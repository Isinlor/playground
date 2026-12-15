//! Hash-consed terms and proofs.  A node is (head, kids); two nodes are equal
//! iff their ids are equal.  Heads are symbols: a label (syntax axiom,
//! assertion or hypothesis), or a variable with VARBIT set (Python's
//! ("$V", v)).  A variable leaf doubles as its floating hypothesis in proofs.
//!
//! Two generations: persistent nodes (lemma statements, parse caches) and
//! scratch nodes (one theorem).  During a theorem the persistent table is
//! only read, so every structure has exactly one id: the persistent one if it
//! exists, else a scratch one.  At the end of a theorem the nodes that must
//! survive are promoted and the scratch generation is cleared.

use hashbrown::hash_table::{Entry, HashTable};
use rustc_hash::FxHashMap;

pub type Id = u32;
pub const SCR: u32 = 1 << 31;
pub const VARBIT: u32 = 1 << 31;

#[derive(Default)]
struct Gen {
    head: Vec<u32>,
    start: Vec<u32>,
    len: Vec<u16>,
    /// the node contains a variable
    hv: Vec<bool>,
    kids: Vec<u32>,
    table: HashTable<u32>,
}

#[inline]
fn hash_node(head: u32, kids: &[Id]) -> u64 {
    const K: u64 = 0xf1357aea2e62a9c5;
    let mut h = (head as u64).wrapping_mul(K) ^ (kids.len() as u64);
    for &k in kids {
        h = (h.rotate_left(26) ^ (k as u64)).wrapping_mul(K);
    }
    h ^ (h >> 29)
}

impl Gen {
    #[inline]
    fn kids_of(&self, i: usize) -> &[Id] {
        let s = self.start[i] as usize;
        &self.kids[s..s + self.len[i] as usize]
    }

    fn find(&self, h: u64, head: u32, kids: &[Id]) -> Option<u32> {
        self.table
            .find(h, |&i| {
                let i = i as usize;
                self.head[i] == head && {
                    let s = self.start[i] as usize;
                    &self.kids[s..s + self.len[i] as usize] == kids
                }
            })
            .copied()
    }

    fn intern(&mut self, h: u64, head: u32, kids: &[Id], has_var: bool) -> u32 {
        let Gen { head: hv, start, len, hv: hasv, kids: kv, table } = self;
        let ent = table.entry(
            h,
            |&i| {
                let i = i as usize;
                hv[i] == head && {
                    let s = start[i] as usize;
                    &kv[s..s + len[i] as usize] == kids
                }
            },
            |&i| {
                let i = i as usize;
                let s = start[i] as usize;
                hash_node(hv[i], &kv[s..s + len[i] as usize])
            },
        );
        match ent {
            Entry::Occupied(o) => *o.get(),
            Entry::Vacant(v) => {
                let id = hv.len() as u32;
                assert!(id < SCR, "arena overflow");
                hv.push(head);
                start.push(kv.len() as u32);
                assert!(kids.len() <= u16::MAX as usize);
                len.push(kids.len() as u16);
                hasv.push(has_var);
                kv.extend_from_slice(kids);
                assert!(kv.len() < u32::MAX as usize, "arena kids overflow");
                v.insert(id);
                id
            }
        }
    }

    fn clear(&mut self) {
        self.head.clear();
        self.start.clear();
        self.len.clear();
        self.hv.clear();
        self.kids.clear();
        self.table.clear();
    }
}

#[derive(Default)]
pub struct Arena {
    p: Gen,
    s: Gen,
    pmemo: FxHashMap<Id, Id>,
}

impl Arena {
    #[inline]
    pub fn head(&self, id: Id) -> u32 {
        if id & SCR != 0 {
            self.s.head[(id & !SCR) as usize]
        } else {
            self.p.head[id as usize]
        }
    }

    #[inline]
    pub fn kids(&self, id: Id) -> &[Id] {
        if id & SCR != 0 {
            self.s.kids_of((id & !SCR) as usize)
        } else {
            self.p.kids_of(id as usize)
        }
    }

    /// the node contains a variable
    #[inline]
    pub fn has_var(&self, id: Id) -> bool {
        if id & SCR != 0 {
            self.s.hv[(id & !SCR) as usize]
        } else {
            self.p.hv[id as usize]
        }
    }

    #[inline]
    pub fn is_var(&self, id: Id) -> bool {
        self.head(id) & VARBIT != 0
    }

    pub fn mk(&mut self, head: u32, kids: &[Id]) -> Id {
        let h = hash_node(head, kids);
        if kids.iter().all(|&k| k & SCR == 0) {
            if let Some(i) = self.p.find(h, head, kids) {
                return i;
            }
        }
        let hv = head & VARBIT != 0 || kids.iter().any(|&k| self.has_var(k));
        self.s.intern(h, head, kids, hv) | SCR
    }

    #[inline]
    pub fn var(&mut self, v: u32) -> Id {
        self.mk(v | VARBIT, &[])
    }

    /// the persistent id of the structure of `id`
    pub fn promote(&mut self, id: Id) -> Id {
        if id & SCR == 0 {
            return id;
        }
        if let Some(&r) = self.pmemo.get(&id) {
            return r;
        }
        let head = self.head(id);
        let ks: Vec<Id> = self.kids(id).to_vec();
        let nk: Vec<Id> = ks.iter().map(|&k| self.promote(k)).collect();
        let h = hash_node(head, &nk);
        let hv = self.has_var(id);
        let r = self.p.intern(h, head, &nk, hv);
        self.pmemo.insert(id, r);
        r
    }

    pub fn clear_scratch(&mut self) {
        self.s.clear();
        self.pmemo.clear();
    }

    pub fn sizes(&self) -> (usize, usize) {
        (self.p.head.len(), self.s.head.len())
    }
}
