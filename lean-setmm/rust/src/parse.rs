//! Port of DB.parse from tool/mmdb.py: all parses by memoized recursive descent
//! over the productions, with a left-recursion guard, and the caches of
//! bracketed class / wff spans across calls.

use crate::arena::{Arena, Id};
use crate::db::{Db, PSym, Sym};
use rustc_hash::FxHashMap;
use std::rc::Rc;

pub type Key = (u32, u64, u64);

#[derive(Default)]
pub struct Caches {
    pub ccache: FxHashMap<Key, Id>,
    pub wcache: FxHashMap<Key, Box<[Id]>>,
    /// keys inserted during the current theorem (their trees may be scratch)
    pub pend_c: Vec<Key>,
    pub pend_w: Vec<Key>,
}

impl Caches {
    pub fn promote_pending(&mut self, ar: &mut Arena) {
        for k in self.pend_c.drain(..) {
            if let Some(v) = self.ccache.get_mut(&k) {
                *v = ar.promote(*v);
            }
        }
        for k in self.pend_w.drain(..) {
            if let Some(v) = self.wcache.get_mut(&k) {
                for x in v.iter_mut() {
                    *x = ar.promote(*x);
                }
            }
        }
    }
}

const MP: u64 = (1u64 << 61) - 1;
const B1: u64 = 0x1f2e3d4c5b6a798;
const B2: u64 = 0x0a5a5a5a3c3c3c3;

#[inline]
fn mulmod(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let lo = (p as u64) & MP;
    let hi = (p >> 61) as u64;
    let r = lo + hi;
    if r >= MP { r - MP } else { r }
}

#[inline]
fn addmod(a: u64, b: u64) -> u64 {
    let r = a + b;
    if r >= MP { r - MP } else { r }
}

#[inline]
fn submod(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + MP - b }
}

pub struct Wk {
    pub wff: Sym,
    pub class: Sym,
    pub open: [Sym; 3],
    pub close: [Sym; 3],
}

type Res = Rc<[(Id, u32)]>;

pub struct Parser<'a> {
    db: &'a Db,
    ar: &'a mut Arena,
    caches: &'a mut Caches,
    wk: &'a Wk,
    toks: &'a [Sym],
    n: u32,
    close: Vec<u32>,
    h1: Vec<u64>,
    h2: Vec<u64>,
    p1: Vec<u64>,
    p2: Vec<u64>,
    memo: FxHashMap<(Sym, u32), Res>,
    empty: Res,
}

pub fn parse(db: &Db, ar: &mut Arena, caches: &mut Caches, wk: &Wk, tc: Sym, toks: &[Sym]) -> Result<Id, String> {
    let n = toks.len();
    let mut close = vec![0u32; n + 1];
    let mut stack: Vec<usize> = Vec::new();
    let mut any_open = false;
    for (k, &t) in toks.iter().enumerate() {
        if wk.open.contains(&t) {
            stack.push(k);
            any_open = true;
        } else if wk.close.contains(&t) {
            if let Some(o) = stack.pop() {
                close[o] = (k + 1) as u32;
            }
        }
    }
    let (mut h1, mut h2, mut p1, mut p2) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    if any_open {
        h1.reserve(n + 1);
        h2.reserve(n + 1);
        p1.reserve(n + 1);
        p2.reserve(n + 1);
        h1.push(0);
        h2.push(0);
        p1.push(1);
        p2.push(1);
        for &t in toks {
            let v = (t as u64) + 1;
            let a = addmod(mulmod(*h1.last().unwrap(), B1), v);
            let b = addmod(mulmod(*h2.last().unwrap(), B2), v);
            h1.push(a);
            h2.push(b);
            let x = mulmod(*p1.last().unwrap(), B1);
            let y = mulmod(*p2.last().unwrap(), B2);
            p1.push(x);
            p2.push(y);
        }
    }
    let mut ps = Parser {
        db,
        ar,
        caches,
        wk,
        toks,
        n: n as u32,
        close,
        h1,
        h2,
        p1,
        p2,
        memo: FxHashMap::default(),
        empty: Rc::from(Vec::new()),
    };
    let res = ps.p(tc, 0);
    let mut full: Vec<Id> = res.iter().filter(|&&(_, j)| j as usize == n).map(|&(t, _)| t).collect();
    if full.is_empty() {
        return Err(format!("cannot parse as {}: {}", db.syms.st(tc), join(db, toks)));
    }
    if full.len() > 1 {
        let mut u: Vec<Id> = Vec::new();
        for t in full {
            if !u.contains(&t) {
                u.push(t);
            }
        }
        if u.len() > 1 {
            return Err(format!("ambiguous parse ({}) for {}", u.len(), join(db, toks)));
        }
        full = u;
    }
    Ok(full[0])
}

pub fn join(db: &Db, toks: &[Sym]) -> String {
    let v: Vec<String> = toks.iter().map(|&t| db.syms.st(t)).collect();
    v.join(" ")
}

impl<'a> Parser<'a> {
    #[inline]
    fn key(&self, i: u32, j: u32) -> Key {
        let (i, j) = (i as usize, j as usize);
        let l = j - i;
        let a = submod(self.h1[j], mulmod(self.h1[i], self.p1[l]));
        let b = submod(self.h2[j], mulmod(self.h2[i], self.p2[l]));
        (l as u32, a, b)
    }

    fn p(&mut self, t: Sym, i: u32) -> Res {
        if let Some(r) = self.memo.get(&(t, i)) {
            return r.clone();
        }
        let j = self.close[i as usize];
        if t == self.wk.class && j != 0 {
            let ck = self.key(i, j);
            if let Some(&tree) = self.caches.ccache.get(&ck) {
                let r: Res = Rc::from(vec![(tree, j)]);
                self.memo.insert((t, i), r.clone());
                return r;
            }
            let res = self.p0(t, i);
            if res.len() == 1 && res[0].1 == j {
                self.caches.ccache.insert(ck, res[0].0);
                self.caches.pend_c.push(ck);
            }
            return res;
        }
        if t == self.wk.wff && j != 0 {
            let ck = self.key(i, j);
            let cached = self.caches.wcache.get(&ck).cloned();
            match cached {
                None => {
                    self.memo.insert((t, i), self.empty.clone());
                    let mut rc = self.p_const(t, i);
                    let rn = self.p_nt(t, i);
                    let all_j = rc.iter().all(|&(_, e)| e == j);
                    let trees: Option<Box<[Id]>> =
                        if all_j { Some(rc.iter().map(|&(tr, _)| tr).collect()) } else { None };
                    rc.extend_from_slice(&rn);
                    let res: Res = Rc::from(rc);
                    self.memo.insert((t, i), res.clone());
                    if let Some(tr) = trees {
                        self.caches.wcache.insert(ck, tr);
                        self.caches.pend_w.push(ck);
                    }
                    return res;
                }
                Some(trees) => {
                    self.memo.insert((t, i), self.empty.clone());
                    let mut v: Vec<(Id, u32)> = trees.iter().map(|&tr| (tr, j)).collect();
                    let rn = self.p_nt(t, i);
                    v.extend_from_slice(&rn);
                    let res: Res = Rc::from(v);
                    self.memo.insert((t, i), res.clone());
                    return res;
                }
            }
        }
        self.p0(t, i)
    }

    fn p_const(&mut self, t: Sym, i: u32) -> Vec<(Id, u32)> {
        let mut res = Vec::new();
        if i < self.n {
            let tok = self.toks[i as usize];
            if self.db.is_var(tok) && self.db.vartc(tok) == t {
                let v = self.ar.var(tok);
                res.push((v, i + 1));
            }
            let db = self.db;
            if let Some(ps) = db.by_first.get(&(t, tok)) {
                for &pi in ps {
                    self.match_prod(pi, i, &mut res);
                }
            }
        }
        res
    }

    fn p_nt(&mut self, t: Sym, i: u32) -> Vec<(Id, u32)> {
        let mut res = Vec::new();
        let db = self.db;
        if let Some(ps) = db.nt_first.get(&t) {
            for &pi in ps {
                self.match_prod(pi, i, &mut res);
            }
        }
        res
    }

    fn p0(&mut self, t: Sym, i: u32) -> Res {
        self.memo.insert((t, i), self.empty.clone());
        let mut res = self.p_const(t, i);
        let rn = self.p_nt(t, i);
        res.extend_from_slice(&rn);
        let r: Res = Rc::from(res);
        self.memo.insert((t, i), r.clone());
        r
    }

    fn match_prod(&mut self, pi: u32, i: u32, out: &mut Vec<(Id, u32)>) {
        let db = self.db;
        let prod = &db.prods[pi as usize];
        let nargs = prod.nargs as usize;
        // partial results: (args, pos); args as a flat list of (argidx, tree)
        let mut partial: Vec<(Vec<(u16, Id)>, u32)> = vec![(Vec::new(), i)];
        for s in prod.syms.iter() {
            let mut newp = Vec::new();
            match *s {
                PSym::C(c) => {
                    for (args, pos) in partial {
                        if pos < self.n && self.toks[pos as usize] == c {
                            newp.push((args, pos + 1));
                        }
                    }
                }
                PSym::V(tc, k) => {
                    for (args, pos) in partial {
                        let r = self.p(tc, pos);
                        for &(tree, pos2) in r.iter() {
                            let mut a2 = args.clone();
                            a2.push((k, tree));
                            newp.push((a2, pos2));
                        }
                    }
                }
            }
            partial = newp;
            if partial.is_empty() {
                return;
            }
        }
        let mut ch: Vec<Id> = vec![u32::MAX; nargs];
        for (args, pos) in partial {
            for c in ch.iter_mut() {
                *c = u32::MAX;
            }
            for (k, tr) in args {
                ch[k as usize] = tr;
            }
            let id = self.ar.mk(prod.label, &ch);
            out.push((id, pos));
        }
    }
}
