//! Port of tool/mmdb.py: database loader and grammar (the parser is in parse.rs).

use crate::pystr;
use hashbrown::HashMap;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use std::rc::Rc;

pub type Sym = u32;
pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub struct SymInfo {
    pub is_var: bool,
    pub vartc: Sym,     // outer-scope typecode or NONE
    pub float: Sym,     // outer-scope float label or NONE
    pub assert: u32,    // assertion index or NONE
}

impl Default for SymInfo {
    fn default() -> Self {
        SymInfo { is_var: false, vartc: NONE, float: NONE, assert: NONE }
    }
}

pub struct Syms {
    map: HashMap<Box<[u8]>, u32, FxBuildHasher>,
    strs: Vec<Box<[u8]>>,
    pub info: Vec<SymInfo>,
}

impl Syms {
    pub fn new() -> Self {
        Syms { map: HashMap::with_hasher(FxBuildHasher), strs: Vec::new(), info: Vec::new() }
    }
    #[inline]
    pub fn intern(&mut self, s: &[u8]) -> Sym {
        if let Some(&i) = self.map.get(s) {
            return i;
        }
        let i = self.strs.len() as u32;
        let b: Box<[u8]> = s.into();
        self.strs.push(b.clone());
        self.map.insert(b, i);
        self.info.push(SymInfo::default());
        i
    }
    #[inline]
    pub fn s(&self, i: Sym) -> &[u8] {
        &self.strs[i as usize]
    }
    pub fn st(&self, i: Sym) -> String {
        String::from_utf8_lossy(self.s(i)).into_owned()
    }
}

#[derive(Clone)]
pub enum Hyp {
    F { label: Sym, tc: Sym, var: Sym },
    E { label: Sym, tc: Sym, expr: Rc<[Sym]> },
}

pub struct Assertion {
    pub label: Sym,
    pub kind: u8,
    pub tc: Sym,
    pub expr: Rc<[Sym]>,
    pub fhyps: Vec<(Sym, Sym, Sym)>,
    pub ehyps: Vec<(Sym, Sym, Rc<[Sym]>)>,
    /// mandatory dv pairs, each (a, b) with a < b by symbol id, deduplicated
    pub dv: Vec<(Sym, Sym)>,
    /// (is_f, index)
    pub hypexprs: Vec<(bool, u32)>,
}

#[derive(Clone, Copy)]
pub enum PSym {
    C(Sym),
    V(Sym, u16),
}

pub struct Prod {
    pub label: Sym,
    pub syms: Box<[PSym]>,
    pub nargs: u16,
}

pub struct Db {
    pub syms: Syms,
    pub assertions: Vec<Assertion>,
    pub outer_hyps: Vec<Hyp>,
    pub outer_dv: Vec<(Sym, Sym)>,
    pub prods: Vec<Prod>,
    pub by_first: FxHashMap<(Sym, Sym), Vec<u32>>,
    pub nt_first: FxHashMap<Sym, Vec<u32>>,
    gram_done: usize,
    // well-known tokens
    t_open_c: Sym,  // $(
    t_close_c: Sym, // $)
}

#[inline]
pub fn norm_pair(a: Sym, b: Sym) -> (Sym, Sym) {
    if a <= b { (a, b) } else { (b, a) }
}

pub struct Tokens<'a> {
    sp: pystr::Split<'a>,
}

impl<'a> Iterator for Tokens<'a> {
    type Item = &'a [u8];
    #[inline]
    fn next(&mut self) -> Option<&'a [u8]> {
        loop {
            let t = self.sp.next()?;
            if t == b"$(" {
                // skip to the token "$)"
                loop {
                    match self.sp.next() {
                        Some(b"$)") => break,
                        Some(_) => {}
                        None => panic!("unterminated comment"),
                    }
                }
                continue;
            }
            return Some(t);
        }
    }
}

pub fn tokens(text: &[u8]) -> Tokens<'_> {
    Tokens { sp: pystr::split(text) }
}

impl Db {
    pub fn new() -> Self {
        let mut syms = Syms::new();
        let t_open_c = syms.intern(b"$(");
        let t_close_c = syms.intern(b"$)");
        Db {
            syms,
            assertions: Vec::new(),
            outer_hyps: Vec::new(),
            outer_dv: Vec::new(),
            prods: Vec::new(),
            by_first: FxHashMap::default(),
            nt_first: FxHashMap::default(),
            gram_done: 0,
            t_open_c,
            t_close_c,
        }
    }

    #[inline]
    pub fn is_var(&self, s: Sym) -> bool {
        self.syms.info[s as usize].is_var
    }
    #[inline]
    pub fn vartc(&self, s: Sym) -> Sym {
        self.syms.info[s as usize].vartc
    }
    #[inline]
    pub fn assert_idx(&self, s: Sym) -> Option<usize> {
        let a = self.syms.info[s as usize].assert;
        if a == NONE { None } else { Some(a as usize) }
    }
    #[inline]
    pub fn float_label(&self, v: Sym) -> Sym {
        self.syms.info[v as usize].float
    }

    pub fn load_text(&mut self, text: &[u8]) -> Result<(), String> {
        let _ = (self.t_open_c, self.t_close_c);
        let mut toks = tokens(text);
        let mut hyps: Vec<Hyp> = std::mem::take(&mut self.outer_hyps);
        let mut dvs: Vec<(Sym, Sym)> = std::mem::take(&mut self.outer_dv);
        // saved (hyps.len(), dvs.len()) of the enclosing frames
        let mut saved: Vec<(usize, usize)> = Vec::new();
        while let Some(t) = toks.next() {
            match t {
                b"${" => {
                    saved.push((hyps.len(), dvs.len()));
                    continue;
                }
                b"$}" => {
                    let (h, d) = saved.pop().ok_or("unmatched $}")?;
                    hyps.truncate(h);
                    dvs.truncate(d);
                    continue;
                }
                b"$c" => {
                    loop {
                        let x = toks.next().ok_or("unterminated $c")?;
                        if x == b"$." {
                            break;
                        }
                        self.syms.intern(x);
                    }
                    continue;
                }
                b"$v" => {
                    loop {
                        let x = toks.next().ok_or("unterminated $v")?;
                        if x == b"$." {
                            break;
                        }
                        let s = self.syms.intern(x);
                        self.syms.info[s as usize].is_var = true;
                    }
                    continue;
                }
                b"$d" => {
                    let mut vs = Vec::new();
                    loop {
                        let x = toks.next().ok_or("unterminated $d")?;
                        if x == b"$." {
                            break;
                        }
                        vs.push(self.syms.intern(x));
                    }
                    for a in 0..vs.len() {
                        for b in a + 1..vs.len() {
                            dvs.push(norm_pair(vs[a], vs[b]));
                        }
                    }
                    continue;
                }
                b"$[" => {
                    loop {
                        let x = toks.next().ok_or("unterminated $[")?;
                        if x == b"$]" {
                            break;
                        }
                    }
                    continue;
                }
                _ => {}
            }
            let label = self.syms.intern(t);
            let kw = toks.next().ok_or("truncated statement")?;
            match kw {
                b"$f" => {
                    let tc = self.syms.intern(toks.next().ok_or("bad $f")?);
                    let var = self.syms.intern(toks.next().ok_or("bad $f")?);
                    let end = toks.next().ok_or("bad $f")?;
                    if end != b"$." {
                        return Err(format!("bad $f {}", self.syms.st(label)));
                    }
                    hyps.push(Hyp::F { label, tc, var });
                    if saved.is_empty() {
                        let inf = &mut self.syms.info[var as usize];
                        inf.float = label;
                        inf.vartc = tc;
                    }
                }
                b"$e" => {
                    let tc = self.syms.intern(toks.next().ok_or("bad $e")?);
                    let mut expr = Vec::new();
                    loop {
                        let x = toks.next().ok_or("unterminated $e")?;
                        if x == b"$." {
                            break;
                        }
                        expr.push(self.syms.intern(x));
                    }
                    hyps.push(Hyp::E { label, tc, expr: expr.into() });
                }
                b"$a" | b"$p" => {
                    let mut body = Vec::new();
                    let stop: &[u8] = if kw == b"$a" { b"$." } else { b"$=" };
                    loop {
                        let x = toks.next().ok_or("unterminated assertion")?;
                        if x == stop {
                            break;
                        }
                        body.push(self.syms.intern(x));
                    }
                    if kw == b"$p" {
                        loop {
                            let x = toks.next().ok_or("unterminated proof")?;
                            if x == b"$." {
                                break;
                            }
                        }
                    }
                    if body.is_empty() {
                        return Err("empty assertion".into());
                    }
                    let tc = body[0];
                    self.add_assertion(label, kw[1], tc, body[1..].into(), &hyps, &dvs)?;
                }
                _ => {
                    return Err(format!("unexpected token {:?}", String::from_utf8_lossy(t)));
                }
            }
        }
        if !saved.is_empty() {
            let (h, d) = saved[0];
            hyps.truncate(h);
            dvs.truncate(d);
        }
        self.outer_hyps = hyps;
        self.outer_dv = dvs;
        Ok(())
    }

    pub fn add_assertion(
        &mut self,
        label: Sym,
        kind: u8,
        tc: Sym,
        expr: Rc<[Sym]>,
        hyps: &[Hyp],
        dvs: &[(Sym, Sym)],
    ) -> Result<(), String> {
        let mut mvars: FxHashSet<Sym> = FxHashSet::default();
        for &x in expr.iter() {
            if self.is_var(x) {
                mvars.insert(x);
            }
        }
        for h in hyps {
            if let Hyp::E { expr: e, .. } = h {
                for &x in e.iter() {
                    if self.is_var(x) {
                        mvars.insert(x);
                    }
                }
            }
        }
        let mut fh = Vec::new();
        let mut eh = Vec::new();
        let mut order = Vec::new();
        for h in hyps {
            match h {
                Hyp::F { label, tc, var } => {
                    if mvars.contains(var) {
                        order.push((true, fh.len() as u32));
                        fh.push((*label, *tc, *var));
                    }
                }
                Hyp::E { label, tc, expr } => {
                    order.push((false, eh.len() as u32));
                    eh.push((*label, *tc, expr.clone()));
                }
            }
        }
        let mut dv: Vec<(Sym, Sym)> =
            dvs.iter().copied().filter(|(a, b)| mvars.contains(a) && mvars.contains(b)).collect();
        dv.sort_unstable();
        dv.dedup();
        if self.syms.info[label as usize].assert != NONE {
            return Err(format!("duplicate label {}", self.syms.st(label)));
        }
        let idx = self.assertions.len() as u32;
        self.assertions.push(Assertion { label, kind, tc, expr, fhyps: fh, ehyps: eh, dv, hypexprs: order });
        self.syms.info[label as usize].assert = idx;
        Ok(())
    }

    pub fn build_grammar(&mut self, turnstile: Sym) {
        for ai in self.gram_done..self.assertions.len() {
            let a = &self.assertions[ai];
            if a.kind != b'a' || a.tc == turnstile {
                continue;
            }
            let mut varpos: FxHashMap<Sym, (u16, Sym)> = FxHashMap::default();
            for (k, &(_, ftc, fv)) in a.fhyps.iter().enumerate() {
                varpos.insert(fv, (k as u16, ftc));
            }
            let syms: Vec<PSym> = a
                .expr
                .iter()
                .map(|x| match varpos.get(x) {
                    Some(&(k, tc)) => PSym::V(tc, k),
                    None => PSym::C(*x),
                })
                .collect();
            let pi = self.prods.len() as u32;
            let tc = a.tc;
            let first = syms.first().copied();
            self.prods.push(Prod { label: a.label, syms: syms.into(), nargs: a.fhyps.len() as u16 });
            match first {
                Some(PSym::C(c)) => self.by_first.entry((tc, c)).or_default().push(pi),
                _ => self.nt_first.entry(tc).or_default().push(pi),
            }
        }
        self.gram_done = self.assertions.len();
    }
}
