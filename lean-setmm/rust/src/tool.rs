//! Port of tool/mmtool.py `build`: compiles proof worksheets (*.src) into
//! Metamath with compressed proofs, byte for byte as the Python tool does.
//!
//! Not ported: the automatic lemma search (`?` labels, AUTO / FIX).  A step
//! that needs it stops the build with a message naming the step; the Python
//! tool remains available for that (it writes the fix back as autofix.json).

use crate::arena::{Arena, Id, VARBIT};
use crate::db::{norm_pair, Db, Hyp, Sym, NONE};
use crate::parse::{self, Caches, Wk};
use crate::pystr;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::{BufRead, Write};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

#[allow(clippy::declare_interior_mutable_const)]
const ZERO: AtomicU64 = AtomicU64::new(0);
pub static PROF: [AtomicU64; 8] = [ZERO; 8];
pub const PROF_NAMES: [&str; 8] = ["raw text", "translate", "fast paths", "parse fallback", "match+proof", "cong/lw", "emit", "register+promote"];
#[inline]
fn prof_add(i: usize, t: std::time::Instant) {
    PROF[i].fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
}

#[derive(Clone, Copy)]
enum Tpl {
    C(Sym),
    K(u16),
}

type Sub = Vec<(Sym, Id)>;

#[inline]
fn sget(s: &Sub, v: Sym) -> Option<Id> {
    for &(k, t) in s {
        if k == v {
            return Some(t);
        }
    }
    None
}

#[derive(Clone, Copy)]
enum V {
    Var(Sym),
    Tree(Id),
}

struct K {
    turnstile: Sym,
    setvar: Sym,
    wceq: Sym,
    cv: Sym,
    wi: Sym,
    wb: Sym,
    wcel: Sym,
    clw: Sym,
    c0: Sym,
    cc: Sym,
    cdc: Sym,
    c1: Sym,
    cc0: Sym,
    cr: Sym,
    cn0: Sym,
    cif: Sym,
    arrow: Sym,
    bicond: Sym,
    eq: Sym,
    lparen: Sym,
    rparen: Sym,
    cong: Sym,
    lw: Sym,
    qmark: Sym,
    biidd: Sym,
    eqidd: Sym,
    id: Sym,
    lw0: Sym,
    lwccc: Sym,
    lwcni: Sym,
    recni: Sym,
    re10: Sym,
    deccl: Sym,
    nn0cni: Sym,
    lwifi: Sym,
    numcn: FxHashMap<Sym, Sym>,
    numnn0: FxHashMap<Sym, Sym>,
    lwi: FxHashMap<Sym, Sym>,
    congm: FxHashMap<Sym, Sym>,
    binder: FxHashMap<Sym, Sym>,
}

pub struct Tool {
    pub db: Db,
    pub ar: Arena,
    pub caches: Caches,
    wk: Wk,
    k: K,
    ptree: Vec<Option<(Id, Rc<[Id]>)>>,
    pend_ptree: Vec<usize>,
    /// per assertion index: (start, len) in tpl_items, or (u32::MAX, 0)
    tpl_off: Vec<(u32, u32)>,
    tpl_items: Vec<Tpl>,
    flats: Vec<Option<Rc<[(bool, Sym)]>>>,
    cong_dv: FxHashSet<(Sym, Sym)>,
    cong_memo: Option<(Id, FxHashMap<Id, Id>)>,
    tmemo: FxHashMap<Id, Id>,
    cmemo: FxHashMap<Id, (Id, Id)>,
    // scratch buffers
    vbuf1: Vec<Sym>,
    vbuf2: Vec<Sym>,
    seen: FxHashSet<Id>,
}

pub struct Step {
    pub sn: Sym,
    pub lab: Sym,
    pub refs: Vec<Sym>,
    pub tc: Sym,
    pub expr: Vec<Sym>,
    pub ln: usize,
}

/// A theorem block.  The reader thread fills it with lexicon ids, which the
/// compiling thread translates to symbols in place.
pub struct Thm {
    pub name: Sym,
    pub desc: Vec<u8>,
    pub hyps: Vec<(Sym, Sym, Vec<Sym>)>,
    pub dv: Vec<(Sym, Sym)>,
    pub steps: Vec<Step>,
}

fn err<T>(s: String) -> Result<T, String> {
    Err(s)
}

impl Tool {
    pub fn new(setmm: &str) -> Result<Tool, String> {
        let mut db = Db::new();
        let text = pystr::read_text(setmm).map_err(|e| format!("{}: {}", setmm, e))?;
        db.load_text(&text)?;
        drop(text);
        if let Ok(extra) = std::env::var("LEANMM") {
            if !extra.is_empty() {
                let t = pystr::read_text(&extra).map_err(|e| format!("{}: {}", extra, e))?;
                let s = String::from_utf8_lossy(&t).replace("$[ set.mm $]", "");
                db.load_text(s.as_bytes())?;
            }
        }
        let mut i = |s: &str| db.syms.intern(s.as_bytes());
        let pairs = |i: &mut dyn FnMut(&str) -> Sym, v: &[(&str, &str)]| -> FxHashMap<Sym, Sym> {
            v.iter().map(|(a, b)| (i(a), i(b))).collect()
        };
        let numcn = pairs(
            &mut i,
            &[("cc0", "0cn"), ("c1", "ax-1cn"), ("c2", "2cn"), ("c3", "3cn"), ("c4", "4cn"), ("c5", "5cn"),
              ("c6", "6cn"), ("c7", "7cn"), ("c8", "8cn"), ("c9", "9cn")],
        );
        let numnn0 = pairs(
            &mut i,
            &[("cc0", "0nn0"), ("c1", "1nn0"), ("c2", "2nn0"), ("c3", "3nn0"), ("c4", "4nn0"), ("c5", "5nn0"),
              ("c6", "6nn0"), ("c7", "7nn0"), ("c8", "8nn0"), ("c9", "9nn0")],
        );
        let lwi = pairs(&mut i, &[("cop", "lwopi"), ("csuc", "lwsuci"), ("cun", "lwuni")]);
        let congm = pairs(
            &mut i,
            &[("cop", "opeq12d"), ("ctp", "tpeq123d"), ("cpr", "preq12d"), ("csn", "sneqd"),
              ("csuc", "suceqd"), ("cif", "ifbieq12d"), ("cun", "uneq12d"), ("cin", "ineq12d"),
              ("wcel", "eleq12d"), ("wceq", "eqeq12d"), ("wa", "anbi12d"), ("w3a", "3anbi123d"),
              ("cfv", "fveq12d"), ("wi", "imbi12d"), ("wb", "bibi12d"), ("cxp", "xpeq12d"),
              ("cima", "imaeq12d"), ("wss", "sseq12d"), ("wn", "notbid"), ("wo", "orbi12d"),
              ("wne", "neeq12d"), ("cint", "inteqd"), ("cpw", "pweqd"), ("cdif", "difeq12d"),
              ("wer", "ereq12d"), ("crn", "rneqd"), ("cqs", "qseq12d"), ("cec", "eceq12d"),
              ("cuni", "unieqd"), ("wbr", "breq123d"), ("co", "oveq123d"),
              ("crdg", "rdgeq12d"), ("cdm", "dmeqd"), ("cfrecs", "frecseq123d"),
              ("cseqom", "kseqomeq12d"), ("wfun", "funeqd")],
        );
        let binder = pairs(
            &mut i,
            &[("wral", "raleqbidv"), ("wrex", "rexeqbidv"), ("wex", "exbidv"), ("wal", "albidv"),
              ("crab", "rabeqbidv"), ("copab", "opabbidv"), ("ciun", "iuneq12d"),
              ("cpil", "pileq12d"), ("clam", "lameq12d"), ("cmpt", "mpteq12dv"),
              ("cmpo", "mpoeq123dv"), ("crio", "riotaeqbidv")],
        );
        let k = K {
            turnstile: i("|-"),
            setvar: i("setvar"),
            wceq: i("wceq"),
            cv: i("cv"),
            wi: i("wi"),
            wb: i("wb"),
            wcel: i("wcel"),
            clw: i("clw"),
            c0: i("c0"),
            cc: i("cc"),
            cdc: i("cdc"),
            c1: i("c1"),
            cc0: i("cc0"),
            cr: i("cr"),
            cn0: i("cn0"),
            cif: i("cif"),
            arrow: i("->"),
            bicond: i("<->"),
            eq: i("="),
            lparen: i("("),
            rparen: i(")"),
            cong: i("!cong"),
            lw: i("!lw"),
            qmark: i("?"),
            biidd: i("biidd"),
            eqidd: i("eqidd"),
            id: i("id"),
            lw0: i("lw0"),
            lwccc: i("lwccc"),
            lwcni: i("lwcni"),
            recni: i("recni"),
            re10: i("10re"),
            deccl: i("deccl"),
            nn0cni: i("nn0cni"),
            lwifi: i("lwifi"),
            numcn,
            numnn0,
            lwi,
            congm,
            binder,
        };
        let wk = Wk {
            wff: i("wff"),
            class: i("class"),
            open: [i("("), i("<."), i("{")],
            close: [i(")"), i(">."), i("}")],
        };
        let turnstile = k.turnstile;
        db.build_grammar(turnstile);
        Ok(Tool {
            db,
            ar: Arena::default(),
            caches: Caches::default(),
            wk,
            k,
            ptree: Vec::new(),
            pend_ptree: Vec::new(),
            tpl_off: Vec::new(),
            tpl_items: Vec::new(),
            flats: Vec::new(),
            cong_dv: FxHashSet::default(),
            cong_memo: None,
            tmemo: FxHashMap::default(),
            cmemo: FxHashMap::default(),
            vbuf1: Vec::new(),
            vbuf2: Vec::new(),
            seen: FxHashSet::default(),
        })
    }

    fn st(&self, s: Sym) -> String {
        self.db.syms.st(s)
    }

    // ---------------- parsing helpers
    fn parse(&mut self, tc: Sym, toks: &[Sym]) -> Result<Id, String> {
        parse::parse(&self.db, &mut self.ar, &mut self.caches, &self.wk, tc, toks)
    }

    fn parse_stmt(&mut self, tc: Sym, expr: &[Sym]) -> Result<Id, String> {
        let t = if tc == self.k.turnstile { self.wk.wff } else { tc };
        self.parse(t, expr)
    }

    fn atrees(&mut self, ai: usize) -> Result<(Id, Rc<[Id]>), String> {
        if ai < self.ptree.len() {
            if let Some(x) = &self.ptree[ai] {
                return Ok(x.clone());
            }
        }
        let (tc, expr) = {
            let a = &self.db.assertions[ai];
            (a.tc, a.expr.clone())
        };
        let concl = self.parse_stmt(tc, &expr)?;
        let eh: Vec<(Sym, Rc<[Sym]>)> = self.db.assertions[ai].ehyps.iter().map(|(_, t, e)| (*t, e.clone())).collect();
        let mut hyps = Vec::with_capacity(eh.len());
        for (t, e) in eh {
            hyps.push(self.parse_stmt(t, &e)?);
        }
        let r: (Id, Rc<[Id]>) = (concl, hyps.into());
        if self.ptree.len() <= ai {
            self.ptree.resize(ai + 1, None);
        }
        self.ptree[ai] = Some(r.clone());
        self.pend_ptree.push(ai);
        Ok(r)
    }

    // ---------------- matching
    fn mat(&self, pat: Id, tgt: Id, sub: &mut Sub) -> bool {
        let ph = self.ar.head(pat);
        if ph & VARBIT != 0 {
            let v = ph & !VARBIT;
            if let Some(t) = sget(sub, v) {
                return t == tgt;
            }
            if self.db.vartc(v) == self.k.setvar && !self.ar.is_var(tgt) {
                return false;
            }
            sub.push((v, tgt));
            return true;
        }
        if self.ar.head(tgt) != ph {
            return false;
        }
        let pk = self.ar.kids(pat);
        let tk = self.ar.kids(tgt);
        for (&pc, &tc) in pk.iter().zip(tk.iter()) {
            if !self.mat(pc, tc, sub) {
                return false;
            }
        }
        true
    }

    fn try_assertion(&mut self, ai: usize, tgt: Id, reftrees: &[Id]) -> Result<Option<Sub>, String> {
        {
            let a = &self.db.assertions[ai];
            if a.tc != self.k.turnstile || a.ehyps.len() != reftrees.len() {
                return Ok(None);
            }
        }
        let (concl, hyps) = self.atrees(ai)?;
        let mut sub = Sub::new();
        if !self.mat(concl, tgt, &mut sub) {
            return Ok(None);
        }
        for (&h, &r) in hyps.iter().zip(reftrees.iter()) {
            if !self.mat(h, r, &mut sub) {
                return Ok(None);
            }
        }
        Ok(Some(sub))
    }

    // ---------------- statements computed instead of parsed
    /// the syntax axiom's tokens with each variable replaced by its child index:
    /// a range of tpl_items
    #[inline]
    fn tpl(&mut self, lab: Sym) -> (usize, usize) {
        let ai = self.db.assert_idx(lab).expect("syntax label");
        if ai < self.tpl_off.len() {
            let (st, ln) = self.tpl_off[ai];
            if st != u32::MAX {
                return (st as usize, ln as usize);
            }
        }
        let a = &self.db.assertions[ai];
        let mut varpos: FxHashMap<Sym, u16> = FxHashMap::default();
        for (k, &(_, _, fv)) in a.fhyps.iter().enumerate() {
            varpos.insert(fv, k as u16);
        }
        let st = self.tpl_items.len();
        for x in a.expr.iter() {
            self.tpl_items.push(match varpos.get(x) {
                Some(&k) => Tpl::K(k),
                None => Tpl::C(*x),
            });
        }
        let ln = self.tpl_items.len() - st;
        if self.tpl_off.len() <= ai {
            self.tpl_off.resize(ai + 1, (u32::MAX, 0));
        }
        self.tpl_off[ai] = (st as u32, ln as u32);
        (st, ln)
    }

    /// if the text of tree t occurs in expr at token position pos, the position after it
    fn rmatch(&mut self, t: Id, expr: &[Sym], pos: usize) -> Option<usize> {
        let h = self.ar.head(t);
        if h & VARBIT != 0 {
            return if pos < expr.len() && expr[pos] == (h & !VARBIT) { Some(pos + 1) } else { None };
        }
        let (ts, tl) = self.tpl(h);
        let mut p = pos;
        for j in ts..ts + tl {
            match self.tpl_items[j] {
                Tpl::C(c) => {
                    if p >= expr.len() || expr[p] != c {
                        return None;
                    }
                    p += 1;
                }
                Tpl::K(k) => {
                    let c = self.ar.kids(t)[k as usize];
                    p = self.rmatch(c, expr, p)?;
                }
            }
        }
        Some(p)
    }

    fn first_tok(&mut self, mut t: Id) -> Sym {
        loop {
            let h = self.ar.head(t);
            if h & VARBIT != 0 {
                return h & !VARBIT;
            }
            let (ts, _) = self.tpl(h);
            match self.tpl_items[ts] {
                Tpl::C(c) => return c,
                Tpl::K(k) => t = self.ar.kids(t)[k as usize],
            }
        }
    }

    fn flat(&mut self, ai: usize) -> Result<Rc<[(bool, Sym)]>, String> {
        if ai < self.flats.len() {
            if let Some(f) = &self.flats[ai] {
                return Ok(f.clone());
            }
        }
        let concl = self.atrees(ai)?.0;
        let mut out = Vec::new();
        self.flat_walk(concl, &mut out);
        let r: Rc<[(bool, Sym)]> = out.into();
        if self.flats.len() <= ai {
            self.flats.resize(ai + 1, None);
        }
        self.flats[ai] = Some(r.clone());
        Ok(r)
    }

    /// (true, constant) / (false, variable)
    fn flat_walk(&mut self, t: Id, out: &mut Vec<(bool, Sym)>) {
        let h = self.ar.head(t);
        if h & VARBIT != 0 {
            out.push((false, h & !VARBIT));
            return;
        }
        let (ts, tl) = self.tpl(h);
        for j in ts..ts + tl {
            match self.tpl_items[j] {
                Tpl::C(c) => out.push((true, c)),
                Tpl::K(k) => {
                    let c = self.ar.kids(t)[k as usize];
                    self.flat_walk(c, out);
                }
            }
        }
    }

    fn depths(&self, expr: &[Sym]) -> Vec<i32> {
        let mut d = Vec::with_capacity(expr.len() + 1);
        let mut c = 0i32;
        d.push(0);
        for &x in expr {
            if self.wk.open.contains(&x) {
                c += 1;
            } else if self.wk.close.contains(&x) {
                c -= 1;
            }
            d.push(c);
        }
        d
    }

    fn find_at_depth(expr: &[Sym], tok: Sym, start: usize, d: i32, depths: &[i32]) -> isize {
        let mut i = start;
        while i < expr.len() {
            if expr[i] == tok && depths[i] == d {
                return i as isize;
            }
            i += 1;
        }
        -1
    }

    fn inst(&mut self, t: Id, sub: &Sub) -> Option<Id> {
        // a subtree without variables instantiates to itself (the same structure)
        if !self.ar.has_var(t) {
            return Some(t);
        }
        let h = self.ar.head(t);
        if h & VARBIT != 0 {
            return sget(sub, h & !VARBIT);
        }
        let ks: Vec<Id> = self.ar.kids(t).to_vec();
        let mut cs = Vec::with_capacity(ks.len());
        for c in ks {
            cs.push(self.inst(c, sub)?);
        }
        Some(self.ar.mk(h, &cs))
    }

    fn fast_target(&mut self, ai: usize, tc: Sym, expr: &[Sym], reftrees: &[Id]) -> Option<Id> {
        {
            let a = &self.db.assertions[ai];
            if tc != self.k.turnstile || a.tc != self.k.turnstile || a.ehyps.len() != reftrees.len() {
                return None;
            }
        }
        let (concl, hyps) = self.atrees(ai).ok()?;
        let items = self.flat(ai).ok()?;
        let mut sub = Sub::new();
        for (&h, &r) in hyps.iter().zip(reftrees.iter()) {
            if !self.mat(h, r, &mut sub) {
                return None;
            }
        }
        let n = expr.len();
        let nit = items.len();
        let mut pos = 0usize;
        let mut depths: Option<Vec<i32>> = None;
        for k in 0..nit {
            let (isc, x) = items[k];
            if isc {
                if pos >= n || expr[pos] != x {
                    return None;
                }
                pos += 1;
                continue;
            }
            if let Some(t) = sget(&sub, x) {
                pos = self.rmatch(t, expr, pos)?;
                continue;
            }
            if pos >= n {
                return None;
            }
            let vtc = self.db.vartc(x);
            let end;
            if vtc == self.k.setvar {
                end = pos + 1;
            } else if k + 1 == nit {
                end = n;
            } else {
                let (nisc, nx) = items[k + 1];
                let anchor = if nisc {
                    nx
                } else {
                    let t2 = sget(&sub, nx)?;
                    self.first_tok(t2)
                };
                if depths.is_none() {
                    depths = Some(self.depths(expr));
                }
                let d = depths.as_ref().unwrap();
                let e = Self::find_at_depth(expr, anchor, pos + 1, d[pos], d);
                if e < 0 {
                    return None;
                }
                end = e as usize;
            }
            if vtc == NONE {
                return None;
            }
            let span = &expr[pos..end];
            let tr = self.parse(vtc, span).ok()?;
            if vtc == self.k.setvar && !self.ar.is_var(tr) {
                return None;
            }
            sub.push((x, tr));
            pos = end;
        }
        if pos != n {
            return None;
        }
        self.inst(concl, &sub)
    }

    fn cv_of(&self, t: Id, v: Sym) -> bool {
        if self.ar.head(t) != self.k.cv {
            return false;
        }
        let ks = self.ar.kids(t);
        ks.len() == 1 && self.ar.head(ks[0]) == (v | VARBIT)
    }

    /// t == v or t == ("cv", (("$V", v),))
    #[inline]
    fn is_v(&self, t: Id, v: V) -> bool {
        match v {
            V::Var(x) => self.cv_of(t, x),
            V::Tree(tv) => t == tv,
        }
    }

    fn tsubst_m(&mut self, t: Id, v: V, rep: Id, memo: &mut FxHashMap<Id, Id>) -> Id {
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        // a subtree without variables contains neither ` cv x ` nor a tree with variables
        let ground_skip = !self.ar.has_var(t)
            && match v {
                V::Var(_) => true,
                V::Tree(tv) => self.ar.has_var(tv),
            };
        let res = if ground_skip {
            t
        } else if self.is_v(t, v) {
            rep
        } else if self.ar.is_var(t) {
            t
        } else {
            let ch: Vec<Id> = self.ar.kids(t).to_vec();
            let mut nch = Vec::with_capacity(ch.len());
            let mut same = true;
            for &c in &ch {
                let x = self.tsubst_m(c, v, rep, memo);
                same &= x == c;
                nch.push(x);
            }
            if same {
                t
            } else {
                let h = self.ar.head(t);
                self.ar.mk(h, &nch)
            }
        };
        memo.insert(t, res);
        res
    }

    fn v_of_phi(&self, phi: Id) -> (V, Id) {
        let ks = self.ar.kids(phi);
        let (a, rep) = (ks[0], ks[1]);
        let v = if self.ar.head(a) == self.k.cv {
            let x = self.ar.kids(a)[0];
            V::Var(self.ar.head(x) & !VARBIT)
        } else {
            V::Tree(a)
        };
        (v, rep)
    }

    fn fast_cong_target(&mut self, tc: Sym, expr: &[Sym]) -> Option<Id> {
        let n = expr.len();
        if tc != self.k.turnstile || n < 7 || expr[0] != self.k.lparen || expr[n - 1] != self.k.rparen {
            return None;
        }
        let depths = self.depths(expr);
        let i = Self::find_at_depth(expr, self.k.arrow, 1, 1, &depths);
        if i < 0 || (i as usize) + 1 >= n - 1 {
            return None;
        }
        let i = i as usize;
        let mut j: isize = -1;
        if expr[i + 1] == self.k.lparen
            && expr[n - 2] == self.k.rparen
            && depths[i + 2..n - 1].iter().copied().min().unwrap() >= 2
        {
            j = Self::find_at_depth(expr, self.k.bicond, i + 2, 2, &depths);
            if j >= (n as isize) - 2 {
                j = -1;
            }
        }
        let (rel, ttc, s1, e1, s2, e2);
        if j >= 0 {
            let j = j as usize;
            (rel, ttc, s1, e1, s2, e2) = (self.k.wb, self.wk.wff, i + 2, j, j + 1, n - 2);
        } else {
            let j = Self::find_at_depth(expr, self.k.eq, i + 1, 1, &depths);
            if j < 0 || j as usize >= n - 1 {
                return None;
            }
            let j = j as usize;
            (rel, ttc, s1, e1, s2, e2) = (self.k.wceq, self.wk.class, i + 1, j, j + 1, n - 1);
        }
        let phi = self.parse(self.wk.wff, &expr[1..i]).ok()?;
        let t1 = self.parse(ttc, &expr[s1..e1]).ok()?;
        if self.ar.head(phi) != self.k.wceq {
            return None;
        }
        let (v, rep) = self.v_of_phi(phi);
        let mut memo = FxHashMap::default();
        let t2 = self.tsubst_m(t1, v, rep, &mut memo);
        let seg = &expr[s2..e2];
        match self.rmatch(t2, seg, 0) {
            Some(p) if p == seg.len() => {}
            _ => return None,
        }
        let b = self.ar.mk(rel, &[t1, t2]);
        let tgt = self.ar.mk(self.k.wi, &[phi, b]);
        self.cong_memo = Some((phi, memo));
        Some(tgt)
    }

    // ---------------- vars and dv
    fn tree_vars_into(&mut self, t: Id, which: u8) {
        self.seen.clear();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if !self.seen.insert(x) {
                continue;
            }
            let h = self.ar.head(x);
            if h & VARBIT != 0 {
                let v = h & !VARBIT;
                if which == 1 { self.vbuf1.push(v) } else { self.vbuf2.push(v) }
            } else {
                stack.extend_from_slice(self.ar.kids(x));
            }
        }
    }

    fn vars_pair(&mut self, a: Id, b: Id) {
        self.vbuf1.clear();
        self.vbuf2.clear();
        self.tree_vars_into(a, 1);
        self.tree_vars_into(b, 2);
    }

    fn dv_check_cong(&mut self, ai: usize, sub: &Sub) -> Result<(), String> {
        let dv = self.db.assertions[ai].dv.clone();
        for (v1, v2) in dv {
            let (t1, t2) = match (sget(sub, v1), sget(sub, v2)) {
                (Some(a), Some(b)) => (a, b),
                _ => continue,
            };
            self.vars_pair(t1, t2);
            for xi in 0..self.vbuf1.len() {
                for yi in 0..self.vbuf2.len() {
                    let (x, y) = (self.vbuf1[xi], self.vbuf2[yi]);
                    if x == y {
                        let lab = self.db.assertions[ai].label;
                        return err(format!("cong: dv violation in {} on {}", self.st(lab), self.st(x)));
                    }
                    self.cong_dv.insert(norm_pair(x, y));
                }
            }
        }
        Ok(())
    }

    fn ttc(&self, t: Id) -> Sym {
        let h = self.ar.head(t);
        if h & VARBIT != 0 {
            self.db.vartc(h & !VARBIT)
        } else {
            self.db.assertions[self.db.assert_idx(h).unwrap()].tc
        }
    }

    /// subs: (tree, proof) for the e-hyps
    fn apply(&mut self, lab: Sym, tgt: Id, subs: &[(Id, Id)]) -> Result<Id, String> {
        let ai = match self.db.assert_idx(lab) {
            Some(a) => a,
            None => return err(format!("unknown label {}", self.st(lab))),
        };
        let reftrees: Vec<Id> = subs.iter().map(|x| x.0).collect();
        let mut found = None;
        for perm in permutations(subs.len()) {
            let rt: Vec<Id> = perm.iter().map(|&i| reftrees[i]).collect();
            if let Some(sub) = self.try_assertion(ai, tgt, &rt)? {
                found = Some((perm, sub));
                break;
            }
        }
        let (perm, sub) = match found {
            Some(x) => x,
            None => {
                return err(format!("cong: {} does not apply to {}", self.st(lab), self.tree_text(tgt)));
            }
        };
        let he = self.db.assertions[ai].hypexprs.clone();
        let mut ch = Vec::with_capacity(he.len());
        for (isf, idx) in he {
            if isf {
                let fv = self.db.assertions[ai].fhyps[idx as usize].2;
                match sget(&sub, fv) {
                    Some(t) => ch.push(t),
                    None => return err(format!("cong: unbound var {} in {}", self.st(fv), self.st(lab))),
                }
            } else {
                ch.push(subs[perm[idx as usize]].1);
            }
        }
        self.dv_check_cong(ai, &sub)?;
        Ok(self.ar.mk(lab, &ch))
    }

    fn cong(&mut self, phi: Id, v: V, rep: Id, t1: Id) -> Result<(Id, Id), String> {
        if let Some(&r) = self.cmemo.get(&t1) {
            return Ok(r);
        }
        let r = self.cong_(phi, v, rep, t1)?;
        self.cmemo.insert(t1, r);
        Ok(r)
    }

    fn cong_(&mut self, phi: Id, v: V, rep: Id, t1: Id) -> Result<(Id, Id), String> {
        let mut tm = std::mem::take(&mut self.tmemo);
        let t2 = self.tsubst_m(t1, v, rep, &mut tm);
        self.tmemo = tm;
        let tc = self.ttc(t1);
        let rel = if tc == self.wk.wff { self.k.wb } else { self.k.wceq };
        let b = self.ar.mk(rel, &[t1, t2]);
        let tgt = self.ar.mk(self.k.wi, &[phi, b]);
        if t1 == t2 {
            let l = if tc == self.wk.wff { self.k.biidd } else { self.k.eqidd };
            return Ok((tgt, self.apply(l, tgt, &[])?));
        }
        if self.is_v(t1, v) {
            return Ok((tgt, self.apply(self.k.id, tgt, &[])?));
        }
        let lab = self.ar.head(t1);
        if let Some(&bl) = self.k.binder.get(&lab) {
            let kids: Vec<Id> = self.ar.kids(t1).to_vec();
            let mut subs = Vec::new();
            for c in kids {
                let ctc = self.ttc(c);
                if ctc == self.wk.wff {
                    subs.push(self.cong(phi, v, rep, c)?);
                } else if ctc == self.k.setvar {
                    let bad = match v {
                        V::Var(x) => self.ar.head(c) == (x | VARBIT),
                        V::Tree(tv) => {
                            // c[1] in tree_vars(v)
                            let cv = self.ar.head(c) & !VARBIT;
                            self.vbuf1.clear();
                            self.tree_vars_into(tv, 1);
                            self.vbuf1.contains(&cv)
                        }
                    };
                    if bad {
                        return err("cong: substituted variable is bound".into());
                    }
                } else {
                    subs.push(self.cong(phi, v, rep, c)?);
                }
            }
            return Ok((tgt, self.apply(bl, tgt, &subs)?));
        }
        let cl = match self.k.congm.get(&lab) {
            Some(&c) => c,
            None => return err(format!("cong: no congruence lemma for {}", self.st(lab))),
        };
        let ai = self.db.assert_idx(lab).unwrap();
        let order: Vec<usize> = {
            let a = &self.db.assertions[ai];
            let mut varpos: FxHashMap<Sym, usize> = FxHashMap::default();
            for (k, &(_, _, fv)) in a.fhyps.iter().enumerate() {
                varpos.insert(fv, k);
            }
            a.expr.iter().filter_map(|x| varpos.get(x).copied()).collect()
        };
        let kids: Vec<Id> = self.ar.kids(t1).to_vec();
        let mut subs = Vec::with_capacity(order.len());
        for k in order {
            subs.push(self.cong(phi, v, rep, kids[k])?);
        }
        Ok((tgt, self.apply(cl, tgt, &subs)?))
    }

    fn cong_top(&mut self, tgt: Id) -> Result<Id, String> {
        if self.ar.head(tgt) != self.k.wi {
            return err("cong: expected implication".into());
        }
        let ks = self.ar.kids(tgt);
        let (phi, body) = (ks[0], ks[1]);
        if self.ar.head(phi) != self.k.wceq {
            return err("cong: antecedent must be A = B".into());
        }
        let (v, rep) = self.v_of_phi(phi);
        let bh = self.ar.head(body);
        if bh != self.k.wb && bh != self.k.wceq {
            return err("cong: consequent must be <-> or =".into());
        }
        let bk = self.ar.kids(body);
        let (t1, t2) = (bk[0], bk[1]);
        let cm = self.cong_memo.take();
        self.tmemo = match cm {
            Some((p, m)) if p == phi => m,
            _ => FxHashMap::default(),
        };
        self.cmemo = FxHashMap::default();
        let mut tm = std::mem::take(&mut self.tmemo);
        let x = self.tsubst_m(t1, v, rep, &mut tm);
        self.tmemo = tm;
        if x != t2 {
            return err("cong: right side is not the substitution instance".into());
        }
        let (_, pf) = self.cong(phi, v, rep, t1)?;
        self.tmemo = FxHashMap::default();
        self.cmemo = FxHashMap::default();
        Ok(pf)
    }

    fn lwprove(&mut self, t: Id, known: &FxHashMap<Id, (Id, Id)>) -> Result<(Id, Id), String> {
        if let Some(&r) = known.get(&t) {
            return Ok(r);
        }
        let clw = self.ar.mk(self.k.clw, &[]);
        let tgt = self.ar.mk(self.k.wcel, &[t, clw]);
        let lab = self.ar.head(t);
        let k = &self.k;
        if lab == k.c0 {
            let l = k.lw0;
            return Ok((tgt, self.apply(l, tgt, &[])?));
        }
        if lab == k.cc {
            let l = k.lwccc;
            return Ok((tgt, self.apply(l, tgt, &[])?));
        }
        let ccn = self.ar.mk(self.k.cc, &[]);
        if let Some(&ncl) = self.k.numcn.get(&lab) {
            let cn = self.ar.mk(self.k.wcel, &[t, ccn]);
            let p = self.apply(ncl, cn, &[])?;
            let l = self.k.lwcni;
            return Ok((tgt, self.apply(l, tgt, &[(cn, p)])?));
        }
        if lab == self.k.cdc {
            let c1 = self.ar.mk(self.k.c1, &[]);
            let c0 = self.ar.mk(self.k.cc0, &[]);
            let ten = self.ar.mk(self.k.cdc, &[c1, c0]);
            if t == ten {
                let crr = self.ar.mk(self.k.cr, &[]);
                let re = self.ar.mk(self.k.wcel, &[t, crr]);
                let cn = self.ar.mk(self.k.wcel, &[t, ccn]);
                let p10 = self.apply(self.k.re10, re, &[])?;
                let p = self.apply(self.k.recni, cn, &[(re, p10)])?;
                return Ok((tgt, self.apply(self.k.lwcni, tgt, &[(cn, p)])?));
            }
            let kids: Vec<Id> = self.ar.kids(t).to_vec();
            if kids.iter().all(|&c| self.k.numcn.contains_key(&self.ar.head(c))) {
                let nn = self.ar.mk(self.k.cn0, &[]);
                let mut dig = Vec::new();
                for &c in &kids {
                    let st = self.ar.mk(self.k.wcel, &[c, nn]);
                    let l = self.k.numnn0[&self.ar.head(c)];
                    dig.push((st, self.apply(l, st, &[])?));
                }
                let st = self.ar.mk(self.k.wcel, &[t, nn]);
                let p = self.apply(self.k.deccl, st, &dig)?;
                let cn = self.ar.mk(self.k.wcel, &[t, ccn]);
                let p2 = self.apply(self.k.nn0cni, cn, &[(st, p)])?;
                return Ok((tgt, self.apply(self.k.lwcni, tgt, &[(cn, p2)])?));
            }
        }
        if let Some(&ll) = self.k.lwi.get(&lab) {
            let kids: Vec<Id> = self.ar.kids(t).to_vec();
            let mut subs = Vec::new();
            for c in kids {
                subs.push(self.lwprove(c, known)?);
            }
            return Ok((tgt, self.apply(ll, tgt, &subs)?));
        }
        if lab == self.k.cif {
            let kids: Vec<Id> = self.ar.kids(t).to_vec();
            let mut subs = Vec::new();
            for &c in &kids[1..] {
                subs.push(self.lwprove(c, known)?);
            }
            return Ok((tgt, self.apply(self.k.lwifi, tgt, &subs)?));
        }
        let ls = if lab & VARBIT != 0 { "$V".to_string() } else { self.st(lab) };
        err(format!("!lw: cannot handle {}", ls))
    }

    fn tree_text(&mut self, t: Id) -> String {
        let mut out = Vec::new();
        self.tree_toks(t, &mut out);
        parse::join(&self.db, &out)
    }

    fn tree_toks(&mut self, t: Id, out: &mut Vec<Sym>) {
        for (isc, s) in {
            let mut v = Vec::new();
            self.flat_walk(t, &mut v);
            v
        } {
            let _ = isc;
            out.push(s);
        }
    }

    // ---------------- theorem compilation
    pub fn compile_thm(&mut self, thm: &Thm) -> Result<String, String> {
        let name = thm.name;
        let nm = self.st(name);
        let mut trees: FxHashMap<Sym, Id> = FxHashMap::default();
        let mut proofs: FxHashMap<Sym, Id> = FxHashMap::default();
        for (hl, tc, e) in &thm.hyps {
            let t = self.parse_stmt(*tc, e).map_err(|e| format!("{}: hypothesis: {}", nm, e))?;
            trees.insert(*hl, t);
            proofs.insert(*hl, self.ar.mk(*hl, &[]));
        }
        self.cong_dv.clear();
        for &(a, b) in &thm.dv {
            self.cong_dv.insert(norm_pair(a, b));
        }
        for st in thm.steps.iter() {
            let _t = std::time::Instant::now();
            let Step { sn, lab, refs, tc, expr, ln } = st;
            let (sn, lab, tc, ln) = (*sn, *lab, *tc, *ln);
            let k_cong = self.k.cong;
            let k_lw = self.k.lw;
            let has_q = refs.contains(&self.k.qmark);
            let lab_ai = self.db.assert_idx(lab);
            let mut tgt = None;
            if lab == k_cong {
                tgt = self.fast_cong_target(tc, expr);
            } else if let Some(ai) = lab_ai {
                if !has_q && refs.iter().all(|r| trees.contains_key(r)) {
                    let rt: Vec<Id> = refs.iter().map(|r| trees[r]).collect();
                    tgt = self.fast_target(ai, tc, expr, &rt);
                }
            }
            prof_add(2, _t);
            let _t = std::time::Instant::now();
            let tgt = match tgt {
                Some(t) => t,
                None => self
                    .parse_stmt(tc, expr)
                    .map_err(|e| format!("{} step {} (line {}): {}", nm, self.st(sn), ln, e))?,
            };
            prof_add(3, _t);
            let _t = std::time::Instant::now();
            trees.insert(sn, tgt);
            if has_q {
                return err(format!(
                    "{} step {} (line {}): '?' needs the automatic search, which only the Python tool has",
                    nm, self.st(sn), ln
                ));
            }
            for r in refs.iter() {
                if !trees.contains_key(r) {
                    return err(format!("{} step {}: unknown ref {}", nm, self.st(sn), self.st(*r)));
                }
            }
            let mut reftrees: Vec<Id> = refs.iter().map(|r| trees[r]).collect();
            let mut refs: Vec<Sym> = refs.clone();
            if lab == k_lw {
                let ks = self.ar.kids(tgt).to_vec();
                let clw = self.ar.mk(self.k.clw, &[]);
                if self.ar.head(tgt) != self.k.wcel || ks.len() != 2 || ks[1] != clw {
                    return err(format!("{} step {} (line {}): !lw: expected X e. LW", nm, self.st(sn), ln));
                }
                let mut known = FxHashMap::default();
                for r in &refs {
                    let rt = trees[r];
                    if self.ar.head(rt) == self.k.wcel {
                        let rk = self.ar.kids(rt);
                        if rk[1] == clw {
                            known.insert(rk[0], (rt, proofs[r]));
                        }
                    }
                }
                let p = self
                    .lwprove(ks[0], &known)
                    .map_err(|e| format!("{} step {} (line {}): {}", nm, self.st(sn), ln, e))?;
                proofs.insert(sn, p.1);
                prof_add(5, _t);
                continue;
            }
            if lab == k_cong {
                let p = self.cong_top(tgt).map_err(|e| format!("{} step {} (line {}): {}", nm, self.st(sn), ln, e))?;
                proofs.insert(sn, p);
                prof_add(5, _t);
                continue;
            }
            let ai = match lab_ai {
                Some(a) => a,
                None => {
                    return err(format!(
                        "{} step {} (line {}): unknown label {}; the automatic search is only in the Python tool",
                        nm, self.st(sn), ln, self.st(lab)
                    ))
                }
            };
            let mut sub = self.try_assertion(ai, tgt, &reftrees)?;
            if sub.is_none() && refs.len() > 1 && refs.len() <= 5 {
                for perm in permutations(refs.len()) {
                    let rt: Vec<Id> = perm.iter().map(|&i| reftrees[i]).collect();
                    if let Some(s) = self.try_assertion(ai, tgt, &rt)? {
                        sub = Some(s);
                        refs = perm.iter().map(|&i| refs[i]).collect();
                        reftrees = rt;
                        break;
                    }
                }
            }
            let sub = match sub {
                Some(s) => s,
                None => {
                    return err(format!(
                        "{} step {} (line {}): {} does not match (the Python tool would try its automatic search)\n  target: {}",
                        nm, self.st(sn), ln, self.st(lab), self.tree_text(tgt)
                    ))
                }
            };
            // dv conditions
            let dv = self.db.assertions[ai].dv.clone();
            for (v1, v2) in dv {
                let (a, b) = (sget(&sub, v1).unwrap(), sget(&sub, v2).unwrap());
                self.vars_pair(a, b);
                for xi in 0..self.vbuf1.len() {
                    for yi in 0..self.vbuf2.len() {
                        let (x, y) = (self.vbuf1[xi], self.vbuf2[yi]);
                        if x == y {
                            return err(format!(
                                "{} step {}: dv violation {}/{} both contain {}",
                                nm, self.st(sn), self.st(v1), self.st(v2), self.st(x)
                            ));
                        }
                        self.cong_dv.insert(norm_pair(x, y));
                    }
                }
            }
            let he = self.db.assertions[ai].hypexprs.clone();
            let mut ch = Vec::with_capacity(he.len());
            for (isf, idx) in he {
                if isf {
                    let fv = self.db.assertions[ai].fhyps[idx as usize].2;
                    ch.push(sget(&sub, fv).unwrap());
                } else {
                    ch.push(proofs[&refs[idx as usize]]);
                }
            }
            let p = self.ar.mk(lab, &ch);
            proofs.insert(sn, p);
            prof_add(4, _t);
        }
        let last = match thm.steps.last() {
            Some(l) => l,
            None => return err(format!("{}: no steps", nm)),
        };
        let concl_tc = last.tc;
        let concl_expr: Rc<[Sym]> = last.expr.clone().into();
        let final_ = proofs[&last.sn];
        // register theorem in db (frame: outer hyps + own e-hyps + dv)
        let mut hyplist: Vec<Hyp> = self.db.outer_hyps.clone();
        let outer_has_e = hyplist.iter().any(|h| matches!(h, Hyp::E { .. }));
        for (hl, tc, e) in &thm.hyps {
            hyplist.push(Hyp::E { label: *hl, tc: *tc, expr: e.clone().into() });
        }
        let need_dv: Vec<(Sym, Sym)> = self.cong_dv.iter().copied().collect();
        self.db.add_assertion(name, b'p', concl_tc, concl_expr.clone(), &hyplist, &need_dv)?;
        let ai = self.db.assertions.len() - 1;
        let _t = std::time::Instant::now();
        let text = self.emit(&nm, thm, ai, final_, &need_dv, concl_tc, &concl_expr)?;
        prof_add(6, _t);
        let _t = std::time::Instant::now();
        // the new theorem's trees: those of its steps (they print as its text)
        if !outer_has_e {
            let c = self.ar.promote(trees[&last.sn]);
            let hs: Vec<Id> = thm.hyps.iter().map(|(hl, _, _)| trees[hl]).collect();
            let hs: Vec<Id> = hs.into_iter().map(|h| self.ar.promote(h)).collect();
            if self.ptree.len() <= ai {
                self.ptree.resize(ai + 1, None);
            }
            self.ptree[ai] = Some((c, hs.into()));
        }
        self.end_theorem();
        prof_add(7, _t);
        Ok(text)
    }

    fn end_theorem(&mut self) {
        self.caches.promote_pending(&mut self.ar);
        for ai in std::mem::take(&mut self.pend_ptree) {
            if let Some((c, hs)) = self.ptree[ai].clone() {
                let c2 = self.ar.promote(c);
                let hs2: Vec<Id> = hs.iter().map(|&h| self.ar.promote(h)).collect();
                self.ptree[ai] = Some((c2, hs2.into()));
            }
        }
        self.cong_memo = None;
        self.tmemo = FxHashMap::default();
        self.cmemo = FxHashMap::default();
        self.ar.clear_scratch();
    }

    #[allow(clippy::too_many_arguments)]
    fn emit(
        &mut self,
        name: &str,
        thm: &Thm,
        ai: usize,
        final_: Id,
        need_dv: &[(Sym, Sym)],
        concl_tc: Sym,
        concl_expr: &[Sym],
    ) -> Result<String, String> {
        let a = &self.db.assertions[ai];
        let mut mand: Vec<Sym> = Vec::new();
        for &(isf, idx) in &a.hypexprs {
            if isf {
                mand.push(a.fhyps[idx as usize].0);
            } else {
                mand.push(a.ehyps[idx as usize].0);
            }
        }
        let mut mandset: FxHashMap<Sym, usize> = FxHashMap::default();
        for (i, &l) in mand.iter().enumerate() {
            mandset.insert(l, i + 1);
        }
        // intern the DAG: nodes in post-order of first completion
        let mut ids: FxHashMap<Id, u32> = FxHashMap::default();
        let mut nlab: Vec<Sym> = Vec::new();
        let mut nkids: Vec<Vec<u32>> = Vec::new();
        {
            // iterative post-order
            let mut stack: Vec<(Id, usize)> = vec![(final_, 0)];
            while let Some(&mut (t, ref mut ci)) = stack.last_mut() {
                if *ci == 0 && ids.contains_key(&t) {
                    stack.pop();
                    continue;
                }
                let ks = self.ar.kids(t);
                if *ci < ks.len() {
                    let c = ks[*ci];
                    *ci += 1;
                    if !ids.contains_key(&c) {
                        stack.push((c, 0));
                    }
                    continue;
                }
                stack.pop();
                if ids.contains_key(&t) {
                    continue;
                }
                let h = self.ar.head(t);
                let lab = if h & VARBIT != 0 {
                    let fl = self.db.float_label(h & !VARBIT);
                    if fl == NONE {
                        return err(format!("{}: variable {} has no floating hypothesis", name, self.st(h & !VARBIT)));
                    }
                    fl
                } else {
                    h
                };
                let kk: Vec<u32> = self.ar.kids(t).iter().map(|c| ids[c]).collect();
                ids.insert(t, nlab.len() as u32);
                nlab.push(lab);
                nkids.push(kk);
            }
        }
        let root = ids[&final_] as usize;
        let nn = nlab.len();
        // count uses
        let mut uses = vec![0u32; nn];
        {
            let mut stack = vec![root];
            while let Some(i) = stack.pop() {
                uses[i] += 1;
                if uses[i] == 1 {
                    for &c in nkids[i].iter().rev() {
                        stack.push(c as usize);
                    }
                }
            }
        }
        // labels in post-order of first visit
        let mut labels: Vec<Sym> = Vec::new();
        let mut labidx: FxHashMap<Sym, usize> = FxHashMap::default();
        {
            let mut seen = vec![false; nn];
            let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
            seen[root] = true;
            while let Some(&mut (i, ref mut ci)) = stack.last_mut() {
                if *ci < nkids[i].len() {
                    let c = nkids[i][*ci] as usize;
                    *ci += 1;
                    if !seen[c] {
                        seen[c] = true;
                        stack.push((c, 0));
                    }
                    continue;
                }
                stack.pop();
                let l = nlab[i];
                if !mandset.contains_key(&l) && !labidx.contains_key(&l) {
                    labidx.insert(l, labels.len());
                    labels.push(l);
                }
            }
        }
        let m = mand.len();
        let nl = labels.len();
        let mut saved: Vec<usize> = vec![0; nn]; // 0 = not saved
        let mut nsaved = 0usize;
        let mut letters: Vec<u8> = Vec::new();
        {
            // emit_node, iterative
            let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
            while let Some(&mut (i, ref mut ci)) = stack.last_mut() {
                if *ci == 0 && saved[i] != 0 {
                    enc(saved[i], &mut letters);
                    stack.pop();
                    continue;
                }
                if *ci < nkids[i].len() {
                    let c = nkids[i][*ci] as usize;
                    *ci += 1;
                    stack.push((c, 0));
                    continue;
                }
                stack.pop();
                let l = nlab[i];
                let num = match mandset.get(&l) {
                    Some(&x) => x,
                    None => m + 1 + labidx[&l],
                };
                enc(num, &mut letters);
                if uses[i] > 1 && !nkids[i].is_empty() {
                    nsaved += 1;
                    saved[i] = m + nl + nsaved;
                    letters.push(b'Z');
                }
            }
        }
        // format
        let mut lines: Vec<String> = vec!["${".to_string()];
        let mut dvl: Vec<(String, String)> = need_dv
            .iter()
            .map(|&(x, y)| {
                let (a, b) = (self.st(x), self.st(y));
                if a <= b { (a, b) } else { (b, a) }
            })
            .collect();
        dvl.sort();
        for (x, y) in dvl {
            lines.push(format!("  $d {} {} $.", x, y));
        }
        for (hl, tc, e) in &thm.hyps {
            lines.push(format!("  {} $e {} {} $.", self.st(*hl), self.st(*tc), parse::join(&self.db, e)));
        }
        if !thm.desc.is_empty() {
            let mut d = b"$( ".to_vec();
            d.extend_from_slice(&thm.desc);
            d.extend_from_slice(b" $)");
            lines.push(wrap(&d, "  ", "     "));
        }
        let stmt = format!("{} $p {} {} $=", name, self.st(concl_tc), parse::join(&self.db, concl_expr));
        lines.push(wrap(stmt.as_bytes(), "  ", "      "));
        let labs: Vec<String> = labels.iter().map(|&l| self.st(l)).collect();
        lines.push(wrapproof(&labs, &letters));
        lines.push("$}".to_string());
        let mut s = lines.join("\n");
        s.push('\n');
        Ok(s)
    }
}

fn enc(n: usize, out: &mut Vec<u8>) {
    let mut s: Vec<u8> = vec![b'A' + ((n - 1) % 20) as u8];
    let mut n = (n - 1) / 20;
    while n > 0 {
        s.push(b'U' + ((n - 1) % 5) as u8);
        n = (n - 1) / 5;
    }
    s.reverse();
    out.extend_from_slice(&s);
}

/// itertools.permutations(range(n)) in its order
pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    let mut used = vec![false; n];
    fn rec(n: usize, cur: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                rec(n, cur, used, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    rec(n, &mut cur, &mut used, &mut out);
    out
}

pub fn wrap(s: &[u8], ind: &str, ind2: &str) -> String {
    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut cur: Vec<u8> = ind.as_bytes().to_vec();
    let mut curlen = pystr::plen(&cur);
    for w in pystr::split(s) {
        let wl = pystr::plen(w);
        if curlen + wl + 1 > 79 && pystr::has_nonspace(&cur) {
            lines.push(pystr::rstrip(&cur).to_vec());
            cur = ind2.as_bytes().to_vec();
            curlen = pystr::plen(&cur);
        }
        cur.extend_from_slice(w);
        cur.push(b' ');
        curlen += wl + 1;
    }
    lines.push(pystr::rstrip(&cur).to_vec());
    let v: Vec<u8> = lines.join(&b'\n');
    String::from_utf8(v).expect("utf-8")
}

pub fn wrapproof(labels: &[String], letters: &[u8]) -> String {
    let ind = "    ";
    let mut out: Vec<String> = Vec::new();
    let mut cur = format!("{}(", ind);
    for l in labels {
        if cur.chars().count() + l.chars().count() + 1 > 79 {
            out.push(cur);
            cur = ind.to_string();
        }
        cur.push(' ');
        cur.push_str(l);
    }
    if cur.chars().count() + 2 > 79 {
        out.push(cur);
        cur = ind.to_string();
    }
    cur.push_str(" )");
    out.push(cur);
    let mut k = 0;
    while k < letters.len() {
        let e = (k + 74).min(letters.len());
        out.push(format!("{}{}", ind, std::str::from_utf8(&letters[k..e]).unwrap()));
        k += 74;
    }
    out.last_mut().unwrap().push_str(" $.");
    out.join("\n")
}

// ---------------- source reading

/// Lines of a file as Python's text-mode iteration + _lines_split give them.
pub struct Lines<R: BufRead> {
    r: R,
    buf: Vec<u8>,
    pending: std::collections::VecDeque<Vec<u8>>,
    last_nl: bool,
    done: bool,
}

impl<R: BufRead> Lines<R> {
    pub fn new(r: R) -> Self {
        Lines { r, buf: Vec::new(), pending: Default::default(), last_nl: true, done: false }
    }

    /// next line into `out`; false at the end
    pub fn next_into(&mut self, out: &mut Vec<u8>) -> std::io::Result<bool> {
        if let Some(l) = self.pending.pop_front() {
            *out = l;
            return Ok(true);
        }
        if self.done {
            return Ok(false);
        }
        self.buf.clear();
        let n = self.r.read_until(b'\n', &mut self.buf)?;
        if n == 0 {
            self.done = true;
            if self.last_nl {
                out.clear();
                return Ok(true);
            }
            return Ok(false);
        }
        let mut b = std::mem::take(&mut self.buf);
        if memchr::memchr(b'\r', &b).is_some() {
            // universal newlines: \r\n and \r end lines too
            let mut segs: Vec<Vec<u8>> = Vec::new();
            let mut cur = Vec::new();
            let mut i = 0;
            while i < b.len() {
                let c = b[i];
                if c == b'\r' || c == b'\n' {
                    if c == b'\r' && i + 1 < b.len() && b[i + 1] == b'\n' {
                        i += 1;
                    }
                    segs.push(std::mem::take(&mut cur));
                } else {
                    cur.push(c);
                }
                i += 1;
            }
            // a tail without a terminator can only be the end of the file
            self.last_nl = cur.is_empty();
            if !cur.is_empty() {
                segs.push(cur);
            }
            let mut it = segs.into_iter();
            match it.next() {
                Some(first) => {
                    *out = first;
                    self.pending.extend(it);
                    return Ok(true);
                }
                None => return Ok(false),
            }
        }
        if b.last() == Some(&b'\n') {
            b.pop();
            self.last_nl = true;
        } else {
            self.last_nl = false;
        }
        // hand the line over and keep the caller's old buffer for the next read
        std::mem::swap(out, &mut b);
        self.buf = b;
        Ok(true)
    }
}

/// token -> lexicon id, local to the reader thread; new entries travel with
/// the next message so that the compiling thread can intern them.  Tokens of
/// at most 8 bytes (nearly all) are looked up by their bytes packed in a u64.
struct Lexicon {
    map: hashbrown::HashMap<Box<[u8]>, u32, rustc_hash::FxBuildHasher>,
    skeys: Vec<u64>,
    svals: Vec<u32>,
    sfill: usize,
    new: Vec<Box<[u8]>>,
    n: u32,
}

impl Lexicon {
    fn new() -> Self {
        let cap = 1 << 16;
        Lexicon {
            map: hashbrown::HashMap::with_hasher(rustc_hash::FxBuildHasher),
            skeys: vec![0; cap],
            svals: vec![0; cap],
            sfill: 0,
            new: Vec::new(),
            n: 0,
        }
    }

    fn fresh(&mut self, s: &[u8]) -> u32 {
        let i = self.n;
        self.n += 1;
        self.new.push(s.into());
        i
    }

    #[inline]
    fn slot(&self, k: u64) -> usize {
        let mask = self.skeys.len() - 1;
        ((k.wrapping_mul(0x9E3779B97F4A7C15) >> 32) as usize) & mask
    }

    fn grow(&mut self) {
        let old_k = std::mem::take(&mut self.skeys);
        let old_v = std::mem::take(&mut self.svals);
        let cap = old_k.len() * 2;
        self.skeys = vec![0; cap];
        self.svals = vec![0; cap];
        let mask = cap - 1;
        for (k, v) in old_k.into_iter().zip(old_v) {
            if k != 0 {
                let mut j = self.slot(k);
                while self.skeys[j] != 0 {
                    j = (j + 1) & mask;
                }
                self.skeys[j] = k;
                self.svals[j] = v;
            }
        }
    }

    #[inline]
    fn id(&mut self, s: &[u8]) -> u32 {
        if s.len() <= 8 && !s.contains(&0) {
            let mut b = [0u8; 8];
            b[..s.len()].copy_from_slice(s);
            return self.id_packed(u64::from_le_bytes(b), s);
        }
        self.id_long(s)
    }

    /// `k`: the bytes of `s` (at most 8, no NUL) packed little-endian
    #[inline]
    fn id_packed(&mut self, k: u64, s: &[u8]) -> u32 {
        {
            let mask = self.skeys.len() - 1;
            let mut j = self.slot(k);
            loop {
                let x = self.skeys[j];
                if x == k {
                    return self.svals[j];
                }
                if x == 0 {
                    break;
                }
                j = (j + 1) & mask;
            }
            let i = self.fresh(s);
            self.skeys[j] = k;
            self.svals[j] = i;
            self.sfill += 1;
            if self.sfill * 2 > self.skeys.len() {
                self.grow();
            }
            i
        }
    }

    fn id_long(&mut self, s: &[u8]) -> u32 {
        if let Some(&i) = self.map.get(s) {
            return i;
        }
        let i = self.fresh(s);
        self.map.insert(s.into(), i);
        i
    }
}

enum Msg {
    /// new lexicon entries (in id order), then the item
    Raw(Vec<u8>),
    Thm(Vec<Box<[u8]>>, Thm),
    FileDone(String),
    Err(String),
}

/// the lexicon ids of `b.split()`, in one pass
fn lex_split_into(lex: &mut Lexicon, b: &[u8], out: &mut Vec<u32>) {
    let n = b.len();
    let mut i = 0;
    loop {
        while i < n && pystr::ws_class(b[i]) == 1 {
            i += 1;
        }
        if i >= n {
            return;
        }
        let st = i;
        let mut k: u64 = 0;
        let mut slow = false;
        while i < n {
            let c = b[i];
            match pystr::ws_class(c) {
                0 => {
                    let d = i - st;
                    if d < 8 {
                        k |= (c as u64) << (8 * d);
                    }
                    i += 1;
                }
                1 => break,
                _ => {
                    slow = true;
                    break;
                }
            }
        }
        if slow {
            // a byte >= 0x80 in this token: Python's whitespace rules
            let mut sp = pystr::split(&b[st..]);
            let t = sp.next().unwrap();
            i = st + t.len();
            out.push(lex.id(t));
            continue;
        }
        let t = &b[st..i];
        if t.len() <= 8 && !t.contains(&0) {
            out.push(lex.id_packed(k, t));
        } else {
            out.push(lex.id_long(t));
        }
    }
}

fn read_step_lex(lex: &mut Lexicon, s: &[u8], ln: usize) -> Result<Step, String> {
    let p = match memchr::memmem::find(s, b"::") {
        Some(p) => p,
        None => return err(format!("line {}: bad step {:?}", ln, String::from_utf8_lossy(s))),
    };
    let (left, right) = (&s[..p], &s[p + 2..]);
    let mut lw = pystr::split(left);
    let sn = lex.id(lw.next().ok_or_else(|| format!("line {}: bad step", ln))?);
    let lab = lex.id(lw.next().ok_or_else(|| format!("line {}: bad step", ln))?);
    let refs: Vec<Sym> = lw.map(|x| lex.id(x)).collect();
    let mut toks: Vec<Sym> = Vec::with_capacity(right.len() / 3 + 4);
    lex_split_into(lex, right, &mut toks);
    if toks.is_empty() {
        return err(format!("line {}: bad step", ln));
    }
    let tc = toks[0];
    toks.remove(0);
    Ok(Step { sn, lab, refs, tc, expr: toks, ln })
}

/// iter_src over the files: raw text and theorem blocks, in order
fn reader_main(srcs: Vec<String>, tx: std::sync::mpsc::SyncSender<Msg>) {
    let mut lex = Lexicon::new();
    let r = (|| -> Result<(), String> {
        for src in &srcs {
            let f = std::fs::File::open(src).map_err(|e| format!("{}: {}", src, e))?;
            let mut lines = Lines::new(std::io::BufReader::with_capacity(1 << 20, f));
            let mut raw: Vec<u8> = Vec::new();
            let mut raw_has = false;
            let mut ln: Vec<u8> = Vec::new();
            let mut i: usize = 0; // index of the line just read
            let mut first = true;
            let send = |m: Msg| tx.send(m).map_err(|_| String::from("stopped"));
            loop {
                if !lines.next_into(&mut ln).map_err(|e| format!("{}: {}", src, e))? {
                    break;
                }
                if first {
                    first = false;
                } else {
                    i += 1;
                }
                if pystr::strip(&ln).starts_with(b"@thm") {
                    if raw_has {
                        send(Msg::Raw(std::mem::take(&mut raw)))?;
                        raw_has = false;
                    }
                    let mut sp = pystr::split(&ln);
                    sp.next();
                    let name = lex.id(sp.next().ok_or_else(|| format!("{}: line {}: @thm without a name", src, i + 1))?);
                    let mut thm = Thm { name, desc: Vec::new(), hyps: Vec::new(), dv: Vec::new(), steps: Vec::new() };
                    let mut l2: Vec<u8> = Vec::new();
                    loop {
                        if !lines.next_into(&mut l2).map_err(|e| format!("{}: {}", src, e))? {
                            break;
                        }
                        i += 1;
                        let s = pystr::strip(&l2);
                        if s.starts_with(b"@end") {
                            break;
                        }
                        if s.is_empty() || s.starts_with(b"#") {
                        } else if s.starts_with(b"@desc") {
                            if !thm.desc.is_empty() {
                                thm.desc.push(b' ');
                            }
                            thm.desc.extend_from_slice(pystr::strip(&s[5..]));
                        } else if s.starts_with(b"@hyp") {
                            let parts: Vec<Sym> = pystr::split(&s[4..]).map(|x| lex.id(x)).collect();
                            if parts.len() < 2 {
                                return err(format!("{}: line {}: bad @hyp", src, i + 1));
                            }
                            thm.hyps.push((parts[0], parts[1], parts[2..].to_vec()));
                        } else if s.starts_with(b"@dv") {
                            let vs: Vec<Sym> = pystr::split(&s[3..]).map(|x| lex.id(x)).collect();
                            for a in 0..vs.len() {
                                for b in a + 1..vs.len() {
                                    thm.dv.push((vs[a], vs[b]));
                                }
                            }
                        } else {
                            let st = read_step_lex(&mut lex, s, i + 1).map_err(|e| format!("{}: {}", src, e))?;
                            thm.steps.push(st);
                        }
                    }
                    send(Msg::Thm(std::mem::take(&mut lex.new), thm))?;
                    continue;
                }
                if raw_has {
                    raw.push(b'\n');
                }
                raw.extend_from_slice(&ln);
                raw_has = true;
            }
            if raw_has {
                send(Msg::Raw(std::mem::take(&mut raw)))?;
            }
            send(Msg::FileDone(src.clone()))?;
        }
        Ok(())
    })();
    if let Err(e) = r {
        let _ = tx.send(Msg::Err(e));
    }
}

fn translate(trans: &[Sym], v: &mut [Sym]) {
    for x in v.iter_mut() {
        *x = trans[*x as usize];
    }
}

pub fn build(setmm: &str, srcs: &[String], out: &str, header: &str) -> Result<usize, String> {
    let (tx, rx) = std::sync::mpsc::sync_channel::<Msg>(8);
    let srcs2: Vec<String> = srcs.to_vec();
    let reader = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || reader_main(srcs2, tx))
        .map_err(|e| e.to_string())?;
    let mut tool = Tool::new(setmm)?;
    let mut pieces: Vec<u8> = header.as_bytes().to_vec();
    let mut nthm = 0usize;
    let verbose = std::env::var("MMRS_VERBOSE").is_ok();
    let t0 = std::time::Instant::now();
    let mut trans: Vec<Sym> = Vec::new();
    let res = (|| -> Result<(), String> {
        for msg in rx.iter() {
            match msg {
                Msg::Raw(text) => {
                    let _t = std::time::Instant::now();
                    tool.db.load_text(&text)?;
                    let ts = tool.k.turnstile;
                    tool.db.build_grammar(ts);
                    pieces.extend_from_slice(&text);
                    pieces.push(b'\n');
                    prof_add(0, _t);
                }
                Msg::Thm(newlex, mut thm) => {
                    let _t = std::time::Instant::now();
                    for b in newlex {
                        trans.push(tool.db.syms.intern(&b));
                    }
                    thm.name = trans[thm.name as usize];
                    for (a, b, e) in thm.hyps.iter_mut() {
                        *a = trans[*a as usize];
                        *b = trans[*b as usize];
                        translate(&trans, e);
                    }
                    for (a, b) in thm.dv.iter_mut() {
                        *a = trans[*a as usize];
                        *b = trans[*b as usize];
                    }
                    for st in thm.steps.iter_mut() {
                        st.sn = trans[st.sn as usize];
                        st.lab = trans[st.lab as usize];
                        st.tc = trans[st.tc as usize];
                        translate(&trans, &mut st.refs);
                        translate(&trans, &mut st.expr);
                    }
                    prof_add(1, _t);
                    let text = tool.compile_thm(&thm)?;
                    pieces.extend_from_slice(text.as_bytes());
                    nthm += 1;
                    if verbose && nthm % 200 == 0 {
                        let (p, _) = tool.ar.sizes();
                        eprintln!(
                            "[{:.1}s] {} theorems, {} persistent nodes, {} syms, {} ccache",
                            t0.elapsed().as_secs_f64(),
                            nthm,
                            p,
                            tool.db.syms.info.len(),
                            tool.caches.ccache.len()
                        );
                    }
                }
                Msg::FileDone(src) => {
                    if verbose {
                        eprintln!("[{:.1}s] done {}", t0.elapsed().as_secs_f64(), src);
                    }
                }
                Msg::Err(e) => return Err(e),
            }
        }
        Ok(())
    })();
    if let Err(e) = res {
        // the reader stops when its next send fails
        drop(rx);
        let _ = reader.join();
        return Err(e);
    }
    let _ = reader.join();
    if verbose {
        for i in 0..8 {
            eprintln!("  {:18} {:8.2}s", PROF_NAMES[i], PROF[i].load(Ordering::Relaxed) as f64 / 1e9);
        }
    }
    let mut f = std::fs::File::create(out).map_err(|e| format!("{}: {}", out, e))?;
    f.write_all(&pieces).map_err(|e| e.to_string())?;
    drop(f);
    std::fs::write(format!("{}.autofix.json", out), b"[]").map_err(|e| e.to_string())?;
    Ok(nthm)
}
