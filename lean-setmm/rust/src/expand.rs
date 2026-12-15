//! Port of tool/expand2.py: [[NAME a1 ,, a2 ,, ...]] macros (innermost
//! first, leftmost first), @def macros with #k placeholders, and @set NAME
//! value plain macros used as $NAME$.

use crate::pystr;
use rustc_hash::FxHashMap;

struct Macro {
    ar: usize,
    tpl: Vec<u8>,
    hash: bool,
}

const BUILTIN: &[(&str, usize, &str)] = &[
    ("CE", 1, "( ( LI ` {0} ) i^i LW )"),
    ("EV", 2, "( ( LI ` {0} ) ` {1} )"),
    ("EPS", 0, "<. 0 , (/) >."),
    ("CONS", 2, "<. 1 , <. {0} , {1} >. >."),
    ("ID", 0, "<. 2 , (/) >."),
    ("P", 0, "<. 3 , (/) >."),
    ("EXT", 2, "<. 4 , <. {0} , {1} >. >."),
    ("Q", 0, "<. 5 , (/) >."),
    ("SUB", 2, "<. 6 , <. {0} , {1} >. >."),
    ("SORT", 1, "<. 7 , {0} >."),
    ("PI", 2, "<. 8 , <. {0} , {1} >. >."),
    ("LAM", 2, "<. 9 , <. {0} , {1} >. >."),
    ("APP", 2, "<. ; 1 0 , <. {0} , {1} >. >."),
    ("JCTX", 1, "<. 0 , {0} >."),
    ("JSB", 3, "<. 1 , <. <. {0} , {1} >. , {2} >. >."),
    ("JTY", 3, "<. 2 , <. <. {0} , {1} >. , {2} >. >."),
    ("JEQ", 4, "<. 3 , <. <. {0} , <. {1} , {2} >. >. , {3} >. >."),
    ("VSB", 4, "A. {3} e. [[CE {0}]] [[EV {1} {3}]] e. [[CE {2}]]"),
    ("VTY", 4, "A. {3} e. [[CE {0}]] [[EV {1} {3}]] e. [[EV {2} {3}]]"),
    ("VEQ", 5, "A. {4} e. [[CE {0}]] ( [[EV {1} {4}]] = [[EV {2} {4}]] /\\ [[EV {1} {4}]] e. [[EV {3} {4}]] )"),
    ("IMAX", 2, "if ( {1} = (/) , (/) , ( {0} u. {1} ) )"),
    ("XN", 3, "<. CC , <. {0} , <. {1} , {2} >. >. >."),
    ("EQ", 2, "<. CC , <. 0 , <. {0} , {1} >. >. >."),
    ("RFL", 1, "<. CC , <. 1 , <. {0} , (/) >. >. >."),
    ("NEI", 1, "<. CC , <. 2 , <. {0} , (/) >. >. >."),
    ("NEREC", 2, "<. CC , <. 3 , <. {0} , {1} >. >. >."),
    ("QIND", 2, "<. CC , <. 4 , <. {0} , {1} >. >. >."),
    ("CAST", 2, "<. CC , <. 5 , <. {0} , {1} >. >. >."),
    ("NE", 1, "<. CC , <. 6 , <. {0} , (/) >. >. >."),
    ("QUOT", 2, "<. CC , <. 7 , <. {0} , {1} >. >. >."),
    ("QMK", 3, "<. CC , <. 8 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >."),
    ("QLIFT", 2, "<. CC , <. 9 , <. {0} , {1} >. >. >."),
    ("WTY", 2, "<. CC , <. ; 1 0 , <. {0} , {1} >. >. >."),
    ("WMK", 2, "<. CC , <. ; 1 1 , <. {0} , {1} >. >. >."),
    ("SIG", 2, "<. CC , <. ; 1 3 , <. {0} , {1} >. >. >."),
    ("SMK", 2, "<. CC , <. ; 1 4 , <. {0} , {1} >. >. >."),
    ("SREC", 2, "<. CC , <. ; 1 5 , <. {0} , {1} >. >. >."),
    ("SUM", 2, "<. CC , <. ; 1 6 , <. {0} , {1} >. >. >."),
    ("INL", 1, "<. CC , <. ; 1 7 , <. {0} , (/) >. >. >."),
    ("INR", 1, "<. CC , <. ; 1 8 , <. {0} , (/) >. >. >."),
    ("SCASE", 3, "<. CC , <. ; 1 9 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >."),
    ("ULIFT", 1, "<. CC , <. ; 2 0 , <. {0} , (/) >. >. >."),
    ("UP", 1, "<. CC , <. ; 2 1 , <. {0} , (/) >. >. >."),
    ("UREC", 2, "<. CC , <. ; 2 2 , <. {0} , {1} >. >. >."),
    ("EMP", 0, "<. CC , <. ; 2 3 , <. (/) , (/) >. >. >."),
    ("EREC", 2, "<. CC , <. ; 2 4 , <. {0} , {1} >. >. >."),
    ("ACC", 3, "<. CC , <. ; 2 5 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >."),
    ("AINTRO", 2, "<. CC , <. ; 2 6 , <. {0} , {1} >. >. >."),
    ("AREC", 4, "<. CC , <. ; 2 7 , <. {0} , <. 4 , <. {1} , <. 4 , <. {2} , {3} >. >. >. >. >. >. >."),
    ("AHT", 3, "[[PI {0} [[PI [[APP [[APP [[WK1 {1}]] [[Q]]]] [[WK1 {2}]]]] [[ACC [[WK2 {0}]] [[WK2 {1}]] [[V1]]]]]]]]"),
    ("AIH", 5, "[[PI {0} [[PI [[APP [[APP [[WK1 {1}]] [[Q]]]] [[WK1 {3}]]]] [[APP [[APP [[WK2 {2}]] [[V1]]]] [[APP [[APP [[WK2 {4}]] [[V1]]]] [[Q]]]]]]]]]]"),
    ("AMIN", 3, "[[PI {0} [[PI [[AHT [[WK1 {0}]] [[WK1 {1}]] [[Q]]]] [[PI [[AIH [[WK2 {0}]] [[WK2 {1}]] [[WK2 {2}]] [[V1]] [[Q]]]] [[APP [[APP [[WK3 {2}]] [[V2]]]] [[AINTRO [[V2]] [[V1]]]]]]]]]]]]"),
    ("AMOT", 3, "[[PI {0} [[PI [[ACC [[WK1 {0}]] [[WK1 {1}]] [[Q]]]] [[SORT {2}]]]]]]"),
    ("IFF", 2, "<. CC , <. ; 2 8 , <. {0} , {1} >. >. >."),
    ("IFFI", 2, "<. CC , <. ; 2 9 , <. {0} , {1} >. >. >."),
    ("IFFREC", 2, "<. CC , <. ; 3 0 , <. {0} , {1} >. >. >."),
    ("IMIN", 3, "[[PI [[FUN {0} {1}]] [[PI [[FUN [[WK1 {1}]] [[WK1 {0}]]]] [[APP [[WK2 {2}]] [[IFFI [[V1]] [[Q]]]]]]]]]]"),
    ("LMAX", 2, "( ( 1o u. {0} ) u. {1} )"),
    ("WRTY", 3, "[[PI {0} [[PI [[PI [[APP [[WK1 {1}]] [[Q]]]] [[WK2 [[WTY {0} {1}]]]]]] [[PI [[PI [[APP [[WK2 {1}]] [[V1]]]] [[APP [[WK3 {2}]] [[APP [[V1]] [[Q]]]]]]]] [[APP [[WK3 {2}]] [[WMK [[V2]] [[V1]]]]]]]]]]]]"),
    ("WREC", 3, "<. CC , <. ; 1 2 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >."),
    ("WK1", 1, "<. 6 , <. {0} , <. 3 , (/) >. >. >."),
    ("WK2", 1, "[[WK1 [[WK1 {0}]]]]"),
    ("WK3", 1, "[[WK1 [[WK2 {0}]]]]"),
    ("WK4", 1, "[[WK1 [[WK3 {0}]]]]"),
    ("V1", 0, "[[WK1 [[Q]]]]"),
    ("V2", 0, "[[WK2 [[Q]]]]"),
    ("V3", 0, "[[WK3 [[Q]]]]"),
    ("V4", 0, "[[WK4 [[Q]]]]"),
    ("RT", 1, "[[PI {0} [[PI [[SUB {0} [[P]]]] [[SORT (/)]]]]]]"),
    ("FUN", 2, "[[PI {0} [[WK1 {1}]]]]"),
    ("RESP", 3, "[[PI {0} [[PI [[WK1 {0}]] [[PI [[APP [[APP [[WK2 {1}]] [[V1]]]] [[Q]]]] [[EQ [[APP [[WK3 {2}]] [[V2]]]] [[APP [[WK3 {2}]] [[V1]]]]]]]]]]]]"),
    ("FALSE", 0, "<. 8 , <. <. 7 , (/) >. , <. 5 , (/) >. >. >."),
];

fn replace(s: &[u8], pat: &[u8], rep: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    for p in memchr::memmem::find_iter(s, pat) {
        if p < i {
            continue;
        }
        out.extend_from_slice(&s[i..p]);
        out.extend_from_slice(rep);
        i = p + pat.len();
    }
    out.extend_from_slice(&s[i..]);
    out
}

/// the leftmost match of \[\[((?:(?!\[\[|\]\]).)*)\]\] : (start, end)
fn find_macro(s: &[u8]) -> Option<(usize, usize)> {
    let n = s.len();
    let mut from = 0;
    while let Some(p) = memchr::memmem::find(&s[from..], b"[[") {
        let st = from + p;
        let mut j = st + 2;
        // advance to the first "[[" or "]]" (or the end)
        loop {
            if j + 1 >= n {
                j = n;
                break;
            }
            match memchr::memchr2(b'[', b']', &s[j..]) {
                None => {
                    j = n;
                    break;
                }
                Some(q) => {
                    let k = j + q;
                    if k + 1 < n && s[k + 1] == s[k] {
                        j = k;
                        break;
                    }
                    j = k + 1;
                }
            }
        }
        if j + 2 <= n && &s[j..j + 2] == b"]]" {
            return Some((st, j + 2));
        }
        from = st + 1;
    }
    None
}

fn group(toks: &[&[u8]]) -> Result<Vec<Vec<u8>>, String> {
    let is_open = |t: &[u8]| t == b"(" || t == b"<." || t == b"{";
    let is_close = |t: &[u8]| t == b")" || t == b">." || t == b"}";
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let t = toks[i];
        if is_open(t) {
            let mut depth = 0i64;
            let mut j = i;
            loop {
                if j >= toks.len() {
                    return Err("unbalanced brackets in macro arguments".into());
                }
                if is_open(toks[j]) {
                    depth += 1;
                } else if is_close(toks[j]) {
                    depth -= 1;
                }
                if depth == 0 {
                    break;
                }
                j += 1;
            }
            out.push(toks[i..=j].join(&b' '));
            i = j + 1;
        } else {
            out.push(t.to_vec());
            i += 1;
        }
    }
    Ok(out)
}

fn format_tpl(tpl: &[u8], args: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(tpl.len() + 64);
    let mut i = 0;
    while i < tpl.len() {
        let c = tpl[i];
        if c == b'{' {
            if i + 1 < tpl.len() && tpl[i + 1] == b'{' {
                out.push(b'{');
                i += 2;
                continue;
            }
            let e = i + 1 + tpl[i + 1..].iter().position(|&x| x == b'}').ok_or("bad template")?;
            let k: usize = std::str::from_utf8(&tpl[i + 1..e]).unwrap().parse().map_err(|_| "bad template field")?;
            out.extend_from_slice(args.get(k).ok_or("template index out of range")?);
            i = e + 1;
        } else if c == b'}' {
            if i + 1 < tpl.len() && tpl[i + 1] == b'}' {
                out.push(b'}');
                i += 2;
                continue;
            }
            return Err("single '}' in template".into());
        } else {
            out.push(c);
            i += 1;
        }
    }
    Ok(out)
}

pub struct Expander {
    m: FxHashMap<Vec<u8>, Macro>,
}

impl Expander {
    pub fn new() -> Self {
        let mut m = FxHashMap::default();
        for &(n, ar, t) in BUILTIN {
            m.insert(n.as_bytes().to_vec(), Macro { ar, tpl: t.as_bytes().to_vec(), hash: false });
        }
        Expander { m }
    }

    fn expand_once(&self, s: &[u8]) -> Result<Option<Vec<u8>>, String> {
        let (st, en) = match find_macro(s) {
            Some(x) => x,
            None => return Ok(None),
        };
        let body = pystr::strip(&s[st + 2..en - 2]);
        let (name, rest) = pystr::split1(body);
        if name.is_empty() {
            return Err("empty macro".into());
        }
        let ent = self
            .m
            .get(name)
            .ok_or_else(|| format!("unknown macro {}", String::from_utf8_lossy(name)))?;
        let ar = ent.ar;
        let args: Vec<Vec<u8>> = if ar == 0 {
            Vec::new()
        } else if memchr::memmem::find(rest, b",,").is_some() {
            let mut v = Vec::new();
            let mut i = 0;
            for p in memchr::memmem::find_iter(rest, b",,") {
                if p < i {
                    continue;
                }
                v.push(pystr::strip(&rest[i..p]).to_vec());
                i = p + 2;
            }
            v.push(pystr::strip(&rest[i..]).to_vec());
            v
        } else {
            let toks: Vec<&[u8]> = pystr::split(rest).collect();
            let g = group(&toks)?;
            if g.len() == ar {
                g
            } else if ar == 1 {
                vec![pystr::strip(rest).to_vec()]
            } else {
                return Err(format!(
                    "bad args for {}: {:?}",
                    String::from_utf8_lossy(name),
                    String::from_utf8_lossy(rest)
                ));
            }
        };
        if args.len() != ar {
            return Err(format!(
                "arity mismatch for {}: {:?}",
                String::from_utf8_lossy(name),
                String::from_utf8_lossy(rest)
            ));
        }
        let out = if ent.hash {
            let mut o = ent.tpl.clone();
            for k in (0..ar).rev() {
                let pat = format!("#{}", k);
                o = replace(&o, pat.as_bytes(), &args[k]);
            }
            o
        } else {
            format_tpl(&ent.tpl, &args)?
        };
        let mut r = Vec::with_capacity(st + out.len() + (s.len() - en));
        r.extend_from_slice(&s[..st]);
        r.extend_from_slice(&out);
        r.extend_from_slice(&s[en..]);
        Ok(Some(r))
    }

    fn expand(&self, s: Vec<u8>) -> Result<Vec<u8>, String> {
        let mut s = s;
        while let Some(t) = self.expand_once(&s)? {
            s = t;
        }
        Ok(s)
    }

    /// expand2.py's main on a file's text
    pub fn run(&mut self, src: &[u8], out: &mut Vec<u8>) -> Result<(), String> {
        // @set macros, in insertion order
        let mut names: Vec<Vec<u8>> = Vec::new();
        let mut vals: Vec<Vec<u8>> = Vec::new();
        let mut first = true;
        for line in src.split(|&c| c == b'\n') {
            if line.starts_with(b"@def ") {
                let mut it = line.splitn(4, |&c| c == b' ');
                let _ = it.next();
                let name = it.next().ok_or("bad @def")?;
                let ar = it.next().ok_or("bad @def")?;
                let tpl = it.next().ok_or("bad @def")?;
                let ar: usize = std::str::from_utf8(pystr::strip(ar))
                    .map_err(|_| "bad @def arity")?
                    .parse()
                    .map_err(|_| "bad @def arity")?;
                self.m.insert(name.to_vec(), Macro { ar, tpl: tpl.to_vec(), hash: true });
                continue;
            }
            if line.starts_with(b"@set ") {
                let mut it = line.splitn(3, |&c| c == b' ');
                let _ = it.next();
                let name = it.next().ok_or("bad @set")?;
                let val = it.next().ok_or("bad @set")?;
                match names.iter().position(|n| n.as_slice() == name) {
                    Some(k) => vals[k] = val.to_vec(),
                    None => {
                        names.push(name.to_vec());
                        vals.push(val.to_vec());
                    }
                }
                continue;
            }
            let mut line = line.to_vec();
            if !names.is_empty() && memchr::memchr(b'$', &line).is_some() {
                let mut changed = true;
                while changed {
                    changed = false;
                    for k in 0..names.len() {
                        let mut pat = Vec::with_capacity(names[k].len() + 2);
                        pat.push(b'$');
                        pat.extend_from_slice(&names[k]);
                        pat.push(b'$');
                        if memchr::memmem::find(&line, &pat).is_some() {
                            line = replace(&line, &pat, &vals[k]);
                            changed = true;
                        }
                    }
                }
            }
            if !first {
                out.push(b'\n');
            }
            first = false;
            if memchr::memmem::find(&line, b"[[").is_some() {
                let e = self.expand(line)?;
                out.extend_from_slice(&e);
            } else {
                out.extend_from_slice(&line);
            }
        }
        Ok(())
    }
}

pub fn expand_file(inp: &str, outp: &str) -> Result<(), String> {
    let src = pystr::read_text(inp).map_err(|e| format!("{}: {}", inp, e))?;
    let mut out = Vec::with_capacity(src.len() + src.len() / 8);
    let mut ex = Expander::new();
    ex.run(&src, &mut out)?;
    drop(src);
    std::fs::write(outp, &out).map_err(|e| format!("{}: {}", outp, e))
}
