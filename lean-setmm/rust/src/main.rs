//! mmrs: Rust ports of the lean-setmm build tools.
//!
//!   mmrs build OUT.mm SRC...      tool/mmtool.py build
//!   mmrs expand2 IN OUT           tool/expand2.py
//!   mmrs wrapmm FILE              wrapmm.py

mod arena;
mod db;
mod expand;
mod parse;
mod pystr;
mod tool;

fn wrapmm(path: &str) -> Result<(), String> {
    let src = pystr::read_text(path).map_err(|e| format!("{}: {}", path, e))?;
    let mut out: Vec<u8> = Vec::with_capacity(src.len() + src.len() / 16);
    let mut first = true;
    for ln in src.split(|&c| c == b'\n') {
        if !first {
            out.push(b'\n');
        }
        first = false;
        if pystr::plen(ln) <= 79 || ln.starts_with(b"$[") {
            out.extend_from_slice(ln);
            continue;
        }
        let ind = pystr::plen(ln) - pystr::plen(&ln[pystr::lstrip_off(ln)..]);
        let mut cur: Vec<u8> = vec![b' '; ind];
        let mut curlen = ind;
        let cont: Vec<u8> = vec![b' '; ind + 4];
        let mut lines_out: Vec<Vec<u8>> = Vec::new();
        for w in pystr::split(ln) {
            let wl = pystr::plen(w);
            if curlen + wl + 1 > 79 && pystr::has_nonspace(&cur) {
                lines_out.push(pystr::rstrip(&cur).to_vec());
                cur = cont.clone();
                curlen = ind + 4;
            }
            cur.extend_from_slice(w);
            cur.push(b' ');
            curlen += wl + 1;
        }
        lines_out.push(pystr::rstrip(&cur).to_vec());
        out.extend_from_slice(&lines_out.join(&b'\n'));
    }
    std::fs::write(path, &out).map_err(|e| format!("{}: {}", path, e))
}

fn run(args: Vec<String>) -> i32 {
    let usage = "usage: mmrs build OUT SRC... | mmrs expand2 IN OUT | mmrs wrapmm FILE";
    if args.len() < 2 {
        eprintln!("{}", usage);
        return 2;
    }
    match args[1].as_str() {
        "build" => {
            if args.len() < 3 {
                eprintln!("{}", usage);
                return 2;
            }
            let out = &args[2];
            let srcs = &args[3..];
            let setmm = std::env::var("SETMM").unwrap_or_else(|_| "set.mm".to_string());
            match tool::build(&setmm, srcs, out, "$[ set.mm $]\n") {
                Ok(n) => {
                    println!("built {} theorems -> {}", n, out);
                    0
                }
                Err(e) => {
                    println!("BUILD ERROR: {}", e);
                    1
                }
            }
        }
        "expand2" => {
            if args.len() != 4 {
                eprintln!("{}", usage);
                return 2;
            }
            match expand::expand_file(&args[2], &args[3]) {
                Ok(()) => 0,
                Err(e) => {
                    eprintln!("expand2: {}", e);
                    1
                }
            }
        }
        "wrapmm" => {
            if args.len() != 3 {
                eprintln!("{}", usage);
                return 2;
            }
            match wrapmm(&args[2]) {
                Ok(()) => 0,
                Err(e) => {
                    eprintln!("wrapmm: {}", e);
                    1
                }
            }
        }
        _ => {
            eprintln!("{}", usage);
            2
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // deep recursion (parse trees, proofs): run on a thread with a large stack
    let child = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || run(args))
        .expect("thread");
    let code = child.join().unwrap_or(101);
    std::process::exit(code);
}
