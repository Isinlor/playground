//! Python `str` semantics on UTF-8 bytes: whitespace as `str.split()` /
//! `str.strip()` see it, and `len()` in code points.

/// Length in bytes of the whitespace character at `b[i]`, or 0 if none
/// (Python's whitespace: \t \n \x0b \x0c \r \x1c-\x1f space, U+0085, U+00A0,
/// U+1680, U+2000-U+200A, U+2028, U+2029, U+202F, U+205F, U+3000).
#[inline]
pub fn ws_at(b: &[u8], i: usize) -> usize {
    let c = b[i];
    if c < 0x80 {
        return matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c | 0x1c..=0x1f) as usize;
    }
    let n = b.len();
    match c {
        0xC2 if i + 1 < n && (b[i + 1] == 0x85 || b[i + 1] == 0xA0) => 2,
        0xE1 if i + 2 < n && b[i + 1] == 0x9A && b[i + 2] == 0x80 => 3,
        0xE2 if i + 2 < n => {
            let (x, y) = (b[i + 1], b[i + 2]);
            if (x == 0x80 && (y <= 0x8A || y == 0xA8 || y == 0xA9 || y == 0xAF)) || (x == 0x81 && y == 0x9F) {
                3
            } else {
                0
            }
        }
        0xE3 if i + 2 < n && b[i + 1] == 0x80 && b[i + 2] == 0x80 => 3,
        _ => 0,
    }
}

/// Length of the UTF-8 character starting at b[i] (1 for ASCII / stray bytes).
#[inline]
fn char_len(b: &[u8], i: usize) -> usize {
    let c = b[i];
    let l = if c < 0x80 {
        1
    } else if c >= 0xF0 {
        4
    } else if c >= 0xE0 {
        3
    } else if c >= 0xC0 {
        2
    } else {
        1
    };
    l.min(b.len() - i)
}

const fn ws_table() -> [u8; 256] {
    // 1: ASCII whitespace, 2: a byte >= 0x80 (needs the general test), 0: other
    let mut t = [0u8; 256];
    let ws = [b' ', b'\t', b'\n', b'\r', 0x0b, 0x0c, 0x1c, 0x1d, 0x1e, 0x1f];
    let mut i = 0;
    while i < ws.len() {
        t[ws[i] as usize] = 1;
        i += 1;
    }
    let mut c = 0x80;
    while c < 256 {
        t[c] = 2;
        c += 1;
    }
    t
}
static WS: [u8; 256] = ws_table();

/// 1: ASCII whitespace, 2: a byte >= 0x80, 0: other
#[inline]
pub fn ws_class(c: u8) -> u8 {
    WS[c as usize]
}

/// `s.split()`
pub struct Split<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Iterator for Split<'a> {
    type Item = &'a [u8];
    #[inline]
    fn next(&mut self) -> Option<&'a [u8]> {
        let b = self.b;
        let n = b.len();
        let mut i = self.i;
        // skip whitespace
        while i < n {
            let w = ws_at(b, i);
            if w == 0 {
                break;
            }
            i += w;
        }
        if i >= n {
            self.i = n;
            return None;
        }
        let st = i;
        while i < n {
            match WS[b[i] as usize] {
                0 => i += 1,
                1 => break,
                _ => {
                    if ws_at(b, i) != 0 {
                        break;
                    }
                    i += char_len(b, i);
                }
            }
        }
        self.i = i;
        Some(&b[st..i])
    }
}

#[inline]
pub fn split(b: &[u8]) -> Split<'_> {
    Split { b, i: 0 }
}

/// `s.split(None, 1)` on an already stripped string: (first, rest)
pub fn split1(b: &[u8]) -> (&[u8], &[u8]) {
    let n = b.len();
    let mut i = 0;
    while i < n && ws_at(b, i) == 0 {
        i += char_len(b, i);
    }
    let first = &b[..i];
    while i < n {
        let w = ws_at(b, i);
        if w == 0 {
            break;
        }
        i += w;
    }
    (first, &b[i..])
}

/// byte offset of the first non-whitespace character
pub fn lstrip_off(b: &[u8]) -> usize {
    let mut i = 0;
    while i < b.len() {
        let w = ws_at(b, i);
        if w == 0 {
            break;
        }
        i += w;
    }
    i
}

/// byte offset just past the last non-whitespace character
pub fn rstrip_end(b: &[u8]) -> usize {
    // fast path: ASCII tail
    let mut e = b.len();
    while e > 0 {
        let c = b[e - 1];
        if c < 0x80 {
            if matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c | 0x1c..=0x1f) {
                e -= 1;
                continue;
            }
            return e;
        }
        break;
    }
    // general: scan forward
    let mut i = 0;
    let mut last = 0;
    while i < e {
        let w = ws_at(b, i);
        if w == 0 {
            i += char_len(b, i);
            last = i;
        } else {
            i += w;
        }
    }
    last
}

pub fn strip(b: &[u8]) -> &[u8] {
    let s = lstrip_off(b);
    let e = rstrip_end(b);
    if s >= e {
        &b[0..0]
    } else {
        &b[s..e]
    }
}

pub fn rstrip(b: &[u8]) -> &[u8] {
    &b[..rstrip_end(b)]
}

/// `len(s)`: the number of code points
#[inline]
pub fn plen(b: &[u8]) -> usize {
    if b.is_ascii() {
        return b.len();
    }
    b.iter().filter(|&&c| (c & 0xC0) != 0x80).count()
}

/// `s.strip() != ""`
pub fn has_nonspace(b: &[u8]) -> bool {
    lstrip_off(b) < b.len()
}

/// Python's universal newlines on reading: \r\n and \r become \n.
pub fn univ_newlines(v: Vec<u8>) -> Vec<u8> {
    if memchr::memchr(b'\r', &v).is_none() {
        return v;
    }
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        let c = v[i];
        if c == b'\r' {
            out.push(b'\n');
            if i + 1 < v.len() && v[i + 1] == b'\n' {
                i += 1;
            }
        } else {
            out.push(c);
        }
        i += 1;
    }
    out
}

/// read a file as Python's `open(path).read()` sees it (universal newlines)
pub fn read_text(path: &str) -> std::io::Result<Vec<u8>> {
    Ok(univ_newlines(std::fs::read(path)?))
}
