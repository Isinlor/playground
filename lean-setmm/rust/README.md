# mmrs: the build tools in Rust

`mmrs` replaces three Python tools of `build.sh` and writes the same files
byte for byte:

| command | replaces |
|---|---|
| `mmrs expand2 IN OUT` | `python3 tool/expand2.py IN OUT` |
| `mmrs build OUT.mm SRC...` | `python3 tool/mmtool.py build OUT.mm SRC...` |
| `mmrs wrapmm FILE` | `python3 wrapmm.py FILE` |

`build.sh` builds it with `cargo build --release --manifest-path rust/Cargo.toml`
and uses it when `cargo` is on the PATH; `MMRS_PYTHON=1 sh build.sh` uses the
Python tools instead.  The generators (`k*spec.py`, `k*.py`, `gen*.py`, ...)
and the checks are unchanged Python.

## What `mmrs build` does

It is a port of `mmtool.py build` (with `mmdb.py`):

* set.mm and the raw Metamath text of the sources are loaded as in
  `DB.load_text` (frames, mandatory hypotheses, `$d` pairs), and the grammar
  is built incrementally from the syntax axioms;
* the parser is `DB.parse`, ported literally: all parses by memoized
  recursive descent with the left-recursion guard, and the caches of
  bracketed class and wff spans across calls (keyed by a 122-bit hash of the
  token span, where Python uses a 128-bit blake2b digest of its text);
* each step goes through the same fast paths (`fast_target`,
  `fast_cong_target`) and falls back to the parser as Python does; `!cong`
  and `!lw` steps are ported as they are (`cong_top`, `lwprove`);
* proofs are emitted as `emit` does: the proof DAG in post-order, uses
  counted, labels in order of first use, `Z` marks, and the same line
  wrapping.

Terms and proofs are hash-consed (one id per structure), so Python's
structural comparisons are id comparisons; a term variable doubles as its
floating hypothesis in proofs.  Nodes made while compiling one theorem live in
a scratch generation that is cleared after it; the ones that must survive
(lemma statements, the parse caches) are promoted.

Not ported: the automatic lemma search of `mmtool.py` (`?` labels and the
AUTO / FIX repair of a label that does not match).  A clean build uses none
(`lean.mm.autofix.json` is `[]`); if a source needs it, `mmrs build` stops
with a message naming the step, and `python3 tool/mmtool.py build` can still
be run to get the fix.

`MMRS_VERBOSE=1` prints progress and a time profile on stderr.

## Build time

Measured on a 2-core, 7 GB machine, on the sources of this tree at 2939
theorems:

| step | Python | Rust |
|---|---|---|
| `mmtool.py build` / `mmrs build` | about 15 min, 5.6 GB peak | 2 min 27 s |
| whole `build.sh` | 29 min 56 s | 12 min 12 s |

`mmrs build` reads and tokenizes the sources on one thread and compiles on
another.  Most of the remaining time is the Python generators.  The
generators that import `kn4c.py` or `kn4cw.py` recomputed the same values
at import time, so `canon` and `inst_fam` there are memoized now (they are
pure functions), with every `.msrc`, `.src` and `lean.mm` unchanged.

## Checked

On the sources of this tree, `build.sh` with mmrs writes the same `lean.mm`
as with the Python tools (`MMRS_PYTHON=1`), and passes its checks.  Needs
Rust 1.77 or newer.
