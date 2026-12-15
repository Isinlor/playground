#!/bin/sh
set -e
cd "$(dirname "$0")"
# needs about 15 GB for the intermediate sources (the sources before k60 at once, then the k60 parts chunk by chunk); every step ends the build on failure
avail=$(df -Pk . | awk 'NR==2 {print $4}'); [ "$avail" -gt 16777216 ] || { echo "BUILD ERROR: less than 16 GB free"; exit 1; }
# The build tools tool/expand2.py, tool/mmtool.py build and wrapmm.py also exist as the Rust program in
# rust/ (mmrs), which writes the same files byte for byte; it is used when cargo is on the PATH
# (MMRS_PYTHON=1 forces the Python tools).
if [ -z "$MMRS_PYTHON" ] && command -v cargo >/dev/null 2>&1; then
    cargo build --quiet --release --manifest-path rust/Cargo.toml || exit 1
    E="rust/target/release/mmrs expand2"
    MMBUILD="rust/target/release/mmrs build"
    WRAPMM="rust/target/release/mmrs wrapmm"
else
    E="python3 tool/expand2.py"
    MMBUILD="python3 tool/mmtool.py build"
    WRAPMM="python3 wrapmm.py"
fi
$E l4.msrc l4.src
$E l4w.msrc l4w.src
$E l4w2.msrc l4w2.src
$E l4a.msrc l4a.src
python3 gen5x.py
python3 gen5.py
$E l6.msrc l6.src
python3 gen6x.py && $E l6x.msrc l6x.src || exit 1
$E l6w.msrc l6w.src
$E l6s.msrc l6s.src
$E l6a.msrc l6a.src
$E l6i.msrc l6i.src
python3 gen7s.py
python3 gen7.py
cat l7defs.msrc l7.msrc l7x.msrc l7y.msrc l7z.msrc l7w.msrc l7s.msrc l7a.msrc l7c.msrc l7e.msrc l7i.msrc > .l7all.msrc && $E .l7all.msrc l7.src || exit 1
cat l7defs.msrc l8.msrc > .l8all.msrc && $E .l8all.msrc l8.src || exit 1
SRCS="l1.src l2.src l3.src l4.src l4w.src l4w2.src l4a.src l5.src l6.src l6x.src l6w.src l6s.src l6a.src l6i.src l7.src l8.src"
$E l9.msrc l9.src && SRCS="$SRCS l9.src" || exit 1
if [ -f l9x.msrc ]; then $E l9x.msrc l9x.src || exit 1; SRCS="$SRCS l9x.src"; fi
python3 l9y.py && $E l9y.msrc l9y.src && SRCS="$SRCS l9y.src" || exit 1
python3 k1spec.py && $E k1.msrc k1.src && SRCS="$SRCS k1.src" || exit 1
python3 k2spec.py && $E k2.msrc k2.src && SRCS="$SRCS k2.src" || exit 1
python3 k3spec.py && $E k3.msrc k3.src && SRCS="$SRCS k3.src" || exit 1
python3 k4spec.py && $E k4.msrc k4.src && SRCS="$SRCS k4.src" || exit 1
python3 k5spec.py && $E k5.msrc k5.src && SRCS="$SRCS k5.src" || exit 1
python3 k6spec.py && $E k6.msrc k6.src && SRCS="$SRCS k6.src" || exit 1
python3 k7spec.py && $E k7.msrc k7.src && SRCS="$SRCS k7.src" || exit 1
python3 k8spec.py && $E k8.msrc k8.src && SRCS="$SRCS k8.src" || exit 1
python3 k9spec.py && $E k9.msrc k9.src && SRCS="$SRCS k9.src" || exit 1
python3 k10spec.py && $E k10.msrc k10.src && SRCS="$SRCS k10.src" || exit 1
python3 k11spec.py && $E k11.msrc k11.src && SRCS="$SRCS k11.src" || exit 1
python3 k12spec.py && $E k12.msrc k12.src && SRCS="$SRCS k12.src" || exit 1
python3 k13spec.py && $E k13.msrc k13.src && SRCS="$SRCS k13.src" || exit 1
python3 k14spec.py && $E k14.msrc k14.src && SRCS="$SRCS k14.src" || exit 1
python3 k15spec.py && $E k15.msrc k15.src && SRCS="$SRCS k15.src" || exit 1
python3 k16spec.py && $E k16.msrc k16.src && SRCS="$SRCS k16.src" || exit 1
python3 k17spec.py && $E k17.msrc k17.src && SRCS="$SRCS k17.src" || exit 1
python3 k18spec.py && $E k18.msrc k18.src && SRCS="$SRCS k18.src" || exit 1
python3 k19spec.py && $E k19.msrc k19.src && SRCS="$SRCS k19.src" || exit 1
python3 k20spec.py && $E k20.msrc k20.src && SRCS="$SRCS k20.src" || exit 1
python3 k21spec.py && $E k21.msrc k21.src && SRCS="$SRCS k21.src" || exit 1
python3 k22spec.py && $E k22.msrc k22.src && SRCS="$SRCS k22.src" || exit 1
python3 k23spec.py && $E k23.msrc k23.src && SRCS="$SRCS k23.src" || exit 1
python3 k24spec.py && $E k24.msrc k24.src && SRCS="$SRCS k24.src" || exit 1
python3 k25spec.py && $E k25.msrc k25.src && SRCS="$SRCS k25.src" || exit 1
python3 -I k26a.py k26a.msrc && python3 -I k26b.py k26b.msrc && cat k26a.msrc k26b.msrc > .k26all.msrc && $E .k26all.msrc k26.src && SRCS="$SRCS k26.src" || exit 1
python3 k27spec.py && $E k27.msrc k27.src && SRCS="$SRCS k27.src" || exit 1
python3 k28spec.py && $E k28.msrc k28.src && SRCS="$SRCS k28.src" || exit 1
python3 -I k29.py k29.msrc && $E k29.msrc k29.src && SRCS="$SRCS k29.src" || exit 1
python3 k30spec.py && $E k30.msrc k30.src && SRCS="$SRCS k30.src" || exit 1
python3 k31spec.py && $E k31.msrc k31.src && SRCS="$SRCS k31.src" || exit 1
python3 k32spec.py && $E k32.msrc k32.src && SRCS="$SRCS k32.src" || exit 1
python3 k33spec.py && $E k33.msrc k33.src && SRCS="$SRCS k33.src" || exit 1
python3 k34spec.py && $E k34.msrc k34.src && SRCS="$SRCS k34.src" || exit 1
python3 k35spec.py && $E k35.msrc k35.src && SRCS="$SRCS k35.src" || exit 1
python3 k36spec.py && $E k36.msrc k36.src && SRCS="$SRCS k36.src" || exit 1
python3 k37spec.py && $E k37.msrc k37.src && SRCS="$SRCS k37.src" || exit 1
python3 -I k38.py k38.msrc && $E k38.msrc k38.src && SRCS="$SRCS k38.src" || exit 1
python3 k39spec.py && $E k39.msrc k39.src && SRCS="$SRCS k39.src" || exit 1
python3 -I k39b.py k39b.msrc && $E k39b.msrc k39b.src && SRCS="$SRCS k39b.src" || exit 1
python3 k40spec.py && $E k40.msrc k40.src && SRCS="$SRCS k40.src" || exit 1
python3 k41spec.py && $E k41.msrc k41.src && SRCS="$SRCS k41.src" || exit 1
python3 k42spec.py && $E k42.msrc k42.src && SRCS="$SRCS k42.src" || exit 1
python3 k43spec.py && $E k43.msrc k43.src && SRCS="$SRCS k43.src" || exit 1
python3 k44spec.py || exit 1
for g in $(python3 k44spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k45spec.py || exit 1
for g in $(python3 k45spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k46spec.py || exit 1
for g in $(python3 k46spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k47spec.py || exit 1
for g in $(python3 k47spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k48spec.py || exit 1
for g in $(python3 k48spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k49spec.py || exit 1
for g in $(python3 k49spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k50spec.py || exit 1
for g in $(python3 k50spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k51spec.py || exit 1
for g in $(python3 k51spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k52spec.py || exit 1
for g in $(python3 k52spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 -I k53.py k53.msrc && $E k53.msrc k53.src && SRCS="$SRCS k53.src" || exit 1
python3 k54a.py && $E k54a.msrc k54a.src && SRCS="$SRCS k54a.src" || exit 1
python3 k55spec.py || exit 1
for g in $(python3 k55spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k56a.py && $E k56a.msrc k56a.src && SRCS="$SRCS k56a.src" || exit 1
python3 k57spec.py || exit 1
for g in $(python3 k57spec.py --parts); do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; SRCS="$SRCS $g.src"; done
python3 k58.py && $E k58.msrc k58.src && SRCS="$SRCS k58.src" || exit 1
python3 -I k59.py k59.msrc && $E k59.msrc k59.src && SRCS="$SRCS k59.src" || exit 1
# lean.mm from the sources so far; the generated ones are then removed to make room
$MMBUILD lean.mm $SRCS || exit 1
for f in $SRCS; do case $f in l1.src|l2.src|l3.src|l4.src) ;; *) rm -f $f ;; esac; done
# the k60 parts in chunks of 60: each chunk's sources are built on top of lean.mm ( LEANMM ) and added to it
set -- $(python3 k60spec.py --parts)
while [ $# -gt 0 ]; do
    CH=""; n=0
    while [ $# -gt 0 ] && [ $n -lt 60 ]; do CH="$CH $1"; shift; n=$((n+1)); done
    python3 k60spec.py --only $(echo $CH | tr ' ' ',') || exit 1
    CS=""
    for g in $CH; do $E $g.msrc $g.src || exit 1; rm -f $g.msrc; CS="$CS $g.src"; done
    LEANMM=lean.mm $MMBUILD .chunk.mm $CS || exit 1
    tail -n +2 .chunk.mm >> lean.mm
    rm -f $CS .chunk.mm .chunk.mm.autofix.json
done
python3 -I lexp.py prelude.ndjson
python3 -I recgen.py classical_em.ndjson
python3 -I gen4a.py classical_em.ndjson
python3 -I k12tpl.py classical_em.ndjson
python3 -I k17tpl.py classical_em.ndjson
python3 -I recgen.py rec_small.ndjson
python3 -I gen4b.py rec_small.ndjson
python3 -I k23tpl.py rec_small.ndjson
python3 -I k23tpl.py classical_em.ndjson
python3 -I recgen.py mut_small.ndjson
python3 -I gen4c.py mut_small.ndjson
python3 -I gen4c.py rec_small.ndjson
python3 -I gen4d.py nest_small.ndjson
python3 -I k39tpl.py mut_small.ndjson
python3 -I k39tpl.py rec_small.ndjson
python3 -I k39tpl.py classical_em.ndjson
python3 -I k54tpl.py mut_small.ndjson
python3 -I k54tpl.py classical_em.ndjson
python3 -I k56tpl.py mut_small.ndjson
python3 -I k56tpl.py classical_em.ndjson
$WRAPMM lean.mm
python3 -I lexp.py prelude.ndjson --mm lean.mm
python3 -I k26a.py --check lean.mm
python3 -I k26b.py --check lean.mm
python3 -I k39b.py --check lean.mm
# every new |- axiom must be a sound definition (shape, no circularity, $d on bound variables);
# defcheck.py reads metamath-knife's parse trees
if command -v metamath-knife >/dev/null 2>&1; then
    metamath-knife --dump-formula lean.mm > .formulas.txt
    python3 -I defcheck.py lean.mm .formulas.txt > .defcheck.log || { cat .defcheck.log; exit 1; }
    head -4 .defcheck.log
else
    echo "defcheck.py skipped: metamath-knife not found (see the header of defcheck.py)"
fi
