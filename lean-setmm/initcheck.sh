#!/bin/sh
# Step 5: rerun the Python recursor checks on a full Init export (not part
# of build.sh; run at each milestone).
#
#   sh initcheck.sh INDS.ndjson.xz      (or an uncompressed .ndjson)
#
# INDS.ndjson.xz: Init's inductive blocks with the constants they mention,
# exported by lean4export 3.1.0 from Lean 4.36.0.  Results (2026-11-29):
#   recgen.py   604 blocks agree, 1 nested skipped
#   gen4a.py    546 non-recursive single inductives agree
#   k12tpl.py   546 agree (df-krt, df-krh)
#   gen4b.py    604 agree
#   gen4c.py    604 agree (the mutual construction; Init has no mutual
#               blocks, mut_small.ndjson has five)
#   gen4d.py    1 agree (the nested construction: Init's one nested block,
#               Lean.Syntax with Array Syntax and List Syntax, its
#               recursors Lean.Syntax.rec, rec_1, rec_2 and their rules;
#               k61a's KRst, transcribed as printed, gives the kernel's
#               restoration on all 10 terms)
#   k23tpl.py   602 agree, 2 differ (df-krtr ... df-kryr; the rule typing
#               of Float.Model and Float32.Model needs Nat literal
#               arithmetic, which the Python checker lacks; their recursor
#               types and rule right sides agree)
#   k17tpl.py   544 agree, 2 differ (df-krl, df-kry; the same two)
#   k39tpl.py   602 agree, 2 differ (df-kmrt ... df-kmry; the same two)
#   initadm.py  604 of 604 admitted by the conditions that need no
#               derivability check
# The exit status is 0 when every check passes except for exactly these two
# known typing failures, and 1 otherwise.
cd "$(dirname "$0")" || exit 1
X=${1:?usage: sh initcheck.sh EXPORT.ndjson[.xz]}
case "$X" in /*) ;; *) X="$OLDPWD/$X" ;; esac
TMP=$(mktemp -d) || exit 1
trap 'rm -rf "$TMP"' EXIT
case "$X" in
    *.xz) python3 -I -c 'import lzma, shutil, sys; shutil.copyfileobj(lzma.open(sys.argv[1]), open(sys.argv[2], "wb"))' "$X" "$TMP/inds.ndjson" || exit 1
          X="$TMP/inds.ndjson" ;;
esac
KNOWN="Float.Model Float32.Model"
st=0
for s in recgen.py gen4a.py k12tpl.py gen4b.py gen4c.py gen4d.py k23tpl.py k39tpl.py k17tpl.py initadm.py; do
    echo "== $s"
    if python3 -I "$s" "$X" > "$TMP/out" 2>&1; then
        cat "$TMP/out"
    else
        cat "$TMP/out"
        case "$s" in
            k23tpl.py|k39tpl.py|k17tpl.py)
                bad=$(sed -n 's/^ILL-TYPED \([^ ]*\) .*/\1/p' "$TMP/out" | sort | tr '\n' ' ')
                ndiff=$(sed -n 's/.* \([0-9]*\) differ.*/\1/p' "$TMP/out" | tail -1)
                if [ "$bad" = "$(echo $KNOWN | tr ' ' '\n' | sort | tr '\n' ' ')" ] && [ "$ndiff" = "2" ]; then
                    echo "(only the known failures: $KNOWN)"
                else
                    st=1
                fi ;;
            *) st=1 ;;
        esac
    fi
done
[ $st = 0 ] && echo "initcheck: OK" || echo "initcheck: FAILED"
exit $st
