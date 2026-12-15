#!/usr/bin/env python3
"""Write automatically resolved proof steps back into worksheet sources.

usage: applyfix.py FIXES.json SOURCE...
Each record names a theorem and a step; the step's label and references
are replaced (or the step is replaced by the listed lines).  Sources that
do not contain the theorem are left alone."""
import json, re, sys

fixes = json.load(open(sys.argv[1]))
files = sys.argv[2:]
texts = {f: open(f).read() for f in files}
done = 0
for fx in fixes:
    for f in files:
        t = texts[f]
        m = re.search(r"^@thm %s\n" % re.escape(fx["thm"]), t, re.M)
        if not m:
            continue
        end = t.index("\n@end", m.end())
        block = t[m.end():end]
        lines = block.split("\n")
        for k, ln in enumerate(lines):
            if ln.startswith(fx["step"] + " ") and " :: " in ln:
                if "lines" in fx:
                    lines[k:k + 1] = fx["lines"]
                else:
                    stmt = ln[ln.index(" :: "):]
                    lines[k] = " ".join([fx["step"], fx["label"]] + fx["refs"]) + stmt
                done += 1
                break
        texts[f] = t[:m.end()] + "\n".join(lines) + t[end:]
        break
for f in files:
    open(f, "w").write(texts[f])
print("applied %d of %d fixes" % (done, len(fixes)))
