import sys
src = open(sys.argv[1]).read().split('\n')
out = []
for ln in src:
    if len(ln) <= 79 or ln.startswith('$[') :
        out.append(ln)
        continue
    ind = len(ln) - len(ln.lstrip())
    words = ln.split()
    cur = ' ' * ind
    cont = ' ' * (ind + 4)
    for w in words:
        if len(cur) + len(w) + 1 > 79 and cur.strip():
            out.append(cur.rstrip())
            cur = cont
        cur += w + ' '
    out.append(cur.rstrip())
open(sys.argv[1], 'w').write('\n'.join(out))
