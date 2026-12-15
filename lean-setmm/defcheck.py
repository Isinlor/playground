#!/usr/bin/env python3
"""Check that every new $a |- statement in lean.mm is a conservative definition.

Usage:
    metamath-knife --dump-formula lean.mm > formulas.txt
    python3 defcheck.py lean.mm formulas.txt      # set.mm next to lean.mm

Exits with status 1 if any definition fails.  Uses knife's parse trees.  Conditions checked per definition:
  1. shape (wceq LHS RHS) or (wb LHS RHS);
  2. LHS is one new syntax constructor applied to distinct variables;
  3. the constructor has exactly one definition, it is not used in its own RHS,
     and every lean.mm constructor used in the RHS was defined earlier;
  4. variables of the RHS not on the LHS (dummies) are setvars;
  5. every occurrence of a dummy is bound (scope table below);
  6. each dummy has a $d with every other variable of the statement.
"""
import re, sys, json
from collections import defaultdict

MM, FORM = sys.argv[1], sys.argv[2]

# ---------- parse lean.mm statements with scopes ----------
src = open(MM).read()
src = re.sub(r'\$\(.*?\$\)', ' ', src, flags=re.S)
toks = src.split()
scope = [[]]          # stack of lists of $d groups
order = []            # (label, kw, body, dset)
i = 0
while i < len(toks):
    t = toks[i]
    if t == '${':
        scope.append([]); i += 1; continue
    if t == '$}':
        scope.pop(); i += 1; continue
    if t in ('$c', '$v', '$d'):
        j = i + 1
        while toks[j] != '$.': j += 1
        if t == '$d':
            scope[-1].append(toks[i+1:j])
        i = j + 1; continue
    if t == '$[':
        while toks[i] != '$]': i += 1
        i += 1; continue
    if i + 1 < len(toks) and toks[i+1] in ('$a', '$p', '$e', '$f'):
        kw = toks[i+1]; j = i + 2; body = []
        end = '$=' if kw == '$p' else '$.'
        while toks[j] != end: body.append(toks[j]); j += 1
        if kw == '$p':
            while toks[j] != '$.': j += 1
        dpairs = set()
        for lvl in scope:
            for g in lvl:
                for a in g:
                    for b in g:
                        if a != b: dpairs.add((a, b))
        order.append((t, kw, body, dpairs))
        i = j + 1; continue
    i += 1

syn = [l for l, k, b, d in order if k == '$a' and b[0] != '|-']
dfs = [(l, b, d) for l, k, b, d in order if k == '$a' and b[0] == '|-']
synset = set(syn)
pos = {l: n for n, (l, k, b, d) in enumerate(order)}

# ---------- parse trees ----------
trees = {}
for line in open(FORM):
    m = re.match(r'^(\S+): (.*)$', line.rstrip('\n'))
    if m: trees[m.group(1)] = m.group(2)

def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    def go(k):
        if toks[k] == '(':
            head = toks[k+1]; k += 2; args = []
            while toks[k] != ')':
                a, k = go(k); args.append(a)
            return (head, args), k + 1
        return (toks[k], []), k + 1
    t, _ = go(0)
    return t

# $f labels from set.mm: setvar labels start with 'v', classes 'c', wffs 'w'.
VARF = {}
import os
setmm = open(os.path.join(os.path.dirname(os.path.abspath(MM)), 'set.mm')).read()
for m in re.finditer(r'(\S+)\s+\$f\s+(\S+)\s+(\S+)\s+\$\.', setmm):
    VARF[m.group(1)] = (m.group(2), m.group(3))

# scope table: constructor -> indices of args NOT in the scope of its bound setvar(s)
# (binder setvars themselves are at the indices listed in 'binds')
SCOPE = {}
def binder(name, binds, outside, partial=None):
    # outside: arg indices out of scope of every binder; partial: {arg: binders in scope}
    SCOPE[name] = (list(binds), set(outside), partial or {})
# restricted binders: (bound var, domain, body...)
for c in ['ciun', 'ciin', 'cixp', 'cmpt', 'crab', 'wral', 'wrex', 'wreu', 'wrmo',
          'clam', 'cpil', 'csu', 'cprod', 'crio']:
    binder(c, [0], [1])
binder('cmpo', [0, 2], [1], {3: [0]})   # ( x e. A , y e. B |-> C ): B in scope of x only
for c in ['wal', 'wex', 'weu', 'wmo', 'cab', 'cio', 'wnf', 'wnfc']:
    binder(c, [0], [])
binder('copab', [0, 1], [])
binder('coprab', [0, 1, 2], [])
binder('wsb', [1], [0])           # [ y / x ] ph : binds x (arg order y x ph)
binder('wsbc', [1], [0])          # [. A / x ]. ph
binder('csb', [1], [0])           # [_ A / x ]_ B
binder('cint', [], [])

def free_occ(t, dummies, bound=frozenset()):
    """Return set of dummies occurring free in t."""
    head, args = t
    if not args:
        return {head} - bound if head in dummies else set()
    out = set()
    if head in SCOPE:
        binds, outside, partial = SCOPE[head]
        bv = frozenset(args[k][0] for k in binds)
        for k, a in enumerate(args):
            if k in binds: continue
            if k in outside: nb = bound
            elif k in partial: nb = bound | frozenset(args[j][0] for j in partial[k])
            else: nb = bound | bv
            out |= free_occ(a, dummies, nb)
    else:
        for a in args:
            # any other constructor taking a setvar argument directly is unknown
            if not a[1] and a[0] in VARF and VARF[a[0]][0] == 'setvar' and head != 'cv':
                UNKNOWN.add(head)
            out |= free_occ(a, dummies, bound)
    return out

def leaves(t):
    h, a = t
    if not a: return [h]
    r = []
    for x in a: r += leaves(x)
    return r

def heads(t):
    h, a = t
    r = {h}
    for x in a: r |= heads(x)
    return r

UNKNOWN = set()
problems = []
defined_at = {}
for l, b, d in dfs:
    t = parse(trees[l])
    if t[0] not in ('wceq', 'wb'):
        problems.append((l, 'not an equality/biconditional')); continue
    lhs, rhs = t[1]
    c, largs = lhs
    if c not in synset:
        problems.append((l, f'LHS head {c} is not new syntax')); continue
    lv = [a[0] for a in largs]
    if any(a[1] for a in largs) or len(set(lv)) != len(lv) or not all(x in VARF for x in lv):
        problems.append((l, 'LHS args are not distinct variables'))
    if c in defined_at:
        problems.append((l, f'{c} defined twice'))
    defined_at[c] = pos[l]
    hs = heads(rhs)
    if c in hs:
        problems.append((l, 'circular: constant used in its own definition'))
    for h in hs & synset:
        if h != c and (h not in defined_at):
            problems.append((l, f'uses {h} before its definition'))
    allv = {x for x in leaves(t) if x in VARF}
    dummies = allv - set(lv)
    for x in dummies:
        if VARF[x][0] != 'setvar':
            problems.append((l, f'free non-setvar variable {x} on RHS'))
    fo = free_occ(rhs, dummies)
    if fo:
        problems.append((l, f'dummy occurs free: {sorted(fo)}'))
    names = {x: VARF[x][1] for x in allv}
    for x in dummies:
        for y in allv:
            if y != x and (names[x], names[y]) not in d:
                problems.append((l, f'missing $d {names[x]} {names[y]}'))

undef = synset - set(defined_at)
print('syntax axioms:', len(syn), ' definitions:', len(dfs))
print('syntax without definition:', sorted(undef))
print('constructors with setvar args not in scope table:', sorted(UNKNOWN))
print('problems:', len(problems))
for p in problems: print('  ', p)
sys.exit(1 if problems or undef else 0)
