#!/usr/bin/env python3
"""Parameterized macro expander: [[NAME a1 ,, a2 ,, ...]] (innermost first).
If no ',,' occurs and the token count equals the arity, tokens are the args.
Also supports '@set NAME value' plain macros used as $NAME$."""
import sys, re

M = {
    'CE': (1, '( ( LI ` {0} ) i^i LW )'),
    'EV': (2, '( ( LI ` {0} ) ` {1} )'),
    'EPS': (0, '<. 0 , (/) >.'),
    'CONS': (2, '<. 1 , <. {0} , {1} >. >.'),
    'ID': (0, '<. 2 , (/) >.'),
    'P': (0, '<. 3 , (/) >.'),
    'EXT': (2, '<. 4 , <. {0} , {1} >. >.'),
    'Q': (0, '<. 5 , (/) >.'),
    'SUB': (2, '<. 6 , <. {0} , {1} >. >.'),
    'SORT': (1, '<. 7 , {0} >.'),
    'PI': (2, '<. 8 , <. {0} , {1} >. >.'),
    'LAM': (2, '<. 9 , <. {0} , {1} >. >.'),
    'APP': (2, '<. ; 1 0 , <. {0} , {1} >. >.'),
    'JCTX': (1, '<. 0 , {0} >.'),
    'JSB': (3, '<. 1 , <. <. {0} , {1} >. , {2} >. >.'),
    'JTY': (3, '<. 2 , <. <. {0} , {1} >. , {2} >. >.'),
    'JEQ': (4, '<. 3 , <. <. {0} , <. {1} , {2} >. >. , {3} >. >.'),
    'VSB': (4, 'A. {3} e. [[CE {0}]] [[EV {1} {3}]] e. [[CE {2}]]'),
    'VTY': (4, 'A. {3} e. [[CE {0}]] [[EV {1} {3}]] e. [[EV {2} {3}]]'),
    'VEQ': (5, 'A. {4} e. [[CE {0}]] ( [[EV {1} {4}]] = [[EV {2} {4}]] /\\ [[EV {1} {4}]] e. [[EV {3} {4}]] )'),
    'IMAX': (2, 'if ( {1} = (/) , (/) , ( {0} u. {1} ) )'),
    'XN': (3, '<. CC , <. {0} , <. {1} , {2} >. >. >.'),
    'EQ': (2, '<. CC , <. 0 , <. {0} , {1} >. >. >.'),
    'RFL': (1, '<. CC , <. 1 , <. {0} , (/) >. >. >.'),
    'NEI': (1, '<. CC , <. 2 , <. {0} , (/) >. >. >.'),
    'NEREC': (2, '<. CC , <. 3 , <. {0} , {1} >. >. >.'),
    'QIND': (2, '<. CC , <. 4 , <. {0} , {1} >. >. >.'),
    'CAST': (2, '<. CC , <. 5 , <. {0} , {1} >. >. >.'),
    'NE': (1, '<. CC , <. 6 , <. {0} , (/) >. >. >.'),
    'QUOT': (2, '<. CC , <. 7 , <. {0} , {1} >. >. >.'),
    'QMK': (3, '<. CC , <. 8 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >.'),
    'QLIFT': (2, '<. CC , <. 9 , <. {0} , {1} >. >. >.'),
    'WTY': (2, '<. CC , <. ; 1 0 , <. {0} , {1} >. >. >.'),
    'WMK': (2, '<. CC , <. ; 1 1 , <. {0} , {1} >. >. >.'),
    'SIG': (2, '<. CC , <. ; 1 3 , <. {0} , {1} >. >. >.'),
    'SMK': (2, '<. CC , <. ; 1 4 , <. {0} , {1} >. >. >.'),
    'SREC': (2, '<. CC , <. ; 1 5 , <. {0} , {1} >. >. >.'),
    'SUM': (2, '<. CC , <. ; 1 6 , <. {0} , {1} >. >. >.'),
    'INL': (1, '<. CC , <. ; 1 7 , <. {0} , (/) >. >. >.'),
    'INR': (1, '<. CC , <. ; 1 8 , <. {0} , (/) >. >. >.'),
    'SCASE': (3, '<. CC , <. ; 1 9 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >.'),
    'ULIFT': (1, '<. CC , <. ; 2 0 , <. {0} , (/) >. >. >.'),
    'UP': (1, '<. CC , <. ; 2 1 , <. {0} , (/) >. >. >.'),
    'UREC': (2, '<. CC , <. ; 2 2 , <. {0} , {1} >. >. >.'),
    'EMP': (0, '<. CC , <. ; 2 3 , <. (/) , (/) >. >. >.'),
    'EREC': (2, '<. CC , <. ; 2 4 , <. {0} , {1} >. >. >.'),
    'ACC': (3, '<. CC , <. ; 2 5 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >.'),
    'AINTRO': (2, '<. CC , <. ; 2 6 , <. {0} , {1} >. >. >.'),
    'AREC': (4, '<. CC , <. ; 2 7 , <. {0} , <. 4 , <. {1} , <. 4 , <. {2} , {3} >. >. >. >. >. >. >.'),
    'AHT': (3, '[[PI {0} [[PI [[APP [[APP [[WK1 {1}]] [[Q]]]] [[WK1 {2}]]]] [[ACC [[WK2 {0}]] [[WK2 {1}]] [[V1]]]]]]]]'),
    'AIH': (5, '[[PI {0} [[PI [[APP [[APP [[WK1 {1}]] [[Q]]]] [[WK1 {3}]]]] [[APP [[APP [[WK2 {2}]] [[V1]]]] [[APP [[APP [[WK2 {4}]] [[V1]]]] [[Q]]]]]]]]]]'),
    'AMIN': (3, '[[PI {0} [[PI [[AHT [[WK1 {0}]] [[WK1 {1}]] [[Q]]]] [[PI [[AIH [[WK2 {0}]] [[WK2 {1}]] [[WK2 {2}]] [[V1]] [[Q]]]] [[APP [[APP [[WK3 {2}]] [[V2]]]] [[AINTRO [[V2]] [[V1]]]]]]]]]]]]'),
    'AMOT': (3, '[[PI {0} [[PI [[ACC [[WK1 {0}]] [[WK1 {1}]] [[Q]]]] [[SORT {2}]]]]]]'),
    'IFF': (2, '<. CC , <. ; 2 8 , <. {0} , {1} >. >. >.'),
    'IFFI': (2, '<. CC , <. ; 2 9 , <. {0} , {1} >. >. >.'),
    'IFFREC': (2, '<. CC , <. ; 3 0 , <. {0} , {1} >. >. >.'),
    'IMIN': (3, '[[PI [[FUN {0} {1}]] [[PI [[FUN [[WK1 {1}]] [[WK1 {0}]]]] [[APP [[WK2 {2}]] [[IFFI [[V1]] [[Q]]]]]]]]]]'),
    'LMAX': (2, '( ( 1o u. {0} ) u. {1} )'),
    'WRTY': (3, '[[PI {0} [[PI [[PI [[APP [[WK1 {1}]] [[Q]]]] [[WK2 [[WTY {0} {1}]]]]]] [[PI [[PI [[APP [[WK2 {1}]] [[V1]]]] [[APP [[WK3 {2}]] [[APP [[V1]] [[Q]]]]]]]] [[APP [[WK3 {2}]] [[WMK [[V2]] [[V1]]]]]]]]]]]]'),
    'WREC': (3, '<. CC , <. ; 1 2 , <. {0} , <. 4 , <. {1} , {2} >. >. >. >. >.'),
    'WK1': (1, '<. 6 , <. {0} , <. 3 , (/) >. >. >.'),
    'WK2': (1, '[[WK1 [[WK1 {0}]]]]'),
    'WK3': (1, '[[WK1 [[WK2 {0}]]]]'),
    'WK4': (1, '[[WK1 [[WK3 {0}]]]]'),
    'V1': (0, '[[WK1 [[Q]]]]'),
    'V2': (0, '[[WK2 [[Q]]]]'),
    'V3': (0, '[[WK3 [[Q]]]]'),
    'V4': (0, '[[WK4 [[Q]]]]'),
    'RT': (1, '[[PI {0} [[PI [[SUB {0} [[P]]]] [[SORT (/)]]]]]]'),
    'FUN': (2, '[[PI {0} [[WK1 {1}]]]]'),
    'RESP': (3, '[[PI {0} [[PI [[WK1 {0}]] [[PI [[APP [[APP [[WK2 {1}]] [[V1]]]] [[Q]]]] [[EQ [[APP [[WK3 {2}]] [[V2]]]] [[APP [[WK3 {2}]] [[V1]]]]]]]]]]]]'),
    'FALSE': (0, '<. 8 , <. <. 7 , (/) >. , <. 5 , (/) >. >. >.'),
}

PAT = re.compile(r'\[\[((?:(?!\[\[|\]\]).)*)\]\]')


OPEN = {'(': ')', '<.': '>.', '{': '}'}


def group(toks):
    out = []
    i = 0
    while i < len(toks):
        t = toks[i]
        if t in OPEN:
            depth = 0
            j = i
            while True:
                if toks[j] in OPEN:
                    depth += 1
                elif toks[j] in OPEN.values():
                    depth -= 1
                if depth == 0:
                    break
                j += 1
            out.append(' '.join(toks[i:j + 1]))
            i = j + 1
        else:
            out.append(t)
            i += 1
    return out


def expand_once(s):
    m = PAT.search(s)
    if not m:
        return s, False
    body = m.group(1).strip()
    parts = body.split(None, 1)
    name = parts[0]
    rest = parts[1] if len(parts) > 1 else ''
    if name not in M:
        raise ValueError('unknown macro ' + name)
    ent = M[name]
    ar, tpl = ent[0], ent[1]
    if ar == 0:
        args = []
    elif ',,' in rest:
        args = [a.strip() for a in rest.split(',,')]
    else:
        toks = group(rest.split())
        if len(toks) == ar:
            args = toks
        elif ar == 1:
            args = [rest.strip()]
        else:
            raise ValueError('bad args for %s: %r' % (name, rest))
    if len(args) != ar:
        raise ValueError('arity mismatch for %s: %r' % (name, rest))
    if len(ent) > 2:
        out = tpl
        for k in range(ar - 1, -1, -1):
            out = out.replace('#%d' % k, args[k])
    else:
        out = tpl.format(*args)
    return s[:m.start()] + out + s[m.end():], True


def expand(s):
    ch = True
    while ch:
        s, ch = expand_once(s)
    return s


def main():
    src = open(sys.argv[1]).read()
    macros = {}
    out = []
    for line in src.split('\n'):
        if line.startswith('@def '):
            _, name, ar, tpl = line.split(' ', 3)
            M[name] = (int(ar), tpl, 'hash')
            continue
        if line.startswith('@set '):
            _, name, val = line.split(' ', 2)
            macros[name] = val
            continue
        changed = True
        while changed:
            changed = False
            for k, v in macros.items():
                if '$' + k + '$' in line:
                    line = line.replace('$' + k + '$', v)
                    changed = True
        out.append(expand(line))
    open(sys.argv[2], 'w').write('\n'.join(out))


if __name__ == '__main__':
    main()
