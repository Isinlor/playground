#!/usr/bin/env python3
"""Substitution rules for the formers of the extension: rule specs (rules_ext3.py)
and semantic cores (l7z.msrc)."""
SR = "[[EV s r]]"
# name, params, X, X', former eval lemma, args of X (setvars), value-function V(args_values) builder
FORMERS = [
    ("eqsub", ["t", "u"], "[[EQ t u]]", "[[EQ [[SUB t s]] [[SUB u s]]]]", "leveq",
     lambda v: "if ( %s = %s , 1o , (/) )" % (v[0], v[1])),
    ("nesub", ["a"], "[[NE a]]", "[[NE [[SUB a s]]]]", "levne",
     lambda v: "if ( %s = (/) , (/) , 1o )" % v[0]),
    ("quotsub", ["a", "c"], "[[QUOT a c]]", "[[QUOT [[SUB a s]] [[SUB c s]]]]", "levquot",
     lambda v: "( %s LQt %s )" % (v[0], v[1])),
    ("qmksub", ["a", "c", "t"], "[[QMK a c t]]", "[[QMK [[SUB a s]] [[SUB c s]] [[SUB t s]]]]", "levqmk",
     lambda v: "( %s LQm <. %s , %s >. )" % (v[0], v[1], v[2])),
    ("qliftsub", ["f", "q"], "[[QLIFT f q]]", "[[QLIFT [[SUB f s]] [[SUB q s]]]]", "levqlift",
     lambda v: "U_ y e. if ( %s = (/) , { (/) } , %s ) ( %s \" { y } )" % (v[1], v[1], v[0])),
    ("wtysub", ["a", "c"], "[[WTY a c]]", "[[WTY [[SUB a s]] [[SUB c s]]]]", "levwty",
     lambda v: "( %s LWt %s )" % (v[0], v[1])),
    ("wmksub", ["a", "c"], "[[WMK a c]]", "[[WMK [[SUB a s]] [[SUB c s]]]]", "levwmk",
     lambda v: "( %s LWm %s )" % (v[0], v[1])),
    ("wrecsub", ["a", "c", "t"], "[[WREC a c t]]", "[[WREC [[SUB a s]] [[SUB c s]] [[SUB t s]]]]", "levwrec",
     lambda v: "( %s LWr <. %s , %s >. )" % (v[0], v[1], v[2])),
    ("sigsub", ["a", "c"], "[[SIG a c]]", "[[SIG [[SUB a s]] [[SUB c s]]]]", "levsig",
     lambda v: "LamL x e. %s ( %s \" { x } )" % (v[0], v[1])),
    ("smksub", ["a", "c"], "[[SMK a c]]", "[[SMK [[SUB a s]] [[SUB c s]]]]", "levsmk",
     lambda v: "<. %s , %s >." % (v[0], v[1])),
    ("srecsub", ["a", "c"], "[[SREC a c]]", "[[SREC [[SUB a s]] [[SUB c s]]]]", "levsrec",
     lambda v: "( ( %s \" { ( 1st ` %s ) } ) \" { ( 2nd ` %s ) } )" % (v[0], v[1], v[1])),
    ("sumsub", ["a", "c"], "[[SUM a c]]", "[[SUM [[SUB a s]] [[SUB c s]]]]", "levsum",
     lambda v: "( ( { (/) } X. %s ) u. ( { 1o } X. %s ) )" % (v[0], v[1])),
    ("inlsub", ["a"], "[[INL a]]", "[[INL [[SUB a s]]]]", "levinl", lambda v: "<. (/) , %s >." % v[0]),
    ("inrsub", ["a"], "[[INR a]]", "[[INR [[SUB a s]]]]", "levinr", lambda v: "<. 1o , %s >." % v[0]),
    ("scasesub", ["a", "c", "t"], "[[SCASE a c t]]", "[[SCASE [[SUB a s]] [[SUB c s]] [[SUB t s]]]]", "levscase",
     lambda v: "if ( ( 1st ` %s ) = (/) , ( %s \" { ( 2nd ` %s ) } ) , ( %s \" { ( 2nd ` %s ) } ) )" % (v[2], v[0], v[2], v[1], v[2])),
    ("uliftsub", ["a"], "[[ULIFT a]]", "[[ULIFT [[SUB a s]]]]", "levulift", lambda v: v[0]),
    ("upsub", ["a"], "[[UP a]]", "[[UP [[SUB a s]]]]", "levup", lambda v: v[0]),
    ("urecsub", ["a", "c"], "[[UREC a c]]", "[[UREC [[SUB a s]] [[SUB c s]]]]", "levurec",
     lambda v: "( %s \" { %s } )" % (v[0], v[1])),
    ("empsub", [], "[[EMP]]", "[[EMP]]", "levemp", lambda v: "(/)"),
    ("erecsub", ["a", "c"], "[[EREC a c]]", "[[EREC [[SUB a s]] [[SUB c s]]]]", "levemprec",
     lambda v: "(/)"),
    ("accsub", ["a", "c", "t"], "[[ACC a c t]]", "[[ACC [[SUB a s]] [[SUB c s]] [[SUB t s]]]]", "levacc",
     lambda v: "if ( %s e. ( %s LAc %s ) , 1o , (/) )" % (v[2], v[0], v[1])),
    ("arecsub", ["a", "c", "h", "t"], "[[AREC a c h t]]", "[[AREC [[SUB a s]] [[SUB c s]] [[SUB h s]] [[SUB t s]]]]",
     "levarec", lambda v: "( ( %s LAr <. %s , %s >. ) ` %s )" % (v[0], v[1], v[2], v[3])),
    ("iffsub", ["a", "c"], "[[IFF a c]]", "[[IFF [[SUB a s]] [[SUB c s]]]]", "leviff",
     lambda v: "if ( %s = %s , 1o , (/) )" % (v[0], v[1])),
    ("iffrecsub", ["a", "c"], "[[IFFREC a c]]", "[[IFFREC [[SUB a s]] [[SUB c s]]]]", "leviffrec",
     lambda v: "( ( %s \" { (/) } ) \" { (/) } )" % v[0]),
    ("castsub", ["m", "h"], "[[CAST m h]]", "[[CAST [[SUB m s]] [[SUB h s]]]]", "levcast",
     lambda v: v[0]),
]

specs = ["# Computation rules of explicit substitution for the formers of the extension.",
         "def J(kind, *args):", "    return (kind, list(args))", "", "EXTRA3 = ["]
cores = ["", "$( Semantic cores of substitution into the formers of the extension. $)", ""]
for name, args, X, X2, lev, V in FORMERS:
    params = ["g", "s", "d"] + args + ["b"]
    specs.append("    dict(name=%r, params=%r, side=None," % (name, params))
    specs.append("         prem=[(J('SB', 'g', 's', 'd'), True), (J('TY', 'd', %r, 'b'), True)]," % X)
    specs.append("         concl=J('EQ', 'g', '[[SUB %s s]]', %r, '[[SUB b s]]'))," % (X, X2))
    V1 = "[[VSB g ,, s ,, d ,, z]]"
    V2 = "[[VTY d ,, %s ,, b ,, z]]" % X
    H = "( ( %s /\\ %s ) /\\ r e. [[CE g]] )" % (V1, V2)
    L = ["@thm lsem" + name, "@desc Semantic core of substitution into a former of the extension.",
         "1a lvsbat :: |- ( ( %s /\\ r e. [[CE g]] ) -> %s e. [[CE d]] )" % (V1, SR),
         "1 adantlr 1a :: |- ( %s -> %s e. [[CE d]] )" % (H, SR),
         "2a lvtyat :: |- ( ( %s /\\ %s e. [[CE d]] ) -> [[EV %s %s]] e. [[EV b %s]] )" % (V2, SR, X, SR, SR),
         "2b simplr :: |- ( %s -> %s )" % (H, V2),
         "2 syl2anc 2b 1 2a :: |- ( %s -> [[EV %s %s]] e. [[EV b %s]] )" % (H, X, SR, SR),
         "3a simpr :: |- ( %s -> r e. [[CE g]] )" % H,
         "3b elinel2 :: |- ( r e. [[CE g]] -> r e. LW )",
         "3 syl 3a 3b :: |- ( %s -> r e. LW )" % H,
         "4a elinel2 :: |- ( %s e. [[CE d]] -> %s e. LW )" % (SR, SR),
         "4 syl 1 4a :: |- ( %s -> %s e. LW )" % (H, SR),
         "5s vex :: |- s e. _V",
         "5x opex :: |- %s e. _V" % X,
         "5a levsub 5x 5s :: |- ( r e. LW -> [[EV [[SUB %s s]] r]] = [[EV %s %s]] )" % (X, X, SR),
         "5 syl 3 5a :: |- ( %s -> [[EV [[SUB %s s]] r]] = [[EV %s %s]] )" % (H, X, X, SR),
         "6b vex :: |- b e. _V",
         "6a levsub 6b 5s :: |- ( r e. LW -> [[EV [[SUB b s]] r]] = [[EV b %s]] )" % SR,
         "6 syl 3 6a :: |- ( %s -> [[EV [[SUB b s]] r]] = [[EV b %s]] )" % (H, SR),
         "7 3eltr4d 2 5 6 :: |- ( %s -> [[EV [[SUB %s s]] r]] e. [[EV [[SUB b s]] r]] )" % (H, X)]
    # equality
    hx = []
    for k, a in enumerate(args):
        L.append("v%d vex :: |- %s e. _V" % (k, a))
        hx.append("v%d" % k)
    valR = V(["[[EV %s %s]]" % (a, SR) for a in args])
    L.append("8a %s %s :: |- ( %s e. LW -> [[EV %s %s]] = %s )" % (lev, " ".join(hx), SR, X, SR, valR))
    L.append("8 syl 4 8a :: |- ( %s -> [[EV %s %s]] = %s )" % (H, X, SR, valR))
    sx = []
    for k, a in enumerate(args):
        L.append("w%d opex :: |- [[SUB %s s]] e. _V" % (k, a))
        sx.append("w%d" % k)
    sub = ["[[EV [[SUB %s s]] r]]" % a for a in args]
    valr = V(sub)
    L.append("9a %s %s :: |- ( r e. LW -> [[EV %s r]] = %s )" % (lev, " ".join(sx), X2, valr))
    L.append("9 syl 3 9a :: |- ( %s -> [[EV %s r]] = %s )" % (H, X2, valr))
    cur = "9"
    curv = list(sub)
    for k, a in enumerate(args):
        L.append("e%da levsub v%d 5s :: |- ( r e. LW -> [[EV [[SUB %s s]] r]] = [[EV %s %s]] )" % (k, k, a, a, SR))
        L.append("e%db syl 3 e%da :: |- ( %s -> [[EV [[SUB %s s]] r]] = [[EV %s %s]] )" % (k, k, H, a, a, SR))
        newv = list(curv)
        newv[k] = "[[EV %s %s]]" % (a, SR)
        L.append("e%dc !cong :: |- ( [[EV [[SUB %s s]] r]] = [[EV %s %s]] -> %s = %s )" % (k, a, a, SR, V(curv), V(newv)))
        L.append("e%dd syl e%db e%dc :: |- ( %s -> %s = %s )" % (k, k, k, H, V(curv), V(newv)))
        L.append("e%d eqtrd %s e%dd :: |- ( %s -> [[EV %s r]] = %s )" % (k, cur, k, H, X2, V(newv)))
        cur = "e%d" % k
        curv = newv
    L.append("10 eqtr4d 8 %s :: |- ( %s -> [[EV %s %s]] = [[EV %s r]] )" % (cur, H, X, SR, X2))
    L.append("11 eqtrd 5 10 :: |- ( %s -> [[EV [[SUB %s s]] r]] = [[EV %s r]] )" % (H, X, X2))
    L.append("12 jca 11 7 :: |- ( %s -> ( [[EV [[SUB %s s]] r]] = [[EV %s r]] /\\ [[EV [[SUB %s s]] r]] e. [[EV [[SUB b s]] r]] ) )" % (H, X, X2, X))
    L.append("13 ralrimiva 12 :: |- $CS_%s$" % name)
    L.append("@end")
    L.append("")
    cores += L
specs.append("]")
open("rules_ext3.py", "w").write("\n".join(specs) + "\n")
open("l7z.msrc", "w").write("\n".join(cores) + "\n")


# Congruence rules for the formers of the extension: rule specs (rules_ext7.py)
# and semantic cores (l7c.msrc).  For a former X with arguments a1..an:
#   G |- ai == ai' : Ti (each i), G |- X : b  ==>  G |- X == X' : b
POOL = ["u", "v", "w", "j", "l", "p", "k", "n", "e", "d", "s", "q", "m", "f", "c", "h", "t", "a"]


def cconj(xs):
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 3:
        return "( " + " /\\ ".join(xs) + " )"
    return "( %s /\\ %s )" % (cconj(xs[:3]), cconj(xs[3:]))


def extract(xs, lab, H, steps, out, prefix):
    if len(xs) == 1:
        out.append(lab)
        return
    if len(xs) <= 3:
        ops = ["simpld", "simprd"] if len(xs) == 2 else ["simp1d", "simp2d", "simp3d"]
        for k, x in enumerate(xs):
            l = "%s%d" % (prefix, k)
            steps.append("%s %s %s :: |- ( %s -> %s )" % (l, ops[k], lab, H, x))
            out.append(l)
        return
    l1, l2 = prefix + "l", prefix + "r"
    steps.append("%s simpld %s :: |- ( %s -> %s )" % (l1, lab, H, cconj(xs[:3])))
    extract(xs[:3], l1, H, steps, out, l1)
    steps.append("%s simprd %s :: |- ( %s -> %s )" % (l2, lab, H, cconj(xs[3:])))
    extract(xs[3:], l2, H, steps, out, l2)


cspecs = ["# Congruence rules for the formers of the extension.",
          "def J(kind, *args):", "    return (kind, list(args))", "", "EXTRA7 = ["]
ccores = ["", "$( Semantic cores of congruence for the formers of the extension. $)", ""]
for name, args, X, X2, lev, V in FORMERS:
    if not args:
        continue
    n = len(args)
    inner = X[2:-2].split()
    assert inner[1:] == args, (name, inner, args)
    avail = [x for x in POOL if x not in args and x not in ("g", "b")]
    primes, types = avail[:n], avail[n:2 * n]
    pm = dict(zip(args, primes))
    Xp = "[[" + " ".join([inner[0]] + [pm[a] for a in args]) + "]]"
    cname = name[:-3] + "cong"
    params = ["g"] + args + primes + types + ["b"]
    cspecs.append("    dict(name=%r, params=%r, side=None," % (cname, params))
    cspecs.append("         prem=[%s, (J('TY', 'g', %r, 'b'), True)]," %
                  (", ".join("(J('EQ', 'g', %r, %r, %r), True)" % (a, pm[a], T) for a, T in zip(args, types)), X))
    cspecs.append("         concl=J('EQ', 'g', %r, %r, 'b'))," % (X, Xp))
    veqs = ["[[VEQ g ,, %s ,, %s ,, %s ,, z]]" % (a, pm[a], T) for a, T in zip(args, types)]
    vty = "[[VTY g ,, %s ,, b ,, z]]" % X
    ante = cconj(veqs + [vty])
    H = "( %s /\\ r e. [[CE g]] )" % ante
    L = ["@thm lsem" + cname, "@desc Semantic core of congruence for a former of the extension.",
         "1 simpr :: |- ( %s -> r e. [[CE g]] )" % H,
         "2a elinel2 :: |- ( r e. [[CE g]] -> r e. LW )",
         "2 syl 1 2a :: |- ( %s -> r e. LW )" % H,
         "3 simpl :: |- ( %s -> %s )" % (H, ante)]
    pl = []
    extract(veqs + [vty], "3", H, L, pl, "p")
    for k, (a, T) in enumerate(zip(args, types)):
        L.append("q%da lveqat :: |- ( ( %s /\\ r e. [[CE g]] ) -> ( [[EV %s r]] = [[EV %s r]] /\\ [[EV %s r]] e. [[EV %s r]] ) )"
                 % (k, veqs[k], a, pm[a], a, T))
        L.append("q%db syl2anc %s 1 q%da :: |- ( %s -> ( [[EV %s r]] = [[EV %s r]] /\\ [[EV %s r]] e. [[EV %s r]] ) )"
                 % (k, pl[k], k, H, a, pm[a], a, T))
        L.append("q%d simpld q%db :: |- ( %s -> [[EV %s r]] = [[EV %s r]] )" % (k, k, H, a, pm[a]))
    L.append("m1 lvtyat :: |- ( ( %s /\\ r e. [[CE g]] ) -> [[EV %s r]] e. [[EV b r]] )" % (vty, X))
    L.append("m syl2anc %s 1 m1 :: |- ( %s -> [[EV %s r]] e. [[EV b r]] )" % (pl[-1], H, X))
    for k, a in enumerate(args):
        L.append("v%d vex :: |- %s e. _V" % (k, a))
        L.append("w%d vex :: |- %s e. _V" % (k, pm[a]))
    cur = ["[[EV %s r]]" % a for a in args]
    L.append("e1a %s %s :: |- ( r e. LW -> [[EV %s r]] = %s )" % (lev, " ".join("v%d" % k for k in range(n)), X, V(cur)))
    L.append("e1 syl 2 e1a :: |- ( %s -> [[EV %s r]] = %s )" % (H, X, V(cur)))
    fin = ["[[EV %s r]]" % pm[a] for a in args]
    L.append("e2a %s %s :: |- ( r e. LW -> [[EV %s r]] = %s )" % (lev, " ".join("w%d" % k for k in range(n)), Xp, V(fin)))
    L.append("e2 syl 2 e2a :: |- ( %s -> [[EV %s r]] = %s )" % (H, Xp, V(fin)))
    prev = "e1"
    for k, a in enumerate(args):
        new = list(cur)
        new[k] = "[[EV %s r]]" % pm[a]
        L.append("c%da !cong :: |- ( [[EV %s r]] = [[EV %s r]] -> %s = %s )" % (k, a, pm[a], V(cur), V(new)))
        L.append("c%d syl q%d c%da :: |- ( %s -> %s = %s )" % (k, k, k, H, V(cur), V(new)))
        L.append("d%d eqtrd %s c%d :: |- ( %s -> [[EV %s r]] = %s )" % (k, prev, k, H, X, V(new)))
        prev = "d%d" % k
        cur = new
    L.append("z1 eqtr4d %s e2 :: |- ( %s -> [[EV %s r]] = [[EV %s r]] )" % (prev, H, X, Xp))
    L.append("z2 jca z1 m :: |- ( %s -> ( [[EV %s r]] = [[EV %s r]] /\\ [[EV %s r]] e. [[EV b r]] ) )" % (H, X, Xp, X))
    L.append("z3 ralrimiva z2 :: |- $CS_%s$" % cname)
    L.append("@end")
    L.append("")
    ccores += L
cspecs.append("]")
open("rules_ext7.py", "w").write("\n".join(cspecs) + "\n")
open("l7c.msrc", "w").write("\n".join(ccores) + "\n")
