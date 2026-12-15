#!/usr/bin/env python3
"""Generate l5x.msrc from l5xhand.msrc: the dispatch macro XB of the
extension combinator LSx, its value lemma lsxval, and one value lemma per
subtag.  Subtags are numerals; the order below is the order of the if-chain."""
import re

# subtag -> (lemma name, description, value in terms of F, G, r)
TAGS = [
    ('0', 'lsxeq', "` Eq `", "if ( ( F ` r ) = ( G ` r ) , 1o , (/) )"),
    ('5', 'lsxcast', "a cast", "( F ` r )"),
    ('6', 'lsxne', "` Nonempty `", "if ( ( F ` r ) = (/) , (/) , 1o )"),
    ('7', 'lsxquot', "` Quot `", "( ( F ` r ) LQt ( G ` r ) )"),
    ('8', 'lsxqmk', "` Quot.mk `", "( ( F ` r ) LQm ( G ` r ) )"),
    ('9', 'lsxqlift', "` Quot.lift `",
     "U_ y e. if ( ( G ` r ) = (/) , { (/) } , ( G ` r ) ) ( ( F ` r ) \" { y } )"),
    ('; 1 0', 'lsxwty', "a W-type", "( ( F ` r ) LWt ( G ` r ) )"),
    ('; 1 1', 'lsxwmk', "the W-type constructor", "( ( F ` r ) LWm ( G ` r ) )"),
    ('; 1 2', 'lsxwrec', "the W-type recursor", "( ( F ` r ) LWr ( G ` r ) )"),
    ('; 1 3', 'lsxsig', "` PSigma `", "LamL x e. ( F ` r ) ( ( G ` r ) \" { x } )"),
    ('; 1 4', 'lsxsmk', "` PSigma.mk `", "<. ( F ` r ) , ( G ` r ) >."),
    ('; 1 5', 'lsxsrec', "the ` PSigma ` recursor",
     "( ( ( F ` r ) \" { ( 1st ` ( G ` r ) ) } ) \" { ( 2nd ` ( G ` r ) ) } )"),
    ('; 1 6', 'lsxsum', "` PSum `", "( ( { (/) } X. ( F ` r ) ) u. ( { 1o } X. ( G ` r ) ) )"),
    ('; 1 7', 'lsxinl', "` PSum.inl `", "<. (/) , ( F ` r ) >."),
    ('; 1 8', 'lsxinr', "` PSum.inr `", "<. 1o , ( F ` r ) >."),
    ('; 1 9', 'lsxscase', "the ` PSum ` recursor",
     "if ( ( 1st ` ( 2nd ` ( G ` r ) ) ) = (/) , ( ( F ` r ) \" { ( 2nd ` ( 2nd ` ( G ` r ) ) ) } ) , ( ( 1st ` ( G ` r ) ) \" { ( 2nd ` ( 2nd ` ( G ` r ) ) ) } ) )"),
    ('; 2 0', 'lsxulift', "` ULift `", "( F ` r )"),
    ('; 2 1', 'lsxup', "` ULift.up `", "( F ` r )"),
    ('; 2 2', 'lsxurec', "the ` ULift ` recursor", "( ( F ` r ) \" { ( G ` r ) } )"),
    ('; 2 5', 'lsxacc', "` Acc `",
     "if ( ( 2nd ` ( G ` r ) ) e. ( ( F ` r ) LAc ( 1st ` ( G ` r ) ) ) , 1o , (/) )"),
    ('; 2 7', 'lsxarec', "the ` Acc ` recursor",
     "( ( ( F ` r ) LAr <. ( 1st ` ( G ` r ) ) , ( 1st ` ( 2nd ` ( G ` r ) ) ) >. ) ` ( 2nd ` ( 2nd ` ( G ` r ) ) ) )"),
    ('; 2 8', 'lsxiff', "` Iff `", "if ( ( F ` r ) = ( G ` r ) , 1o , (/) )"),
    ('; 3 0', 'lsxiffrec', "the ` Iff ` recursor", "( ( ( F ` r ) \" { (/) } ) \" { (/) } )"),
]
# subtags whose value is (/) (proof formers)
PROOFS = [('1', 'lsxrfl'), ('2', 'lsxnei'), ('3', 'lsxnerec'), ('4', 'lsxqind'),
          ('; 2 3', 'lsxemp'), ('; 2 4', 'lsxerec'), ('; 2 6', 'lsxaintro'), ('; 2 9', 'lsxiffi')]

ORDER = [t[0] for t in TAGS]
BR = {t[0]: t[3] for t in TAGS}

# existence steps for each branch value (label :: statement), last proves value e. _V
def brex(K, tag):
    v = BR[K]
    if K == '0':
        return ["%sa 1oex :: |- 1o e. _V" % tag, "%sb 0ex :: |- (/) e. _V" % tag,
                "%s ifex %sa %sb :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '5':
        return ["%s fvex :: |- %s e. _V" % (tag, v)]
    if K == '6':
        return ["%sa 0ex :: |- (/) e. _V" % tag, "%sb 1oex :: |- 1o e. _V" % tag,
                "%s ifex %sa %sb :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '9':
        return ["%sa snex :: |- { (/) } e. _V" % tag,
                "%sb fvex :: |- ( G ` r ) e. _V" % tag,
                "%sc ifex %sa %sb :: |- if ( ( G ` r ) = (/) , { (/) } , ( G ` r ) ) e. _V" % (tag, tag, tag),
                "%sd fvex :: |- ( F ` r ) e. _V" % tag,
                "%se imaex %sd :: |- ( ( F ` r ) \" { y } ) e. _V" % (tag, tag),
                "%s iunex %sc %se :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '; 2 5':
        return ["%sa 1oex :: |- 1o e. _V" % tag, "%sb 0ex :: |- (/) e. _V" % tag,
                "%s ifex %sa %sb :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '; 2 8':
        return ["%sa 1oex :: |- 1o e. _V" % tag, "%sb 0ex :: |- (/) e. _V" % tag,
                "%s ifex %sa %sb :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '; 3 0':
        return ["%sa fvex :: |- ( F ` r ) e. _V" % tag,
                "%sb imaex %sa :: |- ( ( F ` r ) \" { (/) } ) e. _V" % (tag, tag),
                "%s imaex %sb :: |- %s e. _V" % (tag, tag, v)]
    if K == '; 2 7':
        return ["%s fvex :: |- %s e. _V" % (tag, v)]
    if K in ('; 2 0', '; 2 1'):
        return ["%s fvex :: |- %s e. _V" % (tag, v)]
    if K == '; 1 3':
        return ["%sa fvex :: |- ( F ` r ) e. _V" % tag,
                "%sb fvex :: |- ( G ` r ) e. _V" % tag,
                "%sc imaex %sb :: |- ( ( G ` r ) \" { x } ) e. _V" % (tag, tag),
                "%sd rgenw %sc :: |- A. x e. ( F ` r ) ( ( G ` r ) \" { x } ) e. _V" % (tag, tag),
                "%se lamlex :: |- ( ( ( F ` r ) e. _V /\\ A. x e. ( F ` r ) ( ( G ` r ) \" { x } ) e. _V ) -> %s e. _V )" % (tag, v),
                "%s mp2an %sa %sd %se :: |- %s e. _V" % (tag, tag, tag, tag, v)]
    if K in ('; 1 4', '; 1 7', '; 1 8'):
        return ["%s opex :: |- %s e. _V" % (tag, v)]
    if K == '; 2 2':
        return ["%sa fvex :: |- ( F ` r ) e. _V" % tag,
                "%s imaex %sa :: |- %s e. _V" % (tag, tag, v)]
    if K == '; 1 5':
        return ["%sa fvex :: |- ( F ` r ) e. _V" % tag,
                "%sb imaex %sa :: |- ( ( F ` r ) \" { ( 1st ` ( G ` r ) ) } ) e. _V" % (tag, tag),
                "%s imaex %sb :: |- %s e. _V" % (tag, tag, v)]
    if K == '; 1 6':
        return ["%sa snex :: |- { (/) } e. _V" % tag, "%sb fvex :: |- ( F ` r ) e. _V" % tag,
                "%sc xpex %sa %sb :: |- ( { (/) } X. ( F ` r ) ) e. _V" % (tag, tag, tag),
                "%sd snex :: |- { 1o } e. _V" % tag, "%se fvex :: |- ( G ` r ) e. _V" % tag,
                "%sf xpex %sd %se :: |- ( { 1o } X. ( G ` r ) ) e. _V" % (tag, tag, tag),
                "%s unex %sc %sf :: |- %s e. _V" % (tag, tag, tag, v)]
    if K == '; 1 9':
        a = "( ( F ` r ) \" { ( 2nd ` ( 2nd ` ( G ` r ) ) ) } )"
        b = "( ( 1st ` ( G ` r ) ) \" { ( 2nd ` ( 2nd ` ( G ` r ) ) ) } )"
        return ["%sa fvex :: |- ( F ` r ) e. _V" % tag,
                "%sb imaex %sa :: |- %s e. _V" % (tag, tag, a),
                "%sc fvex :: |- ( 1st ` ( G ` r ) ) e. _V" % tag,
                "%sd imaex %sc :: |- %s e. _V" % (tag, tag, b),
                "%s ifex %sb %sd :: |- %s e. _V" % (tag, tag, tag, v)]
    return ["%s ovex :: |- %s e. _V" % (tag, v)]


def chain(J, i, br=BR):
    if i == len(ORDER):
        return "(/)"
    K = ORDER[i]
    return "if ( %s = %s , %s , %s )" % (J, K, br[K], chain(J, i + 1, br))


def isdec(d):
    return d.startswith(';')


def low(d):
    return d.split()[-1]


def tens(d):
    return d.split()[1]


def nn0(d, tag):
    """steps proving d e. NN0 and d e. RR; returns (lines, nn0label, relabel)"""
    if isdec(d):
        b = low(d)
        T = tens(d)
        return (["%sn1 %snn0 :: |- %s e. NN0" % (tag, T, T),
                 "%sn2 %snn0 :: |- %s e. NN0" % (tag, b, b),
                 "%sn deccl %sn1 %sn2 :: |- %s e. NN0" % (tag, tag, tag, d),
                 "%sr nn0rei %sn :: |- %s e. RR" % (tag, tag, d)], "%sn" % tag, "%sr" % tag)
    re_ = "0re" if d == '0' else ("1re" if d == '1' else "%sre" % d)
    return (["%sr %s :: |- %s e. RR" % (tag, re_, d)], None, "%sr" % tag)


def lt(a, b, tag):
    """steps proving a < b for subtags a, b (numerically a < b)"""
    if not isdec(a) and not isdec(b):
        if a == '0':
            l = "0lt1" if b == "1" else "%spos" % b
        else:
            l = "%slt%s" % (a, b)
        return ["%s %s :: |- %s < %s" % (tag, l, a, b)]
    if not isdec(a) and isdec(b):
        lt10 = "10pos" if a == '0' else "%slt10" % a
        T = tens(b)
        return ["%sa %snn :: |- %s e. NN" % (tag, T, T),
                "%sb %snn0 :: |- %s e. NN0" % (tag, low(b), low(b)),
                "%sc %snn0 :: |- %s e. NN0" % (tag, a, a),
                "%sd %s :: |- %s < ; 1 0" % (tag, lt10, a),
                "%s declti %sa %sb %sc %sd :: |- %s < %s" % (tag, tag, tag, tag, tag, a, b)]
    x, y = low(a), low(b)
    Ta, Tb = tens(a), tens(b)
    if Ta == Tb:
        yl = "%slt%s" % (x, y) if x != '0' else ("0lt1" if y == '1' else "%spos" % y)
        return ["%sa %snn0 :: |- %s e. NN0" % (tag, Ta, Ta),
                "%sb %snn0 :: |- %s e. NN0" % (tag, x, x),
                "%sc %snn :: |- %s e. NN" % (tag, y, y),
                "%sd %s :: |- %s < %s" % (tag, yl, x, y),
                "%s declt %sa %sb %sc %sd :: |- %s < %s" % (tag, tag, tag, tag, tag, a, b)]
    lt10 = "10pos" if x == '0' else "%slt10" % x
    tl = "%slt%s" % (Ta, Tb)
    return ["%sa %snn0 :: |- %s e. NN0" % (tag, Ta, Ta),
            "%sb %snn0 :: |- %s e. NN0" % (tag, Tb, Tb),
            "%sc %snn0 :: |- %s e. NN0" % (tag, x, x),
            "%sd %snn0 :: |- %s e. NN0" % (tag, y, y),
            "%se %s :: |- %s < ; 1 0" % (tag, lt10, x),
            "%sf %s :: |- %s < %s" % (tag, tl, Ta, Tb),
            "%s decltc %sa %sb %sc %sd %se %sf :: |- %s < %s" % (tag, tag, tag, tag, tag, tag, tag, a, b)]


def num(d):
    return int(low(d)) + (10 * int(tens(d)) if isdec(d) else 0)


def ne(J, K, tag):
    """steps proving -. J = K for distinct subtags"""
    a, b = (J, K) if num(J) < num(K) else (K, J)
    La, _, ra = nn0(a, tag + "x")
    L = La + lt(a, b, tag + "l")
    L.append("%sc ltneii %s %sl :: |- %s =/= %s" % (tag, ra, tag, a, b))
    if a == J:
        L.append("%sd neii %sc :: |- -. %s = %s" % (tag, tag, J, K))
    else:
        L += ["%se necomi %sc :: |- %s =/= %s" % (tag, tag, J, K),
              "%sd neii %se :: |- -. %s = %s" % (tag, tag, J, K)]
    return L


def jset(J):
    """steps proving J e. _V; returns (lines, label)"""
    if isdec(J):
        L, n, _ = nn0(J, "t")
        return L + ["t1 elexi %s :: |- %s e. _V" % (n, J)], "t1"
    cn = "ax-1cn" if J == '1' else "%scn" % J
    return ["t0 %s :: |- %s e. CC" % (cn, J), "t1 elexi t0 :: |- %s e. _V" % J], "t1"


def lemma(name, J, desc):
    L = ["@thm " + name, "@desc " + desc,
         "@hyp %s.1 |- F e. _V" % name, "@hyp %s.2 |- G e. _V" % name]
    JL, jl = jset(J)
    L += JL
    L += ["s0 lsxval %s %s.1 %s.2 :: |- ( r e. LW -> ( ( <. %s , F >. LSx G ) ` r ) = %s )"
          % (jl, name, name, J, chain(J, 0))]
    cur = None
    i = 0
    while i < len(ORDER) and ORDER[i] != J:
        K = ORDER[i]
        L += ne(J, K, "n%d" % i)
        L += ["f%d iffalse :: |- ( -. %s = %s -> %s = %s )" % (i, J, K, chain(J, i), chain(J, i + 1)),
              "g%d ax-mp n%dd f%d :: |- %s = %s" % (i, i, i, chain(J, i), chain(J, i + 1))]
        if cur is None:
            cur = "g%d" % i
        else:
            L += ["h%d eqtri %s g%d :: |- %s = %s" % (i, cur, i, chain(J, 0), chain(J, i + 1))]
            cur = "h%d" % i
        i += 1
    if i < len(ORDER):
        res = BR[J]
        L += ["e0 eqid :: |- %s = %s" % (J, J),
              "e1 iftrue :: |- ( %s = %s -> %s = %s )" % (J, J, chain(J, i), res),
              "e2 ax-mp e0 e1 :: |- %s = %s" % (chain(J, i), res)]
        if cur is None:
            cur = "e2"
        else:
            L += ["e3 eqtri %s e2 :: |- %s = %s" % (cur, chain(J, 0), res)]
            cur = "e3"
    else:
        res = "(/)"
    L += ["z eqtrdi s0 %s :: |- ( r e. LW -> ( ( <. %s , F >. LSx G ) ` r ) = %s )" % (cur, J, res),
          "@end", ""]
    return "\n".join(L)


def xbdef():
    # #0 J, #1 F, #2 G, #3 r
    br = {}
    for K in ORDER:
        v = BR[K].replace("( F ` r )", "( #1 ` #3 )").replace("( G ` r )", "( #2 ` #3 )")
        br[K] = v
    return "@def XB 4 " + chain("#0", 0, br)


def lsxval():
    XJ = "[[XB J ,, F ,, G ,, r]]"
    L = ["@thm lsxval", "@desc Value of the combinator of the extension.",
         "@hyp lsxval.1 |- J e. _V", "@hyp lsxval.2 |- F e. _V", "@hyp lsxval.3 |- G e. _V",
         "@set XP [[XB ( 1st ` p ) ,, ( 2nd ` p ) ,, v ,, r]]",
         "@set XQ [[XB ( 1st ` <. J , F >. ) ,, ( 2nd ` <. J , F >. ) ,, v ,, r]]",
         "@set XR [[XB ( 1st ` <. J , F >. ) ,, ( 2nd ` <. J , F >. ) ,, G ,, r]]",
         "@set XS [[XB J ,, ( 2nd ` <. J , F >. ) ,, G ,, r]]",
         "@set XJ " + XJ,
         "1 !cong :: |- ( p = <. J , F >. -> ( r e. LW |-> $XP$ ) = ( r e. LW |-> $XQ$ ) )",
         "2 !cong :: |- ( v = G -> ( r e. LW |-> $XQ$ ) = ( r e. LW |-> $XR$ ) )",
         "3 df-lsx :: |- LSx = ( p e. _V , v e. _V |-> ( r e. LW |-> $XP$ ) )",
         "4 lwex :: |- LW e. _V",
         "5 mptex 4 :: |- ( r e. LW |-> $XR$ ) e. _V",
         "6 ovmpog 1 2 3 :: |- ( ( <. J , F >. e. _V /\\ G e. _V /\\ ( r e. LW |-> $XR$ ) e. _V ) -> ( <. J , F >. LSx G ) = ( r e. LW |-> $XR$ ) )",
         "7 opex :: |- <. J , F >. e. _V",
         "8 mp3an 7 lsxval.3 5 6 :: |- ( <. J , F >. LSx G ) = ( r e. LW |-> $XR$ )",
         "9 op1st lsxval.1 lsxval.2 :: |- ( 1st ` <. J , F >. ) = J",
         "10 !cong :: |- ( ( 1st ` <. J , F >. ) = J -> ( r e. LW |-> $XR$ ) = ( r e. LW |-> $XS$ ) )",
         "11 ax-mp 9 10 :: |- ( r e. LW |-> $XR$ ) = ( r e. LW |-> $XS$ )",
         "12 op2nd lsxval.1 lsxval.2 :: |- ( 2nd ` <. J , F >. ) = F",
         "13 !cong :: |- ( ( 2nd ` <. J , F >. ) = F -> ( r e. LW |-> $XS$ ) = ( r e. LW |-> $XJ$ ) )",
         "14 ax-mp 12 13 :: |- ( r e. LW |-> $XS$ ) = ( r e. LW |-> $XJ$ )",
         "15 3eqtri 8 11 14 :: |- ( <. J , F >. LSx G ) = ( r e. LW |-> $XJ$ )",
         "16 fveq1i 15 :: |- ( ( <. J , F >. LSx G ) ` r ) = ( ( r e. LW |-> $XJ$ ) ` r )",
         "17 eqid :: |- ( r e. LW |-> $XJ$ ) = ( r e. LW |-> $XJ$ )",
         "18 fvmpt2 17 :: |- ( ( r e. LW /\\ $XJ$ e. _V ) -> ( ( r e. LW |-> $XJ$ ) ` r ) = $XJ$ )"]
    n = len(ORDER)
    L.append("c%d 0ex :: |- (/) e. _V" % n)
    for i in range(n - 1, -1, -1):
        K = ORDER[i]
        L += brex(K, "b%d" % i)
        L.append("c%d ifex b%d c%d :: |- %s e. _V" % (i, i, i + 1, chain("J", i)))
    L += ["20 mpan2 c0 18 :: |- ( r e. LW -> ( ( r e. LW |-> $XJ$ ) ` r ) = $XJ$ )",
          "21 eqtrid 16 20 :: |- ( r e. LW -> ( ( <. J , F >. LSx G ) ` r ) = $XJ$ )",
          "@end", ""]
    return "\n".join(L)


hand = open("l5xhand.msrc").read()
hand = re.sub(r"^@def XB 4 .*$", lambda m: xbdef(), hand, flags=re.M)
a = hand.index("@thm lsxval\n")
b = hand.index("@end\n", a) + 5
hand = hand[:a] + lsxval() + hand[b:]
out = [hand]
for J, name, what, _ in TAGS:
    out.append(lemma(name, J, "Value of the extension combinator at %s ." % what))
for J, name in PROOFS:
    out.append(lemma(name, J, "Value of the extension combinator at a proof former."))
open("l5x.msrc", "w").write("\n".join(out))
