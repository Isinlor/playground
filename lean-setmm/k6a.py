#!/usr/bin/env python3
"""Stage E, part 1: locality of the interpretation.  kiclo: a closed
expression's value depends only on the bound variables below its depth;
kinmo: an expression's value depends only on the values of the constants it
mentions.  Writes k6a.msrc."""
D1, D2, D3 = "( _om ^m _om )", "( LW ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
LV = "( KLv ` _om )"
OMM = "( ( KLv ` _om ) ^m _om )"
L = []


class P:
    def __init__(self, name, desc, hyps=()):
        self.lines = ["@thm " + name, "@desc " + desc] + ["@hyp " + h for h in hyps]
        self.n = 0

    def st(self, rule, refs, stmt, lab=None):
        self.n += 1
        lab = lab or "s%d" % self.n
        self.lines.append("%s %s %s :: |- %s" % (lab, rule, " ".join(refs), stmt))
        return lab

    def done(self):
        L.extend(self.lines + ["@end", ""])


def IV(e, v):
    return "( ( KI ` %s ) ` %s )" % (e, v)


# ---------------------------------------------------------------- kuif1o2
p = P("kuif1o2", "A conditional between ` 1o ` and ` (/) ` equals ` 1o ` exactly when its condition holds.")
a = p.st("kuif1o", [], "( if ( ph , 1o , (/) ) = 1o <-> ( ph /\\ 1o = 1o ) )")
b = p.st("eqid", [], "1o = 1o")
c = p.st("biantru", [b], "( ph <-> ( ph /\\ 1o = 1o ) )")
p.st("bitr4i", [a, c], "( if ( ph , 1o , (/) ) = 1o <-> ph )")
p.done()


# ---------------------------------------------------------------- kuagree
HA = "( f e. %s /\\ g e. %s /\\ y e. LW )" % (D2, D2)
HB = "( K e. _om /\\ A. o e. K ( f ` o ) = ( g ` o ) )"
HX = "( %s /\\ %s /\\ X e. suc K )" % (HA, HB)
FY, GY = "( f KCons y )", "( g KCons y )"
p = P("kuagree", "Assignments that agree below K agree below ` suc K ` after extending both by y .")
C0 = "( %s /\\ X = (/) )" % HX
C1 = "( %s /\\ X =/= (/) )" % HX
z1 = p.st("simpr", [], "( %s -> X = (/) )" % C0)
z2 = p.st("fveq2d", [z1], "( %s -> ( %s ` X ) = ( %s ` (/) ) )" % (C0, FY, FY))
z3 = p.st("fveq2d", [z1], "( %s -> ( %s ` X ) = ( %s ` (/) ) )" % (C0, GY, GY))
z4 = p.st("kconsv0", [], "( ( f e. %s /\\ y e. LW ) -> ( %s ` (/) ) = y )" % (D2, FY))
z5 = p.st("kconsv0", [], "( ( g e. %s /\\ y e. LW ) -> ( %s ` (/) ) = y )" % (D2, GY))
hf = p.st("simp11", [], "( %s -> f e. %s )" % (HX, D2))
hg = p.st("simp12", [], "( %s -> g e. %s )" % (HX, D2))
hy = p.st("simp13", [], "( %s -> y e. LW )" % HX)
hk = p.st("simp2l", [], "( %s -> K e. _om )" % HX)
ha = p.st("simp2r", [], "( %s -> A. o e. K ( f ` o ) = ( g ` o ) )" % HX)
hx = p.st("simp3", [], "( %s -> X e. suc K )" % HX)
a1 = p.st("adantr", [hf], "( %s -> f e. %s )" % (C0, D2))
a2 = p.st("adantr", [hg], "( %s -> g e. %s )" % (C0, D2))
a3 = p.st("adantr", [hy], "( %s -> y e. LW )" % C0)
z6 = p.st("syl2anc", [a1, a3, z4], "( %s -> ( %s ` (/) ) = y )" % (C0, FY))
z7 = p.st("syl2anc", [a2, a3, z5], "( %s -> ( %s ` (/) ) = y )" % (C0, GY))
z8 = p.st("eqtrd", [z2, z6], "( %s -> ( %s ` X ) = y )" % (C0, FY))
z9 = p.st("eqtrd", [z3, z7], "( %s -> ( %s ` X ) = y )" % (C0, GY))
z10 = p.st("eqtr4d", [z8, z9], "( %s -> ( %s ` X ) = ( %s ` X ) )" % (C0, FY, GY))
o1 = p.st("simpr", [], "( %s -> X =/= (/) )" % C1)
o2a = p.st("peano2", [], "( K e. _om -> suc K e. _om )")
o2b = p.st("syl", [hk, o2a], "( %s -> suc K e. _om )" % HX)
o2c = p.st("elnn", [], "( ( X e. suc K /\\ suc K e. _om ) -> X e. _om )")
o2d = p.st("syl2anc", [hx, o2b, o2c], "( %s -> X e. _om )" % HX)
o2 = p.st("adantr", [o2d], "( %s -> X e. _om )" % C1)
o3 = p.st("jca", [o2, o1], "( %s -> ( X e. _om /\\ X =/= (/) ) )" % C1)
o4 = p.st("kconsvn", [], "( ( f e. %s /\\ y e. LW /\\ ( X e. _om /\\ X =/= (/) ) ) -> ( %s ` X ) = ( f ` U. X ) )" % (D2, FY))
o5 = p.st("kconsvn", [], "( ( g e. %s /\\ y e. LW /\\ ( X e. _om /\\ X =/= (/) ) ) -> ( %s ` X ) = ( g ` U. X ) )" % (D2, GY))
b1 = p.st("adantr", [hf], "( %s -> f e. %s )" % (C1, D2))
b2 = p.st("adantr", [hg], "( %s -> g e. %s )" % (C1, D2))
b3 = p.st("adantr", [hy], "( %s -> y e. LW )" % C1)
o6 = p.st("syl3anc", [b1, b3, o3, o4], "( %s -> ( %s ` X ) = ( f ` U. X ) )" % (C1, FY))
o7 = p.st("syl3anc", [b2, b3, o3, o5], "( %s -> ( %s ` X ) = ( g ` U. X ) )" % (C1, GY))
u1 = p.st("kusucuni", [], "( ( X e. _om /\\ X =/= (/) ) -> suc U. X = X )")
u2 = p.st("syl", [o3, u1], "( %s -> suc U. X = X )" % C1)
u3 = p.st("adantr", [hx], "( %s -> X e. suc K )" % C1)
u4 = p.st("eqeltrd", [u2, u3], "( %s -> suc U. X e. suc K )" % C1)
u5a = p.st("nnord", [], "( K e. _om -> Ord K )")
u5b = p.st("ordsucelsuc", [], "( Ord K -> ( U. X e. K <-> suc U. X e. suc K ) )")
u5c = p.st("syl", [u5a, u5b], "( K e. _om -> ( U. X e. K <-> suc U. X e. suc K ) )")
u5d = p.st("adantr", [hk], "( %s -> K e. _om )" % C1)
u5 = p.st("syl", [u5d, u5c], "( %s -> ( U. X e. K <-> suc U. X e. suc K ) )" % C1)
u6 = p.st("mpbird", [u4, u5], "( %s -> U. X e. K )" % C1)
r1 = p.st("!cong", [], "( o = U. X -> ( ( f ` o ) = ( g ` o ) <-> ( f ` U. X ) = ( g ` U. X ) ) )")
r2 = p.st("rspcv", [r1], "( U. X e. K -> ( A. o e. K ( f ` o ) = ( g ` o ) -> ( f ` U. X ) = ( g ` U. X ) ) )")
r3 = p.st("adantr", [ha], "( %s -> A. o e. K ( f ` o ) = ( g ` o ) )" % C1)
r4 = p.st("sylc", [u6, r3, r2], "( %s -> ( f ` U. X ) = ( g ` U. X ) )" % C1)
r5 = p.st("3eqtr4d", [r4, o6, o7], "( %s -> ( %s ` X ) = ( %s ` X ) )" % (C1, FY, GY))
p.st("pm2.61dane", [z10, r5], "( %s -> ( %s ` X ) = ( %s ` X ) )" % (HX, FY, GY))
p.done()


# ---------------------------------------------------------------- kiclo
def PCg(w, k, f, g):
    return "( ( ( ( KCl ` %s ) ` %s ) = 1o /\\ A. o e. %s ( %s ` o ) = ( %s ` o ) ) -> %s = %s )" % (
        w, k, k, f, g, IV(w, "<. S , <. %s , T >. >." % f), IV(w, "<. S , <. %s , T >. >." % g))


def PC(w):
    return "A. k e. _om A. f e. %s A. g e. %s %s" % (D2, D2, PCg(w, "k", "f", "g"))


def PC2(w):
    return "A. m e. _om A. d e. %s A. e e. %s %s" % (D2, D2, PCg(w, "m", "d", "e"))


VF, VG = "<. S , <. f , T >. >.", "<. S , <. g , T >. >."
V3F = "( S e. %s /\\ f e. %s /\\ T e. %s )" % (D1, D2, D3)
V3G = "( S e. %s /\\ g e. %s /\\ T e. %s )" % (D1, D2, D3)
KA = "( S e. %s /\\ T e. %s )" % (D1, D3)
AG = "A. o e. k ( f ` o ) = ( g ` o )"
KFG = "( k e. _om /\\ f e. %s /\\ g e. %s )" % (D2, D2)


def KCL(x, k="k"):
    return "( ( KCl ` %s ) ` %s ) = 1o" % (x, k)


p = P("kiclo", "The value of an expression closed below K depends only on the values of ` bvar 0 ` to ` bvar ( K - 1 ) ` (the model's form of Lean4Lean's ` ClosedN.liftN_eq ` ).")
cong = {}
for lab, X in [("1", "<. (/) , i >."), ("2", "<. 1o , l >."), ("3", "<. 2o , <. c , u >. >."), ("4", "a"), ("5", "b"),
               ("6", "<. 3o , <. a , b >. >."), ("7", "<. 4o , <. a , b >. >."), ("8", "<. 5o , <. a , b >. >."), ("9", "A")]:
    cong[lab] = p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (X, PC("w"), PC(X)), "c" + lab)


def base(tag, X, var, srt, eqfun):
    """eqfun(CBh, facts) -> label of ( CBh -> [[X]](VF) = [[X]](VG) )"""
    CB = "( ( %s /\\ %s e. %s ) /\\ %s )" % (KA, var, srt, KFG)
    CBh = "( %s /\\ ( %s /\\ %s ) )" % (CB, KCL(X), AG)
    F = {}
    ka = p.st("simplll", [], "( %s -> %s )" % (CBh, KA))
    F["S"] = p.st("simpld", [ka], "( %s -> S e. %s )" % (CBh, D1))
    F["T"] = p.st("simprd", [ka], "( %s -> T e. %s )" % (CBh, D3))
    F["v"] = p.st("simpllr", [], "( %s -> %s e. %s )" % (CBh, var, srt))
    kfg = p.st("simplr", [], "( %s -> %s )" % (CBh, KFG))
    F["k"] = p.st("simp1d", [kfg], "( %s -> k e. _om )" % CBh)
    F["f"] = p.st("simp2d", [kfg], "( %s -> f e. %s )" % (CBh, D2))
    F["g"] = p.st("simp3d", [kfg], "( %s -> g e. %s )" % (CBh, D2))
    F["c"] = p.st("simprl", [], "( %s -> %s )" % (CBh, KCL(X)))
    F["ag"] = p.st("simprr", [], "( %s -> %s )" % (CBh, AG))
    F["vf"] = p.st("3jca", [F["S"], F["f"], F["T"]], "( %s -> %s )" % (CBh, V3F))
    F["vg"] = p.st("3jca", [F["S"], F["g"], F["T"]], "( %s -> %s )" % (CBh, V3G))
    e = eqfun(CBh, F)
    x = p.st("ex", [e], "( %s -> %s )" % (CB, PCg(X, "k", "f", "g")))
    return p.st("ralrimivvva", [x], "( ( %s /\\ %s e. %s ) -> %s )" % (KA, var, srt, PC(X)), tag)


def eq_bvar(CBh, F):
    vi = p.st("vex", [], "i e. _V")
    b1 = p.st("kclbv", [vi], "( k e. _om -> ( ( KCl ` <. (/) , i >. ) ` k ) = if ( i e. k , 1o , (/) ) )")
    b2 = p.st("syl", [F["k"], b1], "( %s -> ( ( KCl ` <. (/) , i >. ) ` k ) = if ( i e. k , 1o , (/) ) )" % CBh)
    b3 = p.st("eqtr3d", [b2, F["c"]], "( %s -> if ( i e. k , 1o , (/) ) = 1o )" % CBh)
    b4 = p.st("kuif1o2", [], "( if ( i e. k , 1o , (/) ) = 1o <-> i e. k )")
    b5 = p.st("sylib", [b3, b4], "( %s -> i e. k )" % CBh)
    b6 = p.st("!cong", [], "( o = i -> ( ( f ` o ) = ( g ` o ) <-> ( f ` i ) = ( g ` i ) ) )")
    b7 = p.st("rspcv", [b6], "( i e. k -> ( %s -> ( f ` i ) = ( g ` i ) ) )" % AG)
    b8 = p.st("sylc", [b5, F["ag"], b7], "( %s -> ( f ` i ) = ( g ` i ) )" % CBh)
    k1 = p.st("kibt", [vi], "( %s -> %s = ( f ` i ) )" % (V3F, IV("<. (/) , i >.", VF)))
    k2 = p.st("syl", [F["vf"], k1], "( %s -> %s = ( f ` i ) )" % (CBh, IV("<. (/) , i >.", VF)))
    k3 = p.st("kibt", [vi], "( %s -> %s = ( g ` i ) )" % (V3G, IV("<. (/) , i >.", VG)))
    k4 = p.st("syl", [F["vg"], k3], "( %s -> %s = ( g ` i ) )" % (CBh, IV("<. (/) , i >.", VG)))
    return p.st("3eqtr4d", [b8, k2, k4], "( %s -> %s = %s )" % (CBh, IV("<. (/) , i >.", VF), IV("<. (/) , i >.", VG)))


def eq_sort(CBh, F):
    vl = p.st("vex", [], "l e. _V")
    R = "( LSort ` ( ( KEv ` l ) ` S ) )"
    k1 = p.st("kist", [vl], "( %s -> %s = %s )" % (V3F, IV("<. 1o , l >.", VF), R))
    k2 = p.st("syl", [F["vf"], k1], "( %s -> %s = %s )" % (CBh, IV("<. 1o , l >.", VF), R))
    k3 = p.st("kist", [vl], "( %s -> %s = %s )" % (V3G, IV("<. 1o , l >.", VG), R))
    k4 = p.st("syl", [F["vg"], k3], "( %s -> %s = %s )" % (CBh, IV("<. 1o , l >.", VG), R))
    return p.st("eqtr4d", [k2, k4], "( %s -> %s = %s )" % (CBh, IV("<. 1o , l >.", VF), IV("<. 1o , l >.", VG)))


def eq_const(CBh, F):
    vc = p.st("vex", [], "c e. _V")
    vu = p.st("vex", [], "u e. _V")
    R = "( ( T ` c ) ` ( n e. _om |-> ( ( KEv ` ( u ` n ) ) ` S ) ) )"
    X = "<. 2o , <. c , u >. >."
    k1 = p.st("kict", [vc, vu], "( %s -> %s = %s )" % (V3F, IV(X, VF), R))
    k2 = p.st("syl", [F["vf"], k1], "( %s -> %s = %s )" % (CBh, IV(X, VF), R))
    k3 = p.st("kict", [vc, vu], "( %s -> %s = %s )" % (V3G, IV(X, VG), R))
    k4 = p.st("syl", [F["vg"], k3], "( %s -> %s = %s )" % (CBh, IV(X, VG), R))
    return p.st("eqtr4d", [k2, k4], "( %s -> %s = %s )" % (CBh, IV(X, VF), IV(X, VG)))


base("10", "<. (/) , i >.", "i", "_om", eq_bvar)
base("11", "<. 1o , l >.", "l", LV, eq_sort)
CBc = "( c e. _om /\\ u e. %s )" % OMM
# const case has a pair of variables; build by hand
def base_const():
    X = "<. 2o , <. c , u >. >."
    CB = "( ( %s /\\ %s ) /\\ %s )" % (KA, CBc, KFG)
    CBh = "( %s /\\ ( %s /\\ %s ) )" % (CB, KCL(X), AG)
    F = {}
    ka = p.st("simplll", [], "( %s -> %s )" % (CBh, KA))
    F["S"] = p.st("simpld", [ka], "( %s -> S e. %s )" % (CBh, D1))
    F["T"] = p.st("simprd", [ka], "( %s -> T e. %s )" % (CBh, D3))
    kfg = p.st("simplr", [], "( %s -> %s )" % (CBh, KFG))
    F["f"] = p.st("simp2d", [kfg], "( %s -> f e. %s )" % (CBh, D2))
    F["g"] = p.st("simp3d", [kfg], "( %s -> g e. %s )" % (CBh, D2))
    F["vf"] = p.st("3jca", [F["S"], F["f"], F["T"]], "( %s -> %s )" % (CBh, V3F))
    F["vg"] = p.st("3jca", [F["S"], F["g"], F["T"]], "( %s -> %s )" % (CBh, V3G))
    e = eq_const(CBh, F)
    x = p.st("ex", [e], "( %s -> %s )" % (CB, PCg(X, "k", "f", "g")))
    return p.st("ralrimivvva", [x], "( ( %s /\\ %s ) -> %s )" % (KA, CBc, PC(X)), "12")
base_const()

# binary case
H0 = "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (KA, PC("a"), PC("b"))
H = "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (KA, PC2("a"), PC2("b"))
HK = "( %s /\\ %s )" % (H, KFG)


def IH(lab, HX, x, kterm, fterm, gterm, kmem, fmem, gmem, Fpc2):
    """instantiate PC2(x) at (kterm,fterm,gterm) in context HX; returns label of ( HX -> PCg(x,kterm,fterm,gterm) )"""
    a0 = PCg(x, "m", "d", "e")
    a1 = PCg(x, kterm, "d", "e")
    a2 = PCg(x, kterm, fterm, "e")
    a3 = PCg(x, kterm, fterm, gterm)
    h1 = p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (kterm, a0, a1))
    h2 = p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (fterm, a1, a2))
    h3 = p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (gterm, a2, a3))
    r = p.st("rspc3v", [h1, h2, h3], "( ( %s e. _om /\\ %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (kterm, fterm, D2, gterm, D2, PC2(x), a3))
    j = p.st("3jca", [kmem, fmem, gmem], "( %s -> ( %s e. _om /\\ %s e. %s /\\ %s e. %s ) )" % (HX, kterm, fterm, D2, gterm, D2))
    return p.st("sylc", [j, Fpc2, r], "( %s -> %s )" % (HX, a3))


def bin_case(tag, X, kind):
    HKh = "( %s /\\ ( %s /\\ %s ) )" % (HK, KCL(X), AG)
    F = {}
    hh = p.st("simpl", [], "( %s -> %s )" % (HKh, HK))
    hH = p.st("simpld", [hh], "( %s -> %s )" % (HKh, H))
    ka = p.st("simpld", [hH], "( %s -> %s )" % (HKh, KA))
    F["S"] = p.st("simpld", [ka], "( %s -> S e. %s )" % (HKh, D1))
    F["T"] = p.st("simprd", [ka], "( %s -> T e. %s )" % (HKh, D3))
    kfg = p.st("simprd", [hh], "( %s -> %s )" % (HKh, KFG))
    F["k"] = p.st("simp1d", [kfg], "( %s -> k e. _om )" % HKh)
    F["f"] = p.st("simp2d", [kfg], "( %s -> f e. %s )" % (HKh, D2))
    F["g"] = p.st("simp3d", [kfg], "( %s -> g e. %s )" % (HKh, D2))
    F["c"] = p.st("simprl", [], "( %s -> %s )" % (HKh, KCL(X)))
    F["ag"] = p.st("simprr", [], "( %s -> %s )" % (HKh, AG))
    F["vf"] = p.st("3jca", [F["S"], F["f"], F["T"]], "( %s -> %s )" % (HKh, V3F))
    F["vg"] = p.st("3jca", [F["S"], F["g"], F["T"]], "( %s -> %s )" % (HKh, V3G))
    HR = "( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) )" % (PC2("a"), PC2("b"))
    hr = p.st("simprd", [hH], "( %s -> %s )" % (HKh, HR))
    hra = p.st("simpld", [hr], "( %s -> ( a e. KEx /\\ %s ) )" % (HKh, PC2("a")))
    hrb = p.st("simprd", [hr], "( %s -> ( b e. KEx /\\ %s ) )" % (HKh, PC2("b")))
    pa = p.st("simprd", [hra], "( %s -> %s )" % (HKh, PC2("a")))
    pb = p.st("simprd", [hrb], "( %s -> %s )" % (HKh, PC2("b")))
    va = p.st("vex", [], "a e. _V")
    vb = p.st("vex", [], "b e. _V")
    if kind == "a":
        k2 = "k"
        lem = "kclav"
    else:
        k2 = "suc k"
        lem = "kcllv" if kind == "l" else "kclfv"
    COND = "( %s /\\ %s )" % (KCL("a"), KCL("b", k2))
    IFC = "if ( ( ( ( KCl ` a ) ` k ) = 1o /\\ ( ( KCl ` b ) ` %s ) = 1o ) , 1o , (/) )" % k2
    q1 = p.st(lem, [va, vb], "( k e. _om -> ( ( KCl ` %s ) ` k ) = %s )" % (X, IFC))
    q2 = p.st("syl", [F["k"], q1], "( %s -> ( ( KCl ` %s ) ` k ) = %s )" % (HKh, X, IFC))
    q3 = p.st("eqtr3d", [q2, F["c"]], "( %s -> %s = 1o )" % (HKh, IFC))
    q4 = p.st("kuif1o2", [], "( %s = 1o <-> %s )" % (IFC, COND))
    q5 = p.st("sylib", [q3, q4], "( %s -> %s )" % (HKh, COND))
    ca = p.st("simpld", [q5], "( %s -> %s )" % (HKh, KCL("a")))
    cb = p.st("simprd", [q5], "( %s -> %s )" % (HKh, KCL("b", k2)))
    ia = IH("a", HKh, "a", "k", "f", "g", F["k"], F["f"], F["g"], pa)
    ja = p.st("jca", [ca, F["ag"]], "( %s -> ( %s /\\ %s ) )" % (HKh, KCL("a"), AG))
    ea = p.st("mpd", [ja, ia], "( %s -> %s = %s )" % (HKh, IV("a", VF), IV("a", VG)))
    if kind == "a":
        ib = IH("b", HKh, "b", "k", "f", "g", F["k"], F["f"], F["g"], pb)
        jb = p.st("jca", [cb, F["ag"]], "( %s -> ( %s /\\ %s ) )" % (HKh, KCL("b"), AG))
        eb = p.st("mpd", [jb, ib], "( %s -> %s = %s )" % (HKh, IV("b", VF), IV("b", VG)))
        a1 = p.st("kiat", [va, vb], "( %s -> %s = ( %s \" { %s } ) )" % (V3F, IV(X, VF), IV("a", VF), IV("b", VF)))
        a2 = p.st("syl", [F["vf"], a1], "( %s -> %s = ( %s \" { %s } ) )" % (HKh, IV(X, VF), IV("a", VF), IV("b", VF)))
        a3 = p.st("kiat", [va, vb], "( %s -> %s = ( %s \" { %s } ) )" % (V3G, IV(X, VG), IV("a", VG), IV("b", VG)))
        a4 = p.st("syl", [F["vg"], a3], "( %s -> %s = ( %s \" { %s } ) )" % (HKh, IV(X, VG), IV("a", VG), IV("b", VG)))
        s1 = p.st("sneqd", [eb], "( %s -> { %s } = { %s } )" % (HKh, IV("b", VF), IV("b", VG)))
        s2 = p.st("imaeq12d", [ea, s1], "( %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (HKh, IV("a", VF), IV("b", VF), IV("a", VG), IV("b", VG)))
        e = p.st("3eqtr4d", [s2, a2, a4], "( %s -> %s = %s )" % (HKh, IV(X, VF), IV(X, VG)))
    else:
        FY = "<. S , <. ( f KCons y ) , T >. >."
        GY = "<. S , <. ( g KCons y ) , T >. >."
        DF = "( %s i^i LW )" % IV("a", VF)
        DG = "( %s i^i LW )" % IV("a", VG)
        HY = "( %s /\\ y e. %s )" % (HKh, DF)
        y1 = p.st("simpr", [], "( %s -> y e. %s )" % (HY, DF))
        y2 = p.st("elin2d", [y1], "( %s -> y e. LW )" % HY)
        yf = p.st("adantr", [F["f"]], "( %s -> f e. %s )" % (HY, D2))
        yg = p.st("adantr", [F["g"]], "( %s -> g e. %s )" % (HY, D2))
        yk = p.st("adantr", [F["k"]], "( %s -> k e. _om )" % HY)
        yag = p.st("adantr", [F["ag"]], "( %s -> %s )" % (HY, AG))
        HP = "( %s /\\ p e. suc k )" % HY
        g1 = p.st("kuagree", [], "( ( ( f e. %s /\\ g e. %s /\\ y e. LW ) /\\ ( k e. _om /\\ %s ) /\\ p e. suc k ) -> ( ( f KCons y ) ` p ) = ( ( g KCons y ) ` p ) )" % (D2, D2, AG))
        g2 = p.st("3jca", [yf, yg, y2], "( %s -> ( f e. %s /\\ g e. %s /\\ y e. LW ) )" % (HY, D2, D2))
        g3 = p.st("jca", [yk, yag], "( %s -> ( k e. _om /\\ %s ) )" % (HY, AG))
        g4 = p.st("adantr", [g2], "( %s -> ( f e. %s /\\ g e. %s /\\ y e. LW ) )" % (HP, D2, D2))
        g5 = p.st("adantr", [g3], "( %s -> ( k e. _om /\\ %s ) )" % (HP, AG))
        g6 = p.st("simpr", [], "( %s -> p e. suc k )" % HP)
        g7 = p.st("syl3anc", [g4, g5, g6, g1], "( %s -> ( ( f KCons y ) ` p ) = ( ( g KCons y ) ` p ) )" % HP)
        g8 = p.st("ralrimiva", [g7], "( %s -> A. p e. suc k ( ( f KCons y ) ` p ) = ( ( g KCons y ) ` p ) )" % HY)
        g9 = p.st("!cong", [], "( p = o -> ( ( ( f KCons y ) ` p ) = ( ( g KCons y ) ` p ) <-> ( ( f KCons y ) ` o ) = ( ( g KCons y ) ` o ) ) )")
        g10 = p.st("cbvralvw", [g9], "( A. p e. suc k ( ( f KCons y ) ` p ) = ( ( g KCons y ) ` p ) <-> A. o e. suc k ( ( f KCons y ) ` o ) = ( ( g KCons y ) ` o ) )")
        g11 = p.st("sylib", [g8, g10], "( %s -> A. o e. suc k ( ( f KCons y ) ` o ) = ( ( g KCons y ) ` o ) )" % HY)
        k1 = p.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> ( f KCons y ) e. %s )" % (D2, D2))
        fk = p.st("syl2anc", [yf, y2, k1], "( %s -> ( f KCons y ) e. %s )" % (HY, D2))
        k2_ = p.st("kconscl", [], "( ( g e. %s /\\ y e. LW ) -> ( g KCons y ) e. %s )" % (D2, D2))
        gk = p.st("syl2anc", [yg, y2, k2_], "( %s -> ( g KCons y ) e. %s )" % (HY, D2))
        sk0 = p.st("peano2", [], "( k e. _om -> suc k e. _om )")
        sk = p.st("syl", [yk, sk0], "( %s -> suc k e. _om )" % HY)
        ypb = p.st("adantr", [pb], "( %s -> %s )" % (HY, PC2("b")))
        ib = IH("b", HY, "b", "suc k", "( f KCons y )", "( g KCons y )", sk, fk, gk, ypb)
        ycb = p.st("adantr", [cb], "( %s -> %s )" % (HY, KCL("b", "suc k")))
        jb = p.st("jca", [ycb, g11], "( %s -> ( %s /\\ A. o e. suc k ( ( f KCons y ) ` o ) = ( ( g KCons y ) ` o ) ) )" % (HY, KCL("b", "suc k")))
        eb = p.st("mpd", [jb, ib], "( %s -> %s = %s )" % (HY, IV("b", FY), IV("b", GY)))
        B = "LamL" if kind == "l" else "PiL"
        lem2 = "kilt" if kind == "l" else "kift"
        e2d = "lameq2dva" if kind == "l" else "pileq2dva"
        e12 = "lameq12d" if kind == "l" else "pileq12d"
        LF = "%s y e. %s %s" % (B, DF, IV("b", FY))
        LFG = "%s y e. %s %s" % (B, DF, IV("b", GY))
        LG = "%s y e. %s %s" % (B, DG, IV("b", GY))
        l1 = p.st(e2d, [eb], "( %s -> %s = %s )" % (HKh, LF, LFG))
        i1 = p.st("ineq1d", [ea], "( %s -> %s = %s )" % (HKh, DF, DG))
        i2 = p.st("eqidd", [], "( %s -> %s = %s )" % (HKh, IV("b", GY), IV("b", GY)))
        l2 = p.st(e12, [i1, i2], "( %s -> %s = %s )" % (HKh, LFG, LG))
        a1 = p.st(lem2, [va, vb], "( %s -> %s = %s )" % (V3F, IV(X, VF), LF))
        a2 = p.st("syl", [F["vf"], a1], "( %s -> %s = %s )" % (HKh, IV(X, VF), LF))
        a3 = p.st(lem2, [va, vb], "( %s -> %s = %s )" % (V3G, IV(X, VG), LG))
        a4 = p.st("syl", [F["vg"], a3], "( %s -> %s = %s )" % (HKh, IV(X, VG), LG))
        q = p.st("3eqtrd", [a2, l1, l2], "( %s -> %s = %s )" % (HKh, IV(X, VF), LG))
        e = p.st("eqtr4d", [q, a4], "( %s -> %s = %s )" % (HKh, IV(X, VF), IV(X, VG)))
    x = p.st("ex", [e], "( %s -> %s )" % (HK, PCg(X, "k", "f", "g")))
    return p.st("ralrimivvva", [x], "( %s -> %s )" % (H, PC(X)), tag)


bin_case("b3", "<. 3o , <. a , b >. >.", "a")
bin_case("b4", "<. 4o , <. a , b >. >.", "l")
bin_case("b5", "<. 5o , <. a , b >. >.", "f")
g1 = p.st("3jca", ["b3", "b4", "b5"], "( %s -> ( %s /\\ %s /\\ %s ) )" % (H, PC("<. 3o , <. a , b >. >."), PC("<. 4o , <. a , b >. >."), PC("<. 5o , <. a , b >. >.")))
bis = []
for x in ("a", "b"):
    t0 = PCg(x, "k", "f", "g")
    t1 = PCg(x, "m", "f", "g")
    t2 = PCg(x, "m", "d", "g")
    t3 = PCg(x, "m", "d", "e")
    h1 = p.st("!cong", [], "( k = m -> ( %s <-> %s ) )" % (t0, t1))
    h2 = p.st("!cong", [], "( f = d -> ( %s <-> %s ) )" % (t1, t2))
    h3 = p.st("!cong", [], "( g = e -> ( %s <-> %s ) )" % (t2, t3))
    bis.append(p.st("cbvral3vw", [h1, h2, h3], "( %s <-> %s )" % (PC(x), PC2(x))))
g4 = p.st("anbi2i", [bis[0]], "( ( a e. KEx /\\ %s ) <-> ( a e. KEx /\\ %s ) )" % (PC("a"), PC2("a")))
g5 = p.st("anbi2i", [bis[1]], "( ( b e. KEx /\\ %s ) <-> ( b e. KEx /\\ %s ) )" % (PC("b"), PC2("b")))
g6 = p.st("anbi12i", [g4, g5], "( ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) <-> ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (PC("a"), PC("b"), PC2("a"), PC2("b")))
g7 = p.st("anbi2i", [g6], "( %s <-> %s )" % (H0, H))
g8 = p.st("sylbi", [g7, g1], "( %s -> ( %s /\\ %s /\\ %s ) )" % (H0, PC("<. 3o , <. a , b >. >."), PC("<. 4o , <. a , b >. >."), PC("<. 5o , <. a , b >. >.")))
ind = p.st("kexi", ["c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "10", "11", "12", g8], "( ( %s /\\ A e. KEx ) -> %s )" % (KA, PC("A")))
FH = "( ( A e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( K e. _om /\\ R e. %s /\\ Q e. %s ) /\\ ( ( ( KCl ` A ) ` K ) = 1o /\\ A. o e. K ( R ` o ) = ( Q ` o ) ) )" % (D1, D3, D2, D2)
f1 = p.st("simp12", [], "( %s -> S e. %s )" % (FH, D1))
f2 = p.st("simp13", [], "( %s -> T e. %s )" % (FH, D3))
f3 = p.st("jca", [f1, f2], "( %s -> %s )" % (FH, KA))
f4 = p.st("simp11", [], "( %s -> A e. KEx )" % FH)
f5 = p.st("syl2anc", [f3, f4, ind], "( %s -> %s )" % (FH, PC("A")))
t0 = PCg("A", "k", "f", "g")
t1 = PCg("A", "K", "f", "g")
t2 = PCg("A", "K", "R", "g")
t3 = PCg("A", "K", "R", "Q")
h1 = p.st("!cong", [], "( k = K -> ( %s <-> %s ) )" % (t0, t1))
h2 = p.st("!cong", [], "( f = R -> ( %s <-> %s ) )" % (t1, t2))
h3 = p.st("!cong", [], "( g = Q -> ( %s <-> %s ) )" % (t2, t3))
r = p.st("rspc3v", [h1, h2, h3], "( ( K e. _om /\\ R e. %s /\\ Q e. %s ) -> ( %s -> %s ) )" % (D2, D2, PC("A"), t3))
f6 = p.st("simp2", [], "( %s -> ( K e. _om /\\ R e. %s /\\ Q e. %s ) )" % (FH, D2, D2))
f7 = p.st("sylc", [f6, f5, r], "( %s -> %s )" % (FH, t3))
f8 = p.st("simp3", [], "( %s -> ( ( ( KCl ` A ) ` K ) = 1o /\\ A. o e. K ( R ` o ) = ( Q ` o ) ) )" % FH)
p.st("mpd", [f8, f7], "( %s -> %s = %s )" % (FH, IV("A", "<. S , <. R , T >. >."), IV("A", "<. S , <. Q , T >. >.")))
p.done()

# ---------------------------------------------------------------- kinmo
def PNg(w, f):
    return "( ( ( KNm ` %s ) ` N ) = 1o -> A. %s e. %s %s = %s )" % (
        w, f, D2, IV(w, "<. S , <. %s , T >. >." % f), IV(w, "<. S , <. %s , U >. >." % f))


def PN(w):
    return PNg(w, "f")


def PN2(w):
    return PNg(w, "g")


VT_, VU_ = "<. S , <. f , T >. >.", "<. S , <. f , U >. >."
V3T = "( S e. %s /\\ f e. %s /\\ T e. %s )" % (D1, D2, D3)
V3U = "( S e. %s /\\ f e. %s /\\ U e. %s )" % (D1, D2, D3)
AGN = "A. o e. N ( T ` o ) = ( U ` o )"
KAN = "( ( S e. %s /\\ T e. %s /\\ U e. %s ) /\\ ( N e. ~P _om /\\ %s ) )" % (D1, D3, D3, AGN)


def KNM(x):
    return "( ( KNm ` %s ) ` N ) = 1o" % x


p = P("kinmo", "The value of an expression depends only on the values of the constants it mentions: models that agree on a set of names N containing every constant of A give A the same value.")
for lab, X in [("1", "<. (/) , i >."), ("2", "<. 1o , l >."), ("3", "<. 2o , <. c , u >. >."), ("4", "a"), ("5", "b"),
               ("6", "<. 3o , <. a , b >. >."), ("7", "<. 4o , <. a , b >. >."), ("8", "<. 5o , <. a , b >. >."), ("9", "A")]:
    p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (X, PN("w"), PN(X)), "c" + lab)


def nbase(tag, CB, X, eqf):
    """CB: context without f; eqf(C, F) -> label ( C -> [[X]]T = [[X]]U ) where C = ( CBk /\\ f e. D2 )"""
    CBk = "( %s /\\ %s )" % (CB, KNM(X))
    C = "( %s /\\ f e. %s )" % (CBk, D2)
    F = {}
    ka = p.st("simplll", [], "( %s -> %s )" % (C, KAN))
    k3 = p.st("simpld", [ka], "( %s -> ( S e. %s /\\ T e. %s /\\ U e. %s ) )" % (C, D1, D3, D3))
    F["S"] = p.st("simp1d", [k3], "( %s -> S e. %s )" % (C, D1))
    F["T"] = p.st("simp2d", [k3], "( %s -> T e. %s )" % (C, D3))
    F["U"] = p.st("simp3d", [k3], "( %s -> U e. %s )" % (C, D3))
    F["f"] = p.st("simpr", [], "( %s -> f e. %s )" % (C, D2))
    F["k"] = p.st("simplr", [], "( %s -> %s )" % (C, KNM(X)))
    F["vt"] = p.st("3jca", [F["S"], F["f"], F["T"]], "( %s -> %s )" % (C, V3T))
    F["vu"] = p.st("3jca", [F["S"], F["f"], F["U"]], "( %s -> %s )" % (C, V3U))
    e = eqf(C, F)
    r = p.st("ralrimiva", [e], "( %s -> A. f e. %s %s = %s )" % (CBk, D2, IV(X, VT_), IV(X, VU_)))
    return p.st("ex", [r], "( %s -> %s )" % (CB, PN(X)), tag)


def two(C, F, X, lem, hyps, R):
    k1 = p.st(lem, hyps, "( %s -> %s = %s )" % (V3T, IV(X, VT_), R(VT_, "T")))
    k2 = p.st("syl", [F["vt"], k1], "( %s -> %s = %s )" % (C, IV(X, VT_), R(VT_, "T")))
    k3 = p.st(lem, hyps, "( %s -> %s = %s )" % (V3U, IV(X, VU_), R(VU_, "U")))
    k4 = p.st("syl", [F["vu"], k3], "( %s -> %s = %s )" % (C, IV(X, VU_), R(VU_, "U")))
    return k2, k4


def neq_bvar(C, F):
    vi = p.st("vex", [], "i e. _V")
    X = "<. (/) , i >."
    k2, k4 = two(C, F, X, "kibt", [vi], lambda v, t: "( f ` i )")
    return p.st("eqtr4d", [k2, k4], "( %s -> %s = %s )" % (C, IV(X, VT_), IV(X, VU_)))


def neq_sort(C, F):
    vl = p.st("vex", [], "l e. _V")
    X = "<. 1o , l >."
    k2, k4 = two(C, F, X, "kist", [vl], lambda v, t: "( LSort ` ( ( KEv ` l ) ` S ) )")
    return p.st("eqtr4d", [k2, k4], "( %s -> %s = %s )" % (C, IV(X, VT_), IV(X, VU_)))


def neq_const(C, F):
    vc = p.st("vex", [], "c e. _V")
    vu = p.st("vex", [], "u e. _V")
    X = "<. 2o , <. c , u >. >."
    LV_ = "( n e. _om |-> ( ( KEv ` ( u ` n ) ) ` S ) )"
    k2, k4 = two(C, F, X, "kict", [vc, vu], lambda v, t: "( ( %s ` c ) ` %s )" % (t, LV_))
    # c e. N from KNm
    kn = p.st("simpllr", [], "( %s -> ( c e. _om /\\ u e. %s ) )" % (C, OMM))
    ka = p.st("simplll", [], "( %s -> %s )" % (C, KAN))
    nn = p.st("simprd", [ka], "( %s -> ( N e. ~P _om /\\ %s ) )" % (C, AGN))
    n1 = p.st("simpld", [nn], "( %s -> N e. ~P _om )" % C)
    ag = p.st("simprd", [nn], "( %s -> %s )" % (C, AGN))
    q1 = p.st("knmcv", [vc, vu], "( N e. ~P _om -> ( ( KNm ` %s ) ` N ) = if ( c e. N , 1o , (/) ) )" % X)
    q2 = p.st("syl", [n1, q1], "( %s -> ( ( KNm ` %s ) ` N ) = if ( c e. N , 1o , (/) ) )" % (C, X))
    q3 = p.st("eqtr3d", [q2, F["k"]], "( %s -> if ( c e. N , 1o , (/) ) = 1o )" % C)
    q4 = p.st("kuif1o2", [], "( if ( c e. N , 1o , (/) ) = 1o <-> c e. N )")
    q5 = p.st("sylib", [q3, q4], "( %s -> c e. N )" % C)
    r1 = p.st("!cong", [], "( o = c -> ( ( T ` o ) = ( U ` o ) <-> ( T ` c ) = ( U ` c ) ) )")
    r2 = p.st("rspcv", [r1], "( c e. N -> ( %s -> ( T ` c ) = ( U ` c ) ) )" % AGN)
    r3 = p.st("sylc", [q5, ag, r2], "( %s -> ( T ` c ) = ( U ` c ) )" % C)
    r4 = p.st("fveq1d", [r3], "( %s -> ( ( T ` c ) ` %s ) = ( ( U ` c ) ` %s ) )" % (C, LV_, LV_))
    return p.st("3eqtr4d", [r4, k2, k4], "( %s -> %s = %s )" % (C, IV(X, VT_), IV(X, VU_)))


nbase("10", "( %s /\\ i e. _om )" % KAN, "<. (/) , i >.", neq_bvar)
nbase("11", "( %s /\\ l e. %s )" % (KAN, LV), "<. 1o , l >.", neq_sort)
nbase("12", "( %s /\\ ( c e. _om /\\ u e. %s ) )" % (KAN, OMM), "<. 2o , <. c , u >. >.", neq_const)

H0n = "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (KAN, PN("a"), PN("b"))
Hn = "( %s /\\ ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (KAN, PN2("a"), PN2("b"))


def nIH(C, x, Fpn, kx, fterm, fmem, V):
    """( C -> IV(x,<S,<fterm,T>>) = IV(x,<S,<fterm,U>>) )"""
    al = p.st("mpd", [kx, Fpn], "( %s -> A. g e. %s %s = %s )" % (C, D2, IV(x, "<. S , <. g , T >. >."), IV(x, "<. S , <. g , U >. >.")))
    h = p.st("!cong", [], "( g = %s -> ( %s = %s <-> %s = %s ) )" % (
        fterm, IV(x, "<. S , <. g , T >. >."), IV(x, "<. S , <. g , U >. >."),
        IV(x, "<. S , <. %s , T >. >." % fterm), IV(x, "<. S , <. %s , U >. >." % fterm)))
    r = p.st("rspcv", [h], "( %s e. %s -> ( A. g e. %s %s = %s -> %s = %s ) )" % (
        fterm, D2, D2, IV(x, "<. S , <. g , T >. >."), IV(x, "<. S , <. g , U >. >."),
        IV(x, "<. S , <. %s , T >. >." % fterm), IV(x, "<. S , <. %s , U >. >." % fterm)))
    return p.st("sylc", [fmem, al, r], "( %s -> %s = %s )" % (
        C, IV(x, "<. S , <. %s , T >. >." % fterm), IV(x, "<. S , <. %s , U >. >." % fterm)))


def nbin(tag, X, kind):
    HK_ = "( %s /\\ %s )" % (Hn, KNM(X))
    C = "( %s /\\ f e. %s )" % (HK_, D2)
    F = {}
    hH = p.st("simpll", [], "( %s -> %s )" % (C, Hn))
    ka = p.st("simpld", [hH], "( %s -> %s )" % (C, KAN))
    k3 = p.st("simpld", [ka], "( %s -> ( S e. %s /\\ T e. %s /\\ U e. %s ) )" % (C, D1, D3, D3))
    F["S"] = p.st("simp1d", [k3], "( %s -> S e. %s )" % (C, D1))
    F["T"] = p.st("simp2d", [k3], "( %s -> T e. %s )" % (C, D3))
    F["U"] = p.st("simp3d", [k3], "( %s -> U e. %s )" % (C, D3))
    nn = p.st("simprd", [ka], "( %s -> ( N e. ~P _om /\\ %s ) )" % (C, AGN))
    n1 = p.st("simpld", [nn], "( %s -> N e. ~P _om )" % C)
    F["f"] = p.st("simpr", [], "( %s -> f e. %s )" % (C, D2))
    kX = p.st("simplr", [], "( %s -> %s )" % (C, KNM(X)))
    F["vt"] = p.st("3jca", [F["S"], F["f"], F["T"]], "( %s -> %s )" % (C, V3T))
    F["vu"] = p.st("3jca", [F["S"], F["f"], F["U"]], "( %s -> %s )" % (C, V3U))
    HR = "( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) )" % (PN2("a"), PN2("b"))
    hr = p.st("simprd", [hH], "( %s -> %s )" % (C, HR))
    hra = p.st("simpld", [hr], "( %s -> ( a e. KEx /\\ %s ) )" % (C, PN2("a")))
    hrb = p.st("simprd", [hr], "( %s -> ( b e. KEx /\\ %s ) )" % (C, PN2("b")))
    pa = p.st("simprd", [hra], "( %s -> %s )" % (C, PN2("a")))
    pb = p.st("simprd", [hrb], "( %s -> %s )" % (C, PN2("b")))
    va = p.st("vex", [], "a e. _V")
    vb = p.st("vex", [], "b e. _V")
    lem = {"a": "knmav", "l": "knmlv", "f": "knmfv"}[kind]
    COND = "( %s /\\ %s )" % (KNM("a"), KNM("b"))
    IFC = "if ( %s , 1o , (/) )" % COND
    q1 = p.st(lem, [va, vb], "( N e. ~P _om -> ( ( KNm ` %s ) ` N ) = %s )" % (X, IFC))
    q2 = p.st("syl", [n1, q1], "( %s -> ( ( KNm ` %s ) ` N ) = %s )" % (C, X, IFC))
    q3 = p.st("eqtr3d", [q2, kX], "( %s -> %s = 1o )" % (C, IFC))
    q4 = p.st("kuif1o2", [], "( %s = 1o <-> %s )" % (IFC, COND))
    q5 = p.st("sylib", [q3, q4], "( %s -> %s )" % (C, COND))
    ca = p.st("simpld", [q5], "( %s -> %s )" % (C, KNM("a")))
    cb = p.st("simprd", [q5], "( %s -> %s )" % (C, KNM("b")))
    ea = nIH(C, "a", pa, ca, "f", F["f"], None)
    if kind == "a":
        eb = nIH(C, "b", pb, cb, "f", F["f"], None)
        R = lambda v: "( %s \" { %s } )" % (IV("a", v), IV("b", v))
        a1 = p.st("kiat", [va, vb], "( %s -> %s = %s )" % (V3T, IV(X, VT_), R(VT_)))
        a2 = p.st("syl", [F["vt"], a1], "( %s -> %s = %s )" % (C, IV(X, VT_), R(VT_)))
        a3 = p.st("kiat", [va, vb], "( %s -> %s = %s )" % (V3U, IV(X, VU_), R(VU_)))
        a4 = p.st("syl", [F["vu"], a3], "( %s -> %s = %s )" % (C, IV(X, VU_), R(VU_)))
        s1 = p.st("sneqd", [eb], "( %s -> { %s } = { %s } )" % (C, IV("b", VT_), IV("b", VU_)))
        s2 = p.st("imaeq12d", [ea, s1], "( %s -> %s = %s )" % (C, R(VT_), R(VU_)))
        e = p.st("3eqtr4d", [s2, a2, a4], "( %s -> %s = %s )" % (C, IV(X, VT_), IV(X, VU_)))
    else:
        FT = "<. S , <. ( f KCons y ) , T >. >."
        FU = "<. S , <. ( f KCons y ) , U >. >."
        DT = "( %s i^i LW )" % IV("a", VT_)
        DU = "( %s i^i LW )" % IV("a", VU_)
        CY = "( %s /\\ y e. %s )" % (C, DT)
        y1 = p.st("simpr", [], "( %s -> y e. %s )" % (CY, DT))
        y2 = p.st("elin2d", [y1], "( %s -> y e. LW )" % CY)
        yf = p.st("adantr", [F["f"]], "( %s -> f e. %s )" % (CY, D2))
        k1 = p.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> ( f KCons y ) e. %s )" % (D2, D2))
        fk = p.st("syl2anc", [yf, y2, k1], "( %s -> ( f KCons y ) e. %s )" % (CY, D2))
        ypb = p.st("adantr", [pb], "( %s -> %s )" % (CY, PN2("b")))
        ycb = p.st("adantr", [cb], "( %s -> %s )" % (CY, KNM("b")))
        eb = nIH(CY, "b", ypb, ycb, "( f KCons y )", fk, None)
        B = "LamL" if kind == "l" else "PiL"
        lem2 = "kilt" if kind == "l" else "kift"
        e2d = "lameq2dva" if kind == "l" else "pileq2dva"
        e12 = "lameq12d" if kind == "l" else "pileq12d"
        LT = "%s y e. %s %s" % (B, DT, IV("b", FT))
        LTU = "%s y e. %s %s" % (B, DT, IV("b", FU))
        LU_ = "%s y e. %s %s" % (B, DU, IV("b", FU))
        l1 = p.st(e2d, [eb], "( %s -> %s = %s )" % (C, LT, LTU))
        i1 = p.st("ineq1d", [ea], "( %s -> %s = %s )" % (C, DT, DU))
        i2 = p.st("eqidd", [], "( %s -> %s = %s )" % (C, IV("b", FU), IV("b", FU)))
        l2 = p.st(e12, [i1, i2], "( %s -> %s = %s )" % (C, LTU, LU_))
        a1 = p.st(lem2, [va, vb], "( %s -> %s = %s )" % (V3T, IV(X, VT_), LT))
        a2 = p.st("syl", [F["vt"], a1], "( %s -> %s = %s )" % (C, IV(X, VT_), LT))
        a3 = p.st(lem2, [va, vb], "( %s -> %s = %s )" % (V3U, IV(X, VU_), LU_))
        a4 = p.st("syl", [F["vu"], a3], "( %s -> %s = %s )" % (C, IV(X, VU_), LU_))
        q = p.st("3eqtrd", [a2, l1, l2], "( %s -> %s = %s )" % (C, IV(X, VT_), LU_))
        e = p.st("eqtr4d", [q, a4], "( %s -> %s = %s )" % (C, IV(X, VT_), IV(X, VU_)))
    r = p.st("ralrimiva", [e], "( %s -> A. f e. %s %s = %s )" % (HK_, D2, IV(X, VT_), IV(X, VU_)))
    return p.st("ex", [r], "( %s -> %s )" % (Hn, PN(X)), tag)


nbin("b3", "<. 3o , <. a , b >. >.", "a")
nbin("b4", "<. 4o , <. a , b >. >.", "l")
nbin("b5", "<. 5o , <. a , b >. >.", "f")
XS = [PN("<. %do , <. a , b >. >." % i) for i in (3, 4, 5)]
g1 = p.st("3jca", ["b3", "b4", "b5"], "( %s -> ( %s /\\ %s /\\ %s ) )" % (Hn, XS[0], XS[1], XS[2]))
bis = []
for x in ("a", "b"):
    h1 = p.st("!cong", [], "( f = g -> ( %s = %s <-> %s = %s ) )" % (
        IV(x, VT_), IV(x, VU_), IV(x, "<. S , <. g , T >. >."), IV(x, "<. S , <. g , U >. >.")))
    c1 = p.st("cbvralvw", [h1], "( A. f e. %s %s = %s <-> A. g e. %s %s = %s )" % (
        D2, IV(x, VT_), IV(x, VU_), D2, IV(x, "<. S , <. g , T >. >."), IV(x, "<. S , <. g , U >. >.")))
    bis.append(p.st("imbi2i", [c1], "( %s <-> %s )" % (PN(x), PN2(x))))
g4 = p.st("anbi2i", [bis[0]], "( ( a e. KEx /\\ %s ) <-> ( a e. KEx /\\ %s ) )" % (PN("a"), PN2("a")))
g5 = p.st("anbi2i", [bis[1]], "( ( b e. KEx /\\ %s ) <-> ( b e. KEx /\\ %s ) )" % (PN("b"), PN2("b")))
g6 = p.st("anbi12i", [g4, g5], "( ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) <-> ( ( a e. KEx /\\ %s ) /\\ ( b e. KEx /\\ %s ) ) )" % (PN("a"), PN("b"), PN2("a"), PN2("b")))
g7 = p.st("anbi2i", [g6], "( %s <-> %s )" % (H0n, Hn))
g8 = p.st("sylbi", [g7, g1], "( %s -> ( %s /\\ %s /\\ %s ) )" % (H0n, XS[0], XS[1], XS[2]))
ind = p.st("kexi", ["c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "10", "11", "12", g8], "( ( %s /\\ A e. KEx ) -> %s )" % (KAN, PN("A")))
FH = "( ( A e. KEx /\\ N e. ~P _om /\\ ( ( KNm ` A ) ` N ) = 1o ) /\\ ( S e. %s /\\ R e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (D1, D2, D3, D3, AGN)
f1 = p.st("simp2l", [], "( %s -> S e. %s )" % (FH, D1))
f2 = p.st("simp3ll", [], "( %s -> T e. %s )" % (FH, D3))
f3 = p.st("simp3lr", [], "( %s -> U e. %s )" % (FH, D3))
f4 = p.st("3jca", [f1, f2, f3], "( %s -> ( S e. %s /\\ T e. %s /\\ U e. %s ) )" % (FH, D1, D3, D3))
f5 = p.st("simp12", [], "( %s -> N e. ~P _om )" % FH)
f6 = p.st("simp3r", [], "( %s -> %s )" % (FH, AGN))
f7 = p.st("jca", [f5, f6], "( %s -> ( N e. ~P _om /\\ %s ) )" % (FH, AGN))
f8 = p.st("jca", [f4, f7], "( %s -> %s )" % (FH, KAN))
f9 = p.st("simp11", [], "( %s -> A e. KEx )" % FH)
f10 = p.st("syl2anc", [f8, f9, ind], "( %s -> %s )" % (FH, PN("A")))
f11 = p.st("simp13", [], "( %s -> %s )" % (FH, KNM("A")))
f12 = p.st("mpd", [f11, f10], "( %s -> A. f e. %s %s = %s )" % (FH, D2, IV("A", VT_), IV("A", VU_)))
h = p.st("!cong", [], "( f = R -> ( %s = %s <-> %s = %s ) )" % (IV("A", VT_), IV("A", VU_), IV("A", "<. S , <. R , T >. >."), IV("A", "<. S , <. R , U >. >.")))
r = p.st("rspcv", [h], "( R e. %s -> ( A. f e. %s %s = %s -> %s = %s ) )" % (D2, D2, IV("A", VT_), IV("A", VU_), IV("A", "<. S , <. R , T >. >."), IV("A", "<. S , <. R , U >. >.")))
f13 = p.st("simp2r", [], "( %s -> R e. %s )" % (FH, D2))
p.st("sylc", [f13, f12, r], "( %s -> %s = %s )" % (FH, IV("A", "<. S , <. R , T >. >."), IV("A", "<. S , <. R , U >. >.")))
p.done()

open("k6a.msrc", "w").write("\n".join(L) + "\n")
