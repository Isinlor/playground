#!/usr/bin/env python3
"""Stage E, part 2: extending a model along a definition or opaque
declaration.  Writes k6b.msrc."""
from kh import *

ID = "( i e. _om |-> <. 4o , i >. )"


def CID(C="C"):
    return "<. 2o , <. %s , %s >. >." % (C, ID)


def VALz(z, V="V", T="T"):
    return IV(V, VS(z, Z0, T))


def ZF(V="V", T="T"):
    return "( z e. %s |-> %s )" % (D1, VALz("z", V, T))


def TPf(C="C", V="V", T="T"):
    return "( m e. _om |-> if ( m = %s , %s , ( %s ` m ) ) )" % (C, ZF(V, T), T)


TP = TPf()


def E1f(E="E", C="C", K="K", Y="Y"):
    return "( ( 1st ` %s ) u. { <. %s , <. %s , %s >. >. } )" % (E, C, K, Y)


def E2f(E="E", C="C", K="K", Y="Y", V="V"):
    return "( ( 2nd ` %s ) u. { <. %s , <. %s , <. %s , %s >. >. >. } )" % (E, K, CID(C), V, Y)


def EDEFf(E="E", C="C", K="K", Y="Y", V="V"):
    return "<. %s , %s >." % (E1f(E, C, K, Y), E2f(E, C, K, Y, V))


def EOPQf(E="E", C="C", K="K", Y="Y"):
    return "<. %s , ( 2nd ` %s ) >." % (E1f(E, C, K, Y), E)


E1, E2, EDEF, EOPQ = E1f(), E2f(), EDEFf(), EOPQf()


def NM(E, x):
    return "E. h e. ~P _om ( h C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` h ) = 1o )" % (E, x)


def INV1(E):
    return "A. p e. _om A. q e. _om A. r e. KEx ( <. p , <. q , r >. >. e. ( 1st ` %s ) -> %s )" % (E, NM(E, "r"))


def INV2(E):
    return "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx ( <. q , <. a , <. b , r >. >. >. e. ( 2nd ` %s ) -> ( %s /\\ %s /\\ %s ) )" % (
        E, NM(E, "a"), NM(E, "b"), NM(E, "r"))


def INV(E):
    return "( %s /\\ %s )" % (INV1(E), INV2(E))


def MK1(T, E):
    return "A. n e. _om A. j e. _om A. y e. KEx ( <. n , <. j , y >. >. e. ( 1st ` %s ) -> A. s e. %s A. f e. %s ( ( %s ` n ) ` s ) e. %s )" % (
        E, D1, D2, T, IV("y", VS("s", "f", T)))


def MK2body(T):
    V_ = VS("s", "f", T)
    return "( %s = %s /\\ %s e. %s )" % (IV("v", V_), IV("d", V_), IV("v", V_), IV("y", V_))


def MK2(T, E):
    return "A. j e. _om A. v e. KEx A. d e. KEx A. y e. KEx ( <. j , <. v , <. d , y >. >. >. e. ( 2nd ` %s ) -> A. s e. %s A. f e. %s %s )" % (
        E, D1, D2, MK2body(T))


def MODT(T, E):
    return "( %s e. %s /\\ %s /\\ %s )" % (T, D3, MK1(T, E), MK2(T, E))


def SEMVf(T="T", Y="Y", V="V"):
    return "A. z e. %s %s e. %s" % (D1, VALz("z", V, T), IV(Y, VS("z", Z0, T)))


def HDtf(T="T", E="E", C="C", K="K", Y="Y", V="V"):
    return Cj(Cj("%s KMod %s" % (T, E), "%s e. KScp" % E),
              Cj(Cj("%s e. _om" % C, "-. %s e. dom ( 1st ` %s )" % (C, E), "%s e. _om" % K), Cj("%s e. KEx" % Y, "%s e. KEx" % V)),
              Cj(Cj("( ( KCl ` %s ) ` (/) ) = 1o" % Y, "( ( KCl ` %s ) ` (/) ) = 1o" % V), Cj(NM(E, Y), NM(E, V)), SEMVf(T, Y, V)))


SEMV = SEMVf()
KCLY = "( ( KCl ` Y ) ` (/) ) = 1o"
KCLV = "( ( KCl ` V ) ` (/) ) = 1o"
NDOM = "-. C e. dom ( 1st ` E )"
HDt = HDtf()
HD = str(HDt)
PATH = {"KMod": (0, 0), "Scp": (0, 1), "C": (1, 0, 0), "ndom": (1, 0, 1), "K": (1, 0, 2), "Y": (1, 1, 0),
        "V": (1, 1, 1), "clY": (2, 0, 0), "clV": (2, 0, 1), "nmY": (2, 1, 0), "nmV": (2, 1, 1), "sem": (2, 2)}


def hd(p, H, hdlab, key):
    return proj(p, H, hdlab, HDt, PATH[key])


def hdT(p, H, hdlab):
    km = hd(p, H, hdlab, "KMod")
    a = p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)
    return p.st("syl", [km, a], "( %s -> T e. %s )" % (H, D3))


# ======================================================================
# kmodi
p = P("kmodi", "Folding the model relation (converse of ~ kmodbr ).")
H = "( E e. _V /\\ %s )" % MODT("T", "E")
a = p.st("simpr", [], "( %s -> %s )" % (H, MODT("T", "E")))
b = p.st("simp1d", [a], "( %s -> T e. %s )" % (H, D3))
c = p.st("elexd", [b], "( %s -> T e. _V )" % H)
d = p.st("simpl", [], "( %s -> E e. _V )" % H)
c1 = p.st("!cong", [], "( t = T -> ( %s <-> %s ) )" % (MODT("t", "e"), MODT("T", "e")))
c2 = p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (MODT("T", "e"), MODT("T", "E")))
c3 = p.st("df-kmod", [], "KMod = { <. t , e >. | %s }" % MODT("t", "e"))
c4 = p.st("brabg", [c1, c2, c3], "( ( T e. _V /\\ E e. _V ) -> ( T KMod E <-> %s ) )" % MODT("T", "E"))
c5 = p.st("syl2anc", [c, d, c4], "( %s -> ( T KMod E <-> %s ) )" % (H, MODT("T", "E")))
p.st("mpbird", [a, c5], "( %s -> T KMod E )" % H)
p.done()

# ======================================================================
# knilsem
from genkd import SD
DQN = "<. 1o , <. <. (/) , (/) >. , <. X , <. Y , A >. >. >. >."
VR = VS("S", "R", "T")
p = P("knilsem", "Meaning of a derivable judgment in the empty context, at one valuation.",
      ["knilsem.1 |- X e. _V", "knilsem.2 |- Y e. _V", "knilsem.3 |- A e. _V"])
H = "( T KMod E /\\ %s e. ( KDer ` E ) /\\ ( S e. %s /\\ R e. %s ) )" % (DQN, D1, D2)
CONC = "( %s = %s /\\ %s e. %s )" % (IV("X", VR), IV("Y", VR), IV("X", VR), IV("A", VR))
BODY = lambda s, f: "( ( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o -> ( %s = %s /\\ %s e. %s ) )" % (
    VS(s, f, "T"), IV("X", VS(s, f, "T")), IV("Y", VS(s, f, "T")), IV("X", VS(s, f, "T")), IV("A", VS(s, f, "T")))
ALL = "A. s e. %s A. f e. %s %s" % (D1, D2, BODY("s", "f"))
a1 = p.st("ksound", [], "( T KMod E -> ( KDer ` E ) C_ %s )" % SD)
a2 = p.st("sseld", [a1], "( T KMod E -> ( %s e. ( KDer ` E ) -> %s e. %s ) )" % (DQN, DQN, SD))
a3 = p.st("imp", [a2], "( ( T KMod E /\\ %s e. ( KDer ` E ) ) -> %s e. %s )" % (DQN, DQN, SD))
a4a = p.st("opex", [], "<. (/) , (/) >. e. _V")
a4 = p.st("ksdq", [a4a, "knilsem.1", "knilsem.2", "knilsem.3"], "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (DQN, SD, DQN, ALL))
a5 = p.st("simprbi", [a4], "( %s e. %s -> %s )" % (DQN, SD, ALL))
a6 = p.st("syl", [a3, a5], "( ( T KMod E /\\ %s e. ( KDer ` E ) ) -> %s )" % (DQN, ALL))
a7 = p.st("3adant3", [a6], "( %s -> %s )" % (H, ALL))
h1 = p.st("!cong", [], "( s = S -> ( %s <-> %s ) )" % (BODY("s", "f"), BODY("S", "f")))
h2 = p.st("!cong", [], "( f = R -> ( %s <-> %s ) )" % (BODY("S", "f"), BODY("S", "R")))
r = p.st("rspc2v", [h1, h2], "( ( S e. %s /\\ R e. %s ) -> ( %s -> %s ) )" % (D1, D2, ALL, BODY("S", "R")))
b1 = p.st("simp3", [], "( %s -> ( S e. %s /\\ R e. %s ) )" % (H, D1, D2))
b2 = p.st("sylc", [b1, a7, r], "( %s -> %s )" % (H, BODY("S", "R")))
k1 = p.st("simp1", [], "( %s -> T KMod E )" % H)
k2 = p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)
k3 = p.st("syl", [k1, k2], "( %s -> T e. %s )" % (H, D3))
k4 = p.st("simp3l", [], "( %s -> S e. %s )" % (H, D1))
k5 = p.st("simp3r", [], "( %s -> R e. %s )" % (H, D2))
k6 = p.st("3jca", [k4, k5, k3], "( %s -> ( S e. %s /\\ R e. %s /\\ T e. %s ) )" % (H, D1, D2, D3))
k7 = p.st("ksat0t", [], "( ( S e. %s /\\ R e. %s /\\ T e. %s ) -> ( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o )" % (D1, D2, D3, VR))
k8 = p.st("syl", [k6, k7], "( %s -> ( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o )" % (H, VR))
p.st("mpd", [k8, b2], "( %s -> %s )" % (H, CONC))
p.done()

# ======================================================================
# ktpcl
p = P("ktpcl", "The model extended at C by the value of V is again an assignment of values to names.")
H = "( T e. %s /\\ V e. KEx )" % D3
Hz = "( %s /\\ z e. %s )" % (H, D1)
Hm = "( %s /\\ m e. _om )" % H
h1 = p.st("simpl", [], "( %s -> T e. %s )" % (H, D3))
h2 = p.st("simpr", [], "( %s -> V e. KEx )" % H)
z1 = p.st("simpr", [], "( %s -> z e. %s )" % (Hz, D1))
z2a = p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, D2))
z2 = p.st("simpri", [z2a], "%s e. %s" % (Z0, D2))
z3 = p.st("a1i", [z2], "( %s -> %s e. %s )" % (Hz, Z0, D2))
z4 = p.st("adantr", [h1], "( %s -> T e. %s )" % (Hz, D3))
z5 = p.st("adantr", [h2], "( %s -> V e. KEx )" % Hz)
z6 = p.st("3jca", [z1, z3, z4], "( %s -> ( z e. %s /\\ %s e. %s /\\ T e. %s ) )" % (Hz, D1, Z0, D2, D3))
z7 = p.st("kilw", [], "( ( V e. KEx /\\ ( z e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s e. LW )" % (D1, Z0, D2, D3, VALz("z")))
z8 = p.st("syl2anc", [z5, z6, z7], "( %s -> %s e. LW )" % (Hz, VALz("z")))
z9 = p.st("fmpttd", [z8], "( %s -> %s : %s --> LW )" % (H, ZF(), D1))
y1 = p.st("lwex", [], "LW e. _V")
y2 = p.st("a1i", [y1], "( %s -> LW e. _V )" % H)
y3 = p.st("ovex", [], "%s e. _V" % D1)
y4 = p.st("a1i", [y3], "( %s -> %s e. _V )" % (H, D1))
z10 = p.st("elmapd", [y2, y4], "( %s -> ( %s e. ( LW ^m %s ) <-> %s : %s --> LW ) )" % (H, ZF(), D1, ZF(), D1))
z11 = p.st("mpbird", [z9, z10], "( %s -> %s e. ( LW ^m %s ) )" % (H, ZF(), D1))
m1 = p.st("adantr", [z11], "( %s -> %s e. ( LW ^m %s ) )" % (Hm, ZF(), D1))
m2 = p.st("elmapi", [], "( T e. %s -> T : _om --> ( LW ^m %s ) )" % (D3, D1))
m3 = p.st("syl", [h1, m2], "( %s -> T : _om --> ( LW ^m %s ) )" % (H, D1))
m4 = p.st("adantr", [m3], "( %s -> T : _om --> ( LW ^m %s ) )" % (Hm, D1))
m5 = p.st("simpr", [], "( %s -> m e. _om )" % Hm)
m6 = p.st("ffvelcdmd", [m4, m5], "( %s -> ( T ` m ) e. ( LW ^m %s ) )" % (Hm, D1))
m7 = p.st("ifcld", [m1, m6], "( %s -> if ( m = C , %s , ( T ` m ) ) e. ( LW ^m %s ) )" % (Hm, ZF(), D1))
m8 = p.st("fmpttd", [m7], "( %s -> %s : _om --> ( LW ^m %s ) )" % (H, TP, D1))
w1 = p.st("ovex", [], "( LW ^m %s ) e. _V" % D1)
w2 = p.st("a1i", [w1], "( %s -> ( LW ^m %s ) e. _V )" % (H, D1))
w3 = p.st("omex", [], "_om e. _V")
w4 = p.st("a1i", [w3], "( %s -> _om e. _V )" % H)
m9 = p.st("elmapd", [w2, w4], "( %s -> ( %s e. %s <-> %s : _om --> ( LW ^m %s ) ) )" % (H, TP, D3, TP, D1))
p.st("mpbird", [m8, m9], "( %s -> %s e. %s )" % (H, TP, D3))
p.done()

# ======================================================================
# ktpne, ktpc, ktpcs


def tpfv(p, N):
    """( N e. _om -> ( TP ` N ) = if ( N = C , ZF , ( T ` N ) ) )"""
    IFN = "if ( %s = C , %s , ( T ` %s ) )" % (N, ZF(), N)
    a1 = p.st("!cong", [], "( m = %s -> if ( m = C , %s , ( T ` m ) ) = %s )" % (N, ZF(), IFN))
    a2 = p.st("eqid", [], "%s = %s" % (TP, TP))
    a3a = p.st("ovex", [], "%s e. _V" % D1)
    a3 = p.st("mptex", [a3a], "%s e. _V" % ZF())
    a4 = p.st("fvex", [], "( T ` %s ) e. _V" % N)
    a5 = p.st("ifex", [a3, a4], "%s e. _V" % IFN)
    return p.st("fvmpt", [a1, a2, a5], "( %s e. _om -> ( %s ` %s ) = %s )" % (N, TP, N, IFN)), IFN


p = P("ktpne", "The extended model agrees with the old one away from C .")
a6, IFN = tpfv(p, "N")
a7 = p.st("ifnefalse", [], "( N =/= C -> %s = ( T ` N ) )" % IFN)
p.st("sylan9eq", [a6, a7], "( ( N e. _om /\\ N =/= C ) -> ( %s ` N ) = ( T ` N ) )" % TP)
p.done()

p = P("ktpc", "The extended model at C .")
a6, IFN = tpfv(p, "C")
b0 = p.st("eqid", [], "C = C")
b1 = p.st("iftrue", [], "( C = C -> %s = %s )" % (IFN, ZF()))
b2 = p.st("ax-mp", [b0, b1], "%s = %s" % (IFN, ZF()))
p.st("eqtrdi", [a6, b2], "( C e. _om -> ( %s ` C ) = %s )" % (TP, ZF()))
p.done()

p = P("ktpcs", "The extended model at C , at a level assignment S .")
a1 = p.st("ktpc", [], "( C e. _om -> ( %s ` C ) = %s )" % (TP, ZF()))
a2 = p.st("fveq1d", [a1], "( C e. _om -> ( ( %s ` C ) ` S ) = ( %s ` S ) )" % (TP, ZF()))
a3 = p.st("!cong", [], "( z = S -> %s = %s )" % (VALz("z"), VALz("S")))
a4 = p.st("eqid", [], "%s = %s" % (ZF(), ZF()))
a5 = p.st("fvex", [], "%s e. _V" % VALz("S"))
a6 = p.st("fvmpt", [a3, a4, a5], "( S e. %s -> ( %s ` S ) = %s )" % (D1, ZF(), VALz("S")))
p.st("sylan9eq", [a2, a6], "( ( C e. _om /\\ S e. %s ) -> ( ( %s ` C ) ` S ) = %s )" % (D1, TP, VALz("S")))
p.done()

# ======================================================================
# ktpag
p = P("ktpag", "The extended model agrees with the old one on every set of names avoiding C .")
H = "( N C_ _om /\\ -. C e. N )"
Ho = "( %s /\\ o e. N )" % H
a1 = p.st("simpr", [], "( %s -> o e. N )" % Ho)
a2 = p.st("simpll", [], "( %s -> N C_ _om )" % Ho)
a3 = p.st("sseldd", [a2, a1], "( %s -> o e. _om )" % Ho)
a4 = p.st("simplr", [], "( %s -> -. C e. N )" % Ho)
a5 = p.st("nelne2", [], "( ( o e. N /\\ -. C e. N ) -> o =/= C )")
a6 = p.st("syl2anc", [a1, a4, a5], "( %s -> o =/= C )" % Ho)
a7 = p.st("ktpne", [], "( ( o e. _om /\\ o =/= C ) -> ( %s ` o ) = ( T ` o ) )" % TP)
a8 = p.st("syl2anc", [a3, a6, a7], "( %s -> ( %s ` o ) = ( T ` o ) )" % (Ho, TP))
a9 = p.st("eqcomd", [a8], "( %s -> ( T ` o ) = ( %s ` o ) )" % (Ho, TP))
p.st("ralrimiva", [a9], "( %s -> A. o e. N ( T ` o ) = ( %s ` o ) )" % (H, TP))
p.done()

# ======================================================================
# kdefcl0
VRT = VS("S", "R", "T")
VQT = VS("S", "Q", "T")
p = P("kdefcl0", "The value of a closed expression does not depend on the values of the bound variables.")
H = "( ( A e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( R e. %s /\\ Q e. %s ) /\\ ( ( KCl ` A ) ` (/) ) = 1o )" % (D1, D3, D2, D2)
a1 = p.st("simp1", [], "( %s -> ( A e. KEx /\\ S e. %s /\\ T e. %s ) )" % (H, D1, D3))
a2 = p.st("peano1", [], "(/) e. _om")
a3 = p.st("a1i", [a2], "( %s -> (/) e. _om )" % H)
a4 = p.st("simp2l", [], "( %s -> R e. %s )" % (H, D2))
a5 = p.st("simp2r", [], "( %s -> Q e. %s )" % (H, D2))
a6 = p.st("3jca", [a3, a4, a5], "( %s -> ( (/) e. _om /\\ R e. %s /\\ Q e. %s ) )" % (H, D2, D2))
a7 = p.st("simp3", [], "( %s -> ( ( KCl ` A ) ` (/) ) = 1o )" % H)
a8 = p.st("ral0", [], "A. o e. (/) ( R ` o ) = ( Q ` o )")
a9 = p.st("a1i", [a8], "( %s -> A. o e. (/) ( R ` o ) = ( Q ` o ) )" % H)
a10 = p.st("jca", [a7, a9], "( %s -> ( ( ( KCl ` A ) ` (/) ) = 1o /\\ A. o e. (/) ( R ` o ) = ( Q ` o ) ) )" % H)
a11 = p.st("kiclo", [], "( ( ( A e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( (/) e. _om /\\ R e. %s /\\ Q e. %s ) /\\ ( ( ( KCl ` A ) ` (/) ) = 1o /\\ A. o e. (/) ( R ` o ) = ( Q ` o ) ) ) -> %s = %s )" % (
    D1, D3, D2, D2, IV("A", VRT), IV("A", VQT)))
p.st("syl3anc", [a1, a6, a10, a11], "( %s -> %s = %s )" % (H, IV("A", VRT), IV("A", VQT)))
p.done()

# ======================================================================
# kdefnm
VRP = VS("S", "R", TP)
p = P("kdefnm", "An expression mentioning only constants declared in E has the same value in the extended model.")
Ht = Cj(Cj("T e. %s" % D3, "V e. KEx"), Cj("X e. KEx", NM("E", "X"), NDOM), Cj("S e. %s" % D1, "R e. %s" % D2))
H = str(Ht)
HB = "( g e. ~P _om /\\ ( g C_ dom ( 1st ` E ) /\\ ( ( KNm ` X ) ` g ) = 1o ) )"
Hh = "( %s /\\ %s )" % (H, HB)
i0 = p.st("id", [], "( %s -> %s )" % (H, H))
b1 = p.st("simprl", [], "( %s -> g e. ~P _om )" % Hh)
b2 = p.st("simprrl", [], "( %s -> g C_ dom ( 1st ` E ) )" % Hh)
b3 = p.st("simprrr", [], "( %s -> ( ( KNm ` X ) ` g ) = 1o )" % Hh)
b4 = p.st("elpwi", [], "( g e. ~P _om -> g C_ _om )")
b5 = p.st("syl", [b1, b4], "( %s -> g C_ _om )" % Hh)
b6 = p.st("ssneld", [b2], "( %s -> ( %s -> -. C e. g ) )" % (Hh, NDOM))
hl = p.st("simpl", [], "( %s -> %s )" % (Hh, H))
nd = proj(p, Hh, hl, Ht, (1, 2))
b8 = p.st("mpd", [nd, b6], "( %s -> -. C e. g )" % Hh)
b9 = p.st("ktpag", [], "( ( g C_ _om /\\ -. C e. g ) -> A. o e. g ( T ` o ) = ( %s ` o ) )" % TP)
b10 = p.st("syl2anc", [b5, b8, b9], "( %s -> A. o e. g ( T ` o ) = ( %s ` o ) )" % (Hh, TP))
xk = proj(p, Hh, hl, Ht, (1, 0))
b11 = p.st("3jca", [xk, b1, b3], "( %s -> ( X e. KEx /\\ g e. ~P _om /\\ ( ( KNm ` X ) ` g ) = 1o ) )" % Hh)
b12 = proj(p, Hh, hl, Ht, (2,))
tt = proj(p, Hh, hl, Ht, (0, 0))
tv = proj(p, Hh, hl, Ht, (0,))
b13 = p.st("ktpcl", [], "( ( T e. %s /\\ V e. KEx ) -> %s e. %s )" % (D3, TP, D3))
b14 = p.st("syl", [tv, b13], "( %s -> %s e. %s )" % (Hh, TP, D3))
b15 = p.st("jca", [tt, b14], "( %s -> ( T e. %s /\\ %s e. %s ) )" % (Hh, D3, TP, D3))
b16 = p.st("jca", [b15, b10], "( %s -> ( ( T e. %s /\\ %s e. %s ) /\\ A. o e. g ( T ` o ) = ( %s ` o ) ) )" % (Hh, D3, TP, D3, TP))
b17a = p.st("kinmo", [], "( ( ( X e. KEx /\\ g e. ~P _om /\\ ( ( KNm ` X ) ` g ) = 1o ) /\\ ( S e. %s /\\ R e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ A. o e. g ( T ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
    D1, D2, D3, TP, D3, TP, IV("X", VRT), IV("X", VRP)))
b17 = p.st("syl3anc", [b11, b12, b16, b17a], "( %s -> %s = %s )" % (Hh, IV("X", VRT), IV("X", VRP)))
b18 = p.st("eqcomd", [b17], "( %s -> %s = %s )" % (Hh, IV("X", VRP), IV("X", VRT)))
b19 = proj(p, H, i0, Ht, (1, 1))
NMG = "E. g e. ~P _om ( g C_ dom ( 1st ` E ) /\\ ( ( KNm ` X ) ` g ) = 1o )"
c1 = p.st("!cong", [], "( h = g -> ( ( h C_ dom ( 1st ` E ) /\\ ( ( KNm ` X ) ` h ) = 1o ) <-> ( g C_ dom ( 1st ` E ) /\\ ( ( KNm ` X ) ` g ) = 1o ) ) )")
c2 = p.st("cbvrexvw", [c1], "( %s <-> %s )" % (NM("E", "X"), NMG))
c3 = p.st("sylib", [b19, c2], "( %s -> %s )" % (H, NMG))
p.st("rexlimddv", [c3, b18], "( %s -> %s = %s )" % (H, IV("X", VRP), IV("X", VRT)))
p.done()

# ======================================================================
# KScp
L.extend([
    "$( Scoped environments: every entry mentions only constants that the",
    "   environment declares. $)",
    "$c KScp $.",
    "$( Extend class notation with the scoped environments. $)",
    "ckscp $a class KScp $.",
    "${",
    "  $d e p q r a b h $.",
    "  $( Define the scoped environments. $)",
    "  df-kscp $a |- KScp = { e | %s } $." % INV("e"),
    "$}",
    ""])
p = P("kscpi", "Unfolding scopedness.")
a1 = p.st("df-kscp", [], "KScp = { e | %s }" % INV("e"))
a2 = p.st("eleq2i", [a1], "( E e. KScp <-> E e. { e | %s } )" % INV("e"))
a3 = p.st("biimpi", [a2], "( E e. KScp -> E e. { e | %s } )" % INV("e"))
a4 = p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (INV("e"), INV("E")))
a5 = p.st("elabg", [a4], "( E e. KScp -> ( E e. { e | %s } <-> %s ) )" % (INV("e"), INV("E")))
p.st("mpbid", [a3, a5], "( E e. KScp -> %s )" % INV("E"))
p.done()
p = P("kscpii", "Folding scopedness.")
a1 = p.st("df-kscp", [], "KScp = { e | %s }" % INV("e"))
a2 = p.st("eleq2i", [a1], "( E e. KScp <-> E e. { e | %s } )" % INV("e"))
a4 = p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (INV("e"), INV("E")))
a5 = p.st("elabg", [a4], "( E e. _V -> ( E e. { e | %s } <-> %s ) )" % (INV("e"), INV("E")))
a6 = p.st("biimpar", [a5], "( ( E e. _V /\\ %s ) -> E e. { e | %s } )" % (INV("E"), INV("e")))
p.st("sylibr", [a6, a2], "( ( E e. _V /\\ %s ) -> E e. KScp )" % INV("E"))
p.done()

# ======================================================================
# part 2: the extended model is a model of the extended environment
SF = "( s e. %s /\\ f e. %s )" % (D1, D2)
E1EX = None


def exE12(p):
    a = p.st("fvex", [], "( 1st ` E ) e. _V")
    b = p.st("snex", [], "{ <. C , <. K , Y >. >. } e. _V")
    e1 = p.st("unex", [a, b], "%s e. _V" % E1)
    c = p.st("fvex", [], "( 2nd ` E ) e. _V")
    d = p.st("snex", [], "{ <. K , <. %s , <. V , Y >. >. >. } e. _V" % CID())
    e2 = p.st("unex", [c, d], "%s e. _V" % E2)
    return e1, e2


def kdefnm_use(p, H, X, tt, vv, xx, nmx, nd, sf, S="s", R="f"):
    """( H -> IV(X,<S,<R,TP>>) = IV(X,<S,<R,T>>) )"""
    a = p.st("jca", [tt, vv], "( %s -> ( T e. %s /\\ V e. KEx ) )" % (H, D3))
    b = p.st("3jca", [xx, nmx, nd], "( %s -> ( %s e. KEx /\\ %s /\\ %s ) )" % (H, X, NM("E", X), NDOM))
    c = p.st("kdefnm", [], "( ( ( T e. %s /\\ V e. KEx ) /\\ ( %s e. KEx /\\ %s /\\ %s ) /\\ ( %s e. %s /\\ %s e. %s ) ) -> %s = %s )" % (
        D3, X, NM("E", X), NDOM, S, D1, R, D2, IV(X, VS(S, R, TP)), IV(X, VS(S, R, "T"))))
    return p.st("syl3anc", [a, b, sf, c], "( %s -> %s = %s )" % (H, IV(X, VS(S, R, TP)), IV(X, VS(S, R, "T"))))


def kdefcl0_use(p, H, A, xx, ss, tt, ff, cl):
    """( H -> IV(A,<s,<Z0,T>>) = IV(A,<s,<f,T>>) )"""
    a = p.st("3jca", [xx, ss, tt], "( %s -> ( %s e. KEx /\\ s e. %s /\\ T e. %s ) )" % (H, A, D1, D3))
    z2a = p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, D2))
    z2 = p.st("simpri", [z2a], "%s e. %s" % (Z0, D2))
    z3 = p.st("a1i", [z2], "( %s -> %s e. %s )" % (H, Z0, D2))
    b = p.st("jca", [z3, ff], "( %s -> ( %s e. %s /\\ f e. %s ) )" % (H, Z0, D2, D2))
    c = p.st("kdefcl0", [], "( ( ( %s e. KEx /\\ s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ f e. %s ) /\\ ( ( KCl ` %s ) ` (/) ) = 1o ) -> %s = %s )" % (
        A, D1, D3, Z0, D2, D2, A, IV(A, VS("s", Z0, "T")), IV(A, VS("s", "f", "T"))))
    return p.st("syl3anc", [a, b, cl, c], "( %s -> %s = %s )" % (H, IV(A, VS("s", Z0, "T")), IV(A, VS("s", "f", "T"))))


VTP = VS("s", "f", TP)

# ---------------------------------------------------------------- kdefty
p = P("kdefty", "The value of the definition lies in the value of its type in the extended model.")
HS = "( %s /\\ %s )" % (HD, SF)
hdl = p.st("simpl", [], "( %s -> %s )" % (HS, HD))
sf = p.st("simpr", [], "( %s -> %s )" % (HS, SF))
ss = p.st("simpld", [sf], "( %s -> s e. %s )" % (HS, D1))
ff = p.st("simprd", [sf], "( %s -> f e. %s )" % (HS, D2))
sem = hd(p, HS, hdl, "sem")
c0 = p.st("!cong", [], "( z = s -> ( %s e. %s <-> %s e. %s ) )" % (VALz("z"), IV("Y", VS("z", Z0, "T")), VALz("s"), IV("Y", VS("s", Z0, "T"))))
c1 = p.st("rspcv", [c0], "( s e. %s -> ( %s -> %s e. %s ) )" % (D1, SEMV, VALz("s"), IV("Y", VS("s", Z0, "T"))))
c2 = p.st("sylc", [ss, sem, c1], "( %s -> %s e. %s )" % (HS, VALz("s"), IV("Y", VS("s", Z0, "T"))))
yy = hd(p, HS, hdl, "Y")
vv = hd(p, HS, hdl, "V")
tt = hdT(p, HS, hdl)
cl = hd(p, HS, hdl, "clY")
nmy = hd(p, HS, hdl, "nmY")
nd = hd(p, HS, hdl, "ndom")
c6 = kdefcl0_use(p, HS, "Y", yy, ss, tt, ff, cl)
c10 = kdefnm_use(p, HS, "Y", tt, vv, yy, nmy, nd, sf)
c11 = p.st("eqtr4d", [c6, c10], "( %s -> %s = %s )" % (HS, IV("Y", VS("s", Z0, "T")), IV("Y", VTP)))
p.st("eleqtrd", [c2, c11], "( %s -> %s e. %s )" % (HS, VALz("s"), IV("Y", VTP)))
p.done()

# ---------------------------------------------------------------- kdefc
NJY = "( n e. _om /\\ j e. _om /\\ y e. KEx )"
ENT = "<. n , <. j , y >. >."
NEWC = "<. C , <. K , Y >. >."
GOAL1 = "( ( %s ` n ) ` s ) e. %s" % (TP, IV("y", VTP))
PT = "( ( T ` n ) ` s ) e. %s" % IV("y", VS("s", "f", "T"))
p = P("kdefc", "Constant entries of the extended environment hold in the extended model.")
G = [HD, NJY, "%s e. ( 1st ` %s )" % (ENT, EDEF), SF]
H3 = ctx(G)
e1x, e2x = exE12(p)
e0 = p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (EDEF, E1))
e1 = cget(p, G, 2)
e2 = p.st("eleqtrdi", [e1, e0], "( %s -> %s e. %s )" % (H3, ENT, E1))
e3 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. { %s } ) )" % (ENT, E1, ENT, ENT, NEWC))
e4 = p.st("sylib", [e2, e3], "( %s -> ( %s e. ( 1st ` E ) \\/ %s e. { %s } ) )" % (H3, ENT, ENT, NEWC))
# case A
GA = G + ["%s e. ( 1st ` E )" % ENT]
HA = ctx(GA)
hdl = cget(p, GA, 0)
njy = cget(p, GA, 1)
nn = p.st("simp1d", [njy], "( %s -> n e. _om )" % HA)
jj = p.st("simp2d", [njy], "( %s -> j e. _om )" % HA)
yy = p.st("simp3d", [njy], "( %s -> y e. KEx )" % HA)
sf = cget(p, GA, 3)
ss = p.st("simpld", [sf], "( %s -> s e. %s )" % (HA, D1))
ff = p.st("simprd", [sf], "( %s -> f e. %s )" % (HA, D2))
ea = cget(p, GA, 4)
vn = p.st("vex", [], "n e. _V")
ojy = p.st("opex", [], "<. j , y >. e. _V")
d1 = p.st("opeldm", [vn, ojy], "( %s e. ( 1st ` E ) -> n e. dom ( 1st ` E ) )" % ENT)
d2 = p.st("syl", [ea, d1], "( %s -> n e. dom ( 1st ` E ) )" % HA)
nd = hd(p, HA, hdl, "ndom")
d3 = p.st("nelne2", [], "( ( n e. dom ( 1st ` E ) /\\ %s ) -> n =/= C )" % NDOM)
d4 = p.st("syl2anc", [d2, nd, d3], "( %s -> n =/= C )" % HA)
d5 = p.st("ktpne", [], "( ( n e. _om /\\ n =/= C ) -> ( %s ` n ) = ( T ` n ) )" % TP)
d6 = p.st("syl2anc", [nn, d4, d5], "( %s -> ( %s ` n ) = ( T ` n ) )" % (HA, TP))
d7 = p.st("fveq1d", [d6], "( %s -> ( ( %s ` n ) ` s ) = ( ( T ` n ) ` s ) )" % (HA, TP))
km = hd(p, HA, hdl, "KMod")
m1 = p.st("kmodbr", [], "( T KMod E -> %s )" % MODT("T", "E"))
m2 = p.st("syl", [km, m1], "( %s -> %s )" % (HA, MODT("T", "E")))
m3 = p.st("simp2d", [m2], "( %s -> %s )" % (HA, MK1("T", "E")))
BODY1 = "( %s e. ( 1st ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT, D1, D2, PT)
m4 = rsp_chain(p, HA, m3, [("n", "_om", nn), ("j", "_om", jj), ("y", "KEx", yy)], BODY1)
m5 = p.st("mpd", [ea, m4], "( %s -> A. s e. %s A. f e. %s %s )" % (HA, D1, D2, PT))
m6 = rsp_chain(p, HA, m5, [("s", D1, ss), ("f", D2, ff)], PT)
sc = hd(p, HA, hdl, "Scp")
i1 = p.st("kscpi", [], "( E e. KScp -> %s )" % INV("E"))
i2 = p.st("syl", [sc, i1], "( %s -> %s )" % (HA, INV("E")))
i3 = p.st("simpld", [i2], "( %s -> %s )" % (HA, INV1("E")))
B1 = lambda P_, Q_, R_: "( <. %s , <. %s , %s >. >. e. ( 1st ` E ) -> %s )" % (P_, Q_, R_, NM("E", R_))
r1 = p.st("!cong", [], "( p = n -> ( %s <-> %s ) )" % (B1("p", "q", "r"), B1("n", "q", "r")))
r2 = p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (B1("n", "q", "r"), B1("n", "j", "r")))
r3 = p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (B1("n", "j", "r"), B1("n", "j", "y")))
i4 = p.st("rspc3v", [r1, r2, r3], "( %s -> ( %s -> %s ) )" % (NJY, INV1("E"), B1("n", "j", "y")))
i5 = p.st("sylc", [njy, i3, i4], "( %s -> %s )" % (HA, B1("n", "j", "y")))
i6 = p.st("mpd", [ea, i5], "( %s -> %s )" % (HA, NM("E", "y")))
tt = hdT(p, HA, hdl)
vv = hd(p, HA, hdl, "V")
n5 = kdefnm_use(p, HA, "y", tt, vv, yy, i6, nd, sf)
g1 = p.st("eqeltrd", [d7, m6], "( %s -> ( ( %s ` n ) ` s ) e. %s )" % (HA, TP, IV("y", VS("s", "f", "T"))))
labA = p.st("eleqtrrd", [g1, n5], "( %s -> %s )" % (HA, GOAL1))
# case B
GB = G + ["%s e. { %s }" % (ENT, NEWC)]
HB = ctx(GB)
hdl = cget(p, GB, 0)
sf = cget(p, GB, 3)
ss = p.st("simpld", [sf], "( %s -> s e. %s )" % (HB, D1))
eb = cget(p, GB, 4)
o1 = p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (ENT, NEWC, ENT, NEWC))
o2 = p.st("syl", [eb, o1], "( %s -> %s = %s )" % (HB, ENT, NEWC))
vn = p.st("vex", [], "n e. _V")
ojy = p.st("opex", [], "<. j , y >. e. _V")
o3 = p.st("opth", [vn, ojy], "( %s = %s <-> ( n = C /\\ <. j , y >. = <. K , Y >. ) )" % (ENT, NEWC))
o4 = p.st("sylib", [o2, o3], "( %s -> ( n = C /\\ <. j , y >. = <. K , Y >. ) )" % HB)
nC = p.st("simpld", [o4], "( %s -> n = C )" % HB)
jy = p.st("simprd", [o4], "( %s -> <. j , y >. = <. K , Y >. )" % HB)
vj = p.st("vex", [], "j e. _V")
vy = p.st("vex", [], "y e. _V")
o5 = p.st("opth", [vj, vy], "( <. j , y >. = <. K , Y >. <-> ( j = K /\\ y = Y ) )")
o6 = p.st("sylib", [jy, o5], "( %s -> ( j = K /\\ y = Y ) )" % HB)
yY = p.st("simprd", [o6], "( %s -> y = Y )" % HB)
q1 = p.st("fveq2d", [nC], "( %s -> ( %s ` n ) = ( %s ` C ) )" % (HB, TP, TP))
q2 = p.st("fveq1d", [q1], "( %s -> ( ( %s ` n ) ` s ) = ( ( %s ` C ) ` s ) )" % (HB, TP, TP))
cc = hd(p, HB, hdl, "C")
q3 = p.st("ktpcs", [], "( ( C e. _om /\\ s e. %s ) -> ( ( %s ` C ) ` s ) = %s )" % (D1, TP, VALz("s")))
q4 = p.st("syl2anc", [cc, ss, q3], "( %s -> ( ( %s ` C ) ` s ) = %s )" % (HB, TP, VALz("s")))
q5 = p.st("eqtrd", [q2, q4], "( %s -> ( ( %s ` n ) ` s ) = %s )" % (HB, TP, VALz("s")))
hs = p.st("jca", [hdl, sf], "( %s -> ( %s /\\ %s ) )" % (HB, HD, SF))
q6 = p.st("kdefty", [], "( ( %s /\\ %s ) -> %s e. %s )" % (HD, SF, VALz("s"), IV("Y", VTP)))
q7 = p.st("syl", [hs, q6], "( %s -> %s e. %s )" % (HB, VALz("s"), IV("Y", VTP)))
q8 = p.st("eqeltrd", [q5, q7], "( %s -> ( ( %s ` n ) ` s ) e. %s )" % (HB, TP, IV("Y", VTP)))
q9 = p.st("fveq2d", [yY], "( %s -> ( KI ` y ) = ( KI ` Y ) )" % HB)
q10 = p.st("fveq1d", [q9], "( %s -> %s = %s )" % (HB, IV("y", VTP), IV("Y", VTP)))
labB = p.st("eleqtrrd", [q8, q10], "( %s -> %s )" % (HB, GOAL1))
e5 = p.st("mpjaodan", [labA, labB, e4], "( %s -> %s )" % (H3, GOAL1))
e6 = p.st("ralrimivva", [e5], "( %s -> A. s e. %s A. f e. %s %s )" % (ctx(G[:3]), D1, D2, GOAL1))
e7 = p.st("ex", [e6], "( %s -> ( %s e. ( 1st ` %s ) -> A. s e. %s A. f e. %s %s ) )" % (ctx(G[:2]), ENT, EDEF, D1, D2, GOAL1))
p.st("ralrimivvva", [e7], "( %s -> %s )" % (HD, MK1(TP, EDEF)))
p.done()

# ---------------------------------------------------------------- kdefd
ENT2 = "<. j , <. v , <. d , y >. >. >."
NEWD = "<. K , <. %s , <. V , Y >. >. >." % CID()
VDY = "( v e. KEx /\\ d e. KEx /\\ y e. KEx )"
GOAL2 = MK2body(TP)
p = P("kdefd", "Definitional equalities of the extended environment hold in the extended model.", ["kdefd.1 |- C e. _V"])
G = [HD, "j e. _om", VDY, "%s e. ( 2nd ` %s )" % (ENT2, EDEF), SF]
H4 = ctx(G)
e1x, e2x = exE12(p)
e0 = p.st("op2nd", [e1x, e2x], "( 2nd ` %s ) = %s" % (EDEF, E2))
e1 = cget(p, G, 3)
e2 = p.st("eleqtrdi", [e1, e0], "( %s -> %s e. %s )" % (H4, ENT2, E2))
e3 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. { %s } ) )" % (ENT2, E2, ENT2, ENT2, NEWD))
e4 = p.st("sylib", [e2, e3], "( %s -> ( %s e. ( 2nd ` E ) \\/ %s e. { %s } ) )" % (H4, ENT2, ENT2, NEWD))
# case A
GA = G + ["%s e. ( 2nd ` E )" % ENT2]
HA = ctx(GA)
hdl = cget(p, GA, 0)
jj = cget(p, GA, 1)
vdy = cget(p, GA, 2)
vv1 = p.st("simp1d", [vdy], "( %s -> v e. KEx )" % HA)
dd = p.st("simp2d", [vdy], "( %s -> d e. KEx )" % HA)
yy = p.st("simp3d", [vdy], "( %s -> y e. KEx )" % HA)
sf = cget(p, GA, 4)
ss = p.st("simpld", [sf], "( %s -> s e. %s )" % (HA, D1))
ff = p.st("simprd", [sf], "( %s -> f e. %s )" % (HA, D2))
ea = cget(p, GA, 5)
km = hd(p, HA, hdl, "KMod")
m1 = p.st("kmodbr", [], "( T KMod E -> %s )" % MODT("T", "E"))
m2 = p.st("syl", [km, m1], "( %s -> %s )" % (HA, MODT("T", "E")))
m3 = p.st("simp3d", [m2], "( %s -> %s )" % (HA, MK2("T", "E")))
BODY2 = "( %s e. ( 2nd ` E ) -> A. s e. %s A. f e. %s %s )" % (ENT2, D1, D2, MK2body("T"))
m4 = rsp_chain(p, HA, m3, [("j", "_om", jj), ("v", "KEx", vv1), ("d", "KEx", dd), ("y", "KEx", yy)], BODY2)
m5 = p.st("mpd", [ea, m4], "( %s -> A. s e. %s A. f e. %s %s )" % (HA, D1, D2, MK2body("T")))
m6 = rsp_chain(p, HA, m5, [("s", D1, ss), ("f", D2, ff)], MK2body("T"))
VT_ = VS("s", "f", "T")
eqT = p.st("simpld", [m6], "( %s -> %s = %s )" % (HA, IV("v", VT_), IV("d", VT_)))
memT = p.st("simprd", [m6], "( %s -> %s e. %s )" % (HA, IV("v", VT_), IV("y", VT_)))
sc = hd(p, HA, hdl, "Scp")
i1 = p.st("kscpi", [], "( E e. KScp -> %s )" % INV("E"))
i2 = p.st("syl", [sc, i1], "( %s -> %s )" % (HA, INV("E")))
i3 = p.st("simprd", [i2], "( %s -> %s )" % (HA, INV2("E")))
B2 = lambda Q_, A_, B_, R_: "( <. %s , <. %s , <. %s , %s >. >. >. e. ( 2nd ` E ) -> ( %s /\\ %s /\\ %s ) )" % (Q_, A_, B_, R_, NM("E", A_), NM("E", B_), NM("E", R_))
r1 = p.st("!cong", [], "( q = j -> ( %s <-> %s ) )" % (B2("q", "a", "b", "r"), B2("j", "a", "b", "r")))
r2 = p.st("!cong", [], "( a = v -> ( %s <-> %s ) )" % (B2("j", "a", "b", "r"), B2("j", "v", "b", "r")))
r3 = p.st("!cong", [], "( b = d -> ( %s <-> %s ) )" % (B2("j", "v", "b", "r"), B2("j", "v", "d", "r")))
r4 = p.st("!cong", [], "( r = y -> ( %s <-> %s ) )" % (B2("j", "v", "d", "r"), B2("j", "v", "d", "y")))
JV = "( ( j e. _om /\\ v e. KEx ) /\\ ( d e. KEx /\\ y e. KEx ) )"
i4 = p.st("rspc4v", [r1, r2, r3, r4], "( %s -> ( %s -> %s ) )" % (JV, INV2("E"), B2("j", "v", "d", "y")))
w1 = p.st("jca", [jj, vv1], "( %s -> ( j e. _om /\\ v e. KEx ) )" % HA)
w2 = p.st("jca", [dd, yy], "( %s -> ( d e. KEx /\\ y e. KEx ) )" % HA)
w3 = p.st("jca", [w1, w2], "( %s -> %s )" % (HA, JV))
i5 = p.st("sylc", [w3, i3, i4], "( %s -> %s )" % (HA, B2("j", "v", "d", "y")))
i6 = p.st("mpd", [ea, i5], "( %s -> ( %s /\\ %s /\\ %s ) )" % (HA, NM("E", "v"), NM("E", "d"), NM("E", "y")))
nv = p.st("simp1d", [i6], "( %s -> %s )" % (HA, NM("E", "v")))
ndd = p.st("simp2d", [i6], "( %s -> %s )" % (HA, NM("E", "d")))
ny = p.st("simp3d", [i6], "( %s -> %s )" % (HA, NM("E", "y")))
tt = hdT(p, HA, hdl)
vV = hd(p, HA, hdl, "V")
nd = hd(p, HA, hdl, "ndom")
kv = kdefnm_use(p, HA, "v", tt, vV, vv1, nv, nd, sf)
kd = kdefnm_use(p, HA, "d", tt, vV, dd, ndd, nd, sf)
ky = kdefnm_use(p, HA, "y", tt, vV, yy, ny, nd, sf)
f1 = p.st("3eqtr4d", [eqT, kv, kd], "( %s -> %s = %s )" % (HA, IV("v", VTP), IV("d", VTP)))
f2 = p.st("eqeltrd", [kv, memT], "( %s -> %s e. %s )" % (HA, IV("v", VTP), IV("y", VT_)))
f3 = p.st("eleqtrrd", [f2, ky], "( %s -> %s e. %s )" % (HA, IV("v", VTP), IV("y", VTP)))
labA = p.st("jca", [f1, f3], "( %s -> %s )" % (HA, GOAL2))
# case B
GB = G + ["%s e. { %s }" % (ENT2, NEWD)]
HB = ctx(GB)
hdl = cget(p, GB, 0)
sf = cget(p, GB, 4)
ss = p.st("simpld", [sf], "( %s -> s e. %s )" % (HB, D1))
ff = p.st("simprd", [sf], "( %s -> f e. %s )" % (HB, D2))
eb = cget(p, GB, 5)
o1 = p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (ENT2, NEWD, ENT2, NEWD))
o2 = p.st("syl", [eb, o1], "( %s -> %s = %s )" % (HB, ENT2, NEWD))
vj = p.st("vex", [], "j e. _V")
ovdy = p.st("opex", [], "<. v , <. d , y >. >. e. _V")
o3 = p.st("opth", [vj, ovdy], "( %s = %s <-> ( j = K /\\ <. v , <. d , y >. >. = <. %s , <. V , Y >. >. ) )" % (ENT2, NEWD, CID()))
o4 = p.st("sylib", [o2, o3], "( %s -> ( j = K /\\ <. v , <. d , y >. >. = <. %s , <. V , Y >. >. ) )" % (HB, CID()))
o5 = p.st("simprd", [o4], "( %s -> <. v , <. d , y >. >. = <. %s , <. V , Y >. >. )" % (HB, CID()))
vv_ = p.st("vex", [], "v e. _V")
ody = p.st("opex", [], "<. d , y >. e. _V")
o6 = p.st("opth", [vv_, ody], "( <. v , <. d , y >. >. = <. %s , <. V , Y >. >. <-> ( v = %s /\\ <. d , y >. = <. V , Y >. ) )" % (CID(), CID()))
o7 = p.st("sylib", [o5, o6], "( %s -> ( v = %s /\\ <. d , y >. = <. V , Y >. ) )" % (HB, CID()))
vC = p.st("simpld", [o7], "( %s -> v = %s )" % (HB, CID()))
o8 = p.st("simprd", [o7], "( %s -> <. d , y >. = <. V , Y >. )" % HB)
vd = p.st("vex", [], "d e. _V")
vy = p.st("vex", [], "y e. _V")
o9 = p.st("opth", [vd, vy], "( <. d , y >. = <. V , Y >. <-> ( d = V /\\ y = Y ) )")
o10 = p.st("sylib", [o8, o9], "( %s -> ( d = V /\\ y = Y ) )" % HB)
dV = p.st("simpld", [o10], "( %s -> d = V )" % HB)
yY = p.st("simprd", [o10], "( %s -> y = Y )" % HB)
w1 = p.st("fveq2d", [vC], "( %s -> ( KI ` v ) = ( KI ` %s ) )" % (HB, CID()))
w2 = p.st("fveq1d", [w1], "( %s -> %s = %s )" % (HB, IV("v", VTP), IV(CID(), VTP)))
tt = hdT(p, HB, hdl)
vV = hd(p, HB, hdl, "V")
tc1 = p.st("ktpcl", [], "( ( T e. %s /\\ V e. KEx ) -> %s e. %s )" % (D3, TP, D3))
tc2 = p.st("syl2anc", [tt, vV, tc1], "( %s -> %s e. %s )" % (HB, TP, D3))
w3 = p.st("3jca", [ss, ff, tc2], "( %s -> ( s e. %s /\\ f e. %s /\\ %s e. %s ) )" % (HB, D1, D2, TP, D3))
LVS = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % ID
idx0 = p.st("omex", [], "_om e. _V")
idx = p.st("mptex", [idx0], "%s e. _V" % ID)
w4 = p.st("kict", ["kdefd.1", idx], "( ( s e. %s /\\ f e. %s /\\ %s e. %s ) -> %s = ( ( %s ` C ) ` %s ) )" % (D1, D2, TP, D3, IV(CID(), VTP), TP, LVS))
w5 = p.st("syl", [w3, w4], "( %s -> %s = ( ( %s ` C ) ` %s ) )" % (HB, IV(CID(), VTP), TP, LVS))
HN = "( %s /\\ n e. _om )" % HB
x1 = p.st("simpr", [], "( %s -> n e. _om )" % HN)
x2a = p.st("!cong", [], "( i = n -> <. 4o , i >. = <. 4o , n >. )")
x2b = p.st("eqid", [], "%s = %s" % (ID, ID))
x2c = p.st("opex", [], "<. 4o , n >. e. _V")
x2 = p.st("fvmpt", [x2a, x2b, x2c], "( n e. _om -> ( %s ` n ) = <. 4o , n >. )" % ID)
x3 = p.st("syl", [x1, x2], "( %s -> ( %s ` n ) = <. 4o , n >. )" % (HN, ID))
x4 = p.st("fveq2d", [x3], "( %s -> ( KEv ` ( %s ` n ) ) = ( KEv ` <. 4o , n >. ) )" % (HN, ID))
x5 = p.st("fveq1d", [x4], "( %s -> ( ( KEv ` ( %s ` n ) ) ` s ) = ( ( KEv ` <. 4o , n >. ) ` s ) )" % (HN, ID))
vn = p.st("vex", [], "n e. _V")
x6 = p.st("kevpv", [vn], "( s e. %s -> ( ( KEv ` <. 4o , n >. ) ` s ) = ( s ` n ) )" % D1)
x7 = p.st("adantr", [ss], "( %s -> s e. %s )" % (HN, D1))
x8 = p.st("syl", [x7, x6], "( %s -> ( ( KEv ` <. 4o , n >. ) ` s ) = ( s ` n ) )" % HN)
x9 = p.st("eqtrd", [x5, x8], "( %s -> ( ( KEv ` ( %s ` n ) ) ` s ) = ( s ` n ) )" % (HN, ID))
x10 = p.st("mpteq2dva", [x9], "( %s -> %s = ( n e. _om |-> ( s ` n ) ) )" % (HB, LVS))
x11 = p.st("elmapi", [], "( s e. %s -> s : _om --> _om )" % D1)
x12 = p.st("syl", [ss, x11], "( %s -> s : _om --> _om )" % HB)
x13 = p.st("feqmptd", [x12], "( %s -> s = ( n e. _om |-> ( s ` n ) ) )" % HB)
x14 = p.st("eqtr4d", [x10, x13], "( %s -> %s = s )" % (HB, LVS))
w6 = p.st("fveq2d", [x14], "( %s -> ( ( %s ` C ) ` %s ) = ( ( %s ` C ) ` s ) )" % (HB, TP, LVS, TP))
cc = hd(p, HB, hdl, "C")
w7a = p.st("ktpcs", [], "( ( C e. _om /\\ s e. %s ) -> ( ( %s ` C ) ` s ) = %s )" % (D1, TP, VALz("s")))
w7 = p.st("syl2anc", [cc, ss, w7a], "( %s -> ( ( %s ` C ) ` s ) = %s )" % (HB, TP, VALz("s")))
w8a = p.st("3eqtrd", [w2, w5, w6], "( %s -> %s = ( ( %s ` C ) ` s ) )" % (HB, IV("v", VTP), TP))
w8 = p.st("eqtrd", [w8a, w7], "( %s -> %s = %s )" % (HB, IV("v", VTP), VALz("s")))
u1 = p.st("fveq2d", [dV], "( %s -> ( KI ` d ) = ( KI ` V ) )" % HB)
u2 = p.st("fveq1d", [u1], "( %s -> %s = %s )" % (HB, IV("d", VTP), IV("V", VTP)))
nmv = hd(p, HB, hdl, "nmV")
nd = hd(p, HB, hdl, "ndom")
u3 = kdefnm_use(p, HB, "V", tt, vV, vV, nmv, nd, sf)
clv = hd(p, HB, hdl, "clV")
u4 = kdefcl0_use(p, HB, "V", vV, ss, tt, ff, clv)
u5a = p.st("eqtrd", [u2, u3], "( %s -> %s = %s )" % (HB, IV("d", VTP), IV("V", VS("s", "f", "T"))))
u5 = p.st("eqtr4d", [u5a, u4], "( %s -> %s = %s )" % (HB, IV("d", VTP), VALz("s")))
f1 = p.st("eqtr4d", [w8, u5], "( %s -> %s = %s )" % (HB, IV("v", VTP), IV("d", VTP)))
hs = p.st("jca", [hdl, sf], "( %s -> ( %s /\\ %s ) )" % (HB, HD, SF))
q6 = p.st("kdefty", [], "( ( %s /\\ %s ) -> %s e. %s )" % (HD, SF, VALz("s"), IV("Y", VTP)))
q7 = p.st("syl", [hs, q6], "( %s -> %s e. %s )" % (HB, VALz("s"), IV("Y", VTP)))
q8 = p.st("eqeltrd", [w8, q7], "( %s -> %s e. %s )" % (HB, IV("v", VTP), IV("Y", VTP)))
q9 = p.st("fveq2d", [yY], "( %s -> ( KI ` y ) = ( KI ` Y ) )" % HB)
q10 = p.st("fveq1d", [q9], "( %s -> %s = %s )" % (HB, IV("y", VTP), IV("Y", VTP)))
f3 = p.st("eleqtrrd", [q8, q10], "( %s -> %s e. %s )" % (HB, IV("v", VTP), IV("y", VTP)))
labB = p.st("jca", [f1, f3], "( %s -> %s )" % (HB, GOAL2))
e5 = p.st("mpjaodan", [labA, labB, e4], "( %s -> %s )" % (H4, GOAL2))
e6 = p.st("ralrimivva", [e5], "( %s -> A. s e. %s A. f e. %s %s )" % (ctx(G[:4]), D1, D2, GOAL2))
e7 = p.st("ex", [e6], "( %s -> ( %s e. ( 2nd ` %s ) -> A. s e. %s A. f e. %s %s ) )" % (ctx(G[:3]), ENT2, EDEF, D1, D2, GOAL2))
INNER = "A. v e. KEx A. d e. KEx A. y e. KEx ( %s e. ( 2nd ` %s ) -> A. s e. %s A. f e. %s %s )" % (ENT2, EDEF, D1, D2, GOAL2)
e8 = p.st("ralrimivvva", [e7], "( ( %s /\\ j e. _om ) -> %s )" % (HD, INNER))
p.st("ralrimiva", [e8], "( %s -> %s )" % (HD, MK2(TP, EDEF)))
p.done()

# ---------------------------------------------------------------- kdefmod
p = P("kdefmod", "Extending a model along a definition: if T is a model of E and the value V has type Y in E , then T updated at the fresh name C by the value of V is a model of E extended by the constant C : Y and the definitional equality ` C = V ` .", ["kdefmod.1 |- C e. _V"])
h0 = p.st("id", [], "( %s -> %s )" % (HD, HD))
tt = hdT(p, HD, h0)
vV = hd(p, HD, h0, "V")
a1 = p.st("ktpcl", [], "( ( T e. %s /\\ V e. KEx ) -> %s e. %s )" % (D3, TP, D3))
a2 = p.st("syl2anc", [tt, vV, a1], "( %s -> %s e. %s )" % (HD, TP, D3))
a3 = p.st("kdefc", [], "( %s -> %s )" % (HD, MK1(TP, EDEF)))
a4 = p.st("kdefd", ["kdefmod.1"], "( %s -> %s )" % (HD, MK2(TP, EDEF)))
a5 = p.st("3jca", [a2, a3, a4], "( %s -> %s )" % (HD, MODT(TP, EDEF)))
a6 = p.st("opex", [], "%s e. _V" % EDEF)
a7 = p.st("a1i", [a6], "( %s -> %s e. _V )" % (HD, EDEF))
a8 = p.st("kmodi", [], "( ( %s e. _V /\\ %s ) -> %s KMod %s )" % (EDEF, MODT(TP, EDEF), TP, EDEF))
p.st("syl2anc", [a7, a5, a8], "( %s -> %s KMod %s )" % (HD, TP, EDEF))
p.done()

# ======================================================================
# part 3: scopedness, opaque declarations, the environments KEnv
# ---------------------------------------------------------------- knmmono
p = P("knmmono", "Declaring more constants keeps an expression in scope.")
H0 = "dom ( 1st ` E ) C_ dom ( 1st ` F )"
KN = "( ( KNm ` X ) ` h ) = 1o"
Hh = "( ( %s /\\ h e. ~P _om ) /\\ ( h C_ dom ( 1st ` E ) /\\ %s ) )" % (H0, KN)
a1 = p.st("simprl", [], "( %s -> h C_ dom ( 1st ` E ) )" % Hh)
a2 = p.st("simpll", [], "( %s -> %s )" % (Hh, H0))
a3 = p.st("sstrd", [a1, a2], "( %s -> h C_ dom ( 1st ` F ) )" % Hh)
a4 = p.st("simprr", [], "( %s -> %s )" % (Hh, KN))
a5 = p.st("jca", [a3, a4], "( %s -> ( h C_ dom ( 1st ` F ) /\\ %s ) )" % (Hh, KN))
a6 = p.st("ex", [a5], "( ( %s /\\ h e. ~P _om ) -> ( ( h C_ dom ( 1st ` E ) /\\ %s ) -> ( h C_ dom ( 1st ` F ) /\\ %s ) ) )" % (H0, KN, KN))
a7 = p.st("reximdva", [a6], "( %s -> ( %s -> %s ) )" % (H0, NM("E", "X"), NM("F", "X")))
p.st("imp", [a7], "( ( %s /\\ %s ) -> %s )" % (H0, NM("E", "X"), NM("F", "X")))
p.done()


def first_sub(p, EX):
    """|- dom ( 1st ` E ) C_ dom ( 1st ` EX ) where ( 1st ` EX ) = E1"""
    e1x, e2x = exE12(p)
    if EX == EDEF:
        b2 = p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (EDEF, E1))
    else:
        f2 = p.st("fvex", [], "( 2nd ` E ) e. _V")
        b2 = p.st("op1st", [e1x, f2], "( 1st ` %s ) = %s" % (EX, E1))
    b1 = p.st("ssun1", [], "( 1st ` E ) C_ %s" % E1)
    b3 = p.st("sseqtrri", [b1, b2], "( 1st ` E ) C_ ( 1st ` %s )" % EX)
    b4 = p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> dom ( 1st ` E ) C_ dom ( 1st ` %s ) )" % (EX, EX))
    return p.st("ax-mp", [b3, b4], "dom ( 1st ` E ) C_ dom ( 1st ` %s )" % EX)


p = P("knmdef", "An expression in scope in E is in scope after a declaration.")
b4 = first_sub(p, EDEF)
b5 = p.st("knmmono", [], "( ( dom ( 1st ` E ) C_ dom ( 1st ` %s ) /\\ %s ) -> %s )" % (EDEF, NM("E", "X"), NM(EDEF, "X")))
p.st("mpan", [b4, b5], "( %s -> %s )" % (NM("E", "X"), NM(EDEF, "X")))
p.done()

# ---------------------------------------------------------------- knmcid
p = P("knmcid", "The newly defined constant, at its own level parameters, is in scope.", ["knmcid.1 |- C e. _V"])
c1 = p.st("snssi", [], "( C e. _om -> { C } C_ _om )")
c2 = p.st("snex", [], "{ C } e. _V")
c3 = p.st("elpw", [c2], "( { C } e. ~P _om <-> { C } C_ _om )")
c4 = p.st("sylibr", [c1, c3], "( C e. _om -> { C } e. ~P _om )")
c5a = p.st("opex", [], "%s e. _V" % NEWC)
c5 = p.st("snid", [c5a], "%s e. { %s }" % (NEWC, NEWC))
c6 = p.st("ssun2", [], "{ %s } C_ %s" % (NEWC, E1))
c7 = p.st("sselii", [c6, c5], "%s e. %s" % (NEWC, E1))
e1x, e2x = exE12(p)
c8 = p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (EDEF, E1))
c9 = p.st("eleqtrri", [c7, c8], "%s e. ( 1st ` %s )" % (NEWC, EDEF))
oky = p.st("opex", [], "<. K , Y >. e. _V")
c10a = p.st("opeldm", ["knmcid.1", oky], "( %s e. ( 1st ` %s ) -> C e. dom ( 1st ` %s ) )" % (NEWC, EDEF, EDEF))
c10 = p.st("ax-mp", [c9, c10a], "C e. dom ( 1st ` %s )" % EDEF)
c11a = p.st("snssi", [], "( C e. dom ( 1st ` %s ) -> { C } C_ dom ( 1st ` %s ) )" % (EDEF, EDEF))
c11 = p.st("ax-mp", [c10, c11a], "{ C } C_ dom ( 1st ` %s )" % EDEF)
c11b = p.st("a1i", [c11], "( C e. _om -> { C } C_ dom ( 1st ` %s ) )" % EDEF)
idx0 = p.st("omex", [], "_om e. _V")
idx = p.st("mptex", [idx0], "%s e. _V" % ID)
c12 = p.st("knmcv", ["knmcid.1", idx], "( { C } e. ~P _om -> ( ( KNm ` %s ) ` { C } ) = if ( C e. { C } , 1o , (/) ) )" % CID())
c13 = p.st("snid", ["knmcid.1"], "C e. { C }")
c14 = p.st("iftrue", [], "( C e. { C } -> if ( C e. { C } , 1o , (/) ) = 1o )")
c15 = p.st("ax-mp", [c13, c14], "if ( C e. { C } , 1o , (/) ) = 1o")
c16a = p.st("syl", [c4, c12], "( C e. _om -> ( ( KNm ` %s ) ` { C } ) = if ( C e. { C } , 1o , (/) ) )" % CID())
c16 = p.st("eqtrdi", [c16a, c15], "( C e. _om -> ( ( KNm ` %s ) ` { C } ) = 1o )" % CID())
c17 = p.st("jca", [c11b, c16], "( C e. _om -> ( { C } C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` { C } ) = 1o ) )" % (EDEF, CID()))
c18a = p.st("!cong", [], "( h = { C } -> ( ( h C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` h ) = 1o ) <-> ( { C } C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` { C } ) = 1o ) ) )" % (EDEF, CID(), EDEF, CID()))
c18 = p.st("rspcev", [c18a], "( ( { C } e. ~P _om /\\ ( { C } C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` { C } ) = 1o ) ) -> %s )" % (EDEF, CID(), NM(EDEF, CID())))
p.st("syl2anc", [c4, c17, c18], "( C e. _om -> %s )" % NM(EDEF, CID()))
p.done()

# ---------------------------------------------------------------- kdefscp
HSt = Cj(Cj("E e. KScp", "C e. _om"), Cj(NM("E", "Y"), NM("E", "V")))
HSs = str(HSt)
p = P("kdefscp", "A definition whose type and value are in scope keeps the environment scoped.", ["kdefscp.1 |- C e. _V"])
# first conjunct
PQR = "( p e. _om /\\ q e. _om /\\ r e. KEx )"
ENTp = "<. p , <. q , r >. >."
G = [HSs, PQR, "%s e. ( 1st ` %s )" % (ENTp, EDEF)]
H2 = ctx(G)
e1x, e2x = exE12(p)
e0 = p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (EDEF, E1))
e1 = cget(p, G, 2)
e2 = p.st("eleqtrdi", [e1, e0], "( %s -> %s e. %s )" % (H2, ENTp, E1))
e3 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. { %s } ) )" % (ENTp, E1, ENTp, ENTp, NEWC))
e4 = p.st("sylib", [e2, e3], "( %s -> ( %s e. ( 1st ` E ) \\/ %s e. { %s } ) )" % (H2, ENTp, ENTp, NEWC))
GA = G + ["%s e. ( 1st ` E )" % ENTp]
HA = ctx(GA)
h0 = cget(p, GA, 0)
pqr = cget(p, GA, 1)
pp = p.st("simp1d", [pqr], "( %s -> p e. _om )" % HA)
qq = p.st("simp2d", [pqr], "( %s -> q e. _om )" % HA)
rr = p.st("simp3d", [pqr], "( %s -> r e. KEx )" % HA)
sc = proj(p, HA, h0, HSt, (0, 0))
i1 = p.st("kscpi", [], "( E e. KScp -> %s )" % INV("E"))
i2 = p.st("syl", [sc, i1], "( %s -> %s )" % (HA, INV("E")))
i3 = p.st("simpld", [i2], "( %s -> %s )" % (HA, INV1("E")))
i4 = rsp_chain(p, HA, i3, [("p", "_om", pp), ("q", "_om", qq), ("r", "KEx", rr)], "( %s e. ( 1st ` E ) -> %s )" % (ENTp, NM("E", "r")))
ea = cget(p, GA, 3)
i5 = p.st("mpd", [ea, i4], "( %s -> %s )" % (HA, NM("E", "r")))
i6 = p.st("knmdef", [], "( %s -> %s )" % (NM("E", "r"), NM(EDEF, "r")))
labA = p.st("syl", [i5, i6], "( %s -> %s )" % (HA, NM(EDEF, "r")))
GB = G + ["%s e. { %s }" % (ENTp, NEWC)]
HB = ctx(GB)
h0 = cget(p, GB, 0)
eb = cget(p, GB, 3)
o1 = p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (ENTp, NEWC, ENTp, NEWC))
o2 = p.st("syl", [eb, o1], "( %s -> %s = %s )" % (HB, ENTp, NEWC))
vp = p.st("vex", [], "p e. _V")
oqr = p.st("opex", [], "<. q , r >. e. _V")
o3 = p.st("opth", [vp, oqr], "( %s = %s <-> ( p = C /\\ <. q , r >. = <. K , Y >. ) )" % (ENTp, NEWC))
o4 = p.st("sylib", [o2, o3], "( %s -> ( p = C /\\ <. q , r >. = <. K , Y >. ) )" % HB)
o5 = p.st("simprd", [o4], "( %s -> <. q , r >. = <. K , Y >. )" % HB)
vq = p.st("vex", [], "q e. _V")
vr = p.st("vex", [], "r e. _V")
o6 = p.st("opth", [vq, vr], "( <. q , r >. = <. K , Y >. <-> ( q = K /\\ r = Y ) )")
o7 = p.st("sylib", [o5, o6], "( %s -> ( q = K /\\ r = Y ) )" % HB)
rY = p.st("simprd", [o7], "( %s -> r = Y )" % HB)
ny = proj(p, HB, h0, HSt, (1, 0))
n1 = p.st("knmdef", [], "( %s -> %s )" % (NM("E", "Y"), NM(EDEF, "Y")))
n2 = p.st("syl", [ny, n1], "( %s -> %s )" % (HB, NM(EDEF, "Y")))
n3 = p.st("!cong", [], "( r = Y -> ( %s <-> %s ) )" % (NM(EDEF, "r"), NM(EDEF, "Y")))
n4 = p.st("syl", [rY, n3], "( %s -> ( %s <-> %s ) )" % (HB, NM(EDEF, "r"), NM(EDEF, "Y")))
labB = p.st("mpbird", [n2, n4], "( %s -> %s )" % (HB, NM(EDEF, "r")))
e5 = p.st("mpjaodan", [labA, labB, e4], "( %s -> %s )" % (H2, NM(EDEF, "r")))
e6 = p.st("ex", [e5], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (ctx(G[:2]), ENTp, EDEF, NM(EDEF, "r")))
part1 = p.st("ralrimivvva", [e6], "( %s -> %s )" % (HSs, INV1(EDEF)))
# second conjunct
ABR = "( a e. KEx /\\ b e. KEx /\\ r e. KEx )"
ENTq = "<. q , <. a , <. b , r >. >. >."
G = [HSs, "q e. _om", ABR, "%s e. ( 2nd ` %s )" % (ENTq, EDEF)]
H3 = ctx(G)
NM3 = lambda E_: "( %s /\\ %s /\\ %s )" % (NM(E_, "a"), NM(E_, "b"), NM(E_, "r"))
e0 = p.st("op2nd", [e1x, e2x], "( 2nd ` %s ) = %s" % (EDEF, E2))
e1 = cget(p, G, 3)
e2 = p.st("eleqtrdi", [e1, e0], "( %s -> %s e. %s )" % (H3, ENTq, E2))
e3 = p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. { %s } ) )" % (ENTq, E2, ENTq, ENTq, NEWD))
e4 = p.st("sylib", [e2, e3], "( %s -> ( %s e. ( 2nd ` E ) \\/ %s e. { %s } ) )" % (H3, ENTq, ENTq, NEWD))
GA = G + ["%s e. ( 2nd ` E )" % ENTq]
HA = ctx(GA)
h0 = cget(p, GA, 0)
qq = cget(p, GA, 1)
abr = cget(p, GA, 2)
aa = p.st("simp1d", [abr], "( %s -> a e. KEx )" % HA)
bb = p.st("simp2d", [abr], "( %s -> b e. KEx )" % HA)
rr = p.st("simp3d", [abr], "( %s -> r e. KEx )" % HA)
sc = proj(p, HA, h0, HSt, (0, 0))
i1 = p.st("kscpi", [], "( E e. KScp -> %s )" % INV("E"))
i2 = p.st("syl", [sc, i1], "( %s -> %s )" % (HA, INV("E")))
i3 = p.st("simprd", [i2], "( %s -> %s )" % (HA, INV2("E")))
i4 = rsp_chain(p, HA, i3, [("q", "_om", qq), ("a", "KEx", aa), ("b", "KEx", bb), ("r", "KEx", rr)], "( %s e. ( 2nd ` E ) -> %s )" % (ENTq, NM3("E")))
ea = cget(p, GA, 4)
i5 = p.st("mpd", [ea, i4], "( %s -> %s )" % (HA, NM3("E")))
outs = []
for k, x in enumerate("abr"):
    t = p.st(("simp1d", "simp2d", "simp3d")[k], [i5], "( %s -> %s )" % (HA, NM("E", x)))
    u = p.st("knmdef", [], "( %s -> %s )" % (NM("E", x), NM(EDEF, x)))
    outs.append(p.st("syl", [t, u], "( %s -> %s )" % (HA, NM(EDEF, x))))
labA = p.st("3jca", outs, "( %s -> %s )" % (HA, NM3(EDEF)))
GB = G + ["%s e. { %s }" % (ENTq, NEWD)]
HB = ctx(GB)
h0 = cget(p, GB, 0)
eb = cget(p, GB, 4)
o1 = p.st("elsni", [], "( %s e. { %s } -> %s = %s )" % (ENTq, NEWD, ENTq, NEWD))
o2 = p.st("syl", [eb, o1], "( %s -> %s = %s )" % (HB, ENTq, NEWD))
vq = p.st("vex", [], "q e. _V")
oabr = p.st("opex", [], "<. a , <. b , r >. >. e. _V")
o3 = p.st("opth", [vq, oabr], "( %s = %s <-> ( q = K /\\ <. a , <. b , r >. >. = <. %s , <. V , Y >. >. ) )" % (ENTq, NEWD, CID()))
o4 = p.st("sylib", [o2, o3], "( %s -> ( q = K /\\ <. a , <. b , r >. >. = <. %s , <. V , Y >. >. ) )" % (HB, CID()))
o5 = p.st("simprd", [o4], "( %s -> <. a , <. b , r >. >. = <. %s , <. V , Y >. >. )" % (HB, CID()))
va = p.st("vex", [], "a e. _V")
obr = p.st("opex", [], "<. b , r >. e. _V")
o6 = p.st("opth", [va, obr], "( <. a , <. b , r >. >. = <. %s , <. V , Y >. >. <-> ( a = %s /\\ <. b , r >. = <. V , Y >. ) )" % (CID(), CID()))
o7 = p.st("sylib", [o5, o6], "( %s -> ( a = %s /\\ <. b , r >. = <. V , Y >. ) )" % (HB, CID()))
aC = p.st("simpld", [o7], "( %s -> a = %s )" % (HB, CID()))
o8 = p.st("simprd", [o7], "( %s -> <. b , r >. = <. V , Y >. )" % HB)
vb = p.st("vex", [], "b e. _V")
vr = p.st("vex", [], "r e. _V")
o9 = p.st("opth", [vb, vr], "( <. b , r >. = <. V , Y >. <-> ( b = V /\\ r = Y ) )")
o10 = p.st("sylib", [o8, o9], "( %s -> ( b = V /\\ r = Y ) )" % HB)
bV = p.st("simpld", [o10], "( %s -> b = V )" % HB)
rY = p.st("simprd", [o10], "( %s -> r = Y )" % HB)
cc = proj(p, HB, h0, HSt, (0, 1))
k1 = p.st("knmcid", ["kdefscp.1"], "( C e. _om -> %s )" % NM(EDEF, CID()))
k2 = p.st("syl", [cc, k1], "( %s -> %s )" % (HB, NM(EDEF, CID())))
k3 = p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (CID(), NM(EDEF, "a"), NM(EDEF, CID())))
k4 = p.st("syl", [aC, k3], "( %s -> ( %s <-> %s ) )" % (HB, NM(EDEF, "a"), NM(EDEF, CID())))
na = p.st("mpbird", [k2, k4], "( %s -> %s )" % (HB, NM(EDEF, "a")))
res = [na]
for (var, X, path, eqlab) in [("b", "V", (1, 1), bV), ("r", "Y", (1, 0), rY)]:
    t = proj(p, HB, h0, HSt, path)
    u = p.st("knmdef", [], "( %s -> %s )" % (NM("E", X), NM(EDEF, X)))
    w = p.st("syl", [t, u], "( %s -> %s )" % (HB, NM(EDEF, X)))
    c = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, X, NM(EDEF, var), NM(EDEF, X)))
    c2 = p.st("syl", [eqlab, c], "( %s -> ( %s <-> %s ) )" % (HB, NM(EDEF, var), NM(EDEF, X)))
    res.append(p.st("mpbird", [w, c2], "( %s -> %s )" % (HB, NM(EDEF, var))))
labB = p.st("3jca", res, "( %s -> %s )" % (HB, NM3(EDEF)))
e5 = p.st("mpjaodan", [labA, labB, e4], "( %s -> %s )" % (H3, NM3(EDEF)))
e6 = p.st("ex", [e5], "( %s -> ( %s e. ( 2nd ` %s ) -> %s ) )" % (ctx(G[:3]), ENTq, EDEF, NM3(EDEF)))
INN = "A. a e. KEx A. b e. KEx A. r e. KEx ( %s e. ( 2nd ` %s ) -> %s )" % (ENTq, EDEF, NM3(EDEF))
e7 = p.st("ralrimivvva", [e6], "( ( %s /\\ q e. _om ) -> %s )" % (HSs, INN))
part2 = p.st("ralrimiva", [e7], "( %s -> %s )" % (HSs, INV2(EDEF)))
j1 = p.st("jca", [part1, part2], "( %s -> %s )" % (HSs, INV(EDEF)))
j2 = p.st("opex", [], "%s e. _V" % EDEF)
j3 = p.st("a1i", [j2], "( %s -> %s e. _V )" % (HSs, EDEF))
j4 = p.st("kscpii", [], "( ( %s e. _V /\\ %s ) -> %s e. KScp )" % (EDEF, INV(EDEF), EDEF))
p.st("syl2anc", [j3, j1, j4], "( %s -> %s e. KScp )" % (HSs, EDEF))
p.done()

# ---------------------------------------------------------------- kmodss
p = P("kmodss", "A model of an environment is a model of every environment with fewer entries.")
H = "( T KMod F /\\ ( E e. _V /\\ ( 1st ` E ) C_ ( 1st ` F ) /\\ ( 2nd ` E ) C_ ( 2nd ` F ) ) )"
km = p.st("simpl", [], "( %s -> T KMod F )" % H)
m1 = p.st("kmodbr", [], "( T KMod F -> %s )" % MODT("T", "F"))
m2 = p.st("syl", [km, m1], "( %s -> %s )" % (H, MODT("T", "F")))
tt = p.st("simp1d", [m2], "( %s -> T e. %s )" % (H, D3))
mk1 = p.st("simp2d", [m2], "( %s -> %s )" % (H, MK1("T", "F")))
mk2 = p.st("simp3d", [m2], "( %s -> %s )" % (H, MK2("T", "F")))
s1 = p.st("simpr2", [], "( %s -> ( 1st ` E ) C_ ( 1st ` F ) )" % H)
s2 = p.st("simpr3", [], "( %s -> ( 2nd ` E ) C_ ( 2nd ` F ) )" % H)
X1 = "A. s e. %s A. f e. %s ( ( T ` n ) ` s ) e. %s" % (D1, D2, IV("y", VS("s", "f", "T")))
G = [H, NJY]
HG = ctx(G)
g0 = cget(p, G, 0)
g1 = cget(p, G, 1)
nn = p.st("simp1d", [g1], "( %s -> n e. _om )" % HG)
jj = p.st("simp2d", [g1], "( %s -> j e. _om )" % HG)
yy = p.st("simp3d", [g1], "( %s -> y e. KEx )" % HG)
a1 = p.st("adantr", [mk1], "( %s -> %s )" % (HG, MK1("T", "F")))
a2 = rsp_chain(p, HG, a1, [("n", "_om", nn), ("j", "_om", jj), ("y", "KEx", yy)], "( %s e. ( 1st ` F ) -> %s )" % (ENT, X1))
a3 = p.st("adantr", [s1], "( %s -> ( 1st ` E ) C_ ( 1st ` F ) )" % HG)
a4 = p.st("sseld", [a3], "( %s -> ( %s e. ( 1st ` E ) -> %s e. ( 1st ` F ) ) )" % (HG, ENT, ENT))
a5 = p.st("syld", [a4, a2], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (HG, ENT, X1))
c1 = p.st("ralrimivvva", [a5], "( %s -> %s )" % (H, MK1("T", "E")))
X2 = "A. s e. %s A. f e. %s %s" % (D1, D2, MK2body("T"))
G = [H, "j e. _om", VDY]
HG = ctx(G)
jj = cget(p, G, 1)
g2 = cget(p, G, 2)
vv1 = p.st("simp1d", [g2], "( %s -> v e. KEx )" % HG)
dd = p.st("simp2d", [g2], "( %s -> d e. KEx )" % HG)
yy = p.st("simp3d", [g2], "( %s -> y e. KEx )" % HG)
b0 = cget(p, G, 0)
b1 = p.st("syl", [b0, mk2], "( %s -> %s )" % (HG, MK2("T", "F")))
b2 = rsp_chain(p, HG, b1, [("j", "_om", jj), ("v", "KEx", vv1), ("d", "KEx", dd), ("y", "KEx", yy)], "( %s e. ( 2nd ` F ) -> %s )" % (ENT2, X2))
b3 = p.st("syl", [b0, s2], "( %s -> ( 2nd ` E ) C_ ( 2nd ` F ) )" % HG)
b4 = p.st("sseld", [b3], "( %s -> ( %s e. ( 2nd ` E ) -> %s e. ( 2nd ` F ) ) )" % (HG, ENT2, ENT2))
b5 = p.st("syld", [b4, b2], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (HG, ENT2, X2))
INN = "A. v e. KEx A. d e. KEx A. y e. KEx ( %s e. ( 2nd ` E ) -> %s )" % (ENT2, X2)
b6 = p.st("ralrimivvva", [b5], "( ( %s /\\ j e. _om ) -> %s )" % (H, INN))
c2 = p.st("ralrimiva", [b6], "( %s -> %s )" % (H, MK2("T", "E")))
c3 = p.st("3jca", [tt, c1, c2], "( %s -> %s )" % (H, MODT("T", "E")))
c4 = p.st("simpr1", [], "( %s -> E e. _V )" % H)
c5 = p.st("kmodi", [], "( ( E e. _V /\\ %s ) -> T KMod E )" % MODT("T", "E"))
p.st("syl2anc", [c4, c3, c5], "( %s -> T KMod E )" % H)
p.done()

# ---------------------------------------------------------------- knmeq, kscpss
p = P("knmeq", "Scope depends only on the declared names.")
Q = "( 1st ` E ) = ( 1st ` F )"
a1 = p.st("dmeq", [], "( %s -> dom ( 1st ` E ) = dom ( 1st ` F ) )" % Q)
a2 = p.st("sseq2d", [a1], "( %s -> ( h C_ dom ( 1st ` E ) <-> h C_ dom ( 1st ` F ) ) )" % Q)
a3 = p.st("anbi1d", [a2], "( %s -> ( ( h C_ dom ( 1st ` E ) /\\ %s ) <-> ( h C_ dom ( 1st ` F ) /\\ %s ) ) )" % (Q, KN, KN))
p.st("rexbidv", [a3], "( %s -> ( %s <-> %s ) )" % (Q, NM("E", "X"), NM("F", "X")))
p.done()

p = P("kscpss", "Removing definitional equalities keeps an environment scoped.")
H = "( F e. KScp /\\ ( E e. _V /\\ ( 1st ` E ) = ( 1st ` F ) /\\ ( 2nd ` E ) C_ ( 2nd ` F ) ) )"
sc = p.st("simpl", [], "( %s -> F e. KScp )" % H)
i1 = p.st("kscpi", [], "( F e. KScp -> %s )" % INV("F"))
i2 = p.st("syl", [sc, i1], "( %s -> %s )" % (H, INV("F")))
inv1 = p.st("simpld", [i2], "( %s -> %s )" % (H, INV1("F")))
inv2 = p.st("simprd", [i2], "( %s -> %s )" % (H, INV2("F")))
q1 = p.st("simpr2", [], "( %s -> %s )" % (H, Q))
q2 = p.st("simpr3", [], "( %s -> ( 2nd ` E ) C_ ( 2nd ` F ) )" % H)
G = [H, PQR]
HG = ctx(G)
g0 = cget(p, G, 0)
g1 = cget(p, G, 1)
pp = p.st("simp1d", [g1], "( %s -> p e. _om )" % HG)
qq = p.st("simp2d", [g1], "( %s -> q e. _om )" % HG)
rr = p.st("simp3d", [g1], "( %s -> r e. KEx )" % HG)
a1 = p.st("syl", [g0, inv1], "( %s -> %s )" % (HG, INV1("F")))
a2 = rsp_chain(p, HG, a1, [("p", "_om", pp), ("q", "_om", qq), ("r", "KEx", rr)], "( %s e. ( 1st ` F ) -> %s )" % (ENTp, NM("F", "r")))
a3 = p.st("syl", [g0, q1], "( %s -> %s )" % (HG, Q))
a4 = p.st("eleq2d", [a3], "( %s -> ( %s e. ( 1st ` E ) <-> %s e. ( 1st ` F ) ) )" % (HG, ENTp, ENTp))
a5 = p.st("biimpd", [a4], "( %s -> ( %s e. ( 1st ` E ) -> %s e. ( 1st ` F ) ) )" % (HG, ENTp, ENTp))
a6 = p.st("knmeq", [], "( %s -> ( %s <-> %s ) )" % (Q, NM("E", "r"), NM("F", "r")))
a7 = p.st("syl", [a3, a6], "( %s -> ( %s <-> %s ) )" % (HG, NM("E", "r"), NM("F", "r")))
a8 = p.st("biimprd", [a7], "( %s -> ( %s -> %s ) )" % (HG, NM("F", "r"), NM("E", "r")))
a9 = p.st("syld", [a5, a2], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (HG, ENTp, NM("F", "r")))
a10 = p.st("syld", [a9, a8], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (HG, ENTp, NM("E", "r")))
c1 = p.st("ralrimivvva", [a10], "( %s -> %s )" % (H, INV1("E")))
G = [H, "q e. _om", ABR]
HG = ctx(G)
g0 = cget(p, G, 0)
qq = cget(p, G, 1)
g2 = cget(p, G, 2)
aa = p.st("simp1d", [g2], "( %s -> a e. KEx )" % HG)
bb = p.st("simp2d", [g2], "( %s -> b e. KEx )" % HG)
rr = p.st("simp3d", [g2], "( %s -> r e. KEx )" % HG)
b1 = p.st("syl", [g0, inv2], "( %s -> %s )" % (HG, INV2("F")))
b2 = rsp_chain(p, HG, b1, [("q", "_om", qq), ("a", "KEx", aa), ("b", "KEx", bb), ("r", "KEx", rr)], "( %s e. ( 2nd ` F ) -> %s )" % (ENTq, NM3("F")))
b3 = p.st("syl", [g0, q2], "( %s -> ( 2nd ` E ) C_ ( 2nd ` F ) )" % HG)
b4 = p.st("sseld", [b3], "( %s -> ( %s e. ( 2nd ` E ) -> %s e. ( 2nd ` F ) ) )" % (HG, ENTq, ENTq))
a3 = p.st("syl", [g0, q1], "( %s -> %s )" % (HG, Q))
eqs = []
for x in "abr":
    t = p.st("knmeq", [], "( %s -> ( %s <-> %s ) )" % (Q, NM("E", x), NM("F", x)))
    eqs.append(p.st("syl", [a3, t], "( %s -> ( %s <-> %s ) )" % (HG, NM("E", x), NM("F", x))))
b5 = p.st("3anbi123d", eqs, "( %s -> ( %s <-> %s ) )" % (HG, NM3("E"), NM3("F")))
b6 = p.st("biimprd", [b5], "( %s -> ( %s -> %s ) )" % (HG, NM3("F"), NM3("E")))
b7 = p.st("syld", [b4, b2], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (HG, ENTq, NM3("F")))
b8 = p.st("syld", [b7, b6], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (HG, ENTq, NM3("E")))
INN = "A. a e. KEx A. b e. KEx A. r e. KEx ( %s e. ( 2nd ` E ) -> %s )" % (ENTq, NM3("E"))
b9 = p.st("ralrimivvva", [b8], "( ( %s /\\ q e. _om ) -> %s )" % (H, INN))
c2 = p.st("ralrimiva", [b9], "( %s -> %s )" % (H, INV2("E")))
c3 = p.st("jca", [c1, c2], "( %s -> %s )" % (H, INV("E")))
c4 = p.st("simpr1", [], "( %s -> E e. _V )" % H)
c5 = p.st("kscpii", [], "( ( E e. _V /\\ %s ) -> E e. KScp )" % INV("E"))
p.st("syl2anc", [c4, c3, c5], "( %s -> E e. KScp )" % H)
p.done()


# ---------------------------------------------------------------- opaque
def opq_facts(p):
    """|- ( 1st ` EOPQ ) = ( 1st ` EDEF ) and |- ( 2nd ` EOPQ ) C_ ( 2nd ` EDEF )"""
    e1x, e2x = exE12(p)
    f2 = p.st("fvex", [], "( 2nd ` E ) e. _V")
    a = p.st("op1st", [e1x, f2], "( 1st ` %s ) = %s" % (EOPQ, E1))
    b = p.st("op1st", [e1x, e2x], "( 1st ` %s ) = %s" % (EDEF, E1))
    c = p.st("eqtr4i", [a, b], "( 1st ` %s ) = ( 1st ` %s )" % (EOPQ, EDEF))
    d = p.st("op2nd", [e1x, f2], "( 2nd ` %s ) = ( 2nd ` E )" % EOPQ)
    e = p.st("op2nd", [e1x, e2x], "( 2nd ` %s ) = %s" % (EDEF, E2))
    f = p.st("ssun1", [], "( 2nd ` E ) C_ %s" % E2)
    g = p.st("sseqtrri", [f, e], "( 2nd ` E ) C_ ( 2nd ` %s )" % EDEF)
    h = p.st("eqsstri", [d, g], "( 2nd ` %s ) C_ ( 2nd ` %s )" % (EOPQ, EDEF))
    return c, h


p = P("kopqmod", "Extending a model along an opaque declaration (a constant with a value of its type, and no definitional equality).", ["kopqmod.1 |- C e. _V"])
c, h = opq_facts(p)
a1 = p.st("kdefmod", ["kopqmod.1"], "( %s -> %s KMod %s )" % (HD, TP, EDEF))
a2 = p.st("opex", [], "%s e. _V" % EOPQ)
a3 = p.st("eqimssi", [c], "( 1st ` %s ) C_ ( 1st ` %s )" % (EOPQ, EDEF))
a4 = p.st("3pm3.2i", [a2, a3, h], "( %s e. _V /\\ ( 1st ` %s ) C_ ( 1st ` %s ) /\\ ( 2nd ` %s ) C_ ( 2nd ` %s ) )" % (EOPQ, EOPQ, EDEF, EOPQ, EDEF))
a5 = p.st("kmodss", [], "( ( %s KMod %s /\\ ( %s e. _V /\\ ( 1st ` %s ) C_ ( 1st ` %s ) /\\ ( 2nd ` %s ) C_ ( 2nd ` %s ) ) ) -> %s KMod %s )" % (
    TP, EDEF, EOPQ, EOPQ, EDEF, EOPQ, EDEF, TP, EOPQ))
a6 = p.st("mpan2", [a4, a5], "( %s KMod %s -> %s KMod %s )" % (TP, EDEF, TP, EOPQ))
p.st("syl", [a1, a6], "( %s -> %s KMod %s )" % (HD, TP, EOPQ))
p.done()

p = P("kopqscp", "An opaque declaration whose type and value are in scope keeps the environment scoped.", ["kopqscp.1 |- C e. _V"])
c, h = opq_facts(p)
a1 = p.st("kdefscp", ["kopqscp.1"], "( %s -> %s e. KScp )" % (HSs, EDEF))
a2 = p.st("opex", [], "%s e. _V" % EOPQ)
a4 = p.st("3pm3.2i", [a2, c, h], "( %s e. _V /\\ ( 1st ` %s ) = ( 1st ` %s ) /\\ ( 2nd ` %s ) C_ ( 2nd ` %s ) )" % (EOPQ, EOPQ, EDEF, EOPQ, EDEF))
a5 = p.st("kscpss", [], "( ( %s e. KScp /\\ ( %s e. _V /\\ ( 1st ` %s ) = ( 1st ` %s ) /\\ ( 2nd ` %s ) C_ ( 2nd ` %s ) ) ) -> %s e. KScp )" % (
    EDEF, EOPQ, EOPQ, EDEF, EOPQ, EDEF, EOPQ))
a6 = p.st("mpan2", [a4, a5], "( %s e. KScp -> %s e. KScp )" % (EDEF, EOPQ))
p.st("syl", [a1, a6], "( %s -> %s e. KScp )" % (HSs, EOPQ))
p.done()

# ---------------------------------------------------------------- kidlv, kdefev
p = P("kidlv", "The identity list of level parameters is a list of levels.")
a0 = p.st("omex", [], "_om e. _V")
a1 = p.st("pwid", [a0], "_om e. ~P _om")
a2 = p.st("kulvp", [], "( ( _om e. ~P _om /\\ i e. _om ) -> <. 4o , i >. e. %s )" % LV)
a3 = p.st("mpan", [a1, a2], "( i e. _om -> <. 4o , i >. e. %s )" % LV)
a4 = p.st("eqid", [], "%s = %s" % (ID, ID))
a5 = p.st("fmpti", [a4, a3], "%s : _om --> %s" % (ID, LV))
a6a = p.st("fvex", [], "%s e. _V" % LV)
a6 = p.st("elmap", [a6a, a0], "( %s e. %s <-> %s : _om --> %s )" % (ID, OMM, ID, LV))
p.st("mpbir", [a5, a6], "%s e. %s" % (ID, OMM))
p.done()

EV1 = "( _om X. ( _om X. KEx ) )"
EV2 = "( _om X. ( KEx X. ( KEx X. KEx ) ) )"
EV = "( ~P %s X. ~P %s )" % (EV1, EV2)
p = P("kdefev", "Declarations stay within the environments built from names and expressions.")
H = "( E e. %s /\\ ( C e. _om /\\ K e. _om ) /\\ ( Y e. KEx /\\ V e. KEx ) )" % EV
e1 = p.st("simp1", [], "( %s -> E e. %s )" % (H, EV))
cc = p.st("simp2l", [], "( %s -> C e. _om )" % H)
kk = p.st("simp2r", [], "( %s -> K e. _om )" % H)
yy = p.st("simp3l", [], "( %s -> Y e. KEx )" % H)
vv = p.st("simp3r", [], "( %s -> V e. KEx )" % H)
e2 = p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))
e3 = p.st("syl", [e1, e2], "( %s -> ( 1st ` E ) e. ~P %s )" % (H, EV1))
e4 = p.st("elpwid", [e3], "( %s -> ( 1st ` E ) C_ %s )" % (H, EV1))
e5 = p.st("opelxpd", [kk, yy], "( %s -> <. K , Y >. e. ( _om X. KEx ) )" % H)
e6 = p.st("opelxpd", [cc, e5], "( %s -> %s e. %s )" % (H, NEWC, EV1))
e7 = p.st("snssd", [e6], "( %s -> { %s } C_ %s )" % (H, NEWC, EV1))
e8 = p.st("unssd", [e4, e7], "( %s -> %s C_ %s )" % (H, E1, EV1))
e1x, e2x = exE12(p)
e9 = p.st("a1i", [e1x], "( %s -> %s e. _V )" % (H, E1))
e10 = p.st("elpwd", [e9, e8], "( %s -> %s e. ~P %s )" % (H, E1, EV1))
f2 = p.st("xp2nd", [], "( E e. %s -> ( 2nd ` E ) e. ~P %s )" % (EV, EV2))
f3 = p.st("syl", [e1, f2], "( %s -> ( 2nd ` E ) e. ~P %s )" % (H, EV2))
f4 = p.st("elpwid", [f3], "( %s -> ( 2nd ` E ) C_ %s )" % (H, EV2))
k1 = p.st("kidlv", [], "%s e. %s" % (ID, OMM))
k2 = p.st("a1i", [k1], "( %s -> %s e. %s )" % (H, ID, OMM))
k3 = p.st("kexco", [], "( ( C e. _om /\\ %s e. %s ) -> %s e. KEx )" % (ID, OMM, CID()))
k4 = p.st("syl2anc", [cc, k2, k3], "( %s -> %s e. KEx )" % (H, CID()))
f5 = p.st("opelxpd", [vv, yy], "( %s -> <. V , Y >. e. ( KEx X. KEx ) )" % H)
f6 = p.st("opelxpd", [k4, f5], "( %s -> <. %s , <. V , Y >. >. e. ( KEx X. ( KEx X. KEx ) ) )" % (H, CID()))
f7 = p.st("opelxpd", [kk, f6], "( %s -> %s e. %s )" % (H, NEWD, EV2))
f8 = p.st("snssd", [f7], "( %s -> { %s } C_ %s )" % (H, NEWD, EV2))
f9 = p.st("unssd", [f4, f8], "( %s -> %s C_ %s )" % (H, E2, EV2))
f10 = p.st("a1i", [e2x], "( %s -> %s e. _V )" % (H, E2))
f11 = p.st("elpwd", [f10, f9], "( %s -> %s e. ~P %s )" % (H, E2, EV2))
g1 = p.st("opelxpd", [e10, f11], "( %s -> %s e. %s )" % (H, EDEF, EV))
g2 = p.st("opelxpd", [e10, f3], "( %s -> %s e. %s )" % (H, EOPQ, EV))
p.st("jca", [g1, g2], "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (H, EDEF, EV, EOPQ, EV))
p.done()

# ---------------------------------------------------------------- KEnv


def DOKf(w, c, a, b):
    return "( -. %s e. dom ( 1st ` %s ) /\\ <. 1o , <. <. (/) , (/) >. , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s ) /\\ ( ( ( ( KCl ` %s ) ` (/) ) = 1o /\\ ( ( KCl ` %s ) ` (/) ) = 1o ) /\\ ( %s /\\ %s ) ) )" % (
        c, w, b, b, a, w, a, b, NM(w, a), NM(w, b))


def DOKt(w, c, a, b):
    return Cj("-. %s e. dom ( 1st ` %s )" % (c, w), "<. 1o , <. <. (/) , (/) >. , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (b, b, a, w),
              Cj(Cj("( ( KCl ` %s ) ` (/) ) = 1o" % a, "( ( KCl ` %s ) ` (/) ) = 1o" % b), Cj(NM(w, a), NM(w, b))))


STEP = "( %s -> ( %s e. x /\\ %s e. x ) )" % (DOKf("w", "c", "a", "b"), EDEFf("w", "c", "k", "a", "b"), EOPQf("w", "c", "k", "a"))


def CLO(x):
    return "( <. (/) , (/) >. e. %s /\\ A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx ( %s -> ( %s e. %s /\\ %s e. %s ) ) )" % (
        x, x, DOKf("w", "c", "a", "b"), EDEFf("w", "c", "k", "a", "b"), x, EOPQf("w", "c", "k", "a"), x)


FAM = "{ x e. ~P %s | %s }" % (EV, CLO("x"))
L.extend([
    "$( The environments reachable from the empty one by definitions and opaque",
    "   declarations.  A declaration of the constant c with type a and value b",
    "   needs c fresh, ` b : a ` derivable in the empty context, a and b closed,",
    "   and their constants declared.  It adds the entry ` <. c , <. k , a >. >. ` ,",
    "   and for a definition also the equality of ` c ` (at its own level",
    "   parameters) with b . $)",
    "$c KEnv $.",
    "$( Extend class notation with the reachable environments. $)",
    "ckenv $a class KEnv $.",
    "${",
    "  $d x w c k a b h i $.",
    "  $( Define the reachable environments. $)",
    "  df-kenv $a |- KEnv = |^| %s $." % FAM,
    "$}",
    ""])

p = P("kexex", "The expressions form a set.")
a = p.st("kexss", [], "KEx C_ LW")
b = p.st("lwex", [], "LW e. _V")
p.st("ssexi", [b, a], "KEx e. _V")
p.done()

ZE = "<. (/) , (/) >."
T0 = "( _om X. { ( %s X. { (/) } ) } )" % D1


def ev_ex(p):
    om = p.st("omex", [], "_om e. _V")
    kx = p.st("kexex", [], "KEx e. _V")
    a = p.st("xpex", [om, kx], "( _om X. KEx ) e. _V")
    b = p.st("xpex", [om, a], "%s e. _V" % EV1)
    c = p.st("pwex", [b], "~P %s e. _V" % EV1)
    d = p.st("xpex", [kx, kx], "( KEx X. KEx ) e. _V")
    e = p.st("xpex", [kx, d], "( KEx X. ( KEx X. KEx ) ) e. _V")
    f = p.st("xpex", [om, e], "%s e. _V" % EV2)
    g = p.st("pwex", [f], "~P %s e. _V" % EV2)
    return p.st("xpex", [c, g], "%s e. _V" % EV)


def zero_model(p):
    """|- E. t t KMod <. (/) , (/) >."""
    a1 = p.st("lw0", [], "(/) e. LW")
    a2 = p.st("fconst6g", [], "( (/) e. LW -> ( %s X. { (/) } ) : %s --> LW )" % (D1, D1))
    a3 = p.st("ax-mp", [a1, a2], "( %s X. { (/) } ) : %s --> LW" % (D1, D1))
    a4 = p.st("lwex", [], "LW e. _V")
    a5 = p.st("ovex", [], "%s e. _V" % D1)
    a6 = p.st("elmap", [a4, a5], "( ( %s X. { (/) } ) e. ( LW ^m %s ) <-> ( %s X. { (/) } ) : %s --> LW )" % (D1, D1, D1, D1))
    a7 = p.st("mpbir", [a3, a6], "( %s X. { (/) } ) e. ( LW ^m %s )" % (D1, D1))
    a8 = p.st("fconst6g", [], "( ( %s X. { (/) } ) e. ( LW ^m %s ) -> %s : _om --> ( LW ^m %s ) )" % (D1, D1, T0, D1))
    a9 = p.st("ax-mp", [a7, a8], "%s : _om --> ( LW ^m %s )" % (T0, D1))
    a10 = p.st("ovex", [], "( LW ^m %s ) e. _V" % D1)
    a11 = p.st("omex", [], "_om e. _V")
    a12 = p.st("elmap", [a10, a11], "( %s e. %s <-> %s : _om --> ( LW ^m %s ) )" % (T0, D3, T0, D1))
    a13 = p.st("mpbir", [a9, a12], "%s e. %s" % (T0, D3))
    a14 = p.st("kmod0", [], "( %s e. %s -> %s KMod %s )" % (T0, D3, T0, ZE))
    a15 = p.st("ax-mp", [a13, a14], "%s KMod %s" % (T0, ZE))
    b1 = p.st("snex", [], "{ ( %s X. { (/) } ) } e. _V" % D1)
    b2 = p.st("xpex", [a11, b1], "%s e. _V" % T0)
    b3 = p.st("!cong", [], "( t = %s -> ( t KMod %s <-> %s KMod %s ) )" % (T0, ZE, T0, ZE))
    b4 = p.st("spcev", [b2, b3], "( %s KMod %s -> E. t t KMod %s )" % (T0, ZE, ZE))
    return p.st("ax-mp", [a15, b4], "E. t t KMod %s" % ZE)


def zero_scp(p):
    """|- <. (/) , (/) >. e. KScp"""
    z0 = p.st("0ex", [], "(/) e. _V")
    o1 = p.st("op1st", [z0, z0], "( 1st ` %s ) = (/)" % ZE)
    o2 = p.st("op2nd", [z0, z0], "( 2nd ` %s ) = (/)" % ZE)
    E1_ = "<. p , <. q , r >. >."
    a1 = p.st("eleq2i", [o1], "( %s e. ( 1st ` %s ) <-> %s e. (/) )" % (E1_, ZE, E1_))
    a2 = p.st("noel", [], "-. %s e. (/)" % E1_)
    a3 = p.st("mtbir", [a2, a1], "-. %s e. ( 1st ` %s )" % (E1_, ZE))
    a4 = p.st("pm2.21i", [a3], "( %s e. ( 1st ` %s ) -> %s )" % (E1_, ZE, NM(ZE, "r")))
    a5 = p.st("rgenw", [a4], "A. r e. KEx ( %s e. ( 1st ` %s ) -> %s )" % (E1_, ZE, NM(ZE, "r")))
    a6 = p.st("rgenw", [a5], "A. q e. _om A. r e. KEx ( %s e. ( 1st ` %s ) -> %s )" % (E1_, ZE, NM(ZE, "r")))
    a7 = p.st("rgenw", [a6], INV1(ZE))
    E2_ = "<. q , <. a , <. b , r >. >. >."
    N3 = "( %s /\\ %s /\\ %s )" % (NM(ZE, "a"), NM(ZE, "b"), NM(ZE, "r"))
    b1 = p.st("eleq2i", [o2], "( %s e. ( 2nd ` %s ) <-> %s e. (/) )" % (E2_, ZE, E2_))
    b2 = p.st("noel", [], "-. %s e. (/)" % E2_)
    b3 = p.st("mtbir", [b2, b1], "-. %s e. ( 2nd ` %s )" % (E2_, ZE))
    b4 = p.st("pm2.21i", [b3], "( %s e. ( 2nd ` %s ) -> %s )" % (E2_, ZE, N3))
    X = "( %s e. ( 2nd ` %s ) -> %s )" % (E2_, ZE, N3)
    b5 = p.st("rgenw", [b4], "A. r e. KEx %s" % X)
    b6 = p.st("rgenw", [b5], "A. b e. KEx A. r e. KEx %s" % X)
    b7 = p.st("rgenw", [b6], "A. a e. KEx A. b e. KEx A. r e. KEx %s" % X)
    b8 = p.st("rgenw", [b7], INV2(ZE))
    c1 = p.st("pm3.2i", [a7, b8], INV(ZE))
    c2 = p.st("opex", [], "%s e. _V" % ZE)
    c3 = p.st("kscpii", [], "( ( %s e. _V /\\ %s ) -> %s e. KScp )" % (ZE, INV(ZE), ZE))
    return p.st("mp2an", [c2, c1, c3], "%s e. KScp" % ZE)


GS = "{ e e. %s | ( e e. KScp /\\ E. t t KMod e ) }" % EV


def PG(e):
    return "( %s e. KScp /\\ E. t t KMod %s )" % (e, e)


def elG(p, X):
    c = p.st("!cong", [], "( e = %s -> ( ( e e. KScp /\\ E. t t KMod e ) <-> %s ) )" % (X, PG(X)))
    return p.st("elrab", [c], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, GS, X, EV, PG(X)))


p = P("kenvcl", "The scoped environments with a model are closed under definitions and opaque declarations.")
# closure
KAB = "( k e. _om /\\ a e. KEx /\\ b e. KEx )"
DK = DOKf("w", "c", "a", "b")
DKt = DOKt("w", "c", "a", "b")
CXl = ["w e. %s" % GS, "c e. _om", KAB, DK]
CX = ctx(CXl)
EDw = EDEFf("w", "c", "k", "a", "b")
EOw = EOPQf("w", "c", "k", "a")
TPg = TPf("c", "b", "g")
wG = cget(p, CXl, 0)
cw = cget(p, CXl, 1)
kab = cget(p, CXl, 2)
dk = cget(p, CXl, 3)
kk = p.st("simp1d", [kab], "( %s -> k e. _om )" % CX)
aa = p.st("simp2d", [kab], "( %s -> a e. KEx )" % CX)
bb = p.st("simp3d", [kab], "( %s -> b e. KEx )" % CX)
w1 = elG(p, "w")
w2 = p.st("sylib", [wG, w1], "( %s -> ( w e. %s /\\ %s ) )" % (CX, EV, PG("w")))
wev = p.st("simpld", [w2], "( %s -> w e. %s )" % (CX, EV))
w3 = p.st("simprd", [w2], "( %s -> %s )" % (CX, PG("w")))
wsc = p.st("simpld", [w3], "( %s -> w e. KScp )" % CX)
wmo = p.st("simprd", [w3], "( %s -> E. t t KMod w )" % CX)
nd = proj(p, CX, dk, DKt, (0,))
dq = proj(p, CX, dk, DKt, (1,))
cla = proj(p, CX, dk, DKt, (2, 0, 0))
clb = proj(p, CX, dk, DKt, (2, 0, 1))
nma = proj(p, CX, dk, DKt, (2, 1, 0))
nmb = proj(p, CX, dk, DKt, (2, 1, 1))
# EV membership
v1 = p.st("jca", [cw, kk], "( %s -> ( c e. _om /\\ k e. _om ) )" % CX)
v2 = p.st("jca", [aa, bb], "( %s -> ( a e. KEx /\\ b e. KEx ) )" % CX)
v3 = p.st("kdefev", [], "( ( w e. %s /\\ ( c e. _om /\\ k e. _om ) /\\ ( a e. KEx /\\ b e. KEx ) ) -> ( %s e. %s /\\ %s e. %s ) )" % (EV, EDw, EV, EOw, EV))
v4 = p.st("syl3anc", [wev, v1, v2, v3], "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (CX, EDw, EV, EOw, EV))
evd = p.st("simpld", [v4], "( %s -> %s e. %s )" % (CX, EDw, EV))
evo = p.st("simprd", [v4], "( %s -> %s e. %s )" % (CX, EOw, EV))
# scopedness
vc = p.st("vex", [], "c e. _V")
s1 = p.st("jca", [wsc, cw], "( %s -> ( w e. KScp /\\ c e. _om ) )" % CX)
s2 = p.st("jca", [nma, nmb], "( %s -> ( %s /\\ %s ) )" % (CX, NM("w", "a"), NM("w", "b")))
HSw = "( ( w e. KScp /\\ c e. _om ) /\\ ( %s /\\ %s ) )" % (NM("w", "a"), NM("w", "b"))
s3 = p.st("jca", [s1, s2], "( %s -> %s )" % (CX, HSw))
s4 = p.st("kdefscp", [vc], "( %s -> %s e. KScp )" % (HSw, EDw))
s5 = p.st("syl", [s3, s4], "( %s -> %s e. KScp )" % (CX, EDw))
s6 = p.st("kopqscp", [vc], "( %s -> %s e. KScp )" % (HSw, EOw))
s7 = p.st("syl", [s3, s6], "( %s -> %s e. KScp )" % (CX, EOw))
# models
GM = "( E. t t KMod %s /\\ E. t t KMod %s )" % (EDw, EOw)
m0 = p.st("!cong", [], "( t = g -> ( t KMod w <-> g KMod w ) )")
m1 = p.st("cbvexvw", [m0], "( E. t t KMod w <-> E. g g KMod w )")
m2 = p.st("sylib", [wmo, m1], "( %s -> E. g g KMod w )" % CX)
CG = "( %s /\\ g KMod w )" % CX
gk = p.st("simpr", [], "( %s -> g KMod w )" % CG)
lift = lambda lab, st: p.st("adantr", [lab], "( %s -> %s )" % (CG, st))
CZ = "( %s /\\ z e. %s )" % (CG, D1)
zz = p.st("simpr", [], "( %s -> z e. %s )" % (CZ, D1))
zg = p.st("adantr", [gk], "( %s -> g KMod w )" % CZ)
DQw = "<. 1o , <. <. (/) , (/) >. , <. b , <. b , a >. >. >. >."
zdq = p.st("adantr", [lift(dq, "%s e. ( KDer ` w )" % DQw)], "( %s -> %s e. ( KDer ` w ) )" % (CZ, DQw))
zza = p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, D2))
zzb = p.st("simpri", [zza], "%s e. %s" % (Z0, D2))
zzc = p.st("a1i", [zzb], "( %s -> %s e. %s )" % (CZ, Z0, D2))
zzd = p.st("jca", [zz, zzc], "( %s -> ( z e. %s /\\ %s e. %s ) )" % (CZ, D1, Z0, D2))
VZ = VS("z", Z0, "g")
vb = p.st("vex", [], "b e. _V")
va = p.st("vex", [], "a e. _V")
kn = p.st("knilsem", [vb, vb, va], "( ( g KMod w /\\ %s e. ( KDer ` w ) /\\ ( z e. %s /\\ %s e. %s ) ) -> ( %s = %s /\\ %s e. %s ) )" % (
    DQw, D1, Z0, D2, IV("b", VZ), IV("b", VZ), IV("b", VZ), IV("a", VZ)))
kn2 = p.st("syl3anc", [zg, zdq, zzd, kn], "( %s -> ( %s = %s /\\ %s e. %s ) )" % (CZ, IV("b", VZ), IV("b", VZ), IV("b", VZ), IV("a", VZ)))
kn3 = p.st("simprd", [kn2], "( %s -> %s e. %s )" % (CZ, IV("b", VZ), IV("a", VZ)))
sem = p.st("ralrimiva", [kn3], "( %s -> %s )" % (CG, SEMVf("g", "a", "b")))
HDg = HDtf("g", "w", "c", "k", "a", "b")
x1 = p.st("jca", [gk, lift(wsc, "w e. KScp")], "( %s -> %s )" % (CG, HDg.kids[0]))
x2 = p.st("3jca", [lift(cw, "c e. _om"), lift(nd, "-. c e. dom ( 1st ` w )"), lift(kk, "k e. _om")], "( %s -> %s )" % (CG, HDg.kids[1].kids[0]))
x3 = p.st("jca", [lift(aa, "a e. KEx"), lift(bb, "b e. KEx")], "( %s -> %s )" % (CG, HDg.kids[1].kids[1]))
x4 = p.st("jca", [x2, x3], "( %s -> %s )" % (CG, HDg.kids[1]))
x5 = p.st("jca", [lift(cla, "( ( KCl ` a ) ` (/) ) = 1o"), lift(clb, "( ( KCl ` b ) ` (/) ) = 1o")], "( %s -> %s )" % (CG, HDg.kids[2].kids[0]))
x6 = p.st("jca", [lift(nma, NM("w", "a")), lift(nmb, NM("w", "b"))], "( %s -> %s )" % (CG, HDg.kids[2].kids[1]))
x7 = p.st("3jca", [x5, x6, sem], "( %s -> %s )" % (CG, HDg.kids[2]))
x8 = p.st("3jca", [x1, x4, x7], "( %s -> %s )" % (CG, HDg))
y1 = p.st("kdefmod", [vc], "( %s -> %s KMod %s )" % (HDg, TPg, EDw))
y2 = p.st("syl", [x8, y1], "( %s -> %s KMod %s )" % (CG, TPg, EDw))
om = p.st("omex", [], "_om e. _V")
tpx = p.st("mptex", [om], "%s e. _V" % TPg)
y3 = p.st("!cong", [], "( t = %s -> ( t KMod %s <-> %s KMod %s ) )" % (TPg, EDw, TPg, EDw))
y4 = p.st("spcev", [tpx, y3], "( %s KMod %s -> E. t t KMod %s )" % (TPg, EDw, EDw))
y5 = p.st("syl", [y2, y4], "( %s -> E. t t KMod %s )" % (CG, EDw))
y6 = p.st("kopqmod", [vc], "( %s -> %s KMod %s )" % (HDg, TPg, EOw))
y7 = p.st("syl", [x8, y6], "( %s -> %s KMod %s )" % (CG, TPg, EOw))
y8 = p.st("!cong", [], "( t = %s -> ( t KMod %s <-> %s KMod %s ) )" % (TPg, EOw, TPg, EOw))
y9 = p.st("spcev", [tpx, y8], "( %s KMod %s -> E. t t KMod %s )" % (TPg, EOw, EOw))
y10 = p.st("syl", [y7, y9], "( %s -> E. t t KMod %s )" % (CG, EOw))
y11 = p.st("jca", [y5, y10], "( %s -> %s )" % (CG, GM))
mm = p.st("exlimddv", [m2, y11], "( %s -> %s )" % (CX, GM))
md = p.st("simpld", [mm], "( %s -> E. t t KMod %s )" % (CX, EDw))
mo = p.st("simprd", [mm], "( %s -> E. t t KMod %s )" % (CX, EOw))
r1 = p.st("jca", [s5, md], "( %s -> %s )" % (CX, PG(EDw)))
r2 = p.st("jca", [evd, r1], "( %s -> ( %s e. %s /\\ %s ) )" % (CX, EDw, EV, PG(EDw)))
r3 = elG(p, EDw)
r4 = p.st("sylibr", [r2, r3], "( %s -> %s e. %s )" % (CX, EDw, GS))
r5 = p.st("jca", [s7, mo], "( %s -> %s )" % (CX, PG(EOw)))
r6 = p.st("jca", [evo, r5], "( %s -> ( %s e. %s /\\ %s ) )" % (CX, EOw, EV, PG(EOw)))
r7 = elG(p, EOw)
r8 = p.st("sylibr", [r6, r7], "( %s -> %s e. %s )" % (CX, EOw, GS))
r9 = p.st("jca", [r4, r8], "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (CX, EDw, GS, EOw, GS))
STEPG = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DK, EDw, GS, EOw, GS)
r10 = p.st("ex", [r9], "( %s -> %s )" % (ctx(CXl[:3]), STEPG))
r11 = p.st("ralrimivvva", [r10], "( ( w e. %s /\\ c e. _om ) -> A. k e. _om A. a e. KEx A. b e. KEx %s )" % (GS, STEPG))
r12 = p.st("ralrimiva", [r11], "( w e. %s -> A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s )" % (GS, STEPG))
r13 = p.st("rgen", [r12], "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (GS, STEPG))
p.done()

p = P("kenvind", "Every reachable environment is scoped and has a model.")
evx = ev_ex(p)
g1 = p.st("rabex", [evx], "%s e. _V" % GS)
g2 = p.st("ssrab2", [], "%s C_ %s" % (GS, EV))
g3 = p.st("elpw", [g1], "( %s e. ~P %s <-> %s C_ %s )" % (GS, EV, GS, EV))
g4 = p.st("mpbir", [g2, g3], "%s e. ~P %s" % (GS, EV))
# zero environment in G
z1 = p.st("0elpw", [], "(/) e. ~P %s" % EV1)
z2 = p.st("0elpw", [], "(/) e. ~P %s" % EV2)
z3 = p.st("opelxpi", [], "( ( (/) e. ~P %s /\\ (/) e. ~P %s ) -> %s e. %s )" % (EV1, EV2, ZE, EV))
z4 = p.st("mp2an", [z1, z2, z3], "%s e. %s" % (ZE, EV))
z5 = zero_scp(p)
z6 = zero_model(p)
z7 = p.st("pm3.2i", [z5, z6], PG(ZE))
z8 = elG(p, ZE)
z9 = p.st("mpbir2an", [z4, z7, z8], "%s e. %s" % (ZE, GS))
DK = DOKf("w", "c", "a", "b")
EDw = EDEFf("w", "c", "k", "a", "b")
EOw = EOPQf("w", "c", "k", "a")
STEPG = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DK, EDw, GS, EOw, GS)
r13 = p.st("kenvcl", [], "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (GS, STEPG))
cl = p.st("pm3.2i", [z9, r13], CLO(GS))
f1 = p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (GS, CLO("x"), CLO(GS)))
f2 = p.st("elrab", [f1], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (GS, FAM, GS, EV, CLO(GS)))
f3 = p.st("mpbir2an", [g4, cl, f2], "%s e. %s" % (GS, FAM))
f4 = p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (GS, FAM, FAM, GS))
f5 = p.st("ax-mp", [f3, f4], "|^| %s C_ %s" % (FAM, GS))
f6 = p.st("df-kenv", [], "KEnv = |^| %s" % FAM)
f7 = p.st("eqsstri", [f6, f5], "KEnv C_ %s" % GS)
f8 = p.st("sseli", [f7], "( E e. KEnv -> E e. %s )" % GS)
f9 = elG(p, "E")
f10 = p.st("simprbi", [f9], "( E e. %s -> %s )" % (GS, PG("E")))
p.st("syl", [f8, f10], "( E e. KEnv -> %s )" % PG("E"))
p.done()

# ---------------------------------------------------------------- kenvcons
FJ = "<. 1o , <. <. (/) , (/) >. , <. x , <. x , <. 5o , <. <. 1o , <. (/) , (/) >. >. , <. (/) , (/) >. >. >. >. >. >. >."
p = P("kenvcons", "Consistency of every reachable environment: in an environment built by definitions and opaque declarations, no term has type ` forall p : Prop , p ` in the empty context.")
a1 = p.st("kenvind", [], "( E e. KEnv -> %s )" % PG("E"))
a2 = p.st("simprd", [a1], "( E e. KEnv -> E. t t KMod E )")
a3 = p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
a4 = p.st("exlimiv", [a3], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
p.st("syl", [a2, a4], "( E e. KEnv -> -. %s e. ( KDer ` E ) )" % FJ)
p.done()

# ---------------------------------------------------------------- kenv0, kenvdef
p = P("kenv0", "The empty environment is reachable.")
a1 = p.st("opex", [], "%s e. _V" % ZE)
a2 = p.st("elintrab", [a1], "( %s e. |^| %s <-> A. x e. ~P %s ( %s -> %s e. x ) )" % (ZE, FAM, EV, CLO("x"), ZE))
a3 = p.st("simpl", [], "( %s -> %s e. x )" % (CLO("x"), ZE))
a4 = p.st("rgenw", [a3], "A. x e. ~P %s ( %s -> %s e. x )" % (EV, CLO("x"), ZE))
a5 = p.st("mpbir", [a4, a2], "%s e. |^| %s" % (ZE, FAM))
a6 = p.st("df-kenv", [], "KEnv = |^| %s" % FAM)
p.st("eleqtrri", [a5, a6], "%s e. KEnv" % ZE)
p.done()

p = P("kenvdef", "Reachable environments are closed under definitions and opaque declarations.")
DKE = DOKf("E", "C", "Y", "V")
HK = "( E e. KEnv /\\ ( ( C e. _om /\\ K e. _om ) /\\ ( Y e. KEx /\\ V e. KEx ) ) /\\ %s )" % DKE
CC = "( ( %s /\\ x e. ~P %s ) /\\ %s )" % (HK, EV, CLO("x"))
b0 = p.st("df-kenv", [], "KEnv = |^| %s" % FAM)
b1 = p.st("simp1", [], "( %s -> E e. KEnv )" % HK)
b2 = p.st("eleqtrdi", [b1, b0], "( %s -> E e. |^| %s )" % (HK, FAM))
b3 = p.st("elexd", [b1], "( %s -> E e. _V )" % HK)
b4 = p.st("elintrabg", [], "( E e. _V -> ( E e. |^| %s <-> A. x e. ~P %s ( %s -> E e. x ) ) )" % (FAM, EV, CLO("x")))
b5 = p.st("syl", [b3, b4], "( %s -> ( E e. |^| %s <-> A. x e. ~P %s ( %s -> E e. x ) ) )" % (HK, FAM, EV, CLO("x")))
b6 = p.st("mpbid", [b2, b5], "( %s -> A. x e. ~P %s ( %s -> E e. x ) )" % (HK, EV, CLO("x")))
c0 = p.st("simpll", [], "( %s -> %s )" % (CC, HK))
c1 = p.st("syl", [c0, b6], "( %s -> A. x e. ~P %s ( %s -> E e. x ) )" % (CC, EV, CLO("x")))
c2 = p.st("simplr", [], "( %s -> x e. ~P %s )" % (CC, EV))
c3 = p.st("rsp", [], "( A. x e. ~P %s ( %s -> E e. x ) -> ( x e. ~P %s -> ( %s -> E e. x ) ) )" % (EV, CLO("x"), EV, CLO("x")))
c4 = p.st("sylc", [c1, c2, c3], "( %s -> ( %s -> E e. x ) )" % (CC, CLO("x")))
c5 = p.st("simpr", [], "( %s -> %s )" % (CC, CLO("x")))
c6 = p.st("mpd", [c5, c4], "( %s -> E e. x )" % CC)
ALLW = "A. w e. x A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % STEP
c7 = p.st("simprd", [c5], "( %s -> %s )" % (CC, ALLW))
STEPE = lambda w, c, k, a, b: "( %s -> ( %s e. x /\\ %s e. x ) )" % (DOKf(w, c, a, b), EDEFf(w, c, k, a, b), EOPQf(w, c, k, a))
A4 = lambda w, c, k, a, b: "A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % STEPE(w, "c", "k", "a", "b") if (c, k, a, b) == ("c", "k", "a", "b") else None
d1 = p.st("!cong", [], "( w = E -> ( %s <-> %s ) )" % (A4("w", "c", "k", "a", "b"), A4("E", "c", "k", "a", "b")))
d2 = p.st("rspcv", [d1], "( E e. x -> ( %s -> %s ) )" % (ALLW, A4("E", "c", "k", "a", "b")))
d3 = p.st("sylc", [c6, c7, d2], "( %s -> %s )" % (CC, A4("E", "c", "k", "a", "b")))
h1 = p.st("!cong", [], "( c = C -> ( %s <-> %s ) )" % (STEPE("E", "c", "k", "a", "b"), STEPE("E", "C", "k", "a", "b")))
h2 = p.st("!cong", [], "( k = K -> ( %s <-> %s ) )" % (STEPE("E", "C", "k", "a", "b"), STEPE("E", "C", "K", "a", "b")))
h3 = p.st("!cong", [], "( a = Y -> ( %s <-> %s ) )" % (STEPE("E", "C", "K", "a", "b"), STEPE("E", "C", "K", "Y", "b")))
h4 = p.st("!cong", [], "( b = V -> ( %s <-> %s ) )" % (STEPE("E", "C", "K", "Y", "b"), STEPE("E", "C", "K", "Y", "V")))
CKYV = "( ( C e. _om /\\ K e. _om ) /\\ ( Y e. KEx /\\ V e. KEx ) )"
d4 = p.st("rspc4v", [h1, h2, h3, h4], "( %s -> ( %s -> %s ) )" % (CKYV, A4("E", "c", "k", "a", "b"), STEPE("E", "C", "K", "Y", "V")))
d5a = p.st("simp2", [], "( %s -> %s )" % (HK, CKYV))
d5 = p.st("syl", [c0, d5a], "( %s -> %s )" % (CC, CKYV))
d6 = p.st("sylc", [d5, d3, d4], "( %s -> %s )" % (CC, STEPE("E", "C", "K", "Y", "V")))
d7a = p.st("simp3", [], "( %s -> %s )" % (HK, DKE))
d7 = p.st("syl", [c0, d7a], "( %s -> %s )" % (CC, DKE))
d8 = p.st("mpd", [d7, d6], "( %s -> ( %s e. x /\\ %s e. x ) )" % (CC, EDEF, EOPQ))
outs = []
for k_, (X, rule) in enumerate([(EDEF, "simpld"), (EOPQ, "simprd")]):
    e1 = p.st(rule, [d8], "( %s -> %s e. x )" % (CC, X))
    e2 = p.st("ex", [e1], "( ( %s /\\ x e. ~P %s ) -> ( %s -> %s e. x ) )" % (HK, EV, CLO("x"), X))
    e3 = p.st("ralrimiva", [e2], "( %s -> A. x e. ~P %s ( %s -> %s e. x ) )" % (HK, EV, CLO("x"), X))
    e4 = p.st("opex", [], "%s e. _V" % X)
    e5 = p.st("elintrab", [e4], "( %s e. |^| %s <-> A. x e. ~P %s ( %s -> %s e. x ) )" % (X, FAM, EV, CLO("x"), X))
    e6 = p.st("sylibr", [e3, e5], "( %s -> %s e. |^| %s )" % (HK, X, FAM))
    outs.append(p.st("eleqtrrdi", [e6, b0], "( %s -> %s e. KEnv )" % (HK, X)))
p.st("jca", outs, "( %s -> ( %s e. KEnv /\\ %s e. KEnv ) )" % (HK, EDEF, EOPQ))
p.done()

if __name__ == "__main__":
    import sys
    extra = sys.argv[1:] 
    open("k6b.msrc", "w").write("\n".join(L) + "\n")
    print("ok")
