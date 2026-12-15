#!/usr/bin/env python3
"""Step 4b (k24, fifteenth part): ` lwmlw ` : ` LWm ` stays in ` LW ` ;
` lamlima0 ` : the image of a point outside the domain of ` LamL ` is
empty; ` kchlw ` : the recursive field at a branch applied to the branch's
values is in ` LW ` ; ` kfcbfd ` : the body of a constructor's value is a
function from valuations to ` LW ` ; ` kcymk ` : a tree whose label has the
given root index values and whose children are coherent trees asked for
by their branches is a coherent tree with those root index values.
Writes k24o.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15c import lw1o
from k24a import KXT, SH, KSB, DM, UT, LB, LBbody, RP, NY, VQ, BR, BRbody, VY, RX, CX, CY, CO, PAR, ROOT, ZR, LAB, CHV, FCb
from k24b import Aa, Pp, Qq, Mm, Co, fo, NN, G3, G3R, KBR_H, g3_at, br_common, br_at, labs, kxtsh_q, INNER
from k24l import KVYXT_H, KVYXT_C
from k24c import HD
from k15c import EVu


def gen_lwmlw():
    p = P("lwmlw", "A node of a W-type built from sets in ` LW ` is in ` LW ` .")
    c = Ctx(p, ("A e. LW", "F e. LW"))
    aL, fL = c.get("A e. LW"), c.get("F e. LW")
    uL = c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ")
    z0 = c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")
    o1 = c.st("a1i", [lw1o(p)], "1o e. LW")
    op = c.st("syl3anc", [uL, z0, aL, p.st("gruop", [], "( ( LW e. Univ /\\ (/) e. LW /\\ A e. LW ) -> <. (/) , A >. e. LW )")], "<. (/) , A >. e. LW")
    s1 = c.st("syl2anc", [uL, op, p.st("grusn", [], "( ( LW e. Univ /\\ <. (/) , A >. e. LW ) -> { <. (/) , A >. } e. LW )")], "{ <. (/) , A >. } e. LW")
    s2 = c.st("syl2anc", [uL, o1, p.st("grusn", [], "( ( LW e. Univ /\\ 1o e. LW ) -> { 1o } e. LW )")], "{ 1o } e. LW")
    xp = c.st("syl3anc", [uL, s2, fL, p.st("gruxp", [], "( ( LW e. Univ /\\ { 1o } e. LW /\\ F e. LW ) -> ( { 1o } X. F ) e. LW )")], "( { 1o } X. F ) e. LW")
    un = c.st("syl3anc", [uL, s1, xp, p.st("gruun", [], "( ( LW e. Univ /\\ { <. (/) , A >. } e. LW /\\ ( { 1o } X. F ) e. LW ) -> ( { <. (/) , A >. } u. ( { 1o } X. F ) ) e. LW )")],
              "( { <. (/) , A >. } u. ( { 1o } X. F ) ) e. LW")
    MK = "( { <. (/) , A >. } u. ( { 1o } X. F ) )"
    ov = p.st("ovmpog", [p.st("!cong", [], "( a = A -> ( { <. (/) , a >. } u. ( { 1o } X. f ) ) = ( { <. (/) , A >. } u. ( { 1o } X. f ) ) )"),
                         p.st("!cong", [], "( f = F -> ( { <. (/) , A >. } u. ( { 1o } X. f ) ) = %s )" % MK),
                         p.st("df-lwm", [], "LWm = ( a e. _V , f e. _V |-> ( { <. (/) , a >. } u. ( { 1o } X. f ) ) )")],
              "( ( A e. _V /\\ F e. _V /\\ %s e. _V ) -> ( A LWm F ) = %s )" % (MK, MK))
    ve = c.st("syl3anc", [c.st("elexd", [aL], "A e. _V"), c.st("elexd", [fL], "F e. _V"), c.st("elexd", [un], "%s e. _V" % MK), ov], "( A LWm F ) = %s" % MK)
    c.st("eqeltrd", [ve, un], "( A LWm F ) e. LW")
    p.done()


def gen_lamlima0():
    p = P("lamlima0", "The image of a point outside the domain of ` LamL x e. A B ` is empty.")
    c = Ctx(p, ("X e. V", "-. X e. A"))
    xV, nX = c.get("X e. V"), c.get("-. X e. A")
    LM = "LamL x e. A B"
    IU = "U_ x e. A ( { x } X. B )"
    e1 = c.st("syl2anc", [xV, c.st("a1i", [p.st("vex", [], "y e. _V")], "y e. _V"), p.st("elimasng", [], "( ( X e. V /\\ y e. _V ) -> ( y e. ( %s \" { X } ) <-> <. X , y >. e. %s ) )" % (LM, LM))],
              "( y e. ( %s \" { X } ) <-> <. X , y >. e. %s )" % (LM, LM))
    e2 = p.st("eleq2i", [p.st("df-laml", [], "%s = %s" % (LM, IU))], "( <. X , y >. e. %s <-> <. X , y >. e. %s )" % (LM, IU))
    e3 = p.st("eliun", [], "( <. X , y >. e. %s <-> E. x e. A <. X , y >. e. ( { x } X. B ) )" % IU)
    e4 = p.st("opelxp", [], "( <. X , y >. e. ( { x } X. B ) <-> ( X e. { x } /\\ y e. B ) )")
    c5 = Ctx(p, ("x e. A", "( X e. { x } /\\ y e. B )"))
    xx = c5.st("syl", [c5.st("simpld", [c5.get("( X e. { x } /\\ y e. B )")], "X e. { x }"), p.st("elsni", [], "( X e. { x } -> X = x )")], "X = x")
    xa = c5.st("eqeltrd", [xx, c5.get("x e. A")], "X e. A")
    r1 = p.st("rexlimiv", [p.st("ex", [xa], "( x e. A -> ( ( X e. { x } /\\ y e. B ) -> X e. A ) )")], "( E. x e. A ( X e. { x } /\\ y e. B ) -> X e. A )")
    r0 = p.st("sylbi", [p.st("rexbii", [e4], "( E. x e. A <. X , y >. e. ( { x } X. B ) <-> E. x e. A ( X e. { x } /\\ y e. B ) )"), r1], "( E. x e. A <. X , y >. e. ( { x } X. B ) -> X e. A )")
    r2 = p.st("sylbi", [e3, r0], "( <. X , y >. e. %s -> X e. A )" % IU)
    r3 = p.st("sylbi", [e2, r2], "( <. X , y >. e. %s -> X e. A )" % LM)
    r5 = c.st("sylbid", [e1, c.st("a1i", [r3], "( <. X , y >. e. %s -> X e. A )" % LM)], "( y e. ( %s \" { X } ) -> X e. A )" % LM)
    n = c.st("mtod", [nX, r5], "-. y e. ( %s \" { X } )" % LM)
    p.st("eq0rdv", [n], "( %s -> ( %s \" { X } ) = (/) )" % (c.H, LM))
    p.done()


X1, K1 = "( 1st ` X )", "( 1st ` Y )"
DMy = DM("D", X1, K1)
VYc = VY("D", "S", "T", "Z", "<. X , Y >.")
KCHLW_H = (KVYXT_H, "V e. LW")
KCHLW_C = "( KAw ` <. V , <. %s , %s >. >. ) e. LW" % (NY(DMy), VYc)


def gen_kchlw():
    p = P("kchlw", "The recursive field value at a branch applied to the branch's values is in ` LW ` .")
    c = Ctx(p, KCHLW_H)
    g = c.get
    vy = kasm.apply(p, c, "kvyxt", KVYXT_H, KVYXT_C, {})
    VQX = VQ("D", "S", "T", "Z", "X")
    XTy = KXT(DMy, NY(DMy), "S", SH(VQX, KSB(fo(X1), K1)), UT("D", "T"))
    kR = c.st("simplrd", [vy], "%s e. %s" % (K1, RP("D", X1)))
    vX = c.st("simprld", [vy], "%s e. %s" % (VYc, XTy))
    com = br_common(p, c)
    L = labs(com)
    b = br_at(p, c, L, K1, kR, sbk="ksbkg")
    sh = kxtsh_q(p, c, DMy, b["dK"], SH(VQX, KSB(fo(X1), K1)), b["shd"], NY(DMy), b["nY"], b["kpd"], UT("D", "T"), L["ut"], VYc, vX, kv="j")
    vD = c.st("simpld", [sh], "%s e. %s" % (VYc, D2))
    c.st("syl3anc", [b["nY"], vD, g("V e. LW"), p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ V e. LW ) -> %s )" % (NY(DMy), VYc, D2, KCHLW_C))], KCHLW_C)
    p.done()


def gen_kfvlw():
    p = P("kfvlw", "A valuation's value at any set is in ` LW ` .")
    c = Ctx(p, "Z e. %s" % D2)
    zD = c.get("Z e. %s" % D2)
    zf = c.st("syl", [zD, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")
    c4 = Ctx(p, (c.t, "X e. _om"))
    a = c4.st("ffvelcdmd", [up(p, zf, "Z : _om --> LW", [c.H, c4.H]), c4.get("X e. _om")], "( Z ` X ) e. LW")
    c5 = Ctx(p, (c.t, "-. X e. _om"))
    fd = c5.st("syl", [up(p, zf, "Z : _om --> LW", [c.H, c5.H]), p.st("fdm", [], "( Z : _om --> LW -> dom Z = _om )")], "dom Z = _om")
    nd = c5.st("mtbird", [c5.get("-. X e. _om"), c5.st("eleq2d", [fd], "( X e. dom Z <-> X e. _om )")], "-. X e. dom Z")
    z0 = c5.st("syl", [nd, p.st("ndmfv", [], "( -. X e. dom Z -> ( Z ` X ) = (/) )")], "( Z ` X ) = (/)")
    b = c5.st("eqeltrd", [z0, c5.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( Z ` X ) e. LW")
    p.st("pm2.61dan", [a, b], "( %s -> ( Z ` X ) e. LW )" % c.H)
    p.done()


fJ = fo("J")
CJ = Co("J")
FC = FCb("D", "J", "S", "T")
KFCB_H = (HD[0], HD[1], ((G3, G3R), "%s e. _om" % Mm, "J e. %s" % Mm))
SHv = SH("z", fJ)
SHw = "( w e. _om |-> ( z ` ( %s +o w ) ) )" % fJ
ZRz = ZR("D", "J", "z")
LABz = LAB("D", "J", "z")
ZRu = ZRz.replace("( v e. _om |-> ", "( u e. _om |-> ").replace("( v e. ", "( u e. ").replace("suc v >.", "suc u >.").replace("( z ` v )", "( z ` u )")
assert " v " not in ZRu
LABu = "<. J , ( %s KTu %s ) >." % (ZRu, fJ)


def gen_kfcbfd():
    p = P("kfcbfd", "The body of a constructor's value is a function from valuations to ` LW ` .")
    c = Ctx(p, KFCB_H)
    g = c.get
    sS, sT, sD, sM, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("%s e. _om" % Mm), g("J e. %s" % Mm)
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    zD = c2.get("z e. %s" % D2)
    fO, bK, kpb = g3_at(p, c2, "J", L2(jM, "J e. %s" % Mm), L2(g(G3), G3))
    # the label
    c3 = Ctx(p, (c2.t, "v e. _om"))
    zf = c3.st("syl", [up(p, zD, "z e. %s" % D2, [c2.H, c3.H]), p.st("elmapi", [], "( z e. %s -> z : _om --> LW )" % D2)], "z : _om --> LW")
    zv = c3.st("ffvelcdmd", [zf, c3.get("v e. _om")], "( z ` v ) e. LW")
    IFv = ZRz[len("( v e. _om |-> "):-2]
    ifl = c3.st("ifcld", [c3.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), zv], "%s e. LW" % IFv)
    zrf = p.st("fmptd", [ifl, p.st("eqid", [], "%s = %s" % (ZRz, ZRz))], "( %s -> %s : _om --> LW )" % (c2.H, ZRz))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (ZRz, D2, ZRz))],
              "( %s e. %s <-> %s : _om --> LW )" % (ZRz, D2, ZRz))
    zrD = c2.st("sylibr", [zrf, em], "%s e. %s" % (ZRz, D2))
    TUz = "( %s KTu %s )" % (ZRz, fJ)
    tl = c2.st("syl2anc", [zrD, fO, p.st("ktulw", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. LW )" % (ZRz, D2, fJ, TUz))], "%s e. LW" % TUz)
    jo = c2.st("syl2anc", [L2(jM, "J e. %s" % Mm), L2(sM, "%s e. _om" % Mm), p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    jl = c2.st("syl", [jo, p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    uL = c2.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ")
    labl = c2.st("syl3anc", [uL, jl, tl, p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ %s e. LW ) -> %s e. LW )" % (TUz, LABz))], "%s e. LW" % LABz)
    # the shift and the alpha-renamed label
    shwD = c2.st("syl2anc", [zD, fO, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))
    cbvw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
    cbe = c2.st("a1i", [cbvw], "%s = %s" % (SHw, SHv))
    zru = p.st("cbvmptv", [p.st("!cong", [], "( v = u -> %s = %s )" % (IFv, ZRu[len("( u e. _om |-> "):-2]))], "%s = %s" % (ZRz, ZRu))
    lzu = c2.st("a1i", [p.st("ax-mp", [zru, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZRz, ZRu, LABz, LABu))], "%s = %s" % (LABz, LABu))], "%s = %s" % (LABz, LABu))
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    BXm = "( %s \" { %s } )" % (BR("D", "S", "T", SHw), LABz)
    BXw = "( %s \" { %s } )" % (BR("D", "S", "T", SHw), LABu)
    b1 = c2.st("syl", [cbe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHw, SHv, BXm, BX))], "%s = %s" % (BXm, BX))
    b2 = c2.st("syl", [lzu, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LABz, LABu, BXm, BXw))], "%s = %s" % (BXm, BXw))
    bxe = c2.st("eqtr3d", [b1, b2], "%s = %s" % (BX, BXw))
    LBw = LB("D", "S", "T", SHw)
    luV = c2.st("eqeltrrd", [lzu, c2.st("elexd", [labl], "%s e. _V" % LABz)], "%s e. _V" % LABu)
    # the image is empty outside the labels
    brb = BRbody("D", "S", "T", SHw)
    bv = c2.st("syl22anc", [L2(sD, "D e. _V"), c2.st("elexd", [L2(sS, "S e. %s" % D1)], "S e. _V"), c2.st("elexd", [L2(sT, "T e. %s" % D3)], "T e. _V"), c2.st("elexd", [shwD], "%s e. _V" % SHw),
                             p.st("kbrval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHw, BR("D", "S", "T", SHw), brb))], "%s = %s" % (BR("D", "S", "T", SHw), brb))
    im = c2.st("imaeq1d", [bv], "%s = ( %s \" { %s } )" % (BXw, brb, LABu))
    assert brb.startswith("LamL a e. %s " % LBw)
    l0 = p.st("lamlima0", [], "( ( %s e. _V /\\ -. %s e. %s ) -> ( %s \" { %s } ) = (/) )" % (LABu, LABu, LBw, brb, LABu))
    c4 = Ctx(p, (c2.t, "-. %s e. %s" % (LABu, LBw)))
    ch4 = ch2 + [c4.H]
    i0 = c4.st("syl2anc", [up(p, luV, "%s e. _V" % LABu, [c2.H, c4.H]), c4.get("-. %s e. %s" % (LABu, LBw)), l0], "( %s \" { %s } ) = (/)" % (brb, LABu))
    bx0 = c4.st("eqtrd", [c4.st("eqtrd", [up(p, bxe, "%s = %s" % (BX, BXw), [c2.H, c4.H]), up(p, im, "%s = ( %s \" { %s } )" % (BXw, brb, LABu), [c2.H, c4.H])], "%s = ( %s \" { %s } )" % (BX, brb, LABu)), i0],
                  "%s = (/)" % BX)
    nl = p.st("ex", [bx0], "( %s -> ( -. %s e. %s -> %s = (/) ) )" % (c2.H, LABu, LBw, BX))
    # BX e. LW
    KBRw = tinst(KBR_H, {"Z": SHw, "X": LABu})
    c5 = Ctx(p, (c2.t, "%s e. %s" % (LABu, LBw)))
    ch5 = ch2 + [c5.H]
    L5 = lambda lab, st: up(p, lab, st, [c2.H, c5.H])
    kb = kasm.apply(p, c5, "kbrlw", KBRw, "%s e. LW" % BXw, {"%s e. %s" % (SHw, D2): L5(shwD, "%s e. %s" % (SHw, D2)), "%s e. %s" % (LABu, LBw): c5.get("%s e. %s" % (LABu, LBw))})
    bxl1 = c5.st("eqeltrd", [L5(bxe, "%s = %s" % (BX, BXw)), kb], "%s e. LW" % BX)
    bxl0 = c4.st("eqeltrd", [bx0, c4.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % BX)
    bxl = p.st("pm2.61dan", [bxl1, bxl0], "( %s -> %s e. LW )" % (c2.H, BX))
    # the children are in LW
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)

    def pch(c6):
        ch6 = [c.H, c2.H, c6.H]
        L6 = lambda lab, st: up(p, lab, st, [c2.H, c6.H])
        yB = c6.get("y e. %s" % BX)
        yBw = c6.st("eleqtrd", [yB, L6(bxe, "%s = %s" % (BX, BXw))], "y e. %s" % BXw)
        n0 = c6.st("syl", [yB, p.st("n0i", [], "( y e. %s -> -. %s = (/) )" % (BX, BX))], "-. %s = (/)" % BX)
        lin = c6.st("mt3d", [n0, L6(nl, "( -. %s e. %s -> %s = (/) )" % (LABu, LBw, BX))], "%s e. %s" % (LABu, LBw))
        FV = "( z ` %s )" % KSB(fJ, "suc ( 1st ` y )")
        fvl = c6.st("syl", [L6(zD, "z e. %s" % D2), p.st("kfvlw", [], "( z e. %s -> %s e. LW )" % (D2, FV))], "%s e. LW" % FV)
        m = {"Z": SHw, "X": LABu, "Y": "y", "V": FV}
        kl = kasm.apply(p, c6, "kchlw", tinst(KCHLW_H, m), tsub(KCHLW_C, m),
                        {"%s e. %s" % (SHw, D2): L6(shwD, "%s e. %s" % (SHw, D2)), "%s e. %s" % (LABu, LBw): lin, "y e. %s" % BXw: yBw, "%s e. LW" % FV: fvl})
        X1u = "( 1st ` %s )" % LABu
        TUu = "( %s KTu %s )" % (ZRu, fJ)
        o1 = c6.st("syl2anc", [c6.st("elexd", [L6(jo, "J e. _om")], "J e. _V"), c6.st("a1i", [p.st("ovex", [], "%s e. _V" % TUu)], "%s e. _V" % TUu),
                               p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUu, X1u))], "%s = J" % X1u)
        S0 = tsub(KCHLW_C, m)
        S1 = S0.replace(X1u, "J")
        a1 = c6.st("mpbid", [kl, c6.st("syl", [o1, p.st("!cong", [], "( %s = J -> ( %s <-> %s ) )" % (X1u, S0, S1))], "( %s <-> %s )" % (S0, S1))], S1)
        S2 = S1.replace(LABu, LABz)
        a2 = c6.st("mpbird", [a1, c6.st("syl", [L6(lzu, "%s = %s" % (LABz, LABu)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LABz, LABu, S2, S1))], "( %s <-> %s )" % (S2, S1))], S2)
        S3 = S2.replace(SHw, SHv)
        assert S3 == "%s e. LW" % CH("y"), (S3, CH("y"))
        return c6.st("mpbid", [a2, c6.st("syl", [L6(cbe, "%s = %s" % (SHw, SHv)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (SHw, SHv, S2, S3))], "( %s <-> %s )" % (S2, S3))], S3)
    chl = ral_intro(p, c2, "y", "y", BX, lambda y: "%s e. LW" % CH(y), pch)
    HB = "LamL y e. %s %s" % (BX, CH("y"))
    hl = c2.st("syl2anc", [bxl, chl, p.st("kulaml", [], "( ( %s e. LW /\\ A. y e. %s %s e. LW ) -> %s e. LW )" % (BX, BX, CH("y"), HB))], "%s e. LW" % HB)
    TR = "( %s LWm %s )" % (LABz, HB)
    trl = c2.st("syl2anc", [labl, hl, p.st("lwmlw", [], "( ( %s e. LW /\\ %s e. LW ) -> %s e. LW )" % (LABz, HB, TR))], "%s e. LW" % TR)
    IFz = "if ( %s = (/) , (/) , %s )" % (EVu, TR)
    assert FC == "( z e. %s |-> %s )" % (D2, IFz), FC[:300]
    vl = c2.st("ifcld", [c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), trl], "%s e. LW" % IFz)
    ff = p.st("fmptd", [vl, p.st("eqid", [], "%s = %s" % (FC, FC))], "( %s -> %s : %s --> LW )" % (c.H, FC, D2))
    m2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2), p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FC, FD, FC, D2))],
              "( %s e. %s <-> %s : %s --> LW )" % (FC, FD, FC, D2))
    c.st("sylibr", [ff, m2], "%s e. %s" % (FC, FD))
    p.done()


def gen_lwmroot2g():
    p = P("lwmroot2g", "The label of a constructor value.")
    base = p.st("lwmroot2", [p.st("vex", [], "a e. _V"), p.st("vex", [], "f e. _V")], "U. ( ( a LWm f ) \" { (/) } ) = a")
    p.st("vtocl2g", [p.st("!cong", [], "( a = A -> ( U. ( ( a LWm f ) \" { (/) } ) = a <-> U. ( ( A LWm f ) \" { (/) } ) = A ) )"),
                     p.st("!cong", [], "( f = F -> ( U. ( ( A LWm f ) \" { (/) } ) = A <-> U. ( ( A LWm F ) \" { (/) } ) = A ) )"), base],
         "( ( A e. V /\\ F e. W ) -> U. ( ( A LWm F ) \" { (/) } ) = A )")
    p.done()


BXg = "( %s \" { X } )" % BR("D", "S", "T", "Z")
COHg = "A. b e. %s %s = %s" % (BXg, RX("D", "S", "T", "Z", ROOT("( F ` b )")), CX("D", "S", "T", "Z", "<. X , b >."))
KCYMK_H = ((("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), ("Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")), ("F e. ( %s ^m %s )" % (CO("D", "S", "T", "Z"), BXg), COHg)),
           ("%s = Z" % PAR("D", "W"), "%s = ( i e. %s |-> ( W ` i ) )" % (RX("D", "S", "T", "Z", "X"), Qq)))
TRg = "( X LWm LamL y e. %s ( F ` y ) )" % BXg
KCYMK_C = "%s e. %s" % (TRg, CY("D", "S", "T", "W"))


def gen_kcymk():
    p = P("kcymk", "A tree built by the constructor from a label with the given root index values and coherent children asked for by their branches is a coherent tree with those root index values.")
    c = Ctx(p, KCYMK_H)
    co = kasm.apply(p, c, "kcocl", KCYMK_H[0], "%s e. %s" % (TRg, CO("D", "S", "T", "Z")), {})
    pe = c.get("%s = Z" % PAR("D", "W"))
    rxe = c.get("%s = ( i e. %s |-> ( W ` i ) )" % (RX("D", "S", "T", "Z", "X"), Qq))
    PW = PAR("D", "W")
    coW = c.st("eleqtrrd", [co, c.st("syl", [pe, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PW, CO("D", "S", "T", PW), CO("D", "S", "T", "Z")))], "%s = %s" % (CO("D", "S", "T", PW), CO("D", "S", "T", "Z")))],
               "%s e. %s" % (TRg, CO("D", "S", "T", PW)))
    HBg = "LamL y e. %s ( F ` y )" % BXg
    xV = c.st("elexd", [c.get("X e. %s" % LB("D", "S", "T", "Z"))], "X e. _V")
    bxV = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BR("D", "S", "T", "Z")), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BR("D", "S", "T", "Z"), BXg))], "%s e. _V" % BXg)], "%s e. _V" % BXg)
    hV = c.st("syl2anc", [bxV, c.st("a1i", [p.st("rgenw", [p.st("fvex", [], "( F ` y ) e. _V")], "A. y e. %s ( F ` y ) e. _V" % BXg)], "A. y e. %s ( F ` y ) e. _V" % BXg),
                          p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( F ` y ) e. _V ) -> %s e. _V )" % (BXg, BXg, HBg))], "%s e. _V" % HBg)
    rt = c.st("syl2anc", [xV, hV, p.st("lwmroot2g", [], "( ( X e. _V /\\ %s e. _V ) -> %s = X )" % (HBg, ROOT(TRg)))], "%s = X" % ROOT(TRg))
    r1 = c.st("syl", [pe, p.st("!cong", [], "( %s = Z -> %s = %s )" % (PW, RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", ROOT(TRg))))], "%s = %s" % (RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", ROOT(TRg))))
    r2 = c.st("syl", [rt, p.st("!cong", [], "( %s = X -> %s = %s )" % (ROOT(TRg), RX("D", "S", "T", "Z", ROOT(TRg)), RX("D", "S", "T", "Z", "X")))], "%s = %s" % (RX("D", "S", "T", "Z", ROOT(TRg)), RX("D", "S", "T", "Z", "X")))
    rx = c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RX("D", "S", "T", PW, ROOT(TRg)), RX("D", "S", "T", "Z", "X"))), rxe], "%s = ( i e. %s |-> ( W ` i ) )" % (RX("D", "S", "T", PW, ROOT(TRg)), Qq))
    CYW = CY("D", "S", "T", "W")
    assert CYW == "{ t e. %s | %s = ( i e. %s |-> ( W ` i ) ) }" % (CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT("t")), Qq), CYW
    el = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s = ( i e. %s |-> ( W ` i ) ) <-> %s = ( i e. %s |-> ( W ` i ) ) ) )" % (TRg, RX("D", "S", "T", PW, ROOT("t")), Qq, RX("D", "S", "T", PW, ROOT(TRg)), Qq))],
              "( %s e. %s <-> ( %s e. %s /\\ %s = ( i e. %s |-> ( W ` i ) ) ) )" % (TRg, CYW, TRg, CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT(TRg)), Qq))
    c.st("sylibr", [c.st("jca", [coW, rx], "( %s e. %s /\\ %s = ( i e. %s |-> ( W ` i ) ) )" % (TRg, CO("D", "S", "T", PW), RX("D", "S", "T", PW, ROOT(TRg)), Qq)), el], KCYMK_C)
    p.done()


if __name__ == "__main__":
    gen_lwmlw()
    gen_lamlima0()
    gen_kchlw()
    gen_kfvlw()
    gen_kfcbfd()
    gen_lwmroot2g()
    gen_kcymk()
    open("k24o.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k24o.msrc")
