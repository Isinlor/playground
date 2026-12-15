#!/usr/bin/env python3
"""v2 (k98, tenth part): the constructor fact ` HC ` for a constructor of an
original former, through ` KTw ` (k84g's argument).  kgvcw: the restored
constant values ` V = TT ( M' , T' ) ` give an original constructor (owner
in ` N ` ) the value ` VCJ ` of ` T' ` .  kfcnfdw: k94b's body of an original
constructor's value is a function from valuations to ` LW ` .  khciiiw: for
a constructor of an original former, at a valuation ` e ` of its minor
premise at Step 4c's model, the constructor's value applied to the fields
is the restored value applied to the converted fields ` FVC ( b , e ) ` :
the former is the body ` FCx ` at the rebased fields ( ` khci ` ); the
restored value is ` kontypw ` 's curried function over the declared type,
which at the ` GQ ` -converted and rebased fields (a valuation of the
declared type's fields, ` kontgxw ` ) is ` FCx ` at ` WH ` of them
( ` kcuapp ` ), the rebased fields ( ` kontgiw ` ); the converted fields
agree with the converted and rebased ones below the field count
( ` kfvcw ` , ` kawext ` ).  Writes k98j.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, eq_sub
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k41h import NF, Mm, Ks, Os, Ie
from k43g import FC, FCx, IFz, IFh
from k44m import grp
from k40g import KFCB_H
from k92f import GQ as GG, CVQ as CVG
from k64b import RB
from k93b import xtsh_l
from k94b import FCN, WH, HB, FD
from k97i import ORC, VCJ, VALJ, E1
from k97j import H_IC, H_NC, G_C
from k82c import TTp, H_MD, H_CF, DXb
import k43g
import k83e
import k98f
import k98g
from k98h import KONTG_CTX, KONTGX_C, XH
from k98i import HQ, HQ1, CG1, KONTGI_C
del kh.L[:]

om = lambda x: "%s e. _om" % x

# kgvc
KJ = Ks("J")
KGVC_H = (("V = %s" % TTp, H_MD), (H_IC, H_CF), (G_C, H_NC, "J e. %s" % ORC))
KGVC_C = "( V ` %s ) = %s" % (KJ, VCJ("J"))


def gen_kgvcw():
    p = P("kgvcw", "The restored constant values of the nested step give an original constructor the curried value of its declared type over the auxiliary constructor's body.")
    c = Ctx(p, KGVC_H)
    g = c.get
    used = set(c.H.split()) | set(KGVC_C.split())
    EV, JV = [v for v in ("e0", "f1", "g0", "g1", "h0", "h1", "q0", "r0", "c'", "f'") if v not in used][:2]
    er = p.st("elrab", [p.st("!cong", [], "( %s = J -> ( %s e. N <-> %s e. N ) )" % (E1, Os(E1), Os("J")))], "( J e. %s <-> ( J e. %s /\\ %s e. N ) )" % (ORC, Mm, Os("J")))
    jb = c.st("sylib", [g("J e. %s" % ORC), er], "( J e. %s /\\ %s e. N )" % (Mm, Os("J")))
    jM = c.st("simpld", [jb], "J e. %s" % Mm)
    oN = c.st("simprd", [jb], "%s e. N" % Os("J"))
    kO = rsp_at(p, c, "j", "J", Mm, lambda j: "%s e. _om" % Ks(j), g(H_NC), jM)
    # the constructor's name is not a former's name
    EB = lambda e: "( -. %s e. N /\\ %s = %s )" % (e, KJ, Ie(e))
    CFJ = "A. k e. %s -. %s = %s" % (NF, KJ, Ie("k"))
    cf = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s -. %s = %s" % (NF, Ks(j), Ie("k")), g(H_CF), jM)

    def pe(ce):
        ne = rsp_at(p, ce, "k", EV, NF, lambda k: "-. %s = %s" % (KJ, Ie(k)), up(p, cf, CFJ, [c.H, ce.H]), ce.get("%s e. %s" % (EV, NF)))
        return ce.st("intnand", [ne], "-. %s" % EB(EV))
    na = ral_intro(p, c, "e", EV, NF, lambda e: "-. %s" % EB(e), pe)
    nA = c.st("sylib", [na, p.st("ralnex", [], "( A. e e. %s -. %s <-> -. E. e e. %s %s )" % (NF, EB("e"), NF, EB("e")))], "-. E. e e. %s %s" % (NF, EB("e")))
    # nor the name of another constructor (one with an auxiliary owner)
    JB = lambda j: "( -. %s e. N /\\ %s = %s )" % (Os(j), KJ, Ks(j))
    ICB = lambda k: "( %s = %s -> J = %s )" % (KJ, Ks(k), k)
    ICJ = "A. k e. %s %s" % (Mm, ICB("k"))
    ic = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s ( %s = %s -> %s = k )" % (Mm, Ks(j), Ks("k"), j), g(H_IC), jM)

    def pj_(cj):
        jv = cj.get("%s e. %s" % (JV, Mm))
        im1 = rsp_at(p, cj, "k", JV, Mm, ICB, up(p, ic, ICJ, [c.H, cj.H]), jv)
        ck = Ctx(p, (cj.t, "%s = %s" % (KJ, Ks(JV))))
        jq = ck.st("mpd", [ck.get("%s = %s" % (KJ, Ks(JV))), up(p, im1, ICB(JV), [cj.H, ck.H])], "J = %s" % JV)
        bi = ck.st("syl", [jq, p.st("!cong", [], "( J = %s -> ( %s e. N <-> %s e. N ) )" % (JV, Os("J"), Os(JV)))], "( %s e. N <-> %s e. N )" % (Os("J"), Os(JV)))
        o2 = ck.st("mpbid", [up(p, oN, "%s e. N" % Os("J"), [c.H, cj.H, ck.H]), bi], "%s e. N" % Os(JV))
        i2 = p.st("ex", [o2], "( %s -> ( %s = %s -> %s e. N ) )" % (cj.H, KJ, Ks(JV), Os(JV)))
        i3 = cj.st("con3d", [i2], "( -. %s e. N -> -. %s = %s )" % (Os(JV), KJ, Ks(JV)))
        return cj.st("sylib", [i3, p.st("imnan", [], "( ( -. %s e. N -> -. %s = %s ) <-> -. %s )" % (Os(JV), KJ, Ks(JV), JB(JV)))], "-. %s" % JB(JV))
    nb = ral_intro(p, c, "j", JV, Mm, lambda j: "-. %s" % JB(j), pj_)
    nB = c.st("sylib", [nb, p.st("ralnex", [], "( A. j e. %s -. %s <-> -. E. j e. %s %s )" % (Mm, JB("j"), Mm, JB("j")))], "-. E. j e. %s %s" % (Mm, JB("j")))
    EA, EJ = "E. e e. %s %s" % (NF, EB("e")), "E. j e. %s %s" % (Mm, JB("j"))
    DX = DXb(KJ)
    assert DX == "( %s \\/ %s )" % (EA, EJ)
    nD = c.st("sylibr", [c.st("jca", [nA, nB], "( -. %s /\\ -. %s )" % (EA, EJ)), p.st("ioran", [], "( -. %s <-> ( -. %s /\\ -. %s ) )" % (DX, EA, EJ))], "-. %s" % DX)
    rs = p.st("rspcv", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (KJ, DXb("k"), DX))], "( %s e. dom M' -> ( %s -> %s ) )" % (KJ, H_MD, DX))
    imc = c.st("syl", [g(H_MD), p.st("com12", [rs], "( %s -> ( %s e. dom M' -> %s ) )" % (H_MD, KJ, DX))], "( %s e. dom M' -> %s )" % (KJ, DX))
    nd = c.st("mtod", [nD, imc], "-. %s e. dom M'" % KJ)
    # so the restored value is T' 's
    IFo = lambda o: "if ( %s e. dom M' , ( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) , ( T' ` %s ) )" % (o, D1, o, R0, o)
    assert TTp == "( o e. _om |-> %s )" % IFo("o")
    ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) e. _V" % (D1, KJ, R0)), p.st("fvex", [], "( T' ` %s ) e. _V" % KJ)], "%s e. _V" % IFo(KJ))
    fv = c.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (KJ, IFo("o"), IFo(KJ))), p.st("eqid", [], "%s = %s" % (TTp, TTp)), ifV], "( %s e. _om -> ( %s ` %s ) = %s )" % (KJ, TTp, KJ, IFo(KJ)))],
              "( %s ` %s ) = %s" % (TTp, KJ, IFo(KJ)))
    v1 = c.st("eqtrd", [c.st("fveq1d", [g("V = %s" % TTp)], "( V ` %s ) = ( %s ` %s )" % (KJ, TTp, KJ)), fv], "( V ` %s ) = %s" % (KJ, IFo(KJ)))
    v2 = c.st("eqtrd", [v1, c.st("iffalsed", [nd], "%s = ( T' ` %s )" % (IFo(KJ), KJ))], "( V ` %s ) = ( T' ` %s )" % (KJ, KJ))
    gc = rsp_at(p, c, "j", "J", ORC, lambda j: "( T' ` %s ) = %s" % (Ks(j), VCJ(j)), g(G_C), g("J e. %s" % ORC))
    c.st("eqtrd", [v2, gc], KGVC_C)
    p.done()


# kfcnfdw: kontypw's body is a function from valuations to LW
assert HB not in set(tstr(KFCB_H).split())


def gen_kfcnfdw():
    p = P("kfcnfdw", "The body of an original constructor's value, the auxiliary constructor's body at ` WH ` of the argument, is a function from valuations to ` LW ` .")
    c = Ctx(p, KFCB_H)
    fcD = kasm.apply(p, c, "kmfcbfd", KFCB_H, "%s e. %s" % (FC, FD), {})
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (IFz, IFh))], "%s = %s" % (FC, FCx))
    fcxD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FC, FCx)), fcD], "%s e. %s" % (FCx, FD))
    ch = Ctx(p, (c.t, "%s e. %s" % (HB, D2)))
    fl = ch.st("syl", [up(p, fcxD, "%s e. %s" % (FCx, FD), [c.H, ch.H]), p.st("kfvlwd", [], "( %s e. %s -> ( %s ` %s ) e. LW )" % (FCx, FD, FCx, WH(HB)))], "( %s ` %s ) e. LW" % (FCx, WH(HB)))
    fm = p.st("fmptd", [fl, p.st("eqid", [], "%s = %s" % (FCN, FCN))], "( %s -> %s : %s --> LW )" % (c.H, FCN, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FCN, FD, FCN, D2))], "( %s e. %s <-> %s : %s --> LW )" % (FCN, FD, FCN, D2))
    c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (FCN, FD, FCN, D2))], "%s e. %s" % (FCN, FD))
    p.done()


# khciii
fJ, CJ, Pp, OJ = k43g.fJ, k43g.CJ, k43g.Pp, k43g.OJ
KHCI1_H, KHCI1_C = k98g.KHCI1_H, k98g.KHCI1_C
XC = "( C\" ` J )"
MX = {"P": XC}
# the restored value at the constructor's name, with its bound level variable renamed away from s
VALJ1 = tsub(VALJ("J"), {"s": "s1"})
VCJ1 = "( s1 e. %s |-> %s )" % (D1, VALJ1)
assert VCJ("J") == "( s e. %s |-> %s )" % (D1, VALJ("J")) and "s1" not in VALJ("J").split()
VCJF = "( V0 ` %s ) = %s" % (KJ, VCJ1)
_L = []
for _l in (leaves(KHCI1_H) + [tinst(l, MX) for l in leaves(KONTG_CTX) if l != "X e. %s" % XH] + leaves(k98f.KFVC_H) + ["Z = %s" % R0, VCJF]):
    if _l not in _L:
        _L.append(_l)
KHCIII_H = grp(_L)
XTW = k98f.XTW
FV, FVp, RBF, FVC = k83e.FV, k83e.FVp, k83e.RBF, k98f.FVC
RBF2 = lambda e: tsub(RBF(e), {"u": "r1"})
KUS = k83e.KUS
KVS0 = k98g.KVS0
X3 = lambda e: AW(KUS, fJ, FV(e))
Y_ = k98g.Y_
assert ("( %s e. N -> %s = %s )" % (OJ, X3("e"), Y_("b", "e"))) in k98f.HCJ1
HB3 = lambda b, e: "%s = %s" % (X3(e), Y_(b, e))
KHCIII_C = "A. b e. %s A. a e. %s A. e e. %s %s" % (D2, D2, XTW("a"), HB3("b", "e"))
VALJ_S = tinst(VALJ("J"), {"s": "S"})
assert VALJ_S == "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. Z , U >. >. >. >. )" % (XC, fJ, FCN)
XQx = "( ( KXt ` %s ) ` <. %s , <. S , <. Z , U >. >. >. )" % (XC, fJ)


def gen_khciiiw():
    p = P("khciiiw", "v2: for a constructor of an original former, the constructor's value at a minor premise valuation's fields is the restored value of the constructor applied to the converted fields.")
    c = Ctx(p, KHCIII_H)
    g = c.get
    used = set(c.H.split()) | set(KHCIII_C.split()) | set(["r1", "u1", "i1"])
    BV, AV, EV, OV = [[v for v in cands if v not in used][0] for cands in (("q0", "y0", "z0"), ("d1", "f1", "g1"), ("e0", "e1"), ("t0", "m0"))]
    hci = kasm.apply(p, c, "khci", KHCI1_H, KHCI1_C, {})
    kfv = kasm.apply(p, c, "kfvcw", k98f.KFVC_H, k98f.KFVC_C, {})
    zr = g("Z = %s" % R0)
    sS, sU, sZ = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2)
    cK, vnp = g("%s e. KEx" % CJ), g("%s = (/)" % Pp)
    xcK, kpx = g("%s e. KEx" % XC), g(KPS(XC, fJ))
    fO = k43g.g3_at(p, c, "J", g("J e. %s" % k43g.Mm), g(k43g.G3))[0]
    # the fields' valuations: no parameters, Z is R0
    PF = "( %s +o %s )" % (Pp, fJ)
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))], "%s = %s" % (PF, fJ))
    BDC = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
    bd = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = ( ( KBd ` %s ) ` (/) )" % (BDC, CJ)), c.st("syl", [cK, p.st("kbd0", [], "( %s e. KEx -> ( ( KBd ` %s ) ` (/) ) = %s )" % (CJ, CJ, CJ))], "( ( KBd ` %s ) ` (/) ) = %s" % (CJ, CJ))], "%s = %s" % (BDC, CJ))
    XTBS = "( ( KXt ` %s ) ` <. %s , <. S , <. Z , U >. >. >. )" % (BDC, fJ)
    assert XTBS == XH
    e1 = c.st("fveq2d", [c.st("eqcomd", [bd], "%s = %s" % (CJ, BDC))], "( KXt ` %s ) = ( KXt ` %s )" % (CJ, BDC))
    o1 = c.st("opeq1d", [c.st("eqcomd", [zr], "%s = Z" % R0)], "<. %s , U >. = <. Z , U >." % R0)
    o2 = c.st("opeq2d", [o1], "<. S , <. %s , U >. >. = <. S , <. Z , U >. >." % R0)
    o3 = c.st("opeq12d", [pf, o2], "<. %s , <. S , <. %s , U >. >. >. = <. %s , <. S , <. Z , U >. >. >." % (PF, R0, fJ))
    xeq = c.st("fveq12d", [e1, o3], "%s = %s" % (k43g.XTC, XTBS))
    # kontyp's body is a function from valuations to LW
    fnD = kasm.apply(p, c, "kfcnfdw", KFCB_H, "%s e. %s" % (FCN, FD), {})
    # the curried value applied to a valuation of X 's fields is the body there (kcuapp)
    XTe = lambda e, r: "( ( KXt ` %s ) ` <. %s , <. S , <. %s , U >. >. >. )" % (e, fJ, r)
    CUe = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (e, fJ, FCN, r)
    QB = lambda e, r: "A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q )" % (XTe(e, r), CUe(e, r), fJ, FCN)
    RBq = lambda e: lambda r: "( %s -> %s )" % (KPS(e, fJ), QB(e, r))
    EBq = lambda e: "A. r e. %s %s" % (D2, RBq(e)("r"))
    KCA = "( %s -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (om(fJ), D1, D3, FCN, FD, EBq("e"))
    kc0 = c.st("sylc", [fO, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fnD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCN, FD)), p.st("kcuapp", [], KCA)],
                "A. e e. KEx %s" % EBq("e"))
    kc1 = rsp_at(p, c, "e", XC, "KEx", EBq, kc0, xcK)
    kc2 = rsp_at(p, c, "r", "Z", D2, RBq(XC), kc1, sZ)
    kc3 = c.st("mpd", [kpx, kc2], QB(XC, "Z"))
    assert CUe(XC, "Z") == VALJ_S and XTe(XC, "Z") == XQx
    KQB = lambda q: "( KAw ` <. %s , <. %s , %s >. >. ) = ( %s ` %s )" % (VALJ_S, fJ, q, FCN, q)
    # the restored value at the constructor's name is the curried value
    VCS = "( %s ` S )" % VCJ1
    vs1 = c.st("fveq1d", [g(VCJF)], "%s = %s" % (KVS0, VCS))
    vs2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s1 = S -> %s = %s )" % (VALJ1, VALJ_S)), p.st("eqid", [], "%s = %s" % (VCJ1, VCJ1)), p.st("fvex", [], "%s e. _V" % VALJ_S)],
                                       "( S e. %s -> %s = %s )" % (D1, VCS, VALJ_S))], "%s = %s" % (VCS, VALJ_S))
    vsq = c.st("eqtrd", [vs1, vs2], "%s = %s" % (KVS0, VALJ_S))

    def pb(c2):
        def pa(c3):
            def pe(c4):
                ch4 = [c.H, c2.H, c3.H, c4.H]
                L = lambda lab, st: up(p, lab, st, ch4)
                eX = c4.get("%s e. %s" % (EV, XTW(AV)))
                a4, b4 = c4.get("%s e. %s" % (AV, D2)), c4.get("%s e. %s" % (BV, D2))
                HCB = lambda e: tinst(k83e.HCIb(e), {"W": "W1"})
                h1 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCB("e")), L(hci, KHCI1_C), a4)
                h2 = rsp_at(p, c4, "e", EV, XTW(AV), HCB, h1, eX)
                # rename the rebased fields' binder away from the lemmas' bound variables
                RB0, RB_ = RBF(EV), RBF2(EV)
                assert RB0.split().count("u") == 4 and "r1" not in RB0.split()
                IU = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, FVp(EV), u, R0, u, fJ)
                assert RB0 == "( u e. _om |-> %s )" % IU("u") and RB_ == "( r1 e. _om |-> %s )" % IU("r1")
                rbeq = c4.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u = r1 -> %s = %s )" % (IU("u"), IU("r1")))], "%s = %s" % (RB0, RB_))], "%s = %s" % (RB0, RB_))
                rbX = c4.st("eqeltrrd", [rbeq, c4.st("simp1d", [h2], "%s e. %s" % (RB0, k43g.XTC))], "%s e. %s" % (RB_, k43g.XTC))
                FCB = "( %s ` %s )" % (FCx, RB_)
                kaw = c4.st("eqtrd", [c4.st("simp2d", [h2], "%s = ( %s ` %s )" % (X3(EV), FCx, RB0)), c4.st("fveq2d", [rbeq], "( %s ` %s ) = %s" % (FCx, RB0, FCB))], "%s = %s" % (X3(EV), FCB))
                xtb = c4.st("eleqtrd", [rbX, L(xeq, "%s = %s" % (k43g.XTC, XTBS))], "%s e. %s" % (RB_, XH))
                # the converted and rebased fields: a valuation of X 's fields, whose WH is the rebased fields
                mQ = {"X": RB_, "P": XC}
                H1 = tinst(HQ, {"X": RB_})
                H1r = tinst(HQ1, {"X": RB_})
                gx = kasm.apply(p, c4, "kontgxw", tinst(KONTG_CTX, mQ), tinst(KONTGX_C, mQ), {"%s e. %s" % (RB_, XH): xtb})
                assert tinst(KONTGX_C, mQ) == "%s e. %s" % (H1, XQx)
                WHr = tinst(WH(HB), {HB: H1r})
                gi = kasm.apply(p, c4, "kontgiw", tinst(KONTG_CTX, mQ), tinst(KONTGI_C, mQ), {"%s e. %s" % (RB_, XH): xtb})
                assert tinst(KONTGI_C, mQ) == "%s = %s" % (WHr, RB_)
                CGr = tinst(CVG(fJ, "X"), {"X": RB_})
                CG1r = tinst(CG1, {"X": RB_})
                IFGr = lambda j: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (j, fJ, GG, fJ, j, RB_, j, RB_, j)
                assert CGr == "( i e. _om |-> %s )" % IFGr("i") and CG1r == "( i1 e. _om |-> %s )" % IFGr("i1")
                cg = c4.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( i = i1 -> %s = %s )" % (IFGr("i"), IFGr("i1")))], "%s = %s" % (CGr, CG1r))], "%s = %s" % (CGr, CG1r))
                hqa, HQA = eq_sub(p, c4, cg, CGr, CG1r, H1)
                IFRr = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CG1r, u, u, fJ)
                assert HQA == "( u e. _om |-> %s )" % IFRr("u") and H1r == "( u1 e. _om |-> %s )" % IFRr("u1")
                hqb = c4.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u = u1 -> %s = %s )" % (IFRr("u"), IFRr("u1")))], "%s = %s" % (HQA, H1r))], "%s = %s" % (HQA, H1r))
                hr = c4.st("eqtrd", [hqa, hqb], "%s = %s" % (H1, H1r))
                h1rX = c4.st("eqeltrrd", [hr, gx], "%s e. %s" % (H1r, XQx))
                xs = xtsh_l(p, c4, XC, L(xcK, "%s e. KEx" % XC), "Z", L(sZ, "Z e. %s" % D2), fJ, L(fO, om(fJ)), L(kpx, KPS(XC, fJ)), "S", L(sS, "S e. %s" % D1), "U", L(sU, "U e. %s" % D3), H1, gx)
                h1D = c4.st("simpld", [xs], "%s e. %s" % (H1, D2))
                h1rD = c4.st("eqeltrrd", [hr, h1D], "%s e. %s" % (H1r, D2))
                kq = rsp_at(p, c4, "q", H1r, XQx, KQB, L(kc3, QB(XC, "Z")), h1rX)
                fv = c4.st("syl", [h1rD, p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (HB, H1r, FCx, WH(HB), FCx, WHr)), p.st("eqid", [], "%s = %s" % (FCN, FCN)),
                                                         p.st("fvex", [], "( %s ` %s ) e. _V" % (FCx, WHr))], "( %s e. %s -> ( %s ` %s ) = ( %s ` %s ) )" % (H1r, D2, FCN, H1r, FCx, WHr))],
                           "( %s ` %s ) = ( %s ` %s )" % (FCN, H1r, FCx, WHr))
                fw = c4.st("fveq2d", [gi], "( %s ` %s ) = %s" % (FCx, WHr, FCB))
                CC = AW(VALJ_S, fJ, H1r)
                cb = c4.st("eqtrd", [c4.st("eqtrd", [kq, fv], "%s = ( %s ` %s )" % (CC, FCx, WHr)), fw], "%s = %s" % (CC, FCB))
                # the converted fields agree with the converted and rebased ones below the field count
                FVb = k98f.FVCb
                f1 = rsp_at(p, c4, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), FVb(b, "e")), L(kfv, k98f.KFVC_C), b4)
                f2 = rsp_at(p, c4, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), FVb(BV, "e")), f1, a4)
                f3 = rsp_at(p, c4, "e", EV, XTW(AV), lambda e: FVb(BV, e), f2, eX)
                FVc = FVC(BV, EV)
                CVR0 = k98f.CVR(EV)
                cvq, CVQ = eq_sub(p, c4, rbeq, RB0, RB_, CVR0)
                assert CVQ == CGr
                AGc = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (fJ, FVc, CVR0)
                fvD = c4.st("simpld", [f3], "%s e. %s" % (FVc, D2))
                ag0 = c4.st("simprd", [f3], AGc)
                IFH = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CGr, u, u, fJ)
                assert H1 == "( u e. _om |-> %s )" % IFH("u")
                AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, H1, o)

                def po(c5):
                    oF = c5.get("%s e. %s" % (OV, fJ))
                    oO = c5.st("syl2anc", [oF, up(p, fO, om(fJ), ch4 + [c5.H]), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, fJ, fJ, OV))], om(OV))
                    ifx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (CGr, OV)), p.st("fvex", [], "( Z ` ( KSb ` <. %s , %s >. ) ) e. _V" % (OV, fJ))], "%s e. _V" % IFH(OV))
                    r1_ = c5.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (OV, IFH("u"), IFH(OV))), p.st("eqid", [], "%s = %s" % (H1, H1)), ifx],
                                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, H1, OV, IFH(OV)))], "( %s ` %s ) = %s" % (H1, OV, IFH(OV)))
                    r2_ = c5.st("iftrued", [oF], "%s = ( %s ` %s )" % (IFH(OV), CGr, OV))
                    a0 = rsp_at(p, c5, "o", OV, fJ, lambda o: "( %s ` %s ) = ( %s ` %s )" % (FVc, o, CVR0, o), up(p, ag0, AGc, [c4.H, c5.H]), oF)
                    a1 = c5.st("eqtrd", [a0, c5.st("fveq1d", [up(p, cvq, CVQ_S, [c4.H, c5.H])], "( %s ` %s ) = ( %s ` %s )" % (CVR0, OV, CGr, OV))], "( %s ` %s ) = ( %s ` %s )" % (FVc, OV, CGr, OV))
                    return c5.st("eqtr4d", [a1, c5.st("eqtrd", [r1_, r2_], "( %s ` %s ) = ( %s ` %s )" % (H1, OV, CGr, OV))], AGb(OV))
                CVQ_S = "%s = %s" % (CVR0, CGr)
                ag = ral_intro(p, c4, "o", OV, fJ, AGb, po)
                BA = lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , b >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (D2, fJ, H1, a, fJ, a, fJ, H1)
                BB = lambda b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (fJ, b, H1, VALJ_S, fJ, b, VALJ_S, fJ, H1)
                KX = "( %s -> ( %s e. %s -> A. a e. _V %s ) )" % (om(fJ), H1, D2, BA("a"))
                kx = c4.st("sylc", [L(fO, om(fJ)), h1D, p.st("kawext", [], KX)], "A. a e. _V %s" % BA("a"))
                k1 = rsp_at(p, c4, "a", VALJ_S, "_V", BA, kx, c4.st("a1i", [p.st("fvex", [], "%s e. _V" % VALJ_S)], "%s e. _V" % VALJ_S))
                k2 = rsp_at(p, c4, "b", FVc, D2, BB, k1, fvD)
                kw = c4.st("mpd", [ag, k2], "%s = %s" % (AW(VALJ_S, fJ, FVc), AW(VALJ_S, fJ, H1)))
                kw2, KW2 = eq_sub(p, c4, hr, H1, H1r, AW(VALJ_S, fJ, H1))
                assert KW2 == CC
                kw3 = c4.st("eqtrd", [kw, kw2], "%s = %s" % (AW(VALJ_S, fJ, FVc), CC))
                ve, VE = eq_sub(p, c4, L(vsq, "%s = %s" % (KVS0, VALJ_S)), KVS0, VALJ_S, Y_(BV, EV))
                assert VE == AW(VALJ_S, fJ, FVc) and Y_(BV, EV) == AW(KVS0, fJ, FVc)
                s1 = c4.st("eqtr4d", [kaw, cb], "%s = %s" % (X3(EV), CC))
                s2 = c4.st("eqtr4d", [s1, kw3], "%s = %s" % (X3(EV), AW(VALJ_S, fJ, FVc)))
                return c4.st("eqtr4d", [s2, ve], HB3(BV, EV))
            return ral_intro(p, c3, "e", EV, XTW(AV), lambda e: HB3(BV, e), pe)
        return ral_intro(p, c2, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HB3(BV, "e")), pa)
    ral_intro(p, c, "b", BV, D2, lambda b: "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HB3(b, "e")), pb)
    p.done()


if __name__ == "__main__":
    gen_kgvcw()
    gen_kfcnfdw()
    gen_khciiiw()
    open("k98j.msrc", "w").write("\n".join(kh.L) + "\n")
