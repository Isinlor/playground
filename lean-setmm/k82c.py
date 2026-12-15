#!/usr/bin/env python3
"""Step 4d (k82, third part): kynpw, the old names with the original
formers' names form a set of natural numbers; kagyn, Step 4c's model ` U `
and the new model ` T' ` agree there; kgv, the restored constant values
` V = TT ( M' , T' ) ` of the nested step: an assignment that agrees with
Step 4c's model ` U ` on the old names and the original formers' names (the
template names, the new constructors' and the recursors' names are fresh),
and gives an auxiliary former's name the value of its template, which is
closed and mentions only old names and the original formers' names, so its
value is the same at ` U ` and at any valuation ( ` krstmd ` , ` kiclo ` ,
` kinmo ` with ` kagyn ` ).  Writes k82c.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import D1, D2, D3, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k41h import NF, Mm, Ks, Os, Ie
from k43e import INM
from k48b import not_ran
from k71b import TT
from k82a import ORC
from k82b import MPC, MPR, Y0, G_O
from k81c import YNEW, TN
del kh.L[:]

TTp = tinst(TT, {"M": "M'", "T": "T'"})
DE = "dom ( 1st ` E )"
H_ED = "%s e. ~P _om" % DE
H_IF = "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (NF, NF, Ie("j"), Ie("k"))
H_FE = "A. j e. %s -. %s e. %s" % (NF, Ie("j"), DE)
H_CE = "A. j e. %s -. %s e. %s" % (Mm, Ks("j"), DE)
H_RE = "A. j e. %s -. ( R ` j ) e. %s" % (NF, DE)
H_CF = "A. j e. %s A. k e. %s -. %s = %s" % (Mm, NF, Ks("j"), Ie("k"))
H_RF = "A. j e. %s A. k e. %s -. ( R ` j ) = %s" % (NF, NF, Ie("k"))
H_NS = "N C_ %s" % NF
H_85 = "A. k e. dom M' ( M' ` k ) e. KEx"
MFb = lambda t: "( -. %s e. N -> ( %s e. dom M' /\\ ( M' ` %s ) = ( C ` %s ) ) )" % (t, Ie(t), Ie(t), t)
H_MF = "A. t e. %s %s" % (NF, MFb("t"))
DXb = lambda k: "( E. e e. %s ( -. e e. N /\\ %s = %s ) \\/ E. j e. %s ( -. %s e. N /\\ %s = %s ) )" % (NF, k, Ie("e"), Mm, Os("j"), k, Ks("j"))
H_MD = "A. k e. dom M' %s" % DXb("k")
TCb = lambda t: "( -. %s e. N -> ( ( C ` %s ) e. KEx /\\ ( ( KCl ` ( C ` %s ) ) ` (/) ) = 1o /\\ ( ( KNm ` ( C ` %s ) ) ` %s ) = 1o ) )" % (t, t, t, t, YNEW)
H_TC = "A. t e. %s %s" % (NF, TCb("t"))
KGV_H = ((("U e. %s" % D3, "T' e. %s" % D3, G_O), ("Z e. %s" % D2, "V = %s" % TTp, H_NS)), ((H_ED, INM, H_IF), (H_FE, H_CE, H_RE), (H_CF, H_RF)), (H_85, H_MF, (H_MD, H_TC)))
QAG = "A. o e. %s ( U ` o ) = ( V ` o )" % YNEW
QM2 = "A. t e. %s ( t e. N -> ( V ` %s ) = ( U ` %s ) )" % (NF, Ie("t"), Ie("t"))
KIC = lambda t, x: "( ( KI ` ( C ` %s ) ) ` <. %s , <. Z , U >. >. )" % (t, x)
QTPb = lambda t: "( -. %s e. N -> A. x e. %s ( ( V ` %s ) ` x ) = %s )" % (t, D1, Ie(t), KIC(t, "x"))
QTP = "A. t e. %s %s" % (NF, QTPb("t"))
KGV_C = "( V e. %s /\\ ( %s /\\ %s /\\ %s ) )" % (D3, QAG, QM2, QTP)


PM = "~P _om"
RANN = "ran ( %s e. N |-> %s )" % (TN, Ie(TN))
MPN = "( %s e. N |-> %s )" % (TN, Ie(TN))
assert YNEW == "( %s u. %s )" % (DE, RANN)
KYNPW_H = ((H_ED, INM), (H_NS, "N e. _V"))
KYNPW_C = "%s e. %s" % (YNEW, PM)


def gen_kynpw():
    p = P("kynpw", "The old names of a nested step with the original formers' names are a set of natural numbers.")
    c = Ctx(p, KYNPW_H)
    g = c.get
    deO = c.st("syl", [g(H_ED), p.st("elpwi", [], "( %s -> %s C_ _om )" % (H_ED, DE))], "%s C_ _om" % DE)
    ALN = "A. e e. N %s e. _om" % Ie("e")
    an = c.st("sylc", [g(H_NS), g(INM), p.st("ssralv", [], "( %s -> ( %s -> %s ) )" % (H_NS, INM, ALN))], ALN)
    ALM = "A. %s e. N %s e. _om" % (TN, Ie(TN))
    am = c.st("sylib", [an, p.st("cbvralvw", [p.st("!cong", [], "( e = %s -> ( %s e. _om <-> %s e. _om ) )" % (TN, Ie("e"), Ie(TN)))], "( %s <-> %s )" % (ALN, ALM))], ALM)
    rs = c.st("syl", [am, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPN, MPN))], "( %s -> %s C_ _om )" % (ALM, RANN))], "%s C_ _om" % RANN)
    yo = c.st("unssd", [deO, rs], "%s C_ _om" % YNEW)
    dV = p.st("dmex", [p.st("fvex", [], "( 1st ` E ) e. _V")], "%s e. _V" % DE)
    mV = c.st("syl", [g("N e. _V"), p.st("mptexg", [], "( N e. _V -> %s e. _V )" % MPN)], "%s e. _V" % MPN)
    rV = c.st("syl", [mV, p.st("rnexg", [], "( %s e. _V -> %s e. _V )" % (MPN, RANN))], "%s e. _V" % RANN)
    yV = c.st("syl2anc", [c.st("a1i", [dV], "%s e. _V" % DE), rV, p.st("unexg", [], "( ( %s e. _V /\\ %s e. _V ) -> %s e. _V )" % (DE, RANN, YNEW))], "%s e. _V" % YNEW)
    ep = c.st("syl", [yV, p.st("elpwg", [], "( %s e. _V -> ( %s <-> %s C_ _om ) )" % (YNEW, KYNPW_C, YNEW))], "( %s <-> %s C_ _om )" % (KYNPW_C, YNEW))
    c.st("mpbird", [yo, ep], KYNPW_C)
    p.done()


KAGYN_H = ((G_O, H_ED, H_NS), (INM, H_CE, H_RE), (H_CF, H_RF))
AGb = lambda o: "( U ` %s ) = ( T' ` %s )" % (o, o)
KAGYN_C = "A. o e. %s %s" % (YNEW, AGb("o"))


def gen_kagyn():
    p = P("kagyn", "Step 4c's model and the new model of the nested step agree on the old names and the original formers' names.")
    c = Ctx(p, KAGYN_H)
    g = c.get
    used = set(c.H.split()) | set(KAGYN_C.split())
    FV = [v for v in ("c'", "f'", "g'", "l'", "m'", "u'", "w'", "z'", "e0", "f1", "g0", "g1", "h0", "h1", "q0", "r0") if v not in used]
    OV, TV = FV[:2]
    tok = used | set(FV)
    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))
    deO = c.st("syl", [g(H_ED), p.st("elpwi", [], "( %s -> %s C_ _om )" % (H_ED, DE))], "%s C_ _om" % DE)
    UN = "( ran %s u. ran %s )" % (MPC, MPR)

    def in_y0(cc, x, xO, nC, nR):
        OR = "( %s e. ran %s \\/ %s e. ran %s )" % (x, MPC, x, MPR)
        n1 = cc.st("sylibr", [cc.st("jca", [nC, nR], "( -. %s e. ran %s /\\ -. %s e. ran %s )" % (x, MPC, x, MPR)),
                              p.st("ioran", [], "( -. %s <-> ( -. %s e. ran %s /\\ -. %s e. ran %s ) )" % (OR, x, MPC, x, MPR))], "-. %s" % OR)
        nU = cc.st("sylnibr", [n1, p.st("elun", [], "( %s e. %s <-> %s )" % (x, UN, OR))], "-. %s e. %s" % (x, UN))
        return cc.st("sylibr", [cc.st("jca", [xO, nU], "( %s e. _om /\\ -. %s e. %s )" % (x, x, UN)), p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. %s ) )" % (x, Y0, x, x, UN))], "%s e. %s" % (x, Y0))

    def de_y0(cc, chain, o, oD):
        oO = cc.st("sseldd", [up(p, deO, "%s C_ _om" % DE, chain), oD], "%s e. _om" % o)

        def neC(c4, v):
            vM = c4.st("sseldd", [c4.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), c4.get("%s e. %s" % (v, ORC))], "%s e. %s" % (v, Mm))
            nk = rsp_at(p, c4, "j", v, Mm, lambda j: "-. %s e. %s" % (Ks(j), DE), c4.get(H_CE), vM)
            ne_ = c4.st("syl2anc", [up(p, oD, "%s e. %s" % (o, DE), [cc.H, c4.H]), nk, p.st("nelne2", [], "( ( %s e. %s /\\ -. %s e. %s ) -> %s =/= %s )" % (o, DE, Ks(v), DE, o, Ks(v)))], "%s =/= %s" % (o, Ks(v)))
            return c4.st("neneqd", [ne_], "-. %s = %s" % (o, Ks(v)))

        def neR(c4, v):
            nk = rsp_at(p, c4, "j", v, NF, lambda j: "-. ( R ` %s ) e. %s" % (j, DE), c4.get(H_RE), c4.get("%s e. %s" % (v, NF)))
            ne_ = c4.st("syl2anc", [up(p, oD, "%s e. %s" % (o, DE), [cc.H, c4.H]), nk, p.st("nelne2", [], "( ( %s e. %s /\\ -. ( R ` %s ) e. %s ) -> %s =/= ( R ` %s ) )" % (o, DE, v, DE, o, v))], "%s =/= ( R ` %s )" % (o, v))
            return c4.st("neneqd", [ne_], "-. %s = ( R ` %s )" % (o, v))
        vx = p.st("vex", [], "%s e. _V" % o)
        nC = not_ran(p, cc, o, vx, MPC, ORC, neC, tok)
        nR = not_ran(p, cc, o, vx, MPR, NF, neR, tok)
        return in_y0(cc, o, oO, nC, nR)

    def orig_y0(cc, chain, t, tN):
        L = lambda lab, st: up(p, lab, st, chain)
        I = Ie(t)
        tF = cc.st("sseldd", [L(g(H_NS), H_NS), tN], "%s e. %s" % (t, NF))
        iO = rsp_at(p, cc, "e", t, NF, lambda e: "%s e. _om" % Ie(e), L(g(INM), INM), tF)

        def neC(c4, v):
            vM = c4.st("sseldd", [c4.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), c4.get("%s e. %s" % (v, ORC))], "%s e. %s" % (v, Mm))
            a = rsp_at(p, c4, "j", v, Mm, lambda j: "A. k e. %s -. %s = %s" % (NF, Ks(j), Ie("k")), up(p, L(g(H_CF), H_CF), H_CF, [cc.H, c4.H]), vM)
            b2 = rsp_at(p, c4, "k", t, NF, lambda k: "-. %s = %s" % (Ks(v), Ie(k)), a, up(p, tF, "%s e. %s" % (t, NF), [cc.H, c4.H]))
            return c4.st("sylnibr", [b2, p.st("eqcom", [], "( %s = %s <-> %s = %s )" % (I, Ks(v), Ks(v), I))], "-. %s = %s" % (I, Ks(v)))

        def neR(c4, v):
            a = rsp_at(p, c4, "j", v, NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (NF, j, Ie("k")), up(p, L(g(H_RF), H_RF), H_RF, [cc.H, c4.H]), c4.get("%s e. %s" % (v, NF)))
            b2 = rsp_at(p, c4, "k", t, NF, lambda k: "-. ( R ` %s ) = %s" % (v, Ie(k)), a, up(p, tF, "%s e. %s" % (t, NF), [cc.H, c4.H]))
            return c4.st("sylnibr", [b2, p.st("eqcom", [], "( %s = ( R ` %s ) <-> ( R ` %s ) = %s )" % (I, v, v, I))], "-. %s = ( R ` %s )" % (I, v))
        ix = p.st("fvex", [], "%s e. _V" % I)
        nC = not_ran(p, cc, I, ix, MPC, ORC, neC, tok)
        nR = not_ran(p, cc, I, ix, MPR, NF, neR, tok)
        return in_y0(cc, I, iO, nC, nR)

    def pag(c2):
        ch2 = [c.H, c2.H]
        oN = c2.get("%s e. %s" % (OV, YNEW))
        GOAL = AGb(OV)
        dj = c2.st("sylib", [oN, p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (OV, YNEW, OV, DE, OV, RANN))], "( %s e. %s \\/ %s e. %s )" % (OV, DE, OV, RANN))
        cA = Ctx(p, (c2.t, "%s e. %s" % (OV, DE)))
        oY = de_y0(cA, ch2 + [cA.H], OV, cA.get("%s e. %s" % (OV, DE)))
        tu = rsp_at(p, cA, "o", OV, Y0, lambda o: "( T' ` %s ) = ( U ` %s )" % (o, o), cA.get(G_O), oY)
        gA = cA.st("eqcomd", [tu], GOAL)
        iA = p.st("ex", [gA], "( %s -> ( %s e. %s -> %s ) )" % (c2.H, OV, DE, GOAL))
        cB = Ctx(p, (c2.t, "%s e. %s" % (OV, RANN)))
        er = p.st("ax-mp", [p.st("vex", [], "%s e. _V" % OV), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPN, MPN))], "( %s e. _V -> ( %s e. %s <-> E. %s e. N %s = %s ) )" % (OV, OV, RANN, TN, OV, Ie(TN)))],
                   "( %s e. %s <-> E. %s e. N %s = %s )" % (OV, RANN, TN, OV, Ie(TN)))
        ex1 = cB.st("sylib", [cB.get("%s e. %s" % (OV, RANN)), er], "E. %s e. N %s = %s" % (TN, OV, Ie(TN)))
        cbv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (TN, TV, OV, Ie(TN), OV, Ie(TV)))], "( E. %s e. N %s = %s <-> E. %s e. N %s = %s )" % (TN, OV, Ie(TN), TV, OV, Ie(TV)))
        ex2 = cB.st("sylib", [ex1, cbv], "E. %s e. N %s = %s" % (TV, OV, Ie(TV)))
        cB1 = Ctx(p, (cB.t, "%s e. N" % TV))
        cB2 = Ctx(p, (cB1.t, "%s = %s" % (OV, Ie(TV))))
        chB2 = ch2 + [cB.H, cB1.H, cB2.H]
        iy = orig_y0(cB2, chB2, TV, up(p, cB1.get("%s e. N" % TV), "%s e. N" % TV, [cB1.H, cB2.H]))
        iy2, IY2 = rw(p, cB2, iy, "%s e. %s" % (Ie(TV), Y0), cB2.st("eqcomd", [cB2.get("%s = %s" % (OV, Ie(TV)))], "%s = %s" % (Ie(TV), OV)), Ie(TV), OV)
        assert IY2 == "%s e. %s" % (OV, Y0)
        tu2 = rsp_at(p, cB2, "o", OV, Y0, lambda o: "( T' ` %s ) = ( U ` %s )" % (o, o), cB2.get(G_O), iy2)
        gB2 = cB2.st("eqcomd", [tu2], GOAL)
        im = p.st("ex", [gB2], "( %s -> ( %s = %s -> %s ) )" % (cB1.H, OV, Ie(TV), GOAL))
        rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. N %s = %s -> %s ) )" % (cB.H, TV, OV, Ie(TV), GOAL))
        gB = cB.st("mpd", [ex2, rl], GOAL)
        iB = p.st("ex", [gB], "( %s -> ( %s e. %s -> %s ) )" % (c2.H, OV, RANN, GOAL))
        return c2.st("mpjaod", [iA, iB, dj], GOAL)
    ral_intro(p, c, "o", OV, YNEW, AGb, pag)
    p.done()


def gen_kgv():
    p = P("kgv", "The restored constant values of the nested step: an assignment agreeing with Step 4c's model on the old names and the original formers' names, and giving each auxiliary former's name its template's value.")
    c = Ctx(p, KGV_H)
    g = c.get
    used = set(c.H.split()) | set(KGV_C.split())
    FV = [v for v in ("c'", "f'", "g'", "l'", "m'", "u'", "w'", "z'", "e0", "f1", "g0", "g1", "h0", "h1", "q0", "r0") if v not in used]
    OV, TV, XV, EV, JV, VV = FV[:6]
    tok = used | set(FV)
    # the old names with the original formers' names: a set of naturals where T' and U agree
    nV = c.st("syl", [g(H_NS), p.st("ssex", [p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)], "( %s -> N e. _V )" % H_NS)], "N e. _V")
    ynP = kasm.apply(p, c, "kynpw", KYNPW_H, KYNPW_C, {"N e. _V": nV})
    kag = kasm.apply(p, c, "kagyn", KAGYN_H, KAGYN_C, {})
    AGY = "A. o e. %s ( T' ` o ) = ( U ` o )" % YNEW
    agy = c.st("sylib", [kag, p.st("ralbii", [p.st("eqcom", [], "( %s <-> ( T' ` o ) = ( U ` o ) )" % AGb("o"))], "( %s <-> %s )" % (KAGYN_C, AGY))], AGY)
    vD = c.st("eqeltrd", [g("V = %s" % TTp), c.st("syl2anc", [g(H_85), g("T' e. %s" % D3), p.st("krstmd", [], "( ( %s /\\ T' e. %s ) -> %s e. %s )" % (H_85, D3, TTp, D3))], "%s e. %s" % (TTp, D3))], "V e. %s" % D3)
    IFo = lambda o: "if ( %s e. dom M' , ( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) , ( T' ` %s ) )" % (o, D1, o, R0, o)
    assert TTp == "( o e. _om |-> %s )" % IFo("o")

    def vfv(cc, chain, x, xO):
        """( cc.H -> ( V ` x ) = IFo ( x ) )"""
        ifV = p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) ) e. _V" % (D1, x, R0)), p.st("fvex", [], "( T' ` %s ) e. _V" % x)], "%s e. _V" % IFo(x))
        fv = cc.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( o = %s -> %s = %s )" % (x, IFo("o"), IFo(x))), p.st("eqid", [], "%s = %s" % (TTp, TTp)), ifV], "( %s e. _om -> ( %s ` %s ) = %s )" % (x, TTp, x, IFo(x)))],
                   "( %s ` %s ) = %s" % (TTp, x, IFo(x)))
        return cc.st("eqtrd", [cc.st("fveq1d", [up(p, g("V = %s" % TTp), "V = %s" % TTp, chain)], "( V ` %s ) = ( %s ` %s )" % (x, TTp, x)), fv], "( V ` %s ) = %s" % (x, IFo(x)))

    def v_off(cc, chain, x, xO, nd):
        """( cc.H -> ( V ` x ) = ( T' ` x ) ) from -. x e. dom M'"""
        return cc.st("eqtrd", [vfv(cc, chain, x, xO), cc.st("iffalsed", [nd], "%s = ( T' ` %s )" % (IFo(x), x))], "( V ` %s ) = ( T' ` %s )" % (x, x))

    def in_y0(cc, x, xO, nC, nR):
        """( cc.H -> x e. Y0 ) from x e. _om , -. x e. ran MPC , -. x e. ran MPR"""
        UN = "( ran %s u. ran %s )" % (MPC, MPR)
        OR = "( %s e. ran %s \\/ %s e. ran %s )" % (x, MPC, x, MPR)
        n1 = cc.st("sylibr", [cc.st("jca", [nC, nR], "( -. %s e. ran %s /\\ -. %s e. ran %s )" % (x, MPC, x, MPR)),
                              p.st("ioran", [], "( -. %s <-> ( -. %s e. ran %s /\\ -. %s e. ran %s ) )" % (OR, x, MPC, x, MPR))], "-. %s" % OR)
        nU = cc.st("sylnibr", [n1, p.st("elun", [], "( %s e. %s <-> %s )" % (x, UN, OR))], "-. %s e. %s" % (x, UN))
        return cc.st("sylibr", [cc.st("jca", [xO, nU], "( %s e. _om /\\ -. %s e. %s )" % (x, x, UN)), p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. %s ) )" % (x, Y0, x, x, UN))], "%s e. %s" % (x, Y0))

    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))
    deO = c.st("syl", [g(H_ED), p.st("elpwi", [], "( %s -> %s C_ _om )" % (H_ED, DE))], "%s C_ _om" % DE)

    def de_y0(cc, chain, o, oD):
        """( cc.H -> o e. Y0 ) from o e. DE"""
        oO = cc.st("sseldd", [up(p, deO, "%s C_ _om" % DE, chain), oD], "%s e. _om" % o)

        def neC(c4, v):
            vM = c4.st("sseldd", [c4.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), c4.get("%s e. %s" % (v, ORC))], "%s e. %s" % (v, Mm))
            nk = rsp_at(p, c4, "j", v, Mm, lambda j: "-. %s e. %s" % (Ks(j), DE), c4.get(H_CE), vM)
            ne_ = c4.st("syl2anc", [up(p, oD, "%s e. %s" % (o, DE), [cc.H, c4.H]), nk, p.st("nelne2", [], "( ( %s e. %s /\\ -. %s e. %s ) -> %s =/= %s )" % (o, DE, Ks(v), DE, o, Ks(v)))], "%s =/= %s" % (o, Ks(v)))
            return c4.st("neneqd", [ne_], "-. %s = %s" % (o, Ks(v)))

        def neR(c4, v):
            nk = rsp_at(p, c4, "j", v, NF, lambda j: "-. ( R ` %s ) e. %s" % (j, DE), c4.get(H_RE), c4.get("%s e. %s" % (v, NF)))
            ne_ = c4.st("syl2anc", [up(p, oD, "%s e. %s" % (o, DE), [cc.H, c4.H]), nk, p.st("nelne2", [], "( ( %s e. %s /\\ -. ( R ` %s ) e. %s ) -> %s =/= ( R ` %s ) )" % (o, DE, v, DE, o, v))], "%s =/= ( R ` %s )" % (o, v))
            return c4.st("neneqd", [ne_], "-. %s = ( R ` %s )" % (o, v))
        vx = p.st("vex", [], "%s e. _V" % o)
        nC = not_ran(p, cc, o, vx, MPC, ORC, neC, tok)
        nR = not_ran(p, cc, o, vx, MPR, NF, neR, tok)
        return in_y0(cc, o, oO, nC, nR), oO

    def not_dm(cc, chain, k, concl, ecase, jcase):
        """( cc.H -> ( k e. dom M' -> concl ) ): ecase(c5, e, lift) and jcase(c5, j, lift) prove concl under the disjunct's facts"""
        cb = Ctx(p, (cc.t, "%s e. dom M'" % k))
        dx = rsp_at(p, cb, "k", k, "dom M'", DXb, cb.get(H_MD), cb.get("%s e. dom M'" % k))
        EB = lambda e: "( -. %s e. N /\\ %s = %s )" % (e, k, Ie(e))
        JB = lambda j: "( -. %s e. N /\\ %s = %s )" % (Os(j), k, Ks(j))
        out = []
        for (var, fv, dom, B, case) in (("e", EV, NF, EB, ecase), ("j", JV, Mm, JB, jcase)):
            cv1 = Ctx(p, (cb.t, "%s e. %s" % (fv, dom)))
            cv2 = Ctx(p, (cv1.t, B(fv)))
            lab = case(cv2, fv, lambda lb, st: up(p, lb, st, [cc.H, cb.H, cv1.H, cv2.H]))
            im = p.st("ex", [lab], "( %s -> ( %s -> %s ) )" % (cv1.H, B(fv), concl))
            rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (cb.H, fv, dom, B(fv), concl))
            cbv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (var, fv, B(var), B(fv)))], "( E. %s e. %s %s <-> E. %s e. %s %s )" % (var, dom, B(var), fv, dom, B(fv)))
            out.append(cb.st("biimtrid", [cbv, rl], "( E. %s e. %s %s -> %s )" % (var, dom, B(var), concl)))
        jo = cb.st("jaod", out, "( %s -> %s )" % (DXb(k), concl))
        r = cb.st("mpd", [dx, jo], concl)
        return p.st("ex", [r], "( %s -> ( %s e. dom M' -> %s ) )" % (cc.H, k, concl))


    def orig_name(cc, chain, t, tN):
        """( cc.H -> ( U ` Ie t ) = ( V ` Ie t ) ) from t e. N"""
        L = lambda lab, st: up(p, lab, st, chain)
        I = Ie(t)
        tF = cc.st("sseldd", [L(g(H_NS), H_NS), tN], "%s e. %s" % (t, NF))
        iO = rsp_at(p, cc, "e", t, NF, lambda e: "%s e. _om" % Ie(e), L(g(INM), INM), tF)

        def ec(c5, fv, lift):
            b = c5.get("( -. %s e. N /\\ %s = %s )" % (fv, I, Ie(fv)))
            nfv = c5.st("simpld", [b], "-. %s e. N" % fv)
            eqI = c5.st("simprd", [b], "%s = %s" % (I, Ie(fv)))
            a = rsp_at(p, c5, "j", t, NF, lambda j: "A. k e. %s ( %s = %s -> %s = k )" % (NF, Ie(j), Ie("k"), j), lift(L(g(H_IF), H_IF), H_IF), lift(tF, "%s e. %s" % (t, NF)))
            b2 = rsp_at(p, c5, "k", fv, NF, lambda k: "( %s = %s -> %s = %s )" % (I, Ie(k), t, k), a, c5.get("%s e. %s" % (fv, NF)))
            tq = c5.st("mpd", [eqI, b2], "%s = %s" % (t, fv))
            r, rs = rw(p, c5, nfv, "-. %s e. N" % fv, c5.st("eqcomd", [tq], "%s = %s" % (fv, t)), fv, t)
            assert rs == "-. %s e. N" % t
            return r

        def jc(c5, fv, lift):
            b = c5.get("( -. %s e. N /\\ %s = %s )" % (Os(fv), I, Ks(fv)))
            eqK = c5.st("simprd", [b], "%s = %s" % (I, Ks(fv)))
            a = rsp_at(p, c5, "j", fv, Mm, lambda j: "A. k e. %s -. %s = %s" % (NF, Ks(j), Ie("k")), lift(L(g(H_CF), H_CF), H_CF), c5.get("%s e. %s" % (fv, Mm)))
            b2 = rsp_at(p, c5, "k", t, NF, lambda k: "-. %s = %s" % (Ks(fv), Ie(k)), a, lift(tF, "%s e. %s" % (t, NF)))
            ng = c5.st("sylnibr", [b2, p.st("eqcom", [], "( %s = %s <-> %s = %s )" % (I, Ks(fv), Ks(fv), I))], "-. %s = %s" % (I, Ks(fv)))
            return c5.st("mpd", [eqK, c5.st("pm2.21d", [ng], "( %s = %s -> -. %s e. N )" % (I, Ks(fv), t))], "-. %s e. N" % t)
        imp = not_dm(cc, chain, I, "-. %s e. N" % t, ec, jc)
        nd = cc.st("mt2d", [tN, imp], "-. %s e. dom M'" % I)
        vo = v_off(cc, chain, I, iO, nd)

        def neC(c4, v):
            vM = c4.st("sseldd", [c4.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), c4.get("%s e. %s" % (v, ORC))], "%s e. %s" % (v, Mm))
            a = rsp_at(p, c4, "j", v, Mm, lambda j: "A. k e. %s -. %s = %s" % (NF, Ks(j), Ie("k")), up(p, L(g(H_CF), H_CF), H_CF, [cc.H, c4.H]), vM)
            b2 = rsp_at(p, c4, "k", t, NF, lambda k: "-. %s = %s" % (Ks(v), Ie(k)), a, up(p, tF, "%s e. %s" % (t, NF), [cc.H, c4.H]))
            return c4.st("sylnibr", [b2, p.st("eqcom", [], "( %s = %s <-> %s = %s )" % (I, Ks(v), Ks(v), I))], "-. %s = %s" % (I, Ks(v)))

        def neR(c4, v):
            a = rsp_at(p, c4, "j", v, NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (NF, j, Ie("k")), up(p, L(g(H_RF), H_RF), H_RF, [cc.H, c4.H]), c4.get("%s e. %s" % (v, NF)))
            b2 = rsp_at(p, c4, "k", t, NF, lambda k: "-. ( R ` %s ) = %s" % (v, Ie(k)), a, up(p, tF, "%s e. %s" % (t, NF), [cc.H, c4.H]))
            return c4.st("sylnibr", [b2, p.st("eqcom", [], "( %s = ( R ` %s ) <-> ( R ` %s ) = %s )" % (I, v, v, I))], "-. %s = ( R ` %s )" % (I, v))
        ix = p.st("fvex", [], "%s e. _V" % I)
        nC = not_ran(p, cc, I, ix, MPC, ORC, neC, tok)
        nR = not_ran(p, cc, I, ix, MPR, NF, neR, tok)
        iY = in_y0(cc, I, iO, nC, nR)
        tu = rsp_at(p, cc, "o", I, Y0, lambda o: "( T' ` %s ) = ( U ` %s )" % (o, o), L(g(G_O), G_O), iY)
        return cc.st("eqcomd", [cc.st("eqtrd", [vo, tu], "( V ` %s ) = ( U ` %s )" % (I, I))], "( U ` %s ) = ( V ` %s )" % (I, I))

    # QAG
    RANN = "ran ( %s e. N |-> %s )" % (TN, Ie(TN))
    assert YNEW == "( %s u. %s )" % (DE, RANN)

    def pag(c2):
        ch2 = [c.H, c2.H]
        oN = c2.get("%s e. %s" % (OV, YNEW))
        GOAL = "( U ` %s ) = ( V ` %s )" % (OV, OV)
        dj = c2.st("sylib", [oN, p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (OV, YNEW, OV, DE, OV, RANN))], "( %s e. %s \\/ %s e. %s )" % (OV, DE, OV, RANN))
        cA = Ctx(p, (c2.t, "%s e. %s" % (OV, DE)))
        chA = ch2 + [cA.H]
        oD = cA.get("%s e. %s" % (OV, DE))
        oY, oO = de_y0(cA, chA, OV, oD)

        def ecA(c5, fv, lift):
            eq = c5.st("simprd", [c5.get("( -. %s e. N /\\ %s = %s )" % (fv, OV, Ie(fv)))], "%s = %s" % (OV, Ie(fv)))
            nf = rsp_at(p, c5, "j", fv, NF, lambda j: "-. %s e. %s" % (Ie(j), DE), c5.get(H_FE), c5.get("%s e. %s" % (fv, NF)))
            r, rs = rw(p, c5, nf, "-. %s e. %s" % (Ie(fv), DE), c5.st("eqcomd", [eq], "%s = %s" % (Ie(fv), OV)), Ie(fv), OV)
            return r

        def jcA(c5, fv, lift):
            eq = c5.st("simprd", [c5.get("( -. %s e. N /\\ %s = %s )" % (Os(fv), OV, Ks(fv)))], "%s = %s" % (OV, Ks(fv)))
            nf = rsp_at(p, c5, "j", fv, Mm, lambda j: "-. %s e. %s" % (Ks(j), DE), c5.get(H_CE), c5.get("%s e. %s" % (fv, Mm)))
            r, rs = rw(p, c5, nf, "-. %s e. %s" % (Ks(fv), DE), c5.st("eqcomd", [eq], "%s = %s" % (Ks(fv), OV)), Ks(fv), OV)
            return r
        imp = not_dm(cA, chA, OV, "-. %s e. %s" % (OV, DE), ecA, jcA)
        nd = cA.st("mt2d", [oD, imp], "-. %s e. dom M'" % OV)
        vo = v_off(cA, chA, OV, oO, nd)
        tu = rsp_at(p, cA, "o", OV, Y0, lambda o: "( T' ` %s ) = ( U ` %s )" % (o, o), cA.get(G_O), oY)
        gA = cA.st("eqcomd", [cA.st("eqtrd", [vo, tu], "( V ` %s ) = ( U ` %s )" % (OV, OV))], GOAL)
        iA = p.st("ex", [gA], "( %s -> ( %s e. %s -> %s ) )" % (c2.H, OV, DE, GOAL))
        cB = Ctx(p, (c2.t, "%s e. %s" % (OV, RANN)))
        MPN = "( %s e. N |-> %s )" % (TN, Ie(TN))
        er = p.st("ax-mp", [p.st("vex", [], "%s e. _V" % OV), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPN, MPN))], "( %s e. _V -> ( %s e. %s <-> E. %s e. N %s = %s ) )" % (OV, OV, RANN, TN, OV, Ie(TN)))],
                   "( %s e. %s <-> E. %s e. N %s = %s )" % (OV, RANN, TN, OV, Ie(TN)))
        ex1 = cB.st("sylib", [cB.get("%s e. %s" % (OV, RANN)), er], "E. %s e. N %s = %s" % (TN, OV, Ie(TN)))
        cbv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (TN, TV, OV, Ie(TN), OV, Ie(TV)))], "( E. %s e. N %s = %s <-> E. %s e. N %s = %s )" % (TN, OV, Ie(TN), TV, OV, Ie(TV)))
        ex2 = cB.st("sylib", [ex1, cbv], "E. %s e. N %s = %s" % (TV, OV, Ie(TV)))
        cB1 = Ctx(p, (cB.t, "%s e. N" % TV))
        cB2 = Ctx(p, (cB1.t, "%s = %s" % (OV, Ie(TV))))
        chB2 = ch2 + [cB.H, cB1.H, cB2.H]
        on = orig_name(cB2, chB2, TV, up(p, cB1.get("%s e. N" % TV), "%s e. N" % TV, [cB1.H, cB2.H]))
        on2, onS = rw(p, cB2, on, "( U ` %s ) = ( V ` %s )" % (Ie(TV), Ie(TV)), cB2.st("eqcomd", [cB2.get("%s = %s" % (OV, Ie(TV)))], "%s = %s" % (Ie(TV), OV)), Ie(TV), OV)
        assert onS == GOAL
        im = p.st("ex", [on2], "( %s -> ( %s = %s -> %s ) )" % (cB1.H, OV, Ie(TV), GOAL))
        rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. N %s = %s -> %s ) )" % (cB.H, TV, OV, Ie(TV), GOAL))
        gB = cB.st("mpd", [ex2, rl], GOAL)
        iB = p.st("ex", [gB], "( %s -> ( %s e. %s -> %s ) )" % (c2.H, OV, RANN, GOAL))
        return c2.st("mpjaod", [iA, iB, dj], GOAL)
    qag = ral_intro(p, c, "o", OV, YNEW, lambda o: "( U ` %s ) = ( V ` %s )" % (o, o), pag)

    # QM2
    def pm2(c2):
        c3 = Ctx(p, (c2.t, "%s e. N" % TV))
        on = orig_name(c3, [c.H, c2.H, c3.H], TV, c3.get("%s e. N" % TV))
        e = c3.st("eqcomd", [on], "( V ` %s ) = ( U ` %s )" % (Ie(TV), Ie(TV)))
        return p.st("ex", [e], "( %s -> ( %s e. N -> ( V ` %s ) = ( U ` %s ) ) )" % (c2.H, TV, Ie(TV), Ie(TV)))
    qm2 = ral_intro(p, c, "t", TV, NF, lambda t: "( %s e. N -> ( V ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t)), pm2)

    # QTP
    def ptp(c2):
        tF = c2.get("%s e. %s" % (TV, NF))
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TV))
        ch3 = [c.H, c2.H, c3.H]
        nN = c3.get("-. %s e. N" % TV)
        I = Ie(TV)
        mf = c3.st("mpd", [nN, rsp_at(p, c3, "t", TV, NF, MFb, c3.get(H_MF), up(p, tF, "%s e. %s" % (TV, NF), [c2.H, c3.H]))], "( %s e. dom M' /\\ ( M' ` %s ) = ( C ` %s ) )" % (I, I, TV))
        dmI = c3.st("simpld", [mf], "%s e. dom M'" % I)
        mI = c3.st("simprd", [mf], "( M' ` %s ) = ( C ` %s )" % (I, TV))
        CT = "( C ` %s )" % TV
        TC3 = "( %s e. KEx /\\ ( ( KCl ` %s ) ` (/) ) = 1o /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (CT, CT, CT, YNEW)
        tc = c3.st("mpd", [nN, rsp_at(p, c3, "t", TV, NF, TCb, c3.get(H_TC), up(p, tF, "%s e. %s" % (TV, NF), [c2.H, c3.H]))], TC3)
        cK, cC, cN = c3.st("simp1d", [tc], "%s e. KEx" % CT), c3.st("simp2d", [tc], "( ( KCl ` %s ) ` (/) ) = 1o" % CT), c3.st("simp3d", [tc], "( ( KNm ` %s ) ` %s ) = 1o" % (CT, YNEW))
        iO = rsp_at(p, c3, "e", TV, NF, lambda e: "%s e. _om" % Ie(e), c3.get(INM), up(p, tF, "%s e. %s" % (TV, NF), [c2.H, c3.H]))
        MAPI = "( s e. %s |-> ( ( KI ` ( M' ` %s ) ) ` <. s , <. %s , T' >. >. ) )" % (D1, I, R0)

        def px(c4):
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
            xD = c4.get("%s e. %s" % (XV, D1))
            v1 = c4.st("eqtrd", [vfv(c4, ch4, I, L4(iO, "%s e. _om" % I)), c4.st("iftrued", [L4(dmI, "%s e. dom M'" % I)], "%s = %s" % (IFo(I), MAPI))], "( V ` %s ) = %s" % (I, MAPI))
            f1 = c4.st("fveq1d", [v1], "( ( V ` %s ) ` %s ) = ( %s ` %s )" % (I, XV, MAPI, XV))
            KM = lambda x: "( ( KI ` ( M' ` %s ) ) ` <. %s , <. %s , T' >. >. )" % (I, x, R0)
            f2 = c4.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (XV, KM("s"), KM(XV))), p.st("eqid", [], "%s = %s" % (MAPI, MAPI)), p.st("fvex", [], "%s e. _V" % KM(XV))],
                                         "( %s e. %s -> ( %s ` %s ) = %s )" % (XV, D1, MAPI, XV, KM(XV)))], "( %s ` %s ) = %s" % (MAPI, XV, KM(XV)))
            KCT = lambda r, m: "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (CT, XV, r, m)
            f3 = c4.st("syl", [L4(mI, "( M' ` %s ) = ( C ` %s )" % (I, TV)), p.st("!cong", [], "( ( M' ` %s ) = %s -> %s = %s )" % (I, CT, KM(XV), KCT(R0, "T'")))], "%s = %s" % (KM(XV), KCT(R0, "T'")))
            ZD = c4.get("Z e. %s" % D2)
            HCL = "( ( %s e. KEx /\\ %s e. %s /\\ T' e. %s ) /\\ ( (/) e. _om /\\ %s e. %s /\\ Z e. %s ) /\\ ( ( ( KCl ` %s ) ` (/) ) = 1o /\\ A. o e. (/) ( %s ` o ) = ( Z ` o ) ) )" % (CT, XV, D1, D3, R0, D2, D2, CT, R0)
            hcl = c4.st("3jca", [c4.st("3jca", [L4(cK, "%s e. KEx" % CT), xD, c4.get("T' e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ T' e. %s )" % (CT, XV, D1, D3)),
                                 c4.st("3jca", [c4.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), c4.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), ZD], "( (/) e. _om /\\ %s e. %s /\\ Z e. %s )" % (R0, D2, D2)),
                                 c4.st("jca", [L4(cC, "( ( KCl ` %s ) ` (/) ) = 1o" % CT), c4.st("a1i", [p.st("ral0", [], "A. o e. (/) ( %s ` o ) = ( Z ` o )" % R0)], "A. o e. (/) ( %s ` o ) = ( Z ` o )" % R0)],
                                           "( ( ( KCl ` %s ) ` (/) ) = 1o /\\ A. o e. (/) ( %s ` o ) = ( Z ` o ) )" % (CT, R0))], HCL)
            f4 = c4.st("syl", [hcl, p.st("kiclo", [], "( %s -> %s = %s )" % (HCL, KCT(R0, "T'"), KCT("Z", "T'")))], "%s = %s" % (KCT(R0, "T'"), KCT("Z", "T'")))
            HNM = "( ( %s e. KEx /\\ %s e. ~P _om /\\ ( ( KNm ` %s ) ` %s ) = 1o ) /\\ ( %s e. %s /\\ Z e. %s ) /\\ ( ( T' e. %s /\\ U e. %s ) /\\ %s ) )" % (CT, YNEW, CT, YNEW, XV, D1, D2, D3, D3, AGY)
            hnm = c4.st("3jca", [c4.st("3jca", [L4(cK, "%s e. KEx" % CT), up(p, ynP, KYNPW_C, ch4), L4(cN, "( ( KNm ` %s ) ` %s ) = 1o" % (CT, YNEW))], "( %s e. KEx /\\ %s e. ~P _om /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (CT, YNEW, CT, YNEW)),
                                 c4.st("jca", [xD, ZD], "( %s e. %s /\\ Z e. %s )" % (XV, D1, D2)),
                                 c4.st("jca", [c4.st("jca", [c4.get("T' e. %s" % D3), c4.get("U e. %s" % D3)], "( T' e. %s /\\ U e. %s )" % (D3, D3)), up(p, agy, AGY, ch4)], "( ( T' e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGY))], HNM)
            f5 = c4.st("syl", [hnm, p.st("kinmo", [], "( %s -> %s = %s )" % (HNM, KCT("Z", "T'"), KCT("Z", "U")))], "%s = %s" % (KCT("Z", "T'"), KCT("Z", "U")))
            cur = f1
            for lab, rhs in ((f2, KM(XV)), (f3, KCT(R0, "T'")), (f4, KCT("Z", "T'")), (f5, KCT("Z", "U"))):
                cur = c4.st("eqtrd", [cur, lab], "( ( V ` %s ) ` %s ) = %s" % (I, XV, rhs))
            assert KCT("Z", "U") == KIC(TV, XV)
            return cur
        r = ral_intro(p, c3, "x", XV, D1, lambda x: "( ( V ` %s ) ` %s ) = %s" % (I, x, KIC(TV, x)), px)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, QTPb(TV)))
    qtp = ral_intro(p, c, "t", TV, NF, QTPb, ptp)
    c.st("jca", [vD, c.st("3jca", [qag, qm2, qtp], "( %s /\\ %s /\\ %s )" % (QAG, QM2, QTP))], KGV_C)
    p.done()


if __name__ == "__main__":
    gen_kynpw()
    gen_kagyn()
    gen_kgv()
    open("k82c.msrc", "w").write("\n".join(kh.L) + "\n")
