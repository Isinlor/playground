#!/usr/bin/env python3
"""Step 4e (k57, ninth part): kpyty: the value of each projection constant
lies in the value of its type ` KPy ` at the tail ` R0 ` (k13's kcutyp:
the body at every valuation reached through the parameters and ` s `
lies in the codomain, kpyt1).  Writes k57i.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD
from k16b import Pp, As
from k16c import XTl
import k56a
from k56a import FPf
import k57a
import k57g as KG
import k57h as KH
from k57h import STH, PRJH, PYJ, KVPJ, XK, NPk, SPS, kity_at, py_facts, sps_ex, st0
from k57c import NF
from kasm import apply, tinst
del kh.L[:]

KPYTY_H = (STH, PRJH)
VS_ = lambda k: "( %s ` S )" % KVPJ(k)
KPYTY = "A. k e. %s %s e. %s" % (NF, VS_("k"), KI(PYJ("k"), W("S", R0, "U")))


def gen_kpyty():
    p = P("kpyty", "The value of each projection constant of a structure lies in the value of its type at the tail ` R0 ` .")
    c = Ctx(p, KPYTY_H)
    g = c.get
    f = st0(p, c)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {"%s e. _om" % NF: f["sF"]})
    spk = sps_ex(p, c)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    NPF = NPk(NF)

    def pb(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        g2 = c2.get
        bN = g2("b e. %s" % NF)
        sF, sP, sS, sU = L(f["sF"], "%s e. _om" % NF), g2("%s e. _om" % Pp), g2("S e. %s" % D1), g2("U e. %s" % D3)
        bo = c2.st("syl2anc", [bN, sF, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        PB = NPk("b")
        pb_ = c2.st("syl2anc", [sP, bo, p.st("nnacl", [], "( ( %s e. _om /\\ b e. _om ) -> %s e. _om )" % (Pp, PB))], "%s e. _om" % PB)
        pbN = c2.st("mpbid", [bN, c2.st("syl3anc", [bo, sF, sP, p.st("nnaord", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( b e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PB, NPF))],
                                        "( b e. %s <-> %s e. %s )" % (NF, PB, NPF))], "%s e. %s" % (PB, NPF))
        pbss = c2.st("syl2anc", [c2.st("syl", [L(f["pn"], "%s e. _om" % NPF), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pbN,
                                 p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PB, NPF, PB, NPF))], "%s C_ %s" % (PB, NPF))
        ff = {"cK": L(f["cK"], "%s e. KEx" % KH.C0), "pn": L(f["pn"], "%s e. _om" % NPF), "kpC": L(f["kpC"], KPS(KH.C0, NPF))}
        tyK, top, _e = kity_at(p, c2, PB, pb_, pbss, pbN, R0, L(r0, "%s e. %s" % (R0, D2)), ff, L(gqx, KG.KGQEX))
        pK, kpY, bdY, xe, UNI = py_facts(p, c2, "b", bo, tyK, top, L(spk, "%s e. KEx" % SPS), L(f["kpP"], KPS(As, Pp)))
        # the body at every reached valuation
        BODY = lambda q: "( %s ` %s ) e. %s" % (FPf("b"), q, KI(XK(PB), W("S", q, "U")))
        XA = XTl(As, Pp, R0, "S", "U")
        YB = lambda g_: "( %s i^i LW )" % KI(SPS, W("S", g_, "U"))
        IY = lambda g_: "U_ y e. %s { ( %s KCons y ) }" % (YB(g_), g_)
        assert UNI == "U_ g e. %s %s" % (XA, IY("g"))

        def pq(c3):
            g3 = c3.get
            qU = g3("q e. %s" % UNI)
            e1 = c3.st("sylib", [qU, p.st("eliun", [], "( q e. %s <-> E. g e. %s q e. %s )" % (UNI, XA, IY("g")))], "E. g e. %s q e. %s" % (XA, IY("g")))
            e1b = c3.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( g = h' -> ( q e. %s <-> q e. %s ) )" % (IY("g"), IY("h'")))], "( E. g e. %s q e. %s <-> E. h' e. %s q e. %s )" % (XA, IY("g"), XA, IY("h'")))],
                        "E. h' e. %s q e. %s" % (XA, IY("h'")))
            c4a = Ctx(p, (c3.t, "h' e. %s" % XA))
            c4 = Ctx(p, (c4a.t, "q e. %s" % IY("h'")))
            e2 = c4.st("sylib", [c4.get("q e. %s" % IY("h'")), p.st("eliun", [], "( q e. %s <-> E. y e. %s q e. { ( h' KCons y ) } )" % (IY("h'"), YB("h'")))], "E. y e. %s q e. { ( h' KCons y ) }" % YB("h'"))
            e2b = c4.st("sylib", [e2, p.st("cbvrexvw", [p.st("!cong", [], "( y = e' -> ( q e. { ( h' KCons y ) } <-> q e. { ( h' KCons e' ) } ) )")],
                                            "( E. y e. %s q e. { ( h' KCons y ) } <-> E. e' e. %s q e. { ( h' KCons e' ) } )" % (YB("h'"), YB("h'")))], "E. e' e. %s q e. { ( h' KCons e' ) }" % YB("h'"))
            c5a = Ctx(p, (c4.t, "e' e. %s" % YB("h'")))
            c5 = Ctx(p, (c5a.t, "q e. { ( h' KCons e' ) }"))
            qe = c5.st("sylib", [c5.get("q e. { ( h' KCons e' ) }"), p.st("velsn", [], "( q e. { ( h' KCons e' ) } <-> q = ( h' KCons e' ) )")], "q = ( h' KCons e' )")
            chx = [c2.H, c3.H, c4a.H, c4.H, c5a.H, c5.H]
            H1 = tinst(KH.KPYT1_H, {"K": "b", "Q": "h'", "X": "e'"})
            CON = k57a_tsub(KH.KPYT1, {"K": "b", "Q": "h'", "X": "e'"})
            kp = apply(p, c5, "kpyt1", H1, CON, {"b e. %s" % NF: up(p, bN, "b e. %s" % NF, chx), "h' e. %s" % XA: up(p, c4a.get("h' e. %s" % XA), "h' e. %s" % XA, [c4a.H, c4.H, c5a.H, c5.H]),
                                                 "e' e. %s" % YB("h'"): up(p, c5a.get("e' e. %s" % YB("h'")), "e' e. %s" % YB("h'"), [c5a.H, c5.H])})
            assert CON == BODY("( h' KCons e' )"), (CON, BODY("( h' KCons e' )"))
            r5 = c5.st("mpbird", [kp, c5.st("syl", [qe, p.st("!cong", [], "( q = ( h' KCons e' ) -> ( %s <-> %s ) )" % (BODY("q"), BODY("( h' KCons e' )")))], "( %s <-> %s )" % (BODY("q"), BODY("( h' KCons e' )")))], BODY("q"))
            r4 = c4.st("mpd", [e2b, p.st("rexlimdva", [p.st("ex", [r5], "( %s -> ( q e. { ( h' KCons e' ) } -> %s ) )" % (c5a.H, BODY("q")))], "( %s -> ( E. e' e. %s q e. { ( h' KCons e' ) } -> %s ) )" % (c4.H, YB("h'"), BODY("q")))], BODY("q"))
            return c3.st("mpd", [e1b, p.st("rexlimdva", [p.st("ex", [r4], "( %s -> ( q e. %s -> %s ) )" % (c4a.H, IY("h'"), BODY("q")))], "( %s -> ( E. h' e. %s q e. %s -> %s ) )" % (c3.H, XA, IY("h'"), BODY("q")))], BODY("q"))
        allq = ral_intro(p, c2, "q", "q", UNI, BODY, pq)
        # back to the reached valuations of the type and its body
        PBQ = lambda q: "( %s ` %s ) e. %s" % (FPf("b"), q, KI(BD(PYJ("b"), "suc %s" % Pp), W("S", q, "U")))
        a1, a1t = rw(p, c2, allq, "A. q e. %s %s" % (UNI, BODY("q")), c2.st("eqcomd", [xe], "%s = %s" % (UNI, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U"))), UNI, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U"))
        a2, a2t = rw(p, c2, a1, a1t, c2.st("eqcomd", [bdY], "%s = %s" % (XK(PB), BD(PYJ("b"), "suc %s" % Pp))), XK(PB), BD(PYJ("b"), "suc %s" % Pp))
        assert a2t == "A. q e. %s %s" % (XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U"), PBQ("q")), a2t
        sp = c2.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Pp, Pp))], "suc %s e. _om" % Pp)
        CUe = lambda e, r: "( ( KCu ` %s ) ` <. suc %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (e, Pp, FPf("b"), r)
        TB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, "suc %s" % Pp), XTl(e, "suc %s" % Pp, r, "S", "U"), FPf("b"), KI(BD(e, "suc %s" % Pp), W("S", "q", "U")), CUe(e, r), KI(e, W("S", r, "U")))
        CT = "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FPf("b"), FD)
        kt = p.st("kcutyp", [], "( suc %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (Pp, CT, D2, TB("e", "r")))
        ct = c2.st("jca", [c2.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), c2.st("a1i", [p.st("kfpfd", [], "%s e. %s" % (FPf("b"), FD))], "%s e. %s" % (FPf("b"), FD))], CT)
        al = c2.st("sylc", [sp, ct, kt], "A. e e. KEx A. r e. %s %s" % (D2, TB("e", "r")))
        r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (PYJ("b"), TB("e", "r"), TB(PYJ("b"), "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, TB(PYJ("b"), "r"), TB(PYJ("b"), R0)))],
                   "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (PYJ("b"), R0, D2, D2, TB("e", "r"), TB(PYJ("b"), R0)))
        b1 = c2.st("sylc", [c2.st("jca", [pK, L(r0, "%s e. %s" % (R0, D2))], "( %s e. KEx /\\ %s e. %s )" % (PYJ("b"), R0, D2)), al, r2], TB(PYJ("b"), R0))
        cu = c2.st("mpd", [c2.st("jca", [kpY, a2], "( %s /\\ A. q e. %s %s )" % (KPS(PYJ("b"), "suc %s" % Pp), XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U"), PBQ("q"))), b1],
                   "%s e. %s" % (CUe(PYJ("b"), R0), KI(PYJ("b"), W("S", R0, "U"))))
        # the value of the constant at S
        VB = k56a.VPbody("D", "N", "b", "U")
        v1 = c2.st("syl2anc", [c2.st("jca", [g2("D e. _V"), g2("N e. _V")], "( D e. _V /\\ N e. _V )"), c2.st("jca", [c2.st("elexd", [bo], "b e. _V"), c2.st("elexd", [sU], "U e. _V")], "( b e. _V /\\ U e. _V )"),
                               p.st("kvpval", [], "( ( ( D e. _V /\\ N e. _V ) /\\ ( b e. _V /\\ U e. _V ) ) -> %s = %s )" % (KVPJ("b"), VB))], "%s = %s" % (KVPJ("b"), VB))
        CUS = lambda s_: "( ( KCu ` %s ) ` <. suc %s , <. %s , <. %s , <. %s , U >. >. >. >. )" % (PYJ("b"), Pp, FPf("b"), s_, R0)
        v2 = c2.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (CUS("s"), CUS("S"))), p.st("eqid", [], "%s = %s" % (VB, VB)), p.st("fvex", [], "%s e. _V" % CUS("S"))],
                                     "( S e. %s -> ( %s ` S ) = %s )" % (D1, VB, CUS("S")))], "( %s ` S ) = %s" % (VB, CUS("S")))
        vs = c2.st("eqtrd", [c2.st("fveq1d", [v1], "%s = ( %s ` S )" % (VS_("b"), VB)), v2], "%s = %s" % (VS_("b"), CUS("S")))
        return c2.st("eqeltrd", [vs, cu], "%s e. %s" % (VS_("b"), KI(PYJ("b"), W("S", R0, "U"))))
    ral_intro(p, c, "k", "b", NF, lambda k: "%s e. %s" % (VS_(k), KI(PYJ(k), W("S", R0, "U"))), pb)
    p.done()


def k57a_tsub(s, m):
    from kasm import tsub
    return tsub(s, m)


if __name__ == "__main__":
    gen_kpyty()
    open("k57i.msrc", "w").write("\n".join(kh.L) + "\n")
