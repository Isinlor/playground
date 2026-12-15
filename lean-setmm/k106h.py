#!/usr/bin/env python3
"""v3 copy of k96g (base ` Z ` , a hypothesis): the entries of the converted valuations.
kctvalw: the entry ` o ` of the restored recursor's converted valuation
` ( CT ` q0 ) ` (krectyw) is the conversion of ` ( q0 ` o ) ` at its binder
` KSb <. NS , suc o >. ` and the converted prefix ` CVSq ` there; kcnvvalw:
the same for a rule's converted valuation ` CNV ( w0 ) ` (krcnvw); both with
the values of the converters and the prefixes in ` LW ^m _om ` ( ` kcvseq ` ).
kcvsagw: when ` q0 ` is a recursor valuation whose entries after the major
premise are those of ` w0 ` after the ` F ` fields, the two converters agree
on the motives and the minor premises, and so do the converted prefixes up
to ` NFM ` .  Writes k106h.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k63a import D1, D2, D3, CV
from k64b import RB
from k72a import NFM, NS
from k72b import KCVSEQ_H, KCVSEQ_C
from k41h import NF, Mm
from k105e import B0, CT, FFq, GVq, GVL, CVSq, Gq, CVq
from k106g import F, NLr, FRq, GRq, GRL, CVSr, Gr, CVr, CNV, NCr
from k105e import NCq, PFq
from k106g import PFr
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x


class Kit:
    """the converter facts for the valuation q with N binders in context c"""

    def __init__(self, p, c, q, ql, N, nl, FF, GVLf, GVf, CVSf, G, CVf, b0l):
        self.p, self.c, self.q, self.N = p, c, q, N
        self.FF, self.GVL, self.GV, self.CVS, self.G, self.CVf = FF, GVLf, GVf, CVSf, G, CVf
        self.ql, self.nl = ql, nl
        self.b0D = b0l
        FV = self.FV
        MP = lambda b: "( d1 e. %s , z0 e. LW |-> %s )" % (D2, GVLf(b, "d1", "z0"))
        cf = Ctx(p, (c.t, ("i1 e. %s" % N, "j1 e. %s" % D2, "u1 e. LW")))
        i1N, j1D, u1L = cf.get("i1 e. %s" % N), cf.get("j1 e. %s" % D2), cf.get("u1 e. LW")
        i1O = self.elnn(cf, "i1", i1N, N, up(p, nl, om(N), [c.H, cf.H]))
        f1 = cf.st("syl", [i1O, p.st("fvmpt", [p.st("!cong", [], "( d0 = i1 -> ( d1 e. %s , z0 e. LW |-> %s ) = %s )" % (D2, GVLf("d0", "d1", "z0"), MP("i1"))),
                                               p.st("eqid", [], "%s = %s" % (FF, FF)),
                                               p.st("mpoex", [p.st("ovex", [], "%s e. _V" % D2), p.st("lwex", [], "LW e. _V")], "%s e. _V" % MP("i1"))],
                                     "( i1 e. _om -> ( %s ` i1 ) = %s )" % (FF, MP("i1")))], "( %s ` i1 ) = %s" % (FF, MP("i1")))
        GI = GVLf("i1", "j1", "u1")
        giL = self.gvl_lw(cf, "i1", "j1", "u1")
        f2 = cf.st("syl3anc", [j1D, u1L, giL,
                               p.st("ovmpog", [p.st("!cong", [], "( d1 = j1 -> %s = %s )" % (GVLf("i1", "d1", "z0"), GVLf("i1", "j1", "z0"))),
                                               p.st("!cong", [], "( z0 = u1 -> %s = %s )" % (GVLf("i1", "j1", "z0"), GI)),
                                               p.st("eqid", [], "%s = %s" % (MP("i1"), MP("i1")))],
                                     "( ( j1 e. %s /\\ u1 e. LW /\\ %s e. LW ) -> ( j1 %s u1 ) = %s )" % (D2, GI, MP("i1"), GI))], "( j1 %s u1 ) = %s" % (MP("i1"), GI))
        DOV = "( %s ` <. j1 , u1 >. ) = ( j1 %s u1 )" % (MP("i1"), MP("i1"))
        f3 = cf.st("3eqtrd", [cf.st("fveq1d", [f1], "%s = ( %s ` <. j1 , u1 >. )" % (FV("i1", "j1", "u1"), MP("i1"))),
                              cf.st("a1i", [p.st("eqcomi", [p.st("df-ov", [], "( j1 %s u1 ) = ( %s ` <. j1 , u1 >. )" % (MP("i1"), MP("i1")))], DOV)], DOV), f2],
                   "%s = %s" % (FV("i1", "j1", "u1"), GI))
        self.FFEb = lambda b, a, y: "%s = %s" % (FV(b, a, y), GVLf(b, a, y))
        self.FFE = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s" % (N, D2, self.FFEb("i1", "j1", "u1"))
        self.ffe = p.st("ralrimivvva", [f3], "( %s -> %s )" % (c.H, self.FFE))
        HLs = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s e. LW" % (N, D2, FV("i1", "j1", "u1"))
        hl = p.st("ralrimivvva", [cf.st("eqeltrd", [f3, giL], "%s e. LW" % FV("i1", "j1", "u1"))], "( %s -> %s )" % (c.H, HLs))
        cg = Ctx(p, (c.t, ("i1 e. %s" % N, "u1 e. LW")))
        i1g = self.elnn(cg, "i1", cg.get("i1 e. %s" % N), N, up(p, nl, om(N), [c.H, cg.H]))
        HGs = "A. i1 e. %s A. u1 e. LW ( ( %s ` i1 ) ` u1 ) = %s" % (N, G, FV("i1", CVSf("i1"), "u1"))
        hg = p.st("ralrimivva", [self.gw_at(cg, "i1", i1g, "u1", cg.get("u1 e. LW"))], "( %s -> %s )" % (c.H, HGs))
        PFk = lambda k: "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (q, N, k)
        self.PFk = PFk
        self.WR = lambda k: RB(CVf(k, PFk(k)), k, B0)
        self.KSb_ = lambda k: "( %s = %s /\\ %s e. %s /\\ %s e. %s )" % (self.WR(k), CVSf(k), CVf(k, PFk(k)), D2, CVSf(k), D2)
        self.KSs = "A. k e. suc %s %s" % (N, self.KSb_("k"))
        mq = {"N": N, "Q": B0, "Z": q, "G": G, "F": FF, "b'": "t0", "a'": "e0", "b": "i1", "y": "u1", "a": "j1"}
        Hq, Cq = tinst(KCVSEQ_H, mq), tinst(KCVSEQ_C, mq)
        assert Hq[1][0] == HGs, (Hq[1][0][:300], HGs[:300])
        assert Hq[1][1] == HLs, (Hq[1][1][:300], HLs[:300])
        assert Cq == self.KSs, (Cq[:300], self.KSs[:300])
        self.ks = kasm.apply(p, c, "kcvseq", Hq, Cq, {om(N): nl, "%s e. %s" % (B0, D2): self.b0D, "%s e. %s" % (q, D2): ql, HGs: hg, HLs: hl})

    def FV(self, b, a, y):
        return "( ( %s ` %s ) ` <. %s , %s >. )" % (self.FF, b, a, y)

    def elnn(self, cc, a, al, b, bl):
        return cc.st("syl2anc", [al, bl, self.p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, b, b, a))], om(a))

    def gvl_lw(self, cc, b, a, y):
        p = self.p
        G_ = self.GV(b, a, y)
        return cc.st("ifclda", [p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (cc.H, G_, G_)),
                                p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cc.H, G_))], "%s e. LW" % self.GVL(b, a, y))

    def gw_at(self, cc, b, bl, y, yl):
        p, FF, G = self.p, self.FF, self.G
        GMb = "( y0 e. LW |-> ( ( %s ` %s ) ` <. %s , y0 >. ) )" % (FF, b, self.CVS(b))
        g1 = cc.st("syl", [bl, p.st("fvmpt", [p.st("!cong", [], "( l0 = %s -> ( y0 e. LW |-> ( ( %s ` l0 ) ` <. %s , y0 >. ) ) = %s )" % (b, FF, self.CVS("l0"), GMb)),
                                              p.st("eqid", [], "%s = %s" % (G, G)), p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % GMb)],
                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (b, G, b, GMb))], "( %s ` %s ) = %s" % (G, b, GMb))
        V_ = self.FV(b, self.CVS(b), y)
        g2 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GMb, GMb)), p.st("!cong", [], "( y0 = %s -> ( ( %s ` %s ) ` <. %s , y0 >. ) = %s )" % (y, FF, b, self.CVS(b), V_)), yl,
                               cc.st("a1i", [p.st("fvex", [], "%s e. _V" % V_)], "%s e. _V" % V_)], "( %s ` %s ) = %s" % (GMb, y, V_))
        return cc.st("eqtrd", [cc.st("fveq1d", [g1], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (G, b, y, GMb, y)), g2], "( ( %s ` %s ) ` %s ) = %s" % (G, b, y, V_))

    def ff_at(self, cc, ch, b, bl, a, al, y, yl):
        L = lambda lab, st: up(self.p, lab, st, ch)
        f_1 = rsp_at(self.p, cc, "i1", b, self.N, lambda i: "A. j1 e. %s A. u1 e. LW %s" % (D2, self.FFEb(i, "j1", "u1")), L(self.ffe, self.FFE), bl)
        f_2 = rsp_at(self.p, cc, "j1", a, D2, lambda j: "A. u1 e. LW %s" % self.FFEb(b, j, "u1"), f_1, al)
        return rsp_at(self.p, cc, "u1", y, "LW", lambda u: self.FFEb(b, a, u), f_2, yl)

    def ksat(self, cc, ch, K, Kl):
        """K e. suc N"""
        L = lambda lab, st: up(self.p, lab, st, ch)
        return rsp_at(self.p, cc, "k", K, "suc %s" % self.N, self.KSb_, L(self.ks, self.KSs), Kl)

    def cvat(self, cc, K, Kl, z, o, ol):
        p, G = self.p, self.G
        oO = self.elnn(cc, o, ol, K, Kl)
        T1 = "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) )" % (G, K, o, z, o)
        IFo = "if ( %s e. %s , %s , ( %s ` %s ) )" % (o, K, T1, z, o)
        IFi = "if ( i e. %s , ( ( %s ` ( KSb ` <. %s , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) )" % (K, G, K, z, z)
        CVv = self.CVf(K, z)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % T1)], "%s e. _V" % T1), cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (z, o))], "( %s ` %s ) e. _V" % (z, o))], "%s e. _V" % IFo)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVv, CVv)), p.st("!cong", [], "( i = %s -> %s = %s )" % (o, IFi, IFo)), oO, ifV], "( %s ` %s ) = %s" % (CVv, o, IFo))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFo, T1))], "( %s ` %s ) = %s" % (CVv, o, T1))

    def rbat(self, cc, Vv, n, r, o, ol, oO):
        p = self.p
        IFr = "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (o, n, Vv, o, r, o, n)
        IFu = "if ( u e. %s , ( %s ` u ) , ( %s ` ( KSb ` <. u , %s >. ) ) )" % (n, Vv, r, n)
        RBv = RB(Vv, n, r)
        A1, A2 = "( %s ` %s )" % (Vv, o), "( %s ` ( KSb ` <. %s , %s >. ) )" % (r, o, n)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % A1)], "%s e. _V" % A1), cc.st("a1i", [p.st("fvex", [], "%s e. _V" % A2)], "%s e. _V" % A2)], "%s e. _V" % IFr)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (RBv, RBv)), p.st("!cong", [], "( u = %s -> %s = %s )" % (o, IFu, IFr)), oO, ifV], "( %s ` %s ) = %s" % (RBv, o, IFr))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFr, A1))], "( %s ` %s ) = %s" % (RBv, o, A1))


def posval(name, desc, H, q, N, FF, GVLf, GVf, CVSf, G, CVf, VAL, val_eq, nlab):
    """the entries of the converted valuation VAL = RB ( CVf ( N , q ) , N , B0 ) ( through val_eq )"""
    p = P(name, desc)
    c = Ctx(p, H)
    g = c.get
    nl = nlab(p, c)
    kit = Kit(p, c, q, g("%s e. %s" % (q, D2)), N, nl, FF, GVLf, GVf, CVSf, G, CVf, g("%s e. %s" % (B0, D2)))
    RBQ = RB(CVf(N, q), N, B0)
    veq = val_eq(p, c)
    KS = lambda o: "( KSb ` <. %s , suc %s >. )" % (N, o)
    POS = lambda o: "( %s ` %s ) = %s" % (VAL, o, GVLf(KS(o), CVSf(KS(o)), "( %s ` %s )" % (q, o)))

    def ppos(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        oN = c2.get("g0 e. %s" % N)
        nl2 = L(nl, om(N))
        oO = kit.elnn(c2, "g0", oN, N, nl2)
        e0 = c2.st("fveq1d", [L(veq, "%s = %s" % (VAL, RBQ))], "( %s ` g0 ) = ( %s ` g0 )" % (VAL, RBQ))
        e1 = kit.rbat(c2, CVf(N, q), N, B0, "g0", oN, oO)
        e2 = kit.cvat(c2, N, nl2, q, "g0", oN)
        kr = c2.st("syl2anc", [nl2, oN, p.st("ksbreg", [], "( ( %s e. _om /\\ g0 e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = g0 ) )" % (N, N, KS("g0"), N, N, KS("g0")))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = g0 )" % (KS("g0"), N, N, KS("g0")))
        bN = c2.st("simpld", [kr], "%s e. %s" % (KS("g0"), N))
        bO = kit.elnn(c2, KS("g0"), bN, N, nl2)
        QO = "( %s ` g0 )" % q
        qL = c2.st("syl", [L(g("%s e. %s" % (q, D2)), "%s e. %s" % (q, D2)), p.st("kfvlw", [], "( %s e. %s -> %s e. LW )" % (q, D2, QO))], "%s e. LW" % QO)
        e3 = kit.gw_at(c2, KS("g0"), bO, QO, qL)
        bS = c2.st("syl", [bN, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (KS("g0"), N, KS("g0"), N))], "%s e. suc %s" % (KS("g0"), N))
        cD = c2.st("simp3d", [kit.ksat(c2, ch, KS("g0"), bS)], "%s e. %s" % (CVSf(KS("g0")), D2))
        e4 = kit.ff_at(c2, ch, KS("g0"), bN, CVSf(KS("g0")), cD, QO, qL)
        T1 = "( ( %s ` %s ) ` %s )" % (G, KS("g0"), QO)
        return c2.st("eqtrd", [c2.st("3eqtrd", [e0, e1, e2], "( %s ` g0 ) = %s" % (VAL, T1)), c2.st("eqtrd", [e3, e4], "%s = %s" % (T1, GVLf(KS("g0"), CVSf(KS("g0")), QO)))], POS("g0"))
    pos = ral_intro(p, c, "o", "g0", N, POS, ppos)
    CSD = "A. k e. suc %s %s e. %s" % (N, CVSf("k"), D2)
    csd = ral_intro(p, c, "k", "h0", "suc %s" % N, lambda k: "%s e. %s" % (CVSf(k), D2),
                    lambda ck: ck.st("simp3d", [kit.ksat(ck, [c.H, ck.H], "h0", ck.get("h0 e. suc %s" % N))], "%s e. %s" % (CVSf("h0"), D2)))
    c.st("3jca", [pos, csd, kit.ffe], "( A. o e. %s %s /\\ %s /\\ %s )" % (N, POS("o"), CSD, kit.FFE))
    p.done()
    return "( A. o e. %s %s /\\ %s /\\ %s )" % (N, POS("o"), CSD, kit.FFE)


KCTVAL_H = (("q0 e. %s" % D2, "%s e. %s" % (B0, D2)), "%s e. _om" % NF, "%s e. _om" % Mm)
KCNVVAL_H = (("w0 e. %s" % D2, "%s e. %s" % (B0, D2)), ("%s e. _om" % NF, "%s e. _om" % Mm), "%s e. _om" % F)
OUT = {}


def nl_ns(p, c):
    A = Arith(p, c, {NF: c.get(om(NF)), Mm: c.get(om(Mm))})
    return A.mem(NS)


def nl_nl(p, c):
    A = Arith(p, c, {NF: c.get(om(NF)), Mm: c.get(om(Mm)), F: c.get(om(F))})
    return A.mem(NLr)


def gen_kctvalw():
    CTq = "( %s ` q0 )" % CT
    RBQ = RB(CVq("q0", NS, "q0"), NS, B0)

    def veq(p, c):
        return c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CT, CT)), p.st("!cong", [], "( r1 = q0 -> %s = %s )" % (RB(CVq("r1", NS, "r1"), NS, B0), RBQ)), c.get("q0 e. %s" % D2),
                                c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBQ)], "%s e. _V" % RBQ)], "%s = %s" % (CTq, RBQ))
    OUT["kctvalw"] = posval("kctvalwp", "The entries of the restored recursor's converted valuation: entry ` o ` is the conversion of ` ( q0 ` o ) ` at its binder and the converted prefix there.",
                           KCTVAL_H, "q0", NS, FFq("q0"), lambda b, a, y: GVL("q0", b, a, y), lambda b, a, y: GVq("q0", b, a, y), lambda k: CVSq("q0", k), Gq("q0"),
                           lambda K, z: CVq("q0", K, z), CTq, veq, nl_ns)


def gen_kcnvvalw():
    RBW = RB(CVr("w0", NLr, "w0"), NLr, B0)

    def veq(p, c):
        return c.st("eqidd", [], "%s = %s" % (RBW, RBW))
    OUT["kcnvvalw"] = posval("kcnvvalwp", "The entries of a rule's converted valuation: entry ` o ` is the conversion of ` ( w0 ` o ) ` at its binder and the converted prefix there.",
                            KCNVVAL_H, "w0", NLr, FRq("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda b, a, y: GRq("w0", b, a, y), lambda k: CVSr("w0", k), Gr("w0"),
                            lambda K, z: CVr("w0", K, z), CNV("w0"), veq, nl_nl)


def POSC(q, N, VAL, GVLf, CVSf, FF):
    """the conclusion of posval"""
    KS = lambda o: "( KSb ` <. %s , suc %s >. )" % (N, o)
    POS = lambda o: "( %s ` %s ) = %s" % (VAL, o, GVLf(KS(o), CVSf(KS(o)), "( %s ` %s )" % (q, o)))
    FV = lambda b, a, y: "( ( %s ` %s ) ` <. %s , %s >. )" % (FF, b, a, y)
    FFE = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s = %s" % (N, D2, FV("i1", "j1", "u1"), GVLf("i1", "j1", "u1"))
    CSD = "A. k e. suc %s %s e. %s" % (N, CVSf("k"), D2)
    return "( A. o e. %s %s /\\ %s /\\ %s )" % (N, POS("o"), CSD, FFE)


KCTVAL_C = POSC("q0", NS, "( %s ` q0 )" % CT, lambda b, a, y: GVL("q0", b, a, y), lambda k: CVSq("q0", k), FFq("q0"))
KCNVVAL_C = POSC("w0", NLr, CNV("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda k: CVSr("w0", k), FRq("w0"))


if __name__ == "__main__":
    gen_kctvalw()
    gen_kcnvvalw()
    assert OUT["kctvalw"] == KCTVAL_C and OUT["kcnvvalw"] == KCNVVAL_C
    open("k106h.msrc", "w").write("\n".join(kh.L) + "\n")
