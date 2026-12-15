#!/usr/bin/env python3
"""v3 (k103, third part): the result type of a constructor with the
block's parameters.  kcodomp: when a constructor's former has no indices,
the value of its result type at a valuation ` q ` of its binders ( the
parameters and the fields , reached from the base ) is the set of coherent
trees of the former with no index values at the parameters' valuation, the
shift of ` q ` by the fields ( ` kcodom ` with parameters ).  The proof is
k43g's ` kmvcbtyp ` up to the result type's value at ` z ` ( ` kmspfi ` )
and the parameters of its argument valuation ( ` kxteq ` ), followed by
k70a's last steps.  Writes k103c.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx
from k15d import KIg
from k24a import SH, ROOT
from k40a import MCO as CO, MRX as RX
from k42c import fJ
from k42d import PRs
import k43g
from k43g import KVCB_H, OJ, Bj, XTC
from k70a import VNIo
from k13b import D1, D2, D3, up
from k13c import AW, ral_intro, rsp_at
from k15d import ARGSo, LL
from k16d import kawext_inst
from k42c import Pp
from k43g import NN, Qq, I_
from k42m import SPJ, IC
del kh.L[:]

RECv = lambda q: "{ t e. %s | %s = <. %s , (/) >. }" % (CO("D", "S", "T", SH(q, fJ)), RX("D", "S", "T", SH(q, fJ), ROOT("t")), OJ)
KCODC = lambda q: "%s = %s" % (KIg(Bj, q, "U"), RECv(q))
KCODOMP_H = (KVCB_H, (VNIo, "-. %s" % PRs))
KCODOMP_C = "A. q e. %s %s" % (XTC, KCODC("q"))

TAIL = '''        assert FI == FIt(OJ)
        MC0 = MCY("D", "S", "T", Z0j, OJ)
        IFv = IFZt(OJ, Z0j)
        assert IFv == "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, MC0, MC0)
        f2 = c2.st("eqtrd", [fiz, c2.st("iffalsed", [c2.get("-. %s" % PRs)], "%s = %s" % (IFv, MC0))], "( %s ` %s ) = %s" % (FI, Z0j, MC0))
        PAR0 = MPAR("D", Z0j, OJ)
        assert PAR0 == PW and MC0.count(PAR0) == 2
        MC1 = MC0.replace(PAR0, SHv)
        m1 = c2.st("syl", [pe0, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PAR0, SHv, MC0, MC1))], "%s = %s" % (MC0, MC1))
        IX = "( i e. %s |-> ( %s ` i ) )" % (Qq, Z0j)
        IX0 = "( i e. (/) |-> ( %s ` i ) )" % Z0j
        assert MC1.count(IX) == 1
        ixe = c2.st("eqtrd", [c2.st("syl", [c2.get(VNIo), p.st("mpteq1", [], "( %s = (/) -> %s = %s )" % (Qq, IX, IX0))], "%s = %s" % (IX, IX0)),
                              c2.st("a1i", [p.st("mpt0", [], "%s = (/)" % IX0)], "%s = (/)" % IX0)], "%s = (/)" % IX)
        MC3 = MC1.replace(IX, "(/)")
        assert MC3 == RECv("z"), MC3[:300]
        m3 = c2.st("syl", [ixe, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (IX, MC1, MC3))], "%s = %s" % (MC1, MC3))
        k2 = c2.st("eqtrd", [kib, f2], "%s = %s" % (KIg(Bj, "z", "U"), MC0))
        return c2.st("eqtrd", [c2.st("eqtrd", [k2, m1], "%s = %s" % (KIg(Bj, "z", "U"), MC1)), m3], KCODC("z"))
    ral_intro(p, c, "q", "z", XTC, KCODC, pz)
    p.done()
'''


def _src():
    src = inspect.getsource(k43g.gen_kmvcbtyp)
    reps = [("def gen_kmvcbtyp():", "def gen_kcodomp():"),
            ('p = P("kmvcbtyp", "The value of a constructor of a mutual block with recursive fields lies in the value of its type.")',
             'p = P("kcodomp", "v3: when a constructor\'s former has no indices, the value of the constructor\'s result type at a valuation of its binders is the set of coherent trees of the former with no index values at the parameters\' valuation, the valuation\'s shift by the fields.")'),
            ("    c = Ctx(p, KVCB_H)\n", "    c = Ctx(p, KCODOMP_H)\n")]
    for a, b in reps:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    cut = "        shvD = c2.st("
    assert src.count(cut) == 1
    return src[:src.index(cut)] + TAIL


# ------------------------------------------------------------------ kresx
AGRW = "A. w e. %s ( R ` ( %s +o w ) ) = ( Q ` ( %s +o w ) )" % (Pp, fJ, fJ)
KRESX_H = ((("S e. %s" % D1, "U e. %s" % D3), ("R e. %s" % D2, "Q e. %s" % D2)), (("%s e. KEx" % Bj, "%s e. _om" % Pp, "%s e. _om" % fJ), (SPJ, VNIo)), AGRW)
KRESX_C = "%s = %s" % (KIg(Bj, "R", "U"), KIg(Bj, "Q", "U"))
LEV = "( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) )" % (I_, LL)


def gen_kresx():
    p = P("kresx", "v3: when a constructor's former has no indices, the value of the constructor's result type (its former applied to the parameters) depends only on the parameters' part of the valuation, the valuation's shift by the fields.")
    c = Ctx(p, KRESX_H)
    g = c.get
    sS, sU = g("S e. %s" % D1), g("U e. %s" % D3)
    bK, sP, fO = g("%s e. KEx" % Bj), g("%s e. _om" % Pp), g("%s e. _om" % fJ)
    spj, vni, agr = g(SPJ), g(VNIo), g(AGRW)
    assert NN == "( %s +o %s )" % (Pp, Qq) and VNIo == "%s = (/)" % Qq
    nn = c.st("eqtrd", [c.st("oveq2d", [vni], "%s = ( %s +o (/) )" % (NN, Pp)), c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))],
              "%s = %s" % (NN, Pp))
    nNN = c.st("eqeltrd", [nn, sP], "%s e. _om" % NN)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    spn = c.st("simplrd", [spj], "( %s KSp %s ) = %s" % (Bj, NN, IC))
    SPP = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >." % (Pp, Bj, Qq, fJ)
    spp = c.st("simprld", [spj], SPP)
    HD = "( %s KSp %s )" % (Bj, NN)
    KSPB = lambda b, r: "( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o -> %s = %s )" % (NN, b, KIg(b, r, "U"), AW(KIg("( %s KSp %s )" % (b, NN), r, "U"), NN, ARGSo(b, r, "U")))
    ks = p.st("kisp", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. b e. KEx A. r e. %s %s ) )" % (NN, D1, D3, D2, KSPB("b", "r")))
    ks1 = c.st("sylc", [nNN, c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), ks], "A. b e. KEx A. r e. %s %s" % (D2, KSPB("b", "r")))

    def val(r, rl):
        """( H -> KI ( Bj ) at r = AW ( LEV , NN , ARGSo ( Bj , r , U ) ) )"""
        ks2 = c.st("sylc", [c.st("jca", [bK, rl], "( %s e. KEx /\\ %s e. %s )" % (Bj, r, D2)), ks1,
                            p.st("rspc2v", [p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (Bj, KSPB("b", "r"), KSPB(Bj, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (r, KSPB(Bj, "r"), KSPB(Bj, r)))],
                                 "( ( %s e. KEx /\\ %s e. %s ) -> ( A. b e. KEx A. r e. %s %s -> %s ) )" % (Bj, r, D2, D2, KSPB("b", "r"), KSPB(Bj, r)))], KSPB(Bj, r))
        kiB = c.st("mpd", [sph, ks2], "%s = %s" % (KIg(Bj, r, "U"), AW(KIg(HD, r, "U"), NN, ARGSo(Bj, r, "U"))))
        h1 = c.st("fveq1d", [c.st("fveq2d", [spn], "( KI ` %s ) = ( KI ` %s )" % (HD, IC))], "%s = %s" % (KIg(HD, r, "U"), KIg(IC, r, "U")))
        h2 = c.st("syl", [c.st("3jca", [sS, rl, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, r, D2, D3)),
                          p.st("kict", [p.st("fvex", [], "%s e. _V" % I_), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LL)],
                               "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) -> %s = %s )" % (D1, r, D2, D3, KIg(IC, r, "U"), LEV))], "%s = %s" % (KIg(IC, r, "U"), LEV))
        hv = c.st("eqtrd", [h1, h2], "%s = %s" % (KIg(HD, r, "U"), LEV))
        e1 = c.st("syl", [hv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KIg(HD, r, "U"), LEV, AW(KIg(HD, r, "U"), NN, ARGSo(Bj, r, "U")), AW(LEV, NN, ARGSo(Bj, r, "U"))))],
                  "%s = %s" % (AW(KIg(HD, r, "U"), NN, ARGSo(Bj, r, "U")), AW(LEV, NN, ARGSo(Bj, r, "U"))))
        ITo = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (Bj, o, KIg("( %s KAg %s )" % (Bj, o), r, "U"))
        cbv = p.st("cbvmptv", [p.st("!cong", [], "( o = w -> %s = %s )" % (ITo("o"), ITo("w")))], "%s = %s" % (ARGSo(Bj, r, "U"), AWr(r)))
        e2 = c.st("a1i", [p.st("ax-mp", [cbv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ARGSo(Bj, r, "U"), AWr(r), AW(LEV, NN, ARGSo(Bj, r, "U")), AW(LEV, NN, AWr(r))))],
                                  "%s = %s" % (AW(LEV, NN, ARGSo(Bj, r, "U")), AW(LEV, NN, AWr(r))))], "%s = %s" % (AW(LEV, NN, ARGSo(Bj, r, "U")), AW(LEV, NN, AWr(r))))
        return c.st("eqtrd", [c.st("eqtrd", [kiB, e1], "%s = %s" % (KIg(Bj, r, "U"), AW(LEV, NN, ARGSo(Bj, r, "U")))), e2], "%s = %s" % (KIg(Bj, r, "U"), AW(LEV, NN, AWr(r))))
    AWr = lambda r: "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (Bj, KIg("( %s KAg w )" % Bj, r, "U"))
    rD, qD = g("R e. %s" % D2), g("Q e. %s" % D2)
    vR, vQ = val("R", rD), val("Q", qD)

    def argsd(r, rl):
        ITo = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (Bj, o, KIg("( %s KAg %s )" % (Bj, o), r, "U"))
        AWW = "( w e. _om |-> %s )" % ITo("w")
        d0 = c.st("syl2anc", [c.st("3jca", [sS, rl, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, r, D2, D3)), c.st("a1i", [p.st("fvex", [], "%s e. _V" % Bj)], "%s e. _V" % Bj),
                              p.st("kargsd2", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, r, D2, D3, Bj, AWW, D2))], "%s e. %s" % (AWW, D2))
        assert AWW == AWr(r)
        return d0
    aR, aQ = argsd("R", rD), argsd("Q", qD)

    def per(cd):
        ch = [c.H, cd.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dN = cd.get("d e. %s" % NN)
        dP = cd.st("eleqtrd", [dN, L(nn, "%s = %s" % (NN, Pp))], "d e. %s" % Pp)
        do = cd.st("syl2anc", [dP, L(sP, "%s e. _om" % Pp), p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Pp, Pp))], "d e. _om")
        BV = "<. (/) , ( %s +o d ) >." % fJ
        sh = rsp_at(p, cd, "w", "d", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( %s +o %s ) >." % (Bj, Qq, w, fJ, w), L(spp, SPP), dP)
        q0 = cd.st("eqtrd", [cd.st("oveq1d", [L(vni, VNIo)], "( %s +o d ) = ( (/) +o d )" % Qq), cd.st("syl", [do, p.st("nna0r", [], "( d e. _om -> ( (/) +o d ) = d )")], "( (/) +o d ) = d")],
                     "( %s +o d ) = d" % Qq)
        ag = cd.st("eqtr3d", [cd.st("oveq2d", [q0], "( %s KAg ( %s +o d ) ) = ( %s KAg d )" % (Bj, Qq, Bj)), sh], "( %s KAg d ) = %s" % (Bj, BV))
        fdO = cd.st("syl2anc", [L(fO, "%s e. _om" % fJ), do, p.st("nnacl", [], "( ( %s e. _om /\\ d e. _om ) -> ( %s +o d ) e. _om )" % (fJ, fJ))], "( %s +o d ) e. _om" % fJ)
        bvK = cd.st("syl", [fdO, p.st("kexbv", [], "( ( %s +o d ) e. _om -> %s e. KEx )" % (fJ, BV))], "%s e. KEx" % BV)
        agK = cd.st("eqeltrd", [ag, bvK], "( %s KAg d ) e. KEx" % Bj)

        def at(r, rl):
            ITo = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (Bj, o, KIg("( %s KAg %s )" % (Bj, o), r, "U"))
            KA = KIg("( %s KAg d )" % Bj, r, "U")
            f1 = cd.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> %s = %s )" % (ITo("w"), ITo("d"))), p.st("eqid", [], "%s = %s" % (AWr(r), AWr(r))),
                                                  p.st("ifex", [p.st("fvex", [], "%s e. _V" % KA), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITo("d"))],
                                           "( d e. _om -> ( %s ` d ) = %s )" % (AWr(r), ITo("d")))], "( %s ` d ) = %s" % (AWr(r), ITo("d")))
            f2 = cd.st("eqtrd", [f1, cd.st("iftrued", [agK], "%s = %s" % (ITo("d"), KA))], "( %s ` d ) = %s" % (AWr(r), KA))
            f3 = cd.st("fveq1d", [cd.st("fveq2d", [ag], "( KI ` ( %s KAg d ) ) = ( KI ` %s )" % (Bj, BV))], "%s = %s" % (KA, KIg(BV, r, "U")))
            f4 = cd.st("syl", [cd.st("3jca", [L(sS, "S e. %s" % D1), L(rl, "%s e. %s" % (r, D2)), L(sU, "U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, r, D2, D3)),
                               p.st("kibt", [p.st("ovex", [], "( %s +o d ) e. _V" % fJ)], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) -> %s = ( %s ` ( %s +o d ) ) )" % (D1, r, D2, D3, KIg(BV, r, "U"), r, fJ))],
                       "%s = ( %s ` ( %s +o d ) )" % (KIg(BV, r, "U"), r, fJ))
            return cd.st("eqtrd", [cd.st("eqtrd", [f2, f3], "( %s ` d ) = %s" % (AWr(r), KIg(BV, r, "U"))), f4], "( %s ` d ) = ( %s ` ( %s +o d ) )" % (AWr(r), r, fJ))
        eR, eQ = at("R", rD), at("Q", qD)
        aw = rsp_at(p, cd, "w", "d", Pp, lambda w: "( R ` ( %s +o %s ) ) = ( Q ` ( %s +o %s ) )" % (fJ, w, fJ, w), L(agr, AGRW), dP)
        return cd.st("eqtr4d", [cd.st("eqtrd", [eR, aw], "( %s ` d ) = ( Q ` ( %s +o d ) )" % (AWr("R"), fJ)), eQ], "( %s ` d ) = ( %s ` d )" % (AWr("R"), AWr("Q")))
    prem = ral_intro(p, c, "o", "d", NN, lambda o: "( %s ` %s ) = ( %s ` %s )" % (AWr("R"), o, AWr("Q"), o), per)
    lv = c.st("a1i", [p.st("fvex", [], "%s e. _V" % LEV)], "%s e. _V" % LEV)
    kw = kawext_inst(p, c, NN, nNN, AWr("Q"), aQ, LEV, lv, AWr("R"), aR, prem)
    c.st("eqtr4d", [c.st("eqtrd", [vR, kw], "%s = %s" % (KIg(Bj, "R", "U"), AW(LEV, NN, AWr("Q")))), vQ], KRESX_C)
    p.done()


# ------------------------------------------------------------------ kcodomp
def gen_kcodomp():
    ns = dict(vars(k43g))
    ns.update(P=P, KCODOMP_H=KCODOMP_H, KCODC=KCODC, RECv=RECv, VNIo=VNIo, PRs=PRs)
    exec(_src(), ns)
    ns["gen_kcodomp"]()


if __name__ == "__main__":
    gen_kresx()
    gen_kcodomp()
    open("k103c.msrc", "w").write("\n".join(kh.L) + "\n")
