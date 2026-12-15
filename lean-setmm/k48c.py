#!/usr/bin/env python3
"""Step 4c, M5 (k48, third part): ` kmindscpr ` : an environment extended by
a mutual block is scoped ( k33b's ` kindscpr ` for a mutual block).  The
names are the old names ` Y ` , the formers' names, the constructors' names
and the recursors' names ( ` YR ` ); every type of a new constant and every
side and type of a new iota rule mentions only names in ` YR ` ( ` kmnmrtr ` ,
` kmnmrl ` , ` kmnmrh ` , ` kmnmry ` of k46 at ` YR ` ), and ` YR ` is part of
the domain of the extended environment.
Writes k48c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D3, up
from k13c import ral_intro, rsp_at
from k16d import elnn_l
from k19a import NM, PM, nm_eq
import k20d as K20D
from k20d import Z0
from k20c import ent_eq, subst_goal
from k20e import SCN, INV1, INV2, G3 as G3s, Z3
from k33b import pm_of, un_om
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Ie, Ae
import k43b
import k44m
import k45d
import k46a
import k46b
import k48a
from k48a import nm_as_e, XIF, XIC, XIR, XI1M, XI2M, EXTM, RLj, RHj, RYj, KRTe
from k48b import L0X, PEREX, NMCR, YI, YC, MPI, MPK, MPR, pere_facts, ran_mem, rn_sub, cbv_all
from k45b import pick

grp, conj_split = k44m.grp, k44m.conj_split
GC, GCo, OWN = k43b.GC, k43b.GCo, k43b.OWN
RA, RAM, IXA = k46b.RA, k46b.RAM, k45d.IXA
DE = "dom ( 1st ` E )"
DM1 = "dom ( 1st ` %s )" % EXTM
YR = "( %s u. ran %s )" % (YC, MPR)
NEEDS = set(k46a.KMNMRTR_L) | set(k46b.KMNMR_L) | {"Y e. %s" % PM, RA, "R e. _V"}
NEED0 = [l for l in L0X if l in NEEDS]
assert {"D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, k45d.FORM, k45d.G3R, k45d.TGFA, k45d.SPKA, IXA, "Y e. %s" % PM, RA, "R e. _V"} <= set(NEED0)
KMSCPR_L = ["E e. KScp", "Y C_ %s" % DE] + NEED0 + [PEREX, NMCR]
KMSCPR_H = grp(KMSCPR_L)
KMSCPR = "%s e. KScp" % EXTM
A1 = "( ( 1st ` E ) u. %s )" % XI1M
B1 = "( ( 2nd ` E ) u. %s )" % XI2M
U2 = "( %s u. %s )" % (XIF, XIC)
assert EXTM == "<. %s , %s >." % (A1, B1)
EF = lambda e: "<. %s , <. L , %s >. >." % (Ie(e), Ae(e))
EC = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
ER = lambda e: "<. ( R ` %s ) , <. M , %s >. >." % (e, KRTe(e))
EL = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))
assert XIF == "ran ( e e. %s |-> %s )" % (NF, EF("e")) and XIC == "ran ( j e. %s |-> %s )" % (Mm, EC("j"))
assert XIR == "ran ( e e. %s |-> %s )" % (NF, ER("e")) and XI2M == "ran ( j e. %s |-> %s )" % (Mm, EL("j"))


def ran_in(p, c, v, dom, EB, x, xl):
    """( H -> EB(x) e. ran ( v e. dom |-> EB(v) ) ) from ( H -> x e. dom )"""
    MP = "( %s e. %s |-> %s )" % (v, dom, EB(v))
    K0 = EB(x)
    er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. ran %s <-> E. %s e. %s %s = %s ) )" % (K0, K0, MP, v, dom, K0, EB(v)))],
               "( %s e. ran %s <-> E. %s e. %s %s = %s )" % (K0, MP, v, dom, K0, EB(v)))
    ex = c.st("sylancl", [xl, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, x, K0, EB(v), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> E. %s e. %s %s = %s )" % (x, dom, K0, K0, v, dom, K0, EB(v)))],
               "E. %s e. %s %s = %s" % (v, dom, K0, EB(v)))
    return c.st("mpbird", [ex, c.st("a1i", [er], "( %s e. ran %s <-> E. %s e. %s %s = %s )" % (K0, MP, v, dom, K0, EB(v)))], "%s e. ran %s" % (K0, MP))


def rn_ss(p, c, MP, dom, allX, v, X):
    """( H -> ran MP C_ X ) from ( H -> A. v e. dom body(v) e. X ) , MP = ( r' e. dom |-> body(r') )"""
    hdr = "( r' e. %s |-> " % dom
    body = lambda x: tsub(MP[len(hdr):-2], {"r'": x})
    a = cbv_all(p, c, allX, dom, lambda x: "%s e. %s" % (body(x), X), v, "r'")
    return c.st("syl", [a, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( A. r' e. %s %s e. %s -> ran %s C_ %s )" % (dom, body("r'"), X, MP, X))], "ran %s C_ %s" % (MP, X))


def from_ran(p, cn, ENT, v, dom, EB, CV, prove, G):
    """( cn.H -> G ) from cn's hypothesis ENT e. ran ( v e. dom |-> EB(v) ) and prove(ce, chain) : ( ce.H -> G ) in ce = cn + CV e. dom + ENT = EB(CV)"""
    RN = "ran ( %s e. %s |-> %s )" % (v, dom, EB(v))
    MP = RN[4:]
    el = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. %s e. %s %s = %s ) )" % (ENT, ENT, RN, v, dom, ENT, EB(v)))],
               "( %s e. %s <-> E. %s e. %s %s = %s )" % (ENT, RN, v, dom, ENT, EB(v)))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, CV, ENT, EB(v), ENT, EB(CV)))], "( E. %s e. %s %s = %s <-> E. %s e. %s %s = %s )" % (v, dom, ENT, EB(v), CV, dom, ENT, EB(CV)))
    ex = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (ENT, RN)), el], "E. %s e. %s %s = %s" % (v, dom, ENT, EB(v))), cv], "E. %s e. %s %s = %s" % (CV, dom, ENT, EB(CV)))
    cm = Ctx(p, (cn.t, "%s e. %s" % (CV, dom)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, EB(CV))))
    g = prove(ce, [cm.H, ce.H])
    return cn.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, EB(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, dom, ENT, EB(CV), G))], G)


def gen_kmindscpr():
    p = P("kmindscpr", "An environment extended by a mutual block whose types mention only declared names and the block's own names is scoped ( ` kindscpr ` for a mutual block).")
    c = Ctx(p, KMSCPR_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KMSCPR.split()) | {"h", "p", "q", "r", "a", "b", "j", "o", "k", "e", "w'", "z", "s", "r'"}
    MV, = pick(toks, 1)
    CV = MV
    mMt, eNt = "%s e. %s" % (MV, Mm), "%s e. %s" % (MV, NF)
    yP, sD = g("Y e. %s" % PM), g("D e. _V")
    yo = c.st("syl", [yP, p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
    iom = cbv_all(p, c, g(IXA), NF, lambda x: "%s e. _om" % Ie(x), "e", "j")
    rom = cbv_all(p, c, g(RA), NF, lambda x: "( R ` %s ) e. _om" % x, "e", "j")

    def pko(c2):
        gcj = rsp_at(p, c2, "j'", MV, Mm, GCo, c2.get(GC), c2.get(mMt))
        g2 = conj_split(GCo(MV))[1]
        return c2.st("simp1d", [c2.st("simprd", [gcj], g2)], "%s e. _om" % Ks(MV))
    kom = ral_intro(p, c, "j", MV, Mm, lambda j: "%s e. _om" % Ks(j), pko)
    # the names: Y C_ YI C_ YC C_ YR , all sets of naturals
    isub = rn_sub(p, c, MPI, NF, iom, "j")
    yisub = un_om(p, c, "Y", "ran %s" % MPI, yo, isub)
    ksub = rn_sub(p, c, MPK, Mm, kom, "j")
    ycsub = un_om(p, c, YI, "ran %s" % MPK, yisub, ksub)
    rsub = rn_sub(p, c, MPR, NF, rom, "j")
    yrsub = un_om(p, c, YC, "ran %s" % MPR, ycsub, rsub)
    yiP, yrP = pm_of(p, c, YI, yisub), pm_of(p, c, YR, yrsub)
    s1, s2, s3 = p.st("ssun1", [], "Y C_ %s" % YI), p.st("ssun1", [], "%s C_ %s" % (YI, YC)), p.st("ssun1", [], "%s C_ %s" % (YC, YR))
    s23 = p.st("sstri", [s2, s3], "%s C_ %s" % (YI, YR))
    yiyr = c.st("a1i", [s23], "%s C_ %s" % (YI, YR))
    ycyr = c.st("a1i", [s3], "%s C_ %s" % (YC, YR))
    yyr = c.st("a1i", [p.st("sstri", [s1, s23], "Y C_ %s" % YR)], "Y C_ %s" % YR)
    # the names of the block in YR
    isa = ral_intro(p, c, "e", MV, NF, lambda e: "%s e. %s" % (Ie(e), YR),
                    lambda c2: c2.st("sseldd", [up(p, yiyr, "%s C_ %s" % (YI, YR), [c.H, c2.H]),
                                                c2.st("syl", [ran_mem(p, c2, MPI, NF, MV, c2.get(eNt)), p.st("elun2", [], "( %s e. ran %s -> %s e. %s )" % (Ie(MV), MPI, Ie(MV), YI))], "%s e. %s" % (Ie(MV), YI))],
                                     "%s e. %s" % (Ie(MV), YR)))
    ksa = ral_intro(p, c, "j'", MV, Mm, lambda j: "%s e. %s" % (Ks(j), YR),
                    lambda c2: c2.st("sseldd", [up(p, ycyr, "%s C_ %s" % (YC, YR), [c.H, c2.H]),
                                                c2.st("syl", [ran_mem(p, c2, MPK, Mm, MV, c2.get(mMt)), p.st("elun2", [], "( %s e. ran %s -> %s e. %s )" % (Ks(MV), MPK, Ks(MV), YC))], "%s e. %s" % (Ks(MV), YC))],
                                     "%s e. %s" % (Ks(MV), YR)))
    ram = ral_intro(p, c, "e", MV, NF, lambda e: "( R ` %s ) e. %s" % (e, YR),
                    lambda c2: c2.st("syl", [ran_mem(p, c2, MPR, NF, MV, c2.get(eNt)), p.st("elun2", [], "( ( R ` %s ) e. ran %s -> ( R ` %s ) e. %s )" % (MV, MPR, MV, YR))], "( R ` %s ) e. %s" % (MV, YR)))

    def pna(c2):
        ch = [c.H, c2.H]
        f = pere_facts(p, c, c2, ch, MV, c2.get(eNt))
        na = nm_as_e(p, c2, f, MV)
        return K20D.knmss_at(p, c2, Ae(MV), f["%s e. KEx" % Ae(MV)], up(p, yP, "Y e. %s" % PM, ch), up(p, yrP, "%s e. %s" % (YR, PM), ch), up(p, yyr, "Y C_ %s" % YR, ch), na, Y="Y", M=YR)
    nmaa = ral_intro(p, c, "e", MV, NF, lambda e: NM(Ae(e), YR), pna)

    def pnc(c2):
        ch = [c.H, c2.H]
        mM = c2.get(mMt)
        gcj = rsp_at(p, c2, "j'", MV, Mm, GCo, up(p, g(GC), GC, ch), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))], "%s e. KEx" % Cs(MV))
        nmc = rsp_at(p, c2, "j", MV, Mm, lambda j: NM(Cs(j), YI), up(p, g(NMCR), NMCR, ch), mM)
        return K20D.knmss_at(p, c2, Cs(MV), cK, up(p, yiP, "%s e. %s" % (YI, PM), ch), up(p, yrP, "%s e. %s" % (YR, PM), ch), up(p, yiyr, "%s C_ %s" % (YI, YR), ch), nmc, Y=YI, M=YR)
    nmca = ral_intro(p, c, "j'", MV, Mm, lambda j: NM(Cs(j), YR), pnc)
    NMH = [tsub(l, {"M": YR}) for l in (k46a.NMAA, k46a.NMCA, k46a.ISA, k46a.KSA, RAM)]
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    base = {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3, "%s e. %s" % (YR, PM): yrP,
            NMH[0]: nmaa, NMH[1]: nmca, NMH[2]: isa, NMH[3]: ksa, NMH[4]: ram}
    mt = {"M": YR, "S": Z0, "T": Z3}
    # the types of the recursors
    def pnr(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        f = {k: up(p, v, k, ch) for k, v in base.items()}
        f["%s e. %s" % (MV, NF)] = el
        mE = dict(mt, E=MV)
        nr = kasm.apply(p, c2, "kmnmrtr", tinst(k46a.KMNMRTR_H, mE), tsub(k46a.KMNMRTR_C, mE), f)
        RT = tinst(k45d.TB2(k48a.RTGm), {"E": MV})
        nRG = c2.st("simprd", [nr], NM(RT, YR))
        eo = elnn_l(p, c2, MV, el, NF, c2.get("%s e. _om" % NF))
        kr = c2.st("syl2anc", [c2.get("D e. _V"), eo, p.st("kmrtrg", [], "( ( D e. _V /\\ %s e. _om ) -> %s = %s )" % (MV, KRTe(MV), RT))], "%s = %s" % (KRTe(MV), RT))
        return c2.st("mpbird", [nRG, nm_eq(p, c2, kr, KRTe(MV), RT, YR)], NM(KRTe(MV), YR))
    nmra = ral_intro(p, c, "e", MV, NF, lambda e: NM(KRTe(e), YR), pnr)
    # the sides and types of the iota rules
    RLB = lambda j: "( %s /\\ %s /\\ %s )" % (NM(RLj(j), YR), NM(RHj(j), YR), NM(RYj(j), YR))

    def pnl(c2):
        ch = [c.H, c2.H]
        mM = c2.get(mMt)
        f = {k: up(p, v, k, ch) for k, v in base.items()}
        f[mMt] = mM
        oN = rsp_at(p, c2, "o", MV, Mm, lambda o: "%s e. %s" % (Os(o), NF), up(p, g(OWN), OWN, ch), mM)
        RO = "( R ` %s )" % Os(MV)
        f["%s e. %s" % (RO, YR)] = rsp_at(p, c2, "e", Os(MV), NF, lambda e: "( R ` %s ) e. %s" % (e, YR), up(p, ram, NMH[4], ch), oN)
        f["%s e. _om" % RO] = rsp_at(p, c2, "j", Os(MV), NF, lambda e: "( R ` %s ) e. _om" % e, up(p, rom, "A. j e. %s ( R ` j ) e. _om" % NF, ch), oN)
        mJ = dict(mt, J=MV)
        nl = kasm.apply(p, c2, "kmnmrl", tinst(k46b.KMNMRL_H, mJ), NM(RLj(MV), YR), f)
        nh = kasm.apply(p, c2, "kmnmrh", tinst(k46b.KMNMRH_H, mJ), NM(RHj(MV), YR), f)
        ny = kasm.apply(p, c2, "kmnmry", tinst(k46b.KMNMR_H, mJ), NM(RYj(MV), YR), f)
        return c2.st("3jca", [nl, nh, ny], RLB(MV))
    nmla = ral_intro(p, c, "j", MV, Mm, RLB, pnl)
    # the first component of the extended environment and its domain
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    u2V = p.st("unex", [rn(XIF, nV), rn(XIC, mV)], "%s e. _V" % U2)
    x1V = p.st("unex", [u2V, rn(XIR, nV)], "%s e. _V" % XI1M)
    x2V = rn(XI2M, mV)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTM, A1))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXTM, B1))

    def in_dom(c_, n, nVl, rest, ent_in_x1):
        ent = "<. %s , %s >." % (n, rest)
        a = c_.st("syl", [ent_in_x1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1M, ent, A1))], "%s e. %s" % (ent, A1))
        b = c_.st("eleqtrrd", [a, c_.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTM, A1))], "%s e. ( 1st ` %s )" % (ent, EXTM))
        im = c_.st("opeldmd", [nVl, c_.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXTM, n, DM1))
        return c_.st("mpd", [b, im], "%s e. %s" % (n, DM1))

    def u2_in(c_, x, xl, left):
        X2 = "( %s e. %s -> %s e. %s )" % (x, XIF if left else XIC, x, U2)
        a = c_.st("syl", [xl, p.st("elun1" if left else "elun2", [], X2)], "%s e. %s" % (x, U2))
        return c_.st("syl", [a, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (x, U2, x, XI1M))], "%s e. %s" % (x, XI1M))

    def pid(c2):
        el = c2.get(eNt)
        x = u2_in(c2, EF(MV), ran_in(p, c2, "e", NF, EF, MV, el), True)
        return in_dom(c2, Ie(MV), c2.st("a1i", [p.st("fvex", [], "%s e. _V" % Ie(MV))], "%s e. _V" % Ie(MV)), "<. L , %s >." % Ae(MV), x)
    idm = ral_intro(p, c, "r'", MV, NF, lambda e: "%s e. %s" % (Ie(e), DM1), pid)

    def pkd(c2):
        mM = c2.get(mMt)
        x = u2_in(c2, EC(MV), ran_in(p, c2, "j", Mm, EC, MV, mM), False)
        return in_dom(c2, Ks(MV), c2.st("a1i", [p.st("fvex", [], "%s e. _V" % Ks(MV))], "%s e. _V" % Ks(MV)), "<. L , %s >." % Cs(MV), x)
    kdm = ral_intro(p, c, "r'", MV, Mm, lambda j: "%s e. %s" % (Ks(j), DM1), pkd)

    def prd(c2):
        el = c2.get(eNt)
        r = ran_in(p, c2, "e", NF, ER, MV, el)
        x = c2.st("syl", [r, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ER(MV), XIR, ER(MV), XI1M))], "%s e. %s" % (ER(MV), XI1M))
        return in_dom(c2, "( R ` %s )" % MV, c2.st("a1i", [p.st("fvex", [], "( R ` %s ) e. _V" % MV)], "( R ` %s ) e. _V" % MV), "<. M , %s >." % KRTe(MV), x)
    rdm = ral_intro(p, c, "r'", MV, NF, lambda e: "( R ` %s ) e. %s" % (e, DM1), prd)
    e1E = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXTM)
    dmE = c.st("a1i", [p.st("ax-mp", [e1E, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXTM, DE, DM1))], "%s C_ %s" % (DE, DM1))], "%s C_ %s" % (DE, DM1))
    dmY = c.st("sstrd", [g("Y C_ %s" % DE), dmE], "Y C_ %s" % DM1)
    us = lambda A_, B_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, DM1, B_, DM1)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, DM1, B_, DM1, A_, B_, DM1))],
                                     "( %s u. %s ) C_ %s" % (A_, B_, DM1))
    yiD = us("Y", "ran %s" % MPI, dmY, rn_ss(p, c, MPI, NF, idm, "r'", DM1))
    ycD = us(YI, "ran %s" % MPK, yiD, rn_ss(p, c, MPK, Mm, kdm, "r'", DM1))
    yrD = us(YC, "ran %s" % MPR, ycD, rn_ss(p, c, MPR, NF, rdm, "r'", DM1))

    def scn(c_, X, nml, ch):
        BOD = lambda h: "( %s C_ %s /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (h, DM1, X, h)
        return c_.st("syl2anc", [up(p, yrP, "%s e. %s" % (YR, PM), ch), c_.st("jca", [up(p, yrD, "%s C_ %s" % (YR, DM1), ch), nml], BOD(YR)),
                                 p.st("rspcev", [p.st("!cong", [], "( h = %s -> ( %s <-> %s ) )" % (YR, BOD("h"), BOD(YR)))], "( ( %s e. %s /\\ %s ) -> %s )" % (YR, PM, BOD(YR), SCN(EXTM, X)))], SCN(EXTM, X))

    def scn_all(v, dom, X, nv, ml):
        """( H -> A. v e. dom SCN ( EXTM , X(v) ) ) from ( H -> A. nv e. dom NM ( X(nv) , YR ) )"""
        def pr(c2):
            ch = [c.H, c2.H]
            n1 = rsp_at(p, c2, nv, MV, dom, lambda w: NM(X(w), YR), up(p, ml, "A. %s e. %s %s" % (nv, dom, NM(X(nv), YR)), ch), c2.get("%s e. %s" % (MV, dom)))
            return scn(c2, X(MV), n1, ch)
        return ral_intro(p, c, v, MV, dom, lambda w: SCN(EXTM, X(w)), pr)
    # quantified over r' , which EXTM does not contain
    SAc = "A. r' e. %s %s" % (NF, SCN(EXTM, Ae("r'")))
    SCc = "A. r' e. %s %s" % (Mm, SCN(EXTM, Cs("r'")))
    SRc = "A. r' e. %s %s" % (NF, SCN(EXTM, KRTe("r'")))
    assert "r'" not in EXTM.split()
    sa = scn_all("r'", NF, Ae, "e", nmaa)
    sc = scn_all("r'", Mm, Cs, "j'", nmca)
    sr = scn_all("r'", NF, KRTe, "e", nmra)
    G3L = lambda j: G3s(EXTM, RLj(j), RHj(j), RYj(j))
    SLc = "A. r' e. %s %s" % (Mm, G3L("r'"))

    def psl(c2):
        ch = [c.H, c2.H]
        b = rsp_at(p, c2, "j", MV, Mm, RLB, up(p, nmla, "A. j e. %s %s" % (Mm, RLB("j")), ch), c2.get(mMt))
        return c2.st("3jca", [scn(c2, X(MV), c2.st(r_, [b], NM(X(MV), YR)), ch) for (X, r_) in ((RLj, "simp1d"), (RHj, "simp2d"), (RYj, "simp3d"))], G3L(MV))
    sl = ral_intro(p, c, "r'", MV, Mm, G3L, psl)
    kscp = c.st("syl", [g("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1("E"), INV2("E")))], "( %s /\\ %s )" % (INV1("E"), INV2("E")))
    mono = lambda c_, X, lab, ch: c_.st("syl2anc", [up(p, dmE, "%s C_ %s" % (DE, DM1), ch), lab, p.st("knmmono", [], "( ( %s C_ %s /\\ %s ) -> %s )" % (DE, DM1, SCN("E", X), SCN(EXTM, X)))], SCN(EXTM, X))

    def rsp_same(c_, var, dom, body, lab, inl):
        r = c_.st("syl", [lab, p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (var, dom, body, var, dom, body))], "( %s e. %s -> %s )" % (var, dom, body))
        return c_.st("mpd", [inl, r], body)
    # the constant entries
    ENT = "<. p , <. q , r >. >."
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTM)))
    chi = [c.H, cq.H, ci.H]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTM)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTM, A1))], "%s e. %s" % (ENT, A1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. %s ) )" % (ENT, A1, ENT, ENT, XI1M))], "( %s e. ( 1st ` E ) \\/ %s e. %s )" % (ENT, ENT, XI1M))
    GL = SCN(EXTM, "r")
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    i1 = co.st("simpld", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV1("E"))
    B1p = lambda x: "A. q e. _om A. r e. KEx ( <. %s , <. q , r >. >. e. ( 1st ` E ) -> %s )" % (x, SCN("E", "r"))
    i2 = rsp_same(co, "p", "_om", B1p("p"), i1, co.get("p e. _om"))
    i3 = rsp_same(co, "q", "_om", "A. r e. KEx ( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i2, co.get("q e. _om"))
    i4 = rsp_same(co, "r", "KEx", "( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i3, co.get("r e. KEx"))
    gO = mono(co, "r", co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), i4], SCN("E", "r")), cho)

    def case1(cx, chx, v, dom, EB, n_fn, LL, y_fn, allS, allSl):
        def prove(ce, ch2):
            ch = chx + ch2
            eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENT, EB(CV))), ["p", "q", "r"], [n_fn(CV), LL, y_fn(CV)])
            hc = rsp_at(p, ce, "r'", CV, dom, lambda w: SCN(EXTM, y_fn(w)), up(p, allSl, allS, ch), ce.get("%s e. %s" % (CV, dom)))
            return subst_goal(p, ce, hc, lambda r_: SCN(EXTM, r_), ["r"], [y_fn(CV)], [eqs[2]])
        return from_ran(p, cx, ENT, v, dom, EB, CV, prove, GL)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, XI1M)))
    u1 = cn.st("sylib", [cn.get("%s e. %s" % (ENT, XI1M)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XI1M, ENT, U2, ENT, XIR))], "( %s e. %s \\/ %s e. %s )" % (ENT, U2, ENT, XIR))
    cu = Ctx(p, (cn.t, "%s e. %s" % (ENT, U2)))
    u2 = cu.st("sylib", [cu.get("%s e. %s" % (ENT, U2)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, U2, ENT, XIF, ENT, XIC))], "( %s e. %s \\/ %s e. %s )" % (ENT, XIF, ENT, XIC))
    cf = Ctx(p, (cu.t, "%s e. %s" % (ENT, XIF)))
    gF = case1(cf, chi + [cn.H, cu.H, cf.H], "e", NF, EF, Ie, "L", Ae, SAc, sa)
    cc = Ctx(p, (cu.t, "%s e. %s" % (ENT, XIC)))
    gC = case1(cc, chi + [cn.H, cu.H, cc.H], "j", Mm, EC, Ks, "L", Cs, SCc, sc)
    gU = cu.st("mpjaod", [p.st("ex", [gF], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENT, XIF, GL)), p.st("ex", [gC], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENT, XIC, GL)), u2], GL)
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT, XIR)))
    gR = case1(cr, chi + [cn.H, cr.H], "e", NF, ER, lambda e: "( R ` %s )" % e, "M", KRTe, SRc, sr)
    gN = cn.st("mpjaod", [p.st("ex", [gU], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, U2, GL)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, XIR, GL)), u1], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XI1M, GL)), un], GL)
    inv1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTM, GL))], "( %s -> %s )" % (c.H, INV1(EXTM)))
    # the definitional equalities
    ENT2 = "<. q , <. a , <. b , r >. >. >."
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTM)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G2L = G3s(EXTM, "a", "b", "r")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTM)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXTM, B1))], "%s e. %s" % (ENT2, B1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. %s ) )" % (ENT2, B1, ENT2, ENT2, XI2M))], "( %s e. ( 2nd ` E ) \\/ %s e. %s )" % (ENT2, ENT2, XI2M))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    j1 = co.st("simprd", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV2("E"))
    IMP = "( %s e. ( 2nd ` E ) -> %s )" % (ENT2, G3s("E", "a", "b", "r"))
    j2 = rsp_same(co, "q", "_om", "A. a e. KEx A. b e. KEx A. r e. KEx %s" % IMP, j1, co.get("q e. _om"))
    j3 = rsp_same(co, "a", "KEx", "A. b e. KEx A. r e. KEx %s" % IMP, j2, co.get("a e. KEx"))
    j4 = rsp_same(co, "b", "KEx", "A. r e. KEx %s" % IMP, j3, co.get("b e. KEx"))
    j5 = rsp_same(co, "r", "KEx", IMP, j4, co.get("r e. KEx"))
    o3 = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), j5], G3s("E", "a", "b", "r"))
    gO = co.st("3jca", [mono(co, x, co.st(r_, [o3], SCN("E", x)), cho) for (x, r_) in (("a", "simp1d"), ("b", "simp2d"), ("r", "simp3d"))], G2L)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, XI2M)))

    def prove2(ce, ch2):
        ch = chi + [cn.H] + ch2
        VALS = [RLj(CV), RHj(CV), RYj(CV)]
        eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EL(CV))), ["q", "a", "b", "r"], ["M"] + VALS)
        hc = rsp_at(p, ce, "r'", CV, Mm, G3L, up(p, sl, SLc, ch), ce.get(mMt))
        return subst_goal(p, ce, hc, lambda a_, b_, r_: G3s(EXTM, a_, b_, r_), ["a", "b", "r"], VALS, eqs[1:])
    gN = from_ran(p, cn, ENT2, "j", Mm, EL, CV, prove2, G2L)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, G2L)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, XI2M, G2L)), un], G2L)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXTM, G2L)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY2))
    inv2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, INV2(EXTM)))
    c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % EXTM)], "%s e. _V" % EXTM), c.st("jca", [inv1, inv2], "( %s /\\ %s )" % (INV1(EXTM), INV2(EXTM))),
                     p.st("kscpii", [], "( ( %s e. _V /\\ ( %s /\\ %s ) ) -> %s e. KScp )" % (EXTM, INV1(EXTM), INV2(EXTM), EXTM))], KMSCPR)
    p.done()


if __name__ == "__main__":
    gen_kmindscpr()
    open("k48c.msrc", "w").write("\n".join(kh.L) + "\n")
