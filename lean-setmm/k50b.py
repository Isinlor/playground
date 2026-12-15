#!/usr/bin/env python3
"""Step 4c, M5 (k50, second part), ported from k35d: the universe bounds of
the fields of a mutual block at the parameter valuations of former ` E `
( kmg4b : the leaf ` G4b ` of k40d's ` kmvibtyp ` at ` KMut ` ), from
derivable sort judgments of the fields' types and of the recursive fields'
binder domains in an environment ` F ` , at a model ` U ` of it that agrees
with ` T ` on the names ` Y ` that the former's type mentions; the
constructors' parameter domains are those of ` E ` ( ` UNIFE ` ).  Writes
k50b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k19a import NM, PM
from k16a import BD, DM, SPA
from k16d import kxtdm_inst, kps_le_n
from k41h import Pp, Mm, Cs, Fs, Ks, Os, Ae, Qe
from k41a import Bs
from k43b import GC, GCo
from k40a import MUT as UT
from k40d import uu as uuE
from k44m import conj_split
from k45b import pick
from k30o import xtshr_b
import k35c as K35C
from k35c import XTs, xtcmp_g, iun_in, Z0
del kh.L[:]

As, Qq = Ae("E"), Qe("E")
NN = "( %s +o %s )" % (Pp, Qq)
USx = uuE
NPk = lambda k: "( %s +o %s )" % (Pp, k)
EVu = lambda s_: "( ( KEv ` %s ) ` %s )" % (USx, s_)
UNIFE = "A. j e. %s A. k e. %s %s = %s" % (Mm, Pp, DM(Cs("j"), "k"), DM(As, "k"))
MV = UT("D", "T")
DMB = lambda o, k: DM(BD(Cs(o), Pp), k)
KNY = lambda o, k: "( KNy ` %s )" % DMB(o, k)
EPo = lambda o, k: "( ( KRc ` %s ) ` <. ( %s +o %s ) , %s >. )" % (Cs(o), Pp, k, DMB(o, k))
NKJo = lambda k, j: "( ( %s +o %s ) +o %s )" % (Pp, k, j)
LUs = lambda s_: "( LU ` U. %s )" % EVu(s_)
NE = "%s =/= (/)" % EVu("S")
LEc = lambda v: "A. s e. %s ( %s =/= (/) -> ( ( KEv ` %s ) ` s ) C_ %s )" % (D1, EVu("s"), v, EVu("s"))
JUD = lambda ctx, n, x, v: "<. 1o , <. ( %s KTl %s ) , <. %s , <. %s , <. 1o , %s >. >. >. >. >." % (ctx, n, x, x, v)
JFb = lambda o, k, v: JUD(Cs(o), NPk(k), DMB(o, k), v)
JRb = lambda o, k, j, v: JUD(EPo(o, k), NKJo(k, j), DM(DMB(o, k), j), v)
UBFM = "A. o e. %s A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (Mm, Fs("o"), JFb("o", "k", "v"), LEc("v"))
UBRM = "A. o e. %s A. k e. ( KMrp ` <. D , o >. ) A. j e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (Mm, KNY("o", "k"), JRb("o", "k", "j", "v"), LEc("v"))
AGTU = K35C.AGTU
NMAF = "A. k e. %s %s" % (NN, NM(DM(As, "k"), "Y"))
L8 = "A. o e. %s ( %s e. _om /\\ %s e. KEx /\\ %s )" % (Mm, Fs("o"), BD(Cs("o"), Pp), KPS(BD(Cs("o"), Pp), Fs("o")))
L9b = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DMB(o, k), KNY(o, k), KPS(DMB(o, k), KNY(o, k), "j"))
L9 = "A. o e. %s A. k e. ( KMrp ` <. D , o >. ) %s" % (Mm, L9b("o", "k"))
KMG4B_H = (((("U KMod F", "T e. %s" % D3, AGTU), ("Y e. %s" % PM, NMAF, "S e. %s" % D1)),
           (("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq), (KPS(As, NN), "%s e. ( KLv ` _om )" % USx, UNIFE))),
          ((GC, L8, L9), (UBFM, UBRM, "D e. _V")))
VQ = lambda X, q, u: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (X, q, u)
PARTA = lambda m, u: "A. o e. %s A. k e. %s A. q e. %s %s e. %s" % (Mm, Fs("o"), XTs(BD(Cs("o"), Pp), "k", "S", m, u), VQ(DMB("o", "k"), "q", u), LUs("S"))
PARTB = lambda m, u: "A. o e. %s A. k e. ( KMrp ` <. D , o >. ) A. g e. %s A. j e. %s A. q e. %s %s e. %s" % (
    Mm, XTs(BD(Cs("o"), Pp), "k", "S", m, u), KNY("o", "k"), XTs(DMB("o", "k"), "j", "S", "g", u), VQ(DM(DMB("o", "k"), "j"), "q", u), LUs("S"))
KG4Bf = lambda u: "( %s -> A. m e. %s ( %s /\\ %s ) )" % (NE, XTs(As, Pp, "S", Z0, "T"), PARTA("m", u), PARTB("m", u))
KMG4B = KG4Bf("U")
G2 = lambda j: conj_split(GCo(j))[1]
assert G2("j") == "( %s e. _om /\\ %s /\\ %s )" % (Ks("j"), KPS(Cs("j"), NPk(Fs("j"))), SPA(Bs("j"), Qe(Os("j"))))


def ctor_facts(p, c, ov, ol, kpAP, z0, ul):
    """at constructor ov: Cs(ov) e. KEx, Fs(ov) e. _om, KPS(Cs, P + Fs), KPS(Cs, P), and XT(Cs(ov), P) = XT(As, P)"""
    g = c.get
    sP, AsK, sl = g("%s e. _om" % Pp), g("%s e. KEx" % As), g("S e. %s" % D1)
    gc = rsp_at(p, c, "j'", ov, Mm, GCo, g(GC), ol)
    g1 = c.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(ov), Fs(ov)))
    cK, fF = c.st("simpld", [g1], "%s e. KEx" % Cs(ov)), c.st("simprd", [g1], "%s e. _om" % Fs(ov))
    kpC = c.st("simp2d", [c.st("simprd", [gc], G2(ov))], KPS(Cs(ov), NPk(Fs(ov))))
    un = rsp_at(p, c, "j", ov, Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), g(UNIFE), ol)
    pF = c.st("syl2anc", [sP, fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(ov), Pp, NPk(Fs(ov))))], "%s C_ %s" % (Pp, NPk(Fs(ov))))
    kpCP = kps_le_n(p, c, Cs(ov), Pp, NPk(Fs(ov)), None, None, pF, kpC)
    xq = kxtdm_inst(p, c, Cs(ov), cK, As, AsK, Pp, sP, kpCP, kpAP, un, Z0, z0, s="S", sl=sl, t="U", tl=ul)
    return cK, fF, kpC, kpCP, xq


class Lift:
    """derived facts recorded at a context depth, lifted on demand along the current chain of contexts"""

    def __init__(self, p):
        self.p, self.hs, self.d = p, [], {}

    def push(self, c):
        self.hs.append(c.H)

    def pop(self):
        n = len(self.hs) - 1
        self.hs.pop()
        for k in [k for k, v in self.d.items() if v[1] >= n]:
            del self.d[k]

    def add(self, x, lab):
        self.d[x] = (lab, len(self.hs) - 1)
        return lab

    def __call__(self, x):
        lab, i = self.d[x]
        return up(self.p, lab, x, self.hs[i:])


def nat_facts(p, c, F, kv, kl, Nv, Nl):
    """kv e. Nv with Nv e. _om: kv e. _om, kv C_ Nv"""
    ko = c.st("syl2anc", [kl, Nl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (kv, Nv, Nv, kv))], "%s e. _om" % kv)
    kss = c.st("syl2anc", [c.st("syl", [Nl, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Nv, Nv))], "Ord %s" % Nv), kl, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (Nv, kv, Nv, kv, Nv))], "%s C_ %s" % (kv, Nv))
    return ko, kss


def gen_kmg4b():
    p = P("kmg4b", "When the universe level of former ` E ` of a mutual block is not zero, the fields' types and the recursive fields' binder domains, derivably of levels below it in the environment with the former added, have their values in its universe at a model of that environment that agrees with the constants on the old names.")
    c = Ctx(p, KMG4B_H)
    toks = set(tstr(KMG4B_H).split()) | set(KMG4B.split()) | set(K35C.KUBG.split()) | set(tstr(K35C.KUBG_H).split()) | set(K35C.KXTRC.split()) | set(tstr(K35C.KXTRC_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    mv, ov, kv, qv, gv, jv, vv = pick(toks, 7)
    c1 = Ctx(p, (c.t, NE))
    F = Lift(p)
    F.push(c1)
    g1 = c1.get
    F.add("U e. %s" % D3, c1.st("syl", [g1("U KMod F"), p.st("kmodd3", [], "( U KMod F -> U e. %s )" % D3)], "U e. %s" % D3))
    F.add("%s e. %s" % (Z0, D2), c1.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2)))
    pN = c1.st("syl2anc", [g1("%s e. _om" % Pp), g1("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    F.add(KPS(As, Pp), kps_le_n(p, c1, As, Pp, NN, None, None, pN, g1(KPS(As, NN))))
    NMAP = "A. k e. %s %s" % (Pp, NM(DM(As, "k"), "Y"))
    nmP = c1.st("mpd", [g1(NMAF), c1.st("syl", [pN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, NMAF, NMAP))], "( %s -> %s )" % (NMAF, NMAP))], NMAP)
    XAT, XAU = XTs(As, Pp, "S", Z0, "T"), XTs(As, Pp, "S", Z0, "U")
    HN = ((("S e. %s" % D1, "%s e. %s" % (Z0, D2)), ("T e. %s" % D3, "U e. %s" % D3)), (("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, Pp)), ("Y e. %s" % PM, AGTU, NMAP)))
    F.add("%s = %s" % (XAT, XAU), kasm.apply(p, c1, "kxtnm", HN, "%s = %s" % (XAT, XAU), {"%s e. %s" % (Z0, D2): F("%s e. %s" % (Z0, D2)), "U e. %s" % D3: F("U e. %s" % D3), KPS(As, Pp): F(KPS(As, Pp)), NMAP: nmP}))
    GOAL = lambda X, q: "%s e. %s" % (VQ(X, q, "U"), LUs("S"))
    A_q = lambda o, k, m: "A. q e. %s %s" % (XTs(BD(Cs(o), Pp), k, "S", m, "U"), GOAL(DMB(o, k), "q"))
    A_k = lambda o, m: "A. k e. %s %s" % (Fs(o), A_q(o, "k", m))
    B_q = lambda o, k, g_, j: "A. q e. %s %s" % (XTs(DMB(o, k), j, "S", g_, "U"), GOAL(DM(DMB(o, k), j), "q"))
    B_j = lambda o, k, g_: "A. j e. %s %s" % (KNY(o, k), B_q(o, k, g_, "j"))
    B_g = lambda o, k, m: "A. g e. %s %s" % (XTs(BD(Cs(o), Pp), k, "S", m, "U"), B_j(o, k, "g"))
    B_k = lambda o, m: "A. k e. ( KMrp ` <. D , %s >. ) %s" % (o, B_g(o, "k", m))
    assert "A. o e. %s %s" % (Mm, A_k("o", "m")) == PARTA("m", "U") and "A. o e. %s %s" % (Mm, B_k("o", "m")) == PARTB("m", "U")
    XM = "%s e. %s" % (mv, XAT)

    def at_ctor(c3):
        """the constructor facts at ov in c3, recorded in F"""
        ol = F.add("%s e. %s" % (ov, Mm), c3.get("%s e. %s" % (ov, Mm)))
        cK, fF, kpC, kpCP, xq = ctor_facts(p, c3, ov, ol, F(KPS(As, Pp)), F("%s e. %s" % (Z0, D2)), F("U e. %s" % D3))
        F.add("%s e. KEx" % Cs(ov), cK)
        F.add("%s e. _om" % Fs(ov), fF)
        F.add(KPS(Cs(ov), NPk(Fs(ov))), kpC)
        F.add(KPS(Cs(ov), Pp), kpCP)
        F.add("%s e. %s" % (mv, XTs(Cs(ov), Pp, "S", Z0, "U")), c3.st("eleqtrrd", [F("%s e. %s" % (mv, XAU)), xq], "%s e. %s" % (mv, XTs(Cs(ov), Pp, "S", Z0, "U"))))
        return ol

    def at_field(c4, kl):
        """the field facts at kv e. Fs(ov) in c4"""
        ko, kss = nat_facts(p, c4, F, kv, kl, Fs(ov), F("%s e. _om" % Fs(ov)))
        F.add("%s e. _om" % kv, ko)
        sP = c4.get("%s e. _om" % Pp)
        npk = F.add("%s e. _om" % NPk(kv), c4.st("syl2anc", [sP, ko, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, kv, NPk(kv)))], "%s e. _om" % NPk(kv)))
        wsub = c4.st("mpbid", [kss, c4.st("syl3anc", [ko, F("%s e. _om" % Fs(ov)), sP, p.st("nnaword", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s C_ %s <-> %s C_ %s ) )" % (kv, Fs(ov), Pp, kv, Fs(ov), NPk(kv), NPk(Fs(ov))))],
                                                    "( %s C_ %s <-> %s C_ %s )" % (kv, Fs(ov), NPk(kv), NPk(Fs(ov))))], "%s C_ %s" % (NPk(kv), NPk(Fs(ov))))
        kpCk = F.add(KPS(Cs(ov), NPk(kv)), kps_le_n(p, c4, Cs(ov), NPk(kv), NPk(Fs(ov)), None, None, wsub, F(KPS(Cs(ov), NPk(Fs(ov))))))
        HB = (("%s e. KEx" % Cs(ov), KPS(Cs(ov), NPk(kv))), ("%s e. _om" % Pp, "%s e. _om" % kv))
        F.add(KPS(BD(Cs(ov), Pp), kv), kasm.apply(p, c4, "kpsbd", HB, KPS(BD(Cs(ov), Pp), kv), {"%s e. KEx" % Cs(ov): F("%s e. KEx" % Cs(ov)), KPS(Cs(ov), NPk(kv)): kpCk, "%s e. _om" % kv: ko}))
        return ko, npk

    def by_level(cx, CJ, jd_fn, ubv, KH, Xset, bodyq, facts_fn, q):
        """from ( cx.H -> E. vv e. KLv CJ(vv) ) and, under CJ(vv), kubg at KH/CK: ( cx.H -> GOAL at q )"""
        c8 = Ctx(p, (cx.t, "%s e. ( KLv ` _om )" % vv))
        c9 = Ctx(p, (c8.t, CJ(vv)))
        F.push(c8)
        F.push(c9)
        cj = c9.get(CJ(vv))
        jd = c9.st("simpld", [cj], jd_fn(vv))
        le = c9.st("simprd", [cj], LEc(vv))
        leS = rsp_at(p, c9, "s", "S", D1, lambda s_: "( %s =/= (/) -> ( ( KEv ` %s ) ` %s ) C_ %s )" % (EVu(s_), vv, s_, EVu(s_)), le, c9.get("S e. %s" % D1))
        leS2 = c9.st("mpd", [c9.get(NE), leS], "( ( KEv ` %s ) ` S ) C_ %s" % (vv, EVu("S")))
        f = facts_fn(c9)
        f[jd_fn(vv)] = jd
        f["( ( KEv ` %s ) ` S ) C_ %s" % (vv, EVu("S"))] = leS2
        kb = kasm.apply(p, c9, "kubg", KH, "A. q e. %s %s" % (Xset, bodyq("q")), f)
        r9 = rsp_at(p, c9, "q", q, Xset, bodyq, kb, F("%s e. %s" % (q, Xset)))
        G = bodyq(q)
        F.pop()
        F.pop()
        e8 = p.st("ex", [r9], "( %s -> ( %s -> %s ) )" % (c8.H, CJ(vv), G))
        rl = p.st("rexlimdva", [e8], "( %s -> ( E. %s e. ( KLv ` _om ) %s -> %s ) )" % (cx.H, vv, CJ(vv), G))
        return cx.st("mpd", [ubv, rl], G)

    def cbv_v(cx, lab, CJf):
        """E. v e. KLv CJf(v) -> E. vv e. KLv CJf(vv)"""
        return cx.st("sylib", [lab, p.st("cbvrexvw", [p.st("!cong", [], "( v = %s -> ( %s <-> %s ) )" % (vv, CJf("v"), CJf(vv)))], "( E. v e. ( KLv ` _om ) %s <-> E. %s e. ( KLv ` _om ) %s )" % (CJf("v"), vv, CJf(vv)))],
                      "E. %s e. ( KLv ` _om ) %s" % (vv, CJf(vv)))

    def kubg_facts(keys, X):
        def f(cx):
            d = {s: F(s) for s in keys}
            d["%s e. _V" % X] = cx.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X)
            d["%s e. %s" % (Z0, D2)] = F("%s e. %s" % (Z0, D2))
            return d
        return f

    XCP = XTs(Cs(ov), Pp, "S", Z0, "U")

    def partA(c2):
        def po(c3):
            F.push(c3)
            at_ctor(c3)

            def pk(c4):
                F.push(c4)
                kl = c4.get("%s e. %s" % (kv, Fs(ov)))
                ko, npk = at_field(c4, kl)
                cmp, Yf = xtcmp_g(p, c4, Cs(ov), F("%s e. KEx" % Cs(ov)), Z0, F("%s e. %s" % (Z0, D2)), Pp, c4.get("%s e. _om" % Pp), kv, ko, F(KPS(Cs(ov), Pp)), "S", c4.get("S e. %s" % D1), "U", F("U e. %s" % D3))
                XC = XTs(Cs(ov), NPk(kv), "S", Z0, "U")
                CMP = "%s = U_ g e. %s %s" % (XC, XCP, Yf)
                F.add(CMP, cmp)
                CJf = lambda v: "( %s e. ( KDer ` F ) /\\ %s )" % (JFb(ov, kv, v), LEc(v))
                ubo = rsp_at(p, c4, "o", ov, Mm, lambda o: "A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (Fs(o), JFb(o, "k", "v"), LEc("v")), c4.get(UBFM), F("%s e. %s" % (ov, Mm)))
                ubk = rsp_at(p, c4, "k", kv, Fs(ov), lambda k: "E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (JFb(ov, k, "v"), LEc("v")), ubo, kl)
                EV = "E. %s e. ( KLv ` _om ) %s" % (vv, CJf(vv))
                F.add(EV, cbv_v(c4, ubk, CJf))
                XQ = XTs(BD(Cs(ov), Pp), kv, "S", mv, "U")

                def pq(c5):
                    F.push(c5)
                    ql = c5.get("%s e. %s" % (qv, XQ))
                    F.add("%s e. %s" % (qv, XC), iun_in(p, c5, qv, XC, F(CMP), XCP, Yf, mv, F("%s e. %s" % (mv, XCP)), ql))
                    KH = tinst(K35C.KUBG_H, {"E": Cs(ov), "N": NPk(kv), "X": DMB(ov, kv), "v": vv, "L": USx, "R": Z0, "T": "U"})
                    r = by_level(c5, CJf, lambda v: "%s e. ( KDer ` F )" % JFb(ov, kv, v), F(EV), KH, XC, lambda q: GOAL(DMB(ov, kv), q),
                                 kubg_facts(["%s e. KEx" % Cs(ov), "%s e. _om" % NPk(kv), KPS(Cs(ov), NPk(kv))], DMB(ov, kv)), qv)
                    F.pop()
                    return r
                r = ral_intro(p, c4, "q", qv, XQ, lambda q: GOAL(DMB(ov, kv), q), pq)
                F.pop()
                return r
            r = ral_intro(p, c3, "k", kv, Fs(ov), lambda k: A_q(ov, k, mv), pk)
            F.pop()
            return r
        return ral_intro(p, c2, "o", ov, Mm, lambda o: A_k(o, mv), po)

    def partB(c2):
        def po(c3):
            F.push(c3)
            at_ctor(c3)
            RP = "( KMrp ` <. D , %s >. )" % ov

            def pk(c4):
                F.push(c4)
                kR = c4.get("%s e. %s" % (kv, RP))
                rps = c4.st("syl2anc", [c4.get("D e. _V"), c4.st("a1i", [p.st("vex", [], "%s e. _V" % ov)], "%s e. _V" % ov),
                                        p.st("kmrpss", [], "( ( D e. _V /\\ %s e. _V ) -> %s C_ %s )" % (ov, RP, Fs(ov)))], "%s C_ %s" % (RP, Fs(ov)))
                kl = c4.st("sseldd", [rps, kR], "%s e. %s" % (kv, Fs(ov)))
                ko, npk = at_field(c4, kl)
                l9o = rsp_at(p, c4, "o", ov, Mm, lambda o: "A. k e. ( KMrp ` <. D , %s >. ) %s" % (o, L9b(o, "k")), c4.get(L9), F("%s e. %s" % (ov, Mm)))
                l9 = rsp_at(p, c4, "k", kv, RP, lambda k: L9b(ov, k), l9o, kR)
                DB, KN = DMB(ov, kv), KNY(ov, kv)
                F.add("%s e. KEx" % DB, c4.st("simp1d", [l9], "%s e. KEx" % DB))
                F.add("%s e. _om" % KN, c4.st("simp2d", [l9], "%s e. _om" % KN))
                F.add(KPS(DB, KN, "j"), c4.st("simp3d", [l9], KPS(DB, KN, "j")))
                UBK = "A. j e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (KN, JRb(ov, kv, "j", "v"), LEc("v"))
                ubo = rsp_at(p, c4, "o", ov, Mm, lambda o: "A. k e. ( KMrp ` <. D , %s >. ) A. j e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (o, KNY(o, "k"), JRb(o, "k", "j", "v"), LEc("v")),
                             c4.get(UBRM), F("%s e. %s" % (ov, Mm)))
                F.add(UBK, rsp_at(p, c4, "k", kv, RP, lambda k: "A. j e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (KNY(ov, k), JRb(ov, k, "j", "v"), LEc("v")), ubo, kR))
                XG = XTs(BD(Cs(ov), Pp), kv, "S", mv, "U")

                def pg(c5):
                    F.push(c5)
                    F.add("%s e. %s" % (gv, XG), c5.get("%s e. %s" % (gv, XG)))

                    def pj(c6):
                        F.push(c6)
                        jl = c6.get("%s e. %s" % (jv, KN))
                        jo, jss = nat_facts(p, c6, F, jv, jl, KN, F("%s e. _om" % KN))
                        F.add("%s e. _om" % jv, jo)
                        P5 = lambda x: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (DB, x)
                        kpjj = c6.st("mpd", [F(KPS(DB, KN, "j")), c6.st("syl", [jss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (jv, KN, KPS(DB, KN, "j"), KPS(DB, jv, "j")))], "( %s -> %s )" % (KPS(DB, KN, "j"), KPS(DB, jv, "j")))], KPS(DB, jv, "j"))
                        kpj = c6.st("sylib", [kpjj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( %s <-> %s ) )" % (P5("j"), P5("k")))], "( %s <-> %s )" % (KPS(DB, jv, "j"), KPS(DB, jv)))], KPS(DB, jv))
                        F.add(KPS(DB, jv), kpj)
                        mp = {"E": Cs(ov), "N": Pp, "K": kv, "B": DB, "J": jv, "R": Z0}
                        EPv, NKJv = EPo(ov, kv), NKJo(kv, jv)
                        assert tsub(K35C.EP, mp) == EPv and tsub(K35C.NKJ, mp) == NKJv
                        xr = kasm.apply(p, c6, "kxtrc", tinst(K35C.KXTRC_H, mp), tsub(K35C.KXTRC, mp),
                                        {s: F(s) for s in ["%s e. KEx" % Cs(ov), KPS(Cs(ov), Pp), "%s e. _om" % kv, KPS(BD(Cs(ov), Pp), kv), "%s e. KEx" % DB, KPS(DB, jv), "%s e. %s" % (Z0, D2), "U e. %s" % D3]} | {"%s e. _om" % jv: jo})
                        XRA, XRB = tsub(K35C.KXTRC_A, mp), tsub(K35C.KXTRC_B, mp)
                        xra = c6.st("simpld", [xr], XRA)
                        F.add("%s e. KEx" % EPv, c6.st("simpld", [xra], "%s e. KEx" % EPv))
                        F.add(KPS(EPv, NKJv), c6.st("simprd", [xra], KPS(EPv, NKJv)))
                        F.add("%s e. _om" % NKJv, c6.st("syl2anc", [F("%s e. _om" % NPk(kv)), jo, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NPk(kv), jv, NKJv))], "%s e. _om" % NKJv))
                        F.add(XRB, c6.st("simprd", [xr], XRB))
                        CJf = lambda v: "( %s e. ( KDer ` F ) /\\ %s )" % (JRb(ov, kv, jv, v), LEc(v))
                        ubj = rsp_at(p, c6, "j", jv, KN, lambda j: "E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (JRb(ov, kv, j, "v"), LEc("v")), F(UBK), jl)
                        EV = "E. %s e. ( KLv ` _om ) %s" % (vv, CJf(vv))
                        F.add(EV, cbv_v(c6, ubj, CJf))
                        XQ = XTs(DB, jv, "S", gv, "U")
                        XF = XTs(EPv, NKJv, "S", Z0, "U")

                        def pq(c7):
                            F.push(c7)
                            ql = c7.get("%s e. %s" % (qv, XQ))
                            xm = rsp_at(p, c7, "m", mv, XCP, lambda m: "A. h e. %s A. y e. %s y e. %s" % (XTs(BD(Cs(ov), Pp), kv, "S", m, "U"), XTs(DB, jv, "S", "h", "U"), XF), F(XRB), F("%s e. %s" % (mv, XCP)))
                            xh = rsp_at(p, c7, "h", gv, XG, lambda h: "A. y e. %s y e. %s" % (XTs(DB, jv, "S", h, "U"), XF), xm, F("%s e. %s" % (gv, XG)))
                            F.add("%s e. %s" % (qv, XF), rsp_at(p, c7, "y", qv, XQ, lambda y: "%s e. %s" % (y, XF), xh, ql))
                            KH = tinst(K35C.KUBG_H, {"E": EPv, "N": NKJv, "X": DM(DB, jv), "v": vv, "L": USx, "R": Z0, "T": "U"})
                            r = by_level(c7, CJf, lambda v: "%s e. ( KDer ` F )" % JRb(ov, kv, jv, v), F(EV), KH, XF, lambda q: GOAL(DM(DB, jv), q),
                                         kubg_facts(["%s e. KEx" % EPv, "%s e. _om" % NKJv, KPS(EPv, NKJv)], DM(DB, jv)), qv)
                            F.pop()
                            return r
                        r = ral_intro(p, c6, "q", qv, XQ, lambda q: GOAL(DM(DB, jv), q), pq)
                        F.pop()
                        return r
                    r = ral_intro(p, c5, "j", jv, KN, lambda j: B_q(ov, kv, gv, j), pj)
                    F.pop()
                    return r
                r = ral_intro(p, c4, "g", gv, XG, lambda g_: B_j(ov, kv, g_), pg)
                F.pop()
                return r
            r = ral_intro(p, c3, "k", kv, RP, lambda k: B_g(ov, k, mv), pk)
            F.pop()
            return r
        return ral_intro(p, c2, "o", ov, Mm, lambda o: B_k(o, mv), po)

    def pm(c2):
        F.push(c2)
        F.add("%s e. %s" % (mv, XAU), c2.st("eleqtrd", [c2.get(XM), F("%s = %s" % (XAT, XAU))], "%s e. %s" % (mv, XAU)))
        a = partA(c2)
        b = partB(c2)
        F.pop()
        return c2.st("jca", [a, b], "( %s /\\ %s )" % (PARTA(mv, "U"), PARTB(mv, "U")))
    m = ral_intro(p, c1, "m", mv, XAT, lambda m_: "( %s /\\ %s )" % (PARTA(m_, "U"), PARTB(m_, "U")), pm)
    p.st("ex", [m], "( %s -> %s )" % (c.H, KMG4B))
    p.done()


if __name__ == "__main__":
    gen_kmg4b()
    open("k50b.msrc", "w").write("\n".join(kh.L) + "\n")
