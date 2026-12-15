#!/usr/bin/env python3
"""Step 4c, M5 (k45, fourth part): ` kmclrtr ` : the recursor type of former
` E ` of a mutual block, with the motive types ` MTF ` and the minor
premises with induction hypotheses ` MNRF ` , is closed, and the motive
types and minor premises are expressions, when the formers' types and the
constructors' types are closed ( k30y's ` kclrtr ` : ` kmclmt ` at every
former, ` kmclmnr ` at every constructor, ` kmclrtg ` ).  Writes
k45d.msrc."""
import kh
from kh import P, D1, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up
from k13c import ral_intro, rsp_at
from k16a import INSL
from k16d import kps_le_n, elnn_l
import k18a
from k41h import Pp, NF, Mm, Cs, USp, MOFF
import k41h as H
from k41e import KMIDX_H, As, Qq, Is, NN, MTp
from k41f import A1z, GG, GH, RTGm, KMRTGSH_H
import k41g
import k42h
import k42d
import k43b
import k44f
import k44m
from k40c import G3R
from k45a import KMCLRTG_H, KMCLRTG_C, KMCLMT_H, KMCLMT_C, cl_inslm, CLA1, CLAE, CLHm, CLGm, PN
from k45b import pick
from k45c import KCLMNR_L, KCLMNR_H, KCLMNR_C, I1
from karith import Arith

grp, conj_split = k44m.grp, k44m.conj_split
MTF, MNRF = k41g.MTF, k41g.MNRF
TB2 = lambda x: tinst(x, {"H": MTF, "G": MNRF})
FORM, TGF, SPKp = k42h.FORM, k42h.TGF, k42d.SPKp
GC, OWN = k43b.GC, k43b.OWN
JA = lambda x: "A. j' e. %s %s" % (Mm, tinst(x, {"J": "j'"}))
EA = lambda x: "A. e e. %s %s" % (NF, tinst(x, {"E": "e"}))
TGFA, SPKA, CLCA = JA(TGF), JA(SPKp), JA(CL(Cs("J"), "(/)"))
CLAA, IXA = EA(CLAE), EA("%s e. _om" % Is)
KMCLRTR_L = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, G3R, TGFA, SPKA, CLCA, CLAA, IXA, "E e. %s" % NF]
KMCLRTR_H = grp(KMCLRTR_L)
SHm = TB2(tstr(KMRTGSH_H))
KMCLRTR_C = "( %s /\\ %s )" % (SHm, CL(TB2(RTGm), "(/)"))
assert "j'" not in TGF.split() + SPKp.split() and "e" not in (CLAE + Is).split()
A_, Q_ = k42h.Dq["A"], k42h.Dq["Q"]
BDF = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A_(v), Q_(v), KPS(A_(v), "( %s +o %s )" % (Pp, Q_(v))))
assert FORM == "A. e e. %s %s" % (NF, BDF("e")) and A_("E") == As and Q_("E") == Qq


def kmidx_at(p, c, v, vN, L):
    """labels for the leaves of tinst(KMIDX_H, {E: v}) in c; L(x) gives the label of a hypothesis x of the outer context lifted to c"""
    fo = rsp_at(p, c, "e", v, NF, BDF, L(FORM), vN)
    sNF = L("%s e. _om" % NF)
    vo = elnn_l(p, c, v, vN, NF, sNF)
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MOFF(v), NF, NF, MOFF(v), v)
    mo = c.st("simpld", [c.st("syl2anc", [sNF, vN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, v, NF, KR))], KR)], "%s e. %s" % (MOFF(v), NF))
    m = {"E": v}
    return {"D e. _V": L("D e. _V"), "%s e. KEx" % A_(v): c.st("simp1d", [fo], "%s e. KEx" % A_(v)), "%s e. _om" % Pp: L("%s e. _om" % Pp),
            "%s e. _om" % Q_(v): c.st("simp2d", [fo], "%s e. _om" % Q_(v)), "%s e. _om" % Mm: L("%s e. _om" % Mm),
            tsub(KPS(As, NN), m): c.st("simp3d", [fo], KPS(A_(v), "( %s +o %s )" % (Pp, Q_(v)))),
            tsub("%s e. _om" % Is, m): rsp_at(p, c, "e", v, NF, lambda e: tsub("%s e. _om" % Is, {"E": e}), L(IXA), vN),
            "%s e. _om" % NF: sNF, "%s e. _om" % v: vo, tsub("%s e. _om" % MOFF("E"), m): elnn_l(p, c, MOFF(v), mo, NF, sNF)}


def gen_kmclrtr():
    p = P("kmclrtr", "The recursor type of former ` E ` of a mutual block with the motive types ` MTF ` and the minor premises with induction hypotheses ` MNRF ` is closed, "
          "and its shape hypotheses ( ` kmrtgsh ` ) hold, when the formers' types and the constructors' types are closed.")
    c = Ctx(p, KMCLRTR_H)
    g = c.get
    sP, sNF, sM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm)
    tok = set(tstr(c.t).split()) | set(tstr(KCLMNR_H).split()) | set(KCLMNR_C.split()) | set(tstr(KMCLMT_H).split()) | set(KMCLMT_C.split()) | set(MNRF.split()) | set(MTF.split())
    va = pick(tok)[0]
    # the motive types
    MT = lambda k: "( %s ` %s )" % (MTF, k)
    BH = lambda k: "( %s e. KEx /\\ %s )" % (MT(k), CL(MT(k), "( %s +o %s )" % (Pp, k)))

    def ph(c2):
        ch = [c.H, c2.H]
        L = lambda x: up(p, g(x), x, ch)
        aN = c2.get("%s e. %s" % (va, NF))
        fx = kmidx_at(p, c2, va, aN, L)
        fx[tsub(CLAE, {"E": va})] = rsp_at(p, c2, "e", va, NF, lambda e: tsub(CLAE, {"E": e}), L(CLAA), aN)
        km = kasm.apply(p, c2, "kmclmt", tinst(KMCLMT_H, {"E": va}), tsub(KMCLMT_C, {"E": va}), fx)
        MV = tsub(MTp, {"E": va})
        fv = p.st("fvmpt", [p.st("!cong", [], "( c' = %s -> %s = %s )" % (va, tsub(MTp, {"E": "c'"}), MV)), p.st("eqid", [], "%s = %s" % (MTF, MTF)), p.st("fvex", [], "%s e. _V" % MV)],
                  "( %s e. _om -> %s = %s )" % (va, MT(va), MV))
        e = c2.st("syl", [fx["%s e. _om" % va], fv], "%s = %s" % (MT(va), MV))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % MV)], "%s e. KEx" % MT(va))
        PV = "( %s +o %s )" % (Pp, va)
        assert tsub(KMCLMT_C, {"E": va}) == "( %s e. KEx /\\ %s )" % (MV, CL(MV, PV))
        cm = c2.st("mpbird", [c2.st("simprd", [km], CL(MV, PV)), k18a.cl_eq(p, c2, e, MT(va), MV, PV)], CL(MT(va), PV))
        return c2.st("jca", [mk, cm], BH(va))
    alh = ral_intro(p, c, "k", va, NF, BH, ph)
    gh = c.st("syl", [alh, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BH("k"), MT("k")))], "( A. k e. %s %s -> %s )" % (NF, BH("k"), TB2(GH)))], TB2(GH))
    clh = c.st("syl", [alh, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BH("k"), CL(MT("k"), "( %s +o k )" % Pp)))], "( A. k e. %s %s -> %s )" % (NF, BH("k"), TB2(CLHm)))], TB2(CLHm))
    # the minor premises
    MN = lambda k: "( %s ` %s )" % (MNRF, k)
    BG = lambda k: "( %s e. KEx /\\ %s )" % (MN(k), CL(MN(k), "( %s +o %s )" % (PN, k)))
    assert I1 == "( %s +o J )" % PN

    def pg(c2):
        ch = [c.H, c2.H]
        L = lambda x: up(p, g(x), x, ch)
        aM = c2.get("%s e. %s" % (va, Mm))
        mJ = {"J": va}
        fx = {tinst(x, mJ): L(x) for x in KCLMNR_L if tinst(x, mJ) == x}
        fx["%s e. %s" % (va, Mm)] = aM
        for x, A in ((TGF, TGFA), (SPKp, SPKA), (CL(Cs("J"), "(/)"), CLCA)):
            fx[tinst(x, mJ)] = rsp_at(p, c2, "j'", va, Mm, lambda j, x=x: tinst(x, {"J": j}), L(A), aM)
        km = kasm.apply(p, c2, "kmclmnr", tinst(KCLMNR_H, mJ), tsub(KCLMNR_C, mJ), fx)
        MV = H.MNRk(va)
        fv = p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (va, H.MNRk("a'"), MV)), p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % MV)],
                  "( %s e. _om -> %s = %s )" % (va, MN(va), MV))
        e = c2.st("syl", [elnn_l(p, c2, va, aM, Mm, L("%s e. _om" % Mm)), fv], "%s = %s" % (MN(va), MV))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % MV)], "%s e. KEx" % MN(va))
        IV = "( %s +o %s )" % (PN, va)
        assert tsub(KCLMNR_C, mJ) == "( %s e. KEx /\\ %s )" % (MV, CL(MV, IV))
        cm = c2.st("mpbird", [c2.st("simprd", [km], CL(MV, IV)), k18a.cl_eq(p, c2, e, MN(va), MV, IV)], CL(MN(va), IV))
        return c2.st("jca", [mk, cm], BG(va))
    alg = ral_intro(p, c, "k", va, Mm, BG, pg)
    gg = c.st("syl", [alg, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BG("k"), MN("k")))], "( A. k e. %s %s -> %s )" % (Mm, BG("k"), TB2(GG)))], TB2(GG))
    clg = c.st("syl", [alg, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BG("k"), CL(MN("k"), "( %s +o k )" % PN)))], "( A. k e. %s %s -> %s )" % (Mm, BG("k"), TB2(CLGm)))], TB2(CLGm))
    # the parameters' telescope: the type of former (/) with the universes inserted
    eN = g("E e. %s" % NF)
    on = c.st("syl", [sNF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NF, NF))], "Ord %s" % NF)
    A0, Q0 = A_("(/)"), Q_("(/)")
    assert A1z == INSL(A0, USp)
    ss = c.st("sylc", [on, eN, p.st("ordsucss", [], "( Ord %s -> ( E e. %s -> suc E C_ %s ) )" % (NF, NF, NF))], "suc E C_ %s" % NF)
    eo = elnn_l(p, c, "E", eN, NF, sNF)
    z1 = c.st("syl", [c.st("syl", [eo, p.st("nnord", [], "( E e. _om -> Ord E )")], "Ord E"), p.st("0elsuc", [], "( Ord E -> (/) e. suc E )")], "(/) e. suc E")
    z0N = c.st("sseldd", [ss, z1], "(/) e. %s" % NF)
    f0 = rsp_at(p, c, "e", "(/)", NF, BDF, g(FORM), z0N)
    a0K, q0 = c.st("simp1d", [f0], "%s e. KEx" % A0), c.st("simp2d", [f0], "%s e. _om" % Q0)
    A = Arith(p, c, {Pp: sP, Q0: q0})
    kp0 = kps_le_n(p, c, A0, Pp, "( %s +o %s )" % (Pp, Q0), None, None, A.le(Pp, "( %s +o %s )" % (Pp, Q0)), c.st("simp3d", [f0], KPS(A0, "( %s +o %s )" % (Pp, Q0))))
    di = k44f.kdminsl_m(p, c, A0, a0K, Pp, sP, kp0)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    cla = cl_inslm(p, c, A0, a0K, "(/)", z0, rsp_at(p, c, "e", "(/)", NF, lambda e: tsub(CLAE, {"E": e}), g(CLAA), z0N))
    # the recursor type
    fx = kmidx_at(p, c, "E", eN, g)
    fx.update({TB2(GG): gg, TB2(GH): gh, "%s e. KEx" % A1z: di["K"], KPS(A1z, Pp): di["kps"], "E e. %s" % NF: eN, CLA1: cla,
               CLAE: rsp_at(p, c, "e", "E", NF, lambda e: tsub(CLAE, {"E": e}), g(CLAA), eN), TB2(CLHm): clh, TB2(CLGm): clg})
    cr = kasm.apply(p, c, "kmclrtg", TB2(KMCLRTG_H), TB2(KMCLRTG_C), fx)
    sh = kasm.build(p, c, TB2(KMRTGSH_H), fx)
    c.st("jca", [sh, cr], KMCLRTR_C)
    p.done()


if __name__ == "__main__":
    gen_kmclrtr()
    open("k45d.msrc", "w").write("\n".join(kh.L) + "\n")
