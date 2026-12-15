#!/usr/bin/env python3
"""v3 copy of k96l (base ` Z ` , a hypothesis): the converted valuations are valuations.
kctd2w: the restored recursor's converted valuation ` ( CT ` q0 ) ` lies in
` LW ^m _om ` ; kcnvd2w: so does a rule's converted valuation ` CNV ( w0 ) ` ; kcnvshwp:
past the rule's ` NLr ` binders ` CNV ( w0 ) ` is the base ` Z `
(k77d's converter facts: ` kcvseq ` at ` N ` , whose prefix valuation is the
valuation itself, then ` krbd2 ` ).  Writes k106l.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
from k13b import up, eq_sub, rw
from k63a import D2
from k64b import RB
from k72a import NS
from k105e import B0, CT, FFq, GVL, GVq, CVSq, Gq, CVq
from k106g import F, NLr, FRq, GRL, GRq, CVSr, Gr, CVr, CNV
from k106h import Kit, KCTVAL_H, KCNVVAL_H, nl_ns, nl_nl
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x


def vald2(name, desc, H, q, N, FF, GVLf, GVf, CVSf, G, CVf, VAL, val_eq, nlab, sh=False):
    p = P(name, desc)
    c = Ctx(p, H)
    qD = c.get("%s e. %s" % (q, D2))
    nl = nlab(p, c)
    kit = Kit(p, c, q, qD, N, nl, FF, GVLf, GVf, CVSf, G, CVf, c.get("%s e. %s" % (B0, D2)))
    nS = c.st("syl", [nl, p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (N, N, N))], "%s e. suc %s" % (N, N))
    ks = kit.ksat(c, [c.H], N, nS)
    PFN = kit.PFk(N)
    cvd = c.st("simp2d", [ks], "%s e. %s" % (CVf(N, PFN), D2))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    s1 = c.st("syl", [nl, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (N, N, N))], "( %s +o (/) ) = %s" % (N, N))
    s2 = c.st("syl2anc", [nl, z0, p.st("ksbadd", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = (/) )" % (N, N, N))], "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (N, N))
    s3, S3 = eq_sub(p, c, s1, "( %s +o (/) )" % N, N, "( KSb ` <. ( %s +o (/) ) , %s >. )" % (N, N))
    ksn = c.st("eqtr3d", [s3, s2], "( KSb ` <. %s , %s >. ) = (/)" % (N, N))
    cv = Ctx(p, (c.t, "v e. _om"))
    vO = cv.get("v e. _om")
    e1, E1 = eq_sub(p, cv, up(p, ksn, "( KSb ` <. %s , %s >. ) = (/)" % (N, N), [c.H, cv.H]), "( KSb ` <. %s , %s >. )" % (N, N), "(/)", "( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) )" % (q, N, N))
    e2 = cv.st("fveq2d", [cv.st("syl", [vO, p.st("nna0r", [], "( v e. _om -> ( (/) +o v ) = v )")], "( (/) +o v ) = v")], "( %s ` ( (/) +o v ) ) = ( %s ` v )" % (q, q))
    m1 = c.st("mpteq2dva", [cv.st("eqtrd", [e1, e2], "( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) = ( %s ` v )" % (q, N, N, q))], "%s = ( v e. _om |-> ( %s ` v ) )" % (PFN, q))
    q5 = c.st("sylib", [c.st("ffnd", [c.st("syl", [qD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (q, D2, q))], "%s : _om --> LW" % q)], "%s Fn _om" % q),
                        p.st("dffn5", [], "( %s Fn _om <-> %s = ( v e. _om |-> ( %s ` v ) ) )" % (q, q, q))], "%s = ( v e. _om |-> ( %s ` v ) )" % (q, q))
    pq = c.st("eqtr4d", [m1, q5], "%s = %s" % (PFN, q))
    c1, C1 = eq_sub(p, c, pq, PFN, q, CVf(N, PFN))
    assert C1 == CVf(N, q)
    cqD = c.st("eqeltrrd", [c1, cvd], "%s e. %s" % (C1, D2))
    RBQ = RB(C1, N, B0)
    if sh:
        SHV = lambda v: "A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w )" % (v, N, B0)
        KBS = "( %s e. %s /\\ %s /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (RBQ, D2, SHV(RBQ), N, RBQ, C1)
        kb = c.st("syl3anc", [cqD, kit.b0D, nl, p.st("krbsh", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s )" % (C1, D2, B0, D2, N, KBS))], KBS)
        rw(p, c, c.st("simp2d", [kb], SHV(RBQ)), SHV(RBQ), c.st("eqcomd", [val_eq(p, c)], "%s = %s" % (RBQ, VAL)), RBQ, VAL)
    else:
        rbD = c.st("syl2anc", [c.st("jca", [cqD, kit.b0D], "( %s e. %s /\\ %s e. %s )" % (C1, D2, B0, D2)), nl,
                               p.st("krbd2", [], "( ( ( %s e. %s /\\ %s e. %s ) /\\ %s e. _om ) -> %s e. %s )" % (C1, D2, B0, D2, N, RBQ, D2))], "%s e. %s" % (RBQ, D2))
        c.st("eqeltrd", [val_eq(p, c), rbD], "%s e. %s" % (VAL, D2))
    p.done()


CTq = "( %s ` q0 )" % CT
KCTD2_C = "%s e. %s" % (CTq, D2)
KCNVD2_C = "%s e. %s" % (CNV("w0"), D2)
KCNVSH_C = "A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w )" % (CNV("w0"), NLr, B0)


def gen_kctd2w():
    RBQ = RB(CVq("q0", NS, "q0"), NS, B0)

    def veq(p, c):
        return c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CT, CT)), p.st("!cong", [], "( r1 = q0 -> %s = %s )" % (RB(CVq("r1", NS, "r1"), NS, B0), RBQ)), c.get("q0 e. %s" % D2),
                                c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBQ)], "%s e. _V" % RBQ)], "%s = %s" % (CTq, RBQ))
    vald2("kctd2wp", "The restored recursor's converted valuation is a valuation.", KCTVAL_H, "q0", NS, FFq("q0"), lambda b, a, y: GVL("q0", b, a, y), lambda b, a, y: GVq("q0", b, a, y),
          lambda k: CVSq("q0", k), Gq("q0"), lambda K, z: CVq("q0", K, z), CTq, veq, nl_ns)


def gen_kcnvd2w():
    RBW = RB(CVr("w0", NLr, "w0"), NLr, B0)

    def veq(p, c):
        return c.st("eqidd", [], "%s = %s" % (RBW, RBW))
    vald2("kcnvd2wp", "A rule's converted valuation is a valuation.", KCNVVAL_H, "w0", NLr, FRq("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda b, a, y: GRq("w0", b, a, y),
          lambda k: CVSr("w0", k), Gr("w0"), lambda K, z: CVr("w0", K, z), CNV("w0"), veq, nl_nl)


def gen_kcnvshwp():
    RBW = RB(CVr("w0", NLr, "w0"), NLr, B0)

    def veq(p, c):
        return c.st("eqidd", [], "%s = %s" % (RBW, RBW))
    vald2("kcnvshwp", "A rule's converted valuation is the base past the rule's binders.", KCNVVAL_H, "w0", NLr, FRq("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda b, a, y: GRq("w0", b, a, y),
          lambda k: CVSr("w0", k), Gr("w0"), lambda K, z: CVr("w0", K, z), CNV("w0"), veq, nl_nl, sh=True)


if __name__ == "__main__":
    gen_kctd2w()
    gen_kcnvd2w()
    gen_kcnvshwp()
    open("k106l.msrc", "w").write("\n".join(kh.L) + "\n")
