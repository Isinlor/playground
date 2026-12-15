#!/usr/bin/env python3
"""Step 4d (k79, sixth part): kfldtg, a recursive field whose type is a
former constant (v1: no parameters, no indices, no binders) has no binders
( ` KNy ` is ` (/) ` ), its lifted type is that constant, an expression, and
its target is the former named by the constant ( ` kliftcp ` , ` kbd0 ` ,
` ksp0 ` , ` int0el ` ).  Writes k79f.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import eq_sub
from k16a import DM
from k41h import Fs
from k44b import LFJ, USp, KLO
from kasm import tinst
from k79a import TG0, C0, LT, NY
from k17c import us1_klo
del kh.L[:]

fJ = Fs("J")
MI = {"E": "I"}
LTI, NYI, C0I, TGI = [tinst(x, MI) for x in (LT, NY, C0, TG0)]
NB = "( B ` K )"
CST = "<. 2o , <. %s , %s >. >." % (NB, USp)
KS = "( KSb ` <. %s , I >. )" % fJ
assert LTI == "( ( KLift ` %s ) ` <. %s , (/) >. )" % (DM(LFJ, "I"), KS)
assert C0I == "( ( KBd ` %s ) ` (/) )" % LTI
PRE = "( KTg ` <. D , ( 1st ` ( 2nd ` ( %s KSp " % C0I
SUF = " ) ) ) >. )"
assert TGI.startswith(PRE) and TGI.endswith(SUF)
NQI = TGI[len(PRE):-len(SUF)]
NYb = lambda n: "-. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (LTI, n)
NQb = lambda q: "-. ( 1st ` ( %s KSp %s ) ) = 3o" % (C0I, q)
assert NYI == "|^| { n e. _om | %s }" % NYb("n")
assert NQI == "|^| { q e. _om | %s }" % NQb("q")
KFLDTG_H = ("%s = %s" % (DM(LFJ, "I"), CST), "%s e. _om" % NB, ("%s e. _om" % fJ, "I e. %s" % fJ))
KFLDTG_C = "( %s = (/) /\\ %s e. KEx /\\ %s = ( KTg ` <. D , %s >. ) )" % (NYI, LTI, TGI, NB)


def gen_kfldtg():
    p = P("kfldtg", "v1: a recursive field whose type is a former constant has no binders, its lifted type is that constant, and its target is the former the constant names.")
    c = Ctx(p, KFLDTG_H)
    g = c.get
    dmE, nO, fO, iF = g(KFLDTG_H[0]), g("%s e. _om" % NB), g("%s e. _om" % fJ), g("I e. %s" % fJ)
    ksO = c.st("simpld", [c.st("syl2anc", [fO, iF, p.st("ksbkg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. _om /\\ ( I +o %s ) = %s ) )" % (fJ, fJ, KS, KS, fJ))],
                                "( %s e. _om /\\ ( I +o %s ) = %s )" % (KS, KS, fJ))], "%s e. _om" % KS)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    l1, L1 = eq_sub(p, c, dmE, DM(LFJ, "I"), CST, LTI)
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)
    l2 = c.st("syl2anc", [ksO, z0, p.st("kliftcp", [p.st("fvex", [], "%s e. _V" % NB), usV], "( ( %s e. _om /\\ (/) e. _om ) -> %s = %s )" % (KS, L1, CST))], "%s = %s" % (L1, CST))
    lte = c.st("eqtrd", [l1, l2], "%s = %s" % (LTI, CST))
    cK = c.st("syl2anc", [nO, c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (NB, USp, KLO, CST))], "%s e. KEx" % CST)
    ltK = c.st("eqeltrd", [lte, cK], "%s e. KEx" % LTI)
    c0e = c.st("eqtrd", [c.st("syl", [ltK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (LTI, C0I, LTI))], "%s = %s" % (C0I, LTI)), lte], "%s = %s" % (C0I, CST))
    f2 = c.st("a1i", [p.st("op1st", [p.st("2oex", [], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (NB, USp))], "( 1st ` %s ) = 2o" % CST)], "( 1st ` %s ) = 2o" % CST)
    # no binders
    b1 = c.st("eqtrd", [c.st("fveq2d", [c0e], "( 1st ` %s ) = ( 1st ` %s )" % (C0I, CST)), f2], "( 1st ` %s ) = 2o" % C0I)
    n25 = c.st("a1i", [p.st("neii", [p.st("necomi", [p.st("kutag52", [], "5o =/= 2o")], "2o =/= 5o")], "-. 2o = 5o")], "-. 2o = 5o")
    ny1 = c.st("mtbird", [n25, c.st("eqeq1d", [b1], "( ( 1st ` %s ) = 5o <-> 2o = 5o )" % C0I)], NYb("(/)"))
    ny2 = c.st("mpbird", [c.st("jca", [z0, ny1], "( (/) e. _om /\\ %s )" % NYb("(/)")),
                          c.st("a1i", [p.st("elrab", [p.st("!cong", [], "( n = (/) -> ( %s <-> %s ) )" % (NYb("n"), NYb("(/)")))], "( (/) e. { n e. _om | %s } <-> ( (/) e. _om /\\ %s ) )" % (NYb("n"), NYb("(/)")))],
                                "( (/) e. { n e. _om | %s } <-> ( (/) e. _om /\\ %s ) )" % (NYb("n"), NYb("(/)")))], "(/) e. { n e. _om | %s }" % NYb("n"))
    ny = c.st("syl", [ny2, p.st("int0el", [], "( (/) e. { n e. _om | %s } -> %s = (/) )" % (NYb("n"), NYI))], "%s = (/)" % NYI)
    # no arguments
    sp0 = c.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % C0I)], "( %s KSp (/) ) = %s" % (C0I, C0I))], "( %s KSp (/) ) = %s" % (C0I, C0I))
    q1 = c.st("eqtrd", [c.st("fveq2d", [sp0], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (C0I, C0I)), b1], "( 1st ` ( %s KSp (/) ) ) = 2o" % C0I)
    n23 = c.st("a1i", [p.st("neii", [p.st("necomi", [p.st("kutag32", [], "3o =/= 2o")], "2o =/= 3o")], "-. 2o = 3o")], "-. 2o = 3o")
    nq1 = c.st("mtbird", [n23, c.st("eqeq1d", [q1], "( ( 1st ` ( %s KSp (/) ) ) = 3o <-> 2o = 3o )" % C0I)], NQb("(/)"))
    nq2 = c.st("mpbird", [c.st("jca", [z0, nq1], "( (/) e. _om /\\ %s )" % NQb("(/)")),
                          c.st("a1i", [p.st("elrab", [p.st("!cong", [], "( q = (/) -> ( %s <-> %s ) )" % (NQb("q"), NQb("(/)")))], "( (/) e. { q e. _om | %s } <-> ( (/) e. _om /\\ %s ) )" % (NQb("q"), NQb("(/)")))],
                                "( (/) e. { q e. _om | %s } <-> ( (/) e. _om /\\ %s ) )" % (NQb("q"), NQb("(/)")))], "(/) e. { q e. _om | %s }" % NQb("q"))
    nq = c.st("syl", [nq2, p.st("int0el", [], "( (/) e. { q e. _om | %s } -> %s = (/) )" % (NQb("q"), NQI))], "%s = (/)" % NQI)
    # the target
    t1, T1 = eq_sub(p, c, nq, NQI, "(/)", TGI)
    t2, T2 = eq_sub(p, c, sp0, "( %s KSp (/) )" % C0I, C0I, T1)
    t3, T3 = eq_sub(p, c, c0e, C0I, CST, T2)
    assert T3 == "( KTg ` <. D , ( 1st ` ( 2nd ` %s ) ) >. )" % CST
    nm = c.st("a1i", [p.st("eqtri", [p.st("fveq2i", [p.st("op2nd", [p.st("2oex", [], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (NB, USp))], "( 2nd ` %s ) = <. %s , %s >." % (CST, NB, USp))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (CST, NB, USp)),
                                     p.st("op1st", [p.st("fvex", [], "%s e. _V" % NB), usV], "( 1st ` <. %s , %s >. ) = %s" % (NB, USp, NB))], "( 1st ` ( 2nd ` %s ) ) = %s" % (CST, NB))], "( 1st ` ( 2nd ` %s ) ) = %s" % (CST, NB))
    t4, T4 = eq_sub(p, c, nm, "( 1st ` ( 2nd ` %s ) )" % CST, NB, T3)
    tg = c.st("eqtrd", [c.st("3eqtrd", [t1, t2, t3], "%s = %s" % (TGI, T3)), t4], "%s = %s" % (TGI, T4))
    c.st("3jca", [ny, ltK, tg], KFLDTG_C)
    p.done()


if __name__ == "__main__":
    gen_kfldtg()
    open("k79f.msrc", "w").write("\n".join(kh.L) + "\n")
