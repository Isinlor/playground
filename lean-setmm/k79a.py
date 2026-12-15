#!/usr/bin/env python3
"""Step 4d (k79, first part): the induction hypotheses' terms in v1.
kiht0: when the field ` E ` has no binders ( ` KNy ` is ` (/) ` ), the
right side's induction hypothesis term ` IHT ( E ) ` is its body ` BODY0 `
( ` krc0 ` , ` kpl0 ` ), an instance of k44e's ` APPt ` : the recursor of
the field's target applied to the motives and minor premises and the
field.  kbdy0: that body, its spine and its major premise are expressions
when the field's type is one and the target has no indices ( ` krs0 ` ,
` kbaex ` , ` kexco ` , ` kexbv ` , ` kexbin ` ).  Writes k79a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from karith import Arith
from k13b import trep, eq_sub
from k16a import RS
from k41h import Pp, NF, Mm, Fs
from k41e import Qq
from k44e import APPt, RECt, SPM, HD
from k44i import IHT, _match, _top_split
from k44b import KLO
from k30e import US1
from k17c import us1_klo
del kh.L[:]


def _umatch(pat, s, vars_):
    p, t = pat.split(), s.split()
    sub = {}
    i = j = 0
    while i < len(p):
        if p[i] in vars_:
            e = _match(t, j) if t[j] in ("(", "<.", "{") else j
            val = " ".join(t[j:e + 1])
            assert sub.get(p[i], val) == val
            sub[p[i]] = val
            i, j = i + 1, e + 1
        else:
            assert p[i] == t[j], (p[i], t[j])
            i, j = i + 1, j + 1
    assert j == len(t)
    return sub


def _parts(x):
    t = IHT(x).split()
    j = _match(t, 4)
    inner = t[4:j + 1]
    k = _match(inner, 1)
    lt = " ".join(inner[4:k])
    ny, body = _top_split(inner[k + 2:-1][1:-1])
    assert " ".join(t) == "( ( KPl ` ( ( KRc ` %s ) ` <. %s , %s >. ) ) ` %s )" % (lt, ny, body, ny)
    return lt, ny, body


LT, NY, BODY = _parts("E")
BODY0 = trep(BODY, NY, "(/)")
PC = _umatch(APPt, BODY0, {"C", "E", "R", "K", "M"})
C0, TG0, RTG0, K0, M0 = PC["C"], PC["E"], PC["R"], PC["K"], PC["M"]
fJ = Fs("J")
assert C0 == "( ( KBd ` %s ) ` (/) )" % LT
assert K0 == "( (/) +o %s )" % fJ
DV0 = "( (/) +o ( KSb ` <. %s , suc E >. ) )" % fJ
assert M0 == "( ( KBa ` <. <. (/) , %s >. , (/) >. ) ` (/) )" % DV0
assert RTG0 == "( R ` %s )" % TG0
QTG0 = trep(Qq, "E", TG0)
H0 = HD(RTG0, K0)
assert BODY0 == "<. 3o , <. %s , %s >. >." % (RS(C0, QTG0, H0), M0)
assert IHT("E") == "( ( KPl ` ( ( KRc ` %s ) ` <. %s , %s >. ) ) ` %s )" % (LT, NY, BODY, NY)

KIHT0_H = ("%s = (/)" % NY, "%s e. KEx" % LT, "%s e. KEx" % BODY0)
KIHT0_C = "%s = %s" % (IHT("E"), BODY0)


def gen_kiht0():
    p = P("kiht0", "v1: the induction hypothesis term of a field without binders is its body.")
    c = Ctx(p, KIHT0_H)
    ny0, ltK, bK = c.get(KIHT0_H[0]), c.get(KIHT0_H[1]), c.get(KIHT0_H[2])
    e1, E1 = eq_sub(p, c, ny0, NY, "(/)", IHT("E"))
    assert E1 == "( ( KPl ` ( ( KRc ` %s ) ` <. (/) , %s >. ) ) ` (/) )" % (LT, BODY0)
    bL = c.st("sseldd", [c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), bK], "%s e. LW" % BODY0)
    RC = "( ( KRc ` %s ) ` <. (/) , %s >. )" % (LT, BODY0)
    r0 = c.st("syl2anc", [bL, ltK, p.st("krc0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (BODY0, LT, RC, BODY0))], "%s = %s" % (RC, BODY0))
    e2, E2 = eq_sub(p, c, r0, RC, BODY0, E1)
    assert E2 == "( ( KPl ` %s ) ` (/) )" % BODY0
    e3 = c.st("syl", [bK, p.st("kpl0", [], "( %s e. KEx -> %s = %s )" % (BODY0, E2, BODY0))], "%s = %s" % (E2, BODY0))
    c.st("3eqtrd", [e1, e2, e3], KIHT0_C)
    p.done()


KBDY0_H = (("%s e. KEx" % LT, "%s = (/)" % QTG0, "%s e. _om" % RTG0), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm), ("%s e. _om" % fJ, "E e. %s" % fJ))
KBDY0_C = "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (C0, M0, BODY0)


def gen_kbdy0():
    p = P("kbdy0", "v1: the body of the induction hypothesis term of a field without binders, its spine and its major premise are expressions when the field's type is one and the target has no indices.")
    c = Ctx(p, KBDY0_H)
    g = c.get
    ltK, q0, rO = g("%s e. KEx" % LT), g("%s = (/)" % QTG0), g("%s e. _om" % RTG0)
    pO, nO, mO, fO, eF = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("%s e. _om" % fJ), g("E e. %s" % fJ)
    c0e = c.st("syl", [ltK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (LT, C0, LT))], "%s = %s" % (C0, LT))
    c0K = c.st("eqeltrd", [c0e, ltK], "%s e. KEx" % C0)
    KS = "( KSb ` <. %s , suc E >. )" % fJ
    kr = c.st("syl2anc", [fO, eF, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E ) )" % (fJ, fJ, KS, fJ, fJ, KS))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E )" % (KS, fJ, fJ, KS))
    ksO = c.st("syl2anc", [c.st("simpld", [kr], "%s e. %s" % (KS, fJ)), fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS, fJ, fJ, KS))], "%s e. _om" % KS)
    A = Arith(p, c, {Pp: pO, NF: nO, Mm: mO, fJ: fO, KS: ksO})
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    bvK = c.st("syl", [A.mem(DV0), p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (DV0, DV0))], "<. (/) , %s >. e. KEx" % DV0)
    m0K = c.st("syl3anc", [bvK, z0, z0, p.st("kbaex", [], "( ( <. (/) , %s >. e. KEx /\\ (/) e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (DV0, M0))], "%s e. KEx" % M0)
    reK = c.st("syl2anc", [rO, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (RTG0, US1, KLO, RECt(RTG0)))], "%s e. KEx" % RECt(RTG0))
    h0K = c.st("syl3anc", [reK, A.mem(SPM), A.mem(K0), p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (RECt(RTG0), SPM, K0, H0))], "%s e. KEx" % H0)
    r1, R1 = eq_sub(p, c, q0, QTG0, "(/)", RS(C0, QTG0, H0))
    assert R1 == RS(C0, "(/)", H0)
    h0L = c.st("sseldd", [c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), h0K], "%s e. LW" % H0)
    r2 = c.st("syl2anc", [h0L, c0K, p.st("krs0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (H0, C0, R1, H0))], "%s = %s" % (R1, H0))
    rsK = c.st("eqeltrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RS(C0, QTG0, H0), H0)), h0K], "%s e. KEx" % RS(C0, QTG0, H0))
    RSs = RS(C0, QTG0, H0)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (RSs, M0, RSs, M0, RSs, M0)
    bK = c.st("simp1d", [c.st("syl2anc", [rsK, m0K, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RSs, M0, BIN))], BIN)], "%s e. KEx" % BODY0)
    c.st("3jca", [c0K, m0K, bK], KBDY0_C)
    p.done()


if __name__ == "__main__":
    gen_kiht0()
    gen_kbdy0()
    open("k79a.msrc", "w").write("\n".join(kh.L) + "\n")
