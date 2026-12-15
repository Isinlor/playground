#!/usr/bin/env python3
"""v2 (k91, second part): Step 4b records its block.  krec4b: the model of a
declaration with recursive fields that passes Lean's checks (with the facts
of ` kindexarg ` : agreement on the old names, the former's value
` KVib ` at the old model, the constructors' values ` KVcb ` ) gives the
declaration's block its Step 4b record in the extended environment: the
names its constructors' types mention are among the old names and the
former's (Lean's check on the constructors' binder domains), the shape
facts from Lean's checks on the constructors, the former's and the
constructors' names declared by the new entries, and the old model as the
witness ` s0 ` , and the block's admissibility in the environment
before it ( ` KAdmR ` , whose declared names are the old ones, scoped,
with the old model as a model).  Writes
k91b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tsub
from k13b import D3
from k13c import ral_intro, rsp_at
from k15b import dpr
from k19a import PM
from k33a import split_tree
from k44m import conj_split
from k48b import cbv_all
from k48c import ran_in
import k33a
import k33b
import k36b
from k91a import CB4t, CB4A, CNA, AGX, CVB, CVBA, IVB, BODY4bt, BODY4b, RECd4bs, RECd4b, ADM4, ADMRf, KADMRB, KADMREQ
import k37a
del kh.L[:]

DE = "dom ( 1st ` E )"
EXTR, XI1R, XI2R = k33a.EXTR, k33a.XI1R, k33a.XI2R
X1 = "( ( 1st ` E ) u. %s )" % XI1R
X2 = "( ( 2nd ` E ) u. %s )" % XI2R
assert EXTR == "<. %s , %s >." % (X1, X2)
DEX = "dom ( 1st ` %s )" % EXTR
Dq = dpr("D")
Iq, Aq, Pq, CSq, MD = Dq["I"], Dq["A"], Dq["P"], Dq["CS"], Dq["M"]
Cq, fq, cq = Dq["C"], Dq["f"], Dq["c"]
PRR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Iq, Aq, k33a.KRTR)
ECn = lambda j: "<. %s , <. L , %s >. >." % (cq(j), Cq(j))
RNC = "ran ( j e. %s |-> %s )" % (MD, ECn("j"))
assert XI1R == "( %s u. %s )" % (PRR, RNC)
YI = "( %s u. { %s } )" % (DE, Iq)
KL = k36b.KADM_L
L_P, L_DE, L_I = "%s e. _om" % Pq, "%s e. ~P _om" % DE, "%s e. _om" % Iq
L_CS = [l for l in KL if l.startswith("A. j' e. %s ( ( %s e. KEx /\\ %s e. _om ) /\\ " % (MD, Cq("j'"), fq("j'")))]
assert len(L_CS) == 1
L_CS = L_CS[0]
CSb = lambda j: tsub(L_CS[len("A. j' e. %s " % MD):], {"j'": j})


def CSt(j):
    """the parts of Lean's check on constructor j : ( ( C e. KEx , f e. _om ) , ( c e. _om , the binders , the result's spine ) )"""
    a, b = conj_split(CSb(j))
    return (tuple(conj_split(a)), tuple(conj_split(b)))


assert CSt("J")[0] == ("%s e. KEx" % Dq["C"]("J"), "%s e. _om" % fq("J")) and CSt("J")[1][1] == CB4t("D", "J", "Y")[0][2]
NMb = lambda j: "A. k e. ( %s +o %s ) ( ( KNm ` ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) ) ) ` %s ) = 1o" % (Pq, fq(j), Cq(j), YI)
L_NM = "A. j e. %s %s" % (MD, NMb("j"))
assert NMb("J") == CB4t("D", "J", YI)[1]
for _l in (L_P, L_DE, L_I, L_CS, L_NM):
    assert _l in KL, _l[:200]
AGn = k33b.AGRx("n").replace("A. o e. Y ", "A. o e. %s " % DE)
UIn = k33b.UIVx("n")
KCn = k33b.KVCALLx("n")
assert UIn == IVB("D", "T", "n") and KCn == "A. j e. %s %s" % (MD, CVB("D", "j", "T", "n"))
KREC4B_H = (("T KMod E", (L_P, L_DE, L_I)), (L_CS, L_NM, (k37a.ADMR_t, "L e. _om", "E e. KScp")), ("n e. %s" % D3, AGn, (UIn, KCn)))
L_FR = "-. %s e. %s" % (Iq, DE)
assert L_FR in kasm.leaves(k37a.ADMR_t) and "R e. _om" in kasm.leaves(k37a.ADMR_t)
KREC4B_C = RECd4b(DEX, "D", "n")


def gen_krec4b():
    p = P("krec4b", "The model of a declaration with recursive fields that passes Lean's checks gives the declaration's block its record of Step 4b blocks in the extended environment.")
    c = Ctx(p, KREC4B_H)
    g = c.get
    used = set(c.H.split()) | set(KREC4B_C.split())
    JV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][0]
    tD = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    # the names the constructors' types mention
    deo = c.st("syl", [g(L_DE), p.st("elpwi", [], "( %s -> %s C_ _om )" % (L_DE, DE))], "%s C_ _om" % DE)
    io = c.st("snssd", [g(L_I)], "{ %s } C_ _om" % Iq)
    yo = c.st("unssd", [deo, io], "%s C_ _om" % YI)
    yV = c.st("unexd", [c.st("elexd", [g(L_DE)], "%s e. _V" % DE), c.st("a1i", [p.st("snex", [], "{ %s } e. _V" % Iq)], "{ %s } e. _V" % Iq)], "%s e. _V" % YI)
    yP = c.st("mpbird", [yo, c.st("syl", [yV, p.st("elpwg", [], "( %s e. _V -> ( %s e. %s <-> %s C_ _om ) )" % (YI, YI, PM, YI))], "( %s e. %s <-> %s C_ _om )" % (YI, PM, YI))], "%s e. %s" % (YI, PM))
    # the extension's first component and its names
    mV = p.st("dmex", [p.st("fvex", [], "%s e. _V" % CSq)], "%s e. _V" % MD)
    rn = lambda X: p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PRR), rn(RNC)], "%s e. _V" % XI1R)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % X1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), rn(XI2R)], "%s e. _V" % X2)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTR, X1))
    e1 = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % X1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXTR)
    deX = c.st("a1i", [p.st("ax-mp", [e1, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXTR, DE, DEX))], "%s C_ %s" % (DE, DEX))], "%s C_ %s" % (DE, DEX))

    def in_dex(cc, n, rest, ent_xi1):
        ent = "<. %s , %s >." % (n, rest)
        a = cc.st("syl", [ent_xi1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1R, ent, X1))], "%s e. %s" % (ent, X1))
        b = cc.st("eleqtrrd", [a, cc.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTR, X1))], "%s e. ( 1st ` %s )" % (ent, EXTR))
        im = cc.st("opeldmd", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % n)], "%s e. _V" % n), cc.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXTR, n, DEX))
        return cc.st("mpd", [b, im], "%s e. %s" % (n, DEX))
    EI = "<. %s , <. L , %s >. >." % (Iq, Aq)
    pi = p.st("prid1", [p.st("opex", [], "%s e. _V" % EI)], "%s e. %s" % (EI, PRR))
    ix = c.st("a1i", [p.st("ax-mp", [pi, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (EI, PRR, EI, XI1R))], "%s e. %s" % (EI, XI1R))], "%s e. %s" % (EI, XI1R))
    iD = in_dex(c, Iq, "<. L , %s >." % Aq, ix)
    yX = c.st("unssd", [deX, c.st("snssd", [iD], "{ %s } C_ %s" % (Iq, DEX))], "%s C_ %s" % (YI, DEX))

    def pcn(c2):
        r = ran_in(p, c2, "j", MD, ECn, JV, c2.get("%s e. %s" % (JV, MD)))
        x = c2.st("syl", [r, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ECn(JV), RNC, ECn(JV), XI1R))], "%s e. %s" % (ECn(JV), XI1R))
        return in_dex(c2, cq(JV), "<. L , %s >." % Cq(JV), x)
    cna = ral_intro(p, c, "d1", JV, MD, lambda j: "%s e. %s" % (cq(j), DEX), pcn)
    # the shape facts of the constructors
    om = lambda x: "%s e. _om" % x

    def pcb(c2):
        jl = c2.get("%s e. %s" % (JV, MD))
        cs = split_tree(p, c2, rsp_at(p, c2, "j'", JV, MD, CSb, c2.get(L_CS), jl), CSt(JV))
        nm = rsp_at(p, c2, "j", JV, MD, NMb, c2.get(L_NM), jl)
        cK, fO = cs["%s e. KEx" % Cq(JV)], cs[om(fq(JV))]
        pf = c2.st("syl2anc", [c2.get(L_P), fO, p.st("nnacl", [], "( ( %s /\\ %s ) -> ( %s +o %s ) e. _om )" % (L_P, om(fq(JV)), Pq, fq(JV)))], "( %s +o %s ) e. _om" % (Pq, fq(JV)))
        kps = cs[CSt(JV)[1][1]]
        return kasm.build(p, c2, CB4t("D", JV, YI), {"%s e. KEx" % Cq(JV): cK, "( %s +o %s ) e. _om" % (Pq, fq(JV)): pf, CSt(JV)[1][1]: kps, NMb(JV): nm})
    cba = ral_intro(p, c, "d1", JV, MD, lambda j: tstr(CB4t("D", j, YI)), pcb)
    # the witness: the old model agrees with the new one on the old names
    YII = "( %s \\ { %s } )" % (YI, Iq)
    sd = p.st("eqsstri", [p.st("difun2", [], "%s = ( %s \\ { %s } )" % (YII, DE, Iq)), p.st("difss", [], "( %s \\ { %s } ) C_ %s" % (DE, Iq, DE))], "%s C_ %s" % (YII, DE))
    AGI = AGX("D", "T", "n", YI)
    imp = p.st("ax-mp", [sd, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (YII, DE, AGn, AGI))], "( %s -> %s )" % (AGn, AGI))
    agx = c.st("mpd", [g(AGn), c.st("a1i", [imp], "( %s -> %s )" % (AGn, AGI))], AGI)
    cva = cbv_all(p, c, g(KCn), MD, lambda j: CVB("D", j, "T", "n"), "j", "d1")
    # the block is admissible in E , whose declared names are the old ones
    ds = c.st("syl", [g(L_FR), p.st("difsn", [], "( %s -> ( %s \\ { %s } ) = %s )" % (L_FR, DE, Iq, DE))], "( %s \\ { %s } ) = %s" % (DE, Iq, DE))
    yd = c.st("eqtrid", [p.st("difun2", [], "%s = ( %s \\ { %s } )" % (YII, DE, Iq)), ds], "%s = %s" % (YII, DE))
    dE = c.st("eqcomd", [yd], "%s = %s" % (DE, YII))
    adm = kasm.build(p, c, k37a.ADMR_t, {})
    A0 = tstr(k37a.ADMR_t)
    assert A0 == ADMRf("E", "D", "L", "R")
    rV = c.st("elexd", [g("R e. _om")], "R e. _V")
    lV = c.st("elexd", [g("L e. _om")], "L e. _V")
    s1 = p.st("spcegv", [p.st("!cong", [], "( r1 = R -> ( %s <-> %s ) )" % (ADMRf("E", "D", "L", "r1"), A0))], "( R e. _V -> ( %s -> E. r1 %s ) )" % (A0, ADMRf("E", "D", "L", "r1")))
    x1 = c.st("mpd", [adm, c.st("syl", [rV, s1], "( %s -> E. r1 %s )" % (A0, ADMRf("E", "D", "L", "r1")))], "E. r1 %s" % ADMRf("E", "D", "L", "r1"))
    s2 = p.st("spcegv", [p.st("!cong", [], "( l1 = L -> ( E. r1 %s <-> E. r1 %s ) )" % (ADMRf("E", "D", "l1", "r1"), ADMRf("E", "D", "L", "r1")))],
              "( L e. _V -> ( E. r1 %s -> %s ) )" % (ADMRf("E", "D", "L", "r1"), KADMRB("E", "D")))
    x2 = c.st("mpd", [x1, c.st("syl", [lV, s2], "( E. r1 %s -> %s )" % (ADMRf("E", "D", "L", "r1"), KADMRB("E", "D")))], KADMRB("E", "D"))
    eV = c.st("syl", [g("T KMod E"), p.st("brrelex2i", [p.st("kmodrel", [], "Rel KMod")], "( T KMod E -> E e. _V )")], "E e. _V")
    MEM = "<. E , D >. e. KAdmR"
    mem = c.st("mpbird", [x2, c.st("syl", [c.st("jca", [eV, g("D e. _V")], "( E e. _V /\\ D e. _V )"), p.st("kadmreq", [], KADMREQ)], "( %s <-> %s )" % (MEM, KADMRB("E", "D")))], MEM)
    A4 = ADM4("D", "T", YI)
    B3 = lambda e: "( dom ( 1st ` %s ) = %s /\\ T KMod %s /\\ %s e. KScp )" % (e, YII, e, e)
    B4 = lambda e: "( %s /\\ <. %s , D >. e. KAdmR )" % (B3(e), e)
    s3 = p.st("spcegv", [p.st("!cong", [], "( e1 = E -> ( %s <-> %s ) )" % (B4("e1"), B4("E")))], "( E e. _V -> ( %s -> %s ) )" % (B4("E"), A4))
    b3 = c.st("3jca", [dE, g("T KMod E"), g("E e. KScp")], B3("E"))
    a4 = c.st("mpd", [c.st("jca", [b3, mem], B4("E")), c.st("syl", [eV, s3], "( %s -> %s )" % (B4("E"), A4))], A4)
    bd = kasm.build(p, c, BODY4bt(DEX, "D", "T", "n", YI), {"%s C_ %s" % (YI, DEX): yX, CB4A("D", YI): cba, A4: a4, "%s e. %s" % (Iq, DEX): iD, CNA("D", DEX): cna,
                                                         AGI: agx, IVB("D", "T", "n"): g(UIn), CVBA("D", "T", "n"): cva})
    es = c.st("syl2anc", [tD, bd, p.st("rspcev", [p.st("!cong", [], "( s0 = T -> ( %s <-> %s ) )" % (BODY4b(DEX, "D", "s0", "n", YI), BODY4b(DEX, "D", "T", "n", YI)))],
                                                 "( ( T e. %s /\\ %s ) -> %s )" % (D3, BODY4b(DEX, "D", "T", "n", YI), RECd4bs(DEX, "D", "n", YI)))], RECd4bs(DEX, "D", "n", YI))
    c.st("syl2anc", [yP, es, p.st("rspcev", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YI, RECd4bs(DEX, "D", "n", "y0"), RECd4bs(DEX, "D", "n", YI)))],
                                             "( ( %s e. %s /\\ %s ) -> %s )" % (YI, PM, RECd4bs(DEX, "D", "n", YI), KREC4B_C))], KREC4B_C)
    p.done()


if __name__ == "__main__":
    gen_krec4b()
    open("k91b.msrc", "w").write("\n".join(kh.L) + "\n")
