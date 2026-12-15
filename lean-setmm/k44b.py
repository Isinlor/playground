#!/usr/bin/env python3
"""Step 4c, M5 (k44, second part): the shape of the telescope of rule ` J `
of a mutual block ( ` kmtel ` , from k17a's ` ktel ` and k30b's ` ktelg ` ):
the parameters, the chain of the motive types ` ( H ` e ) ` , the chain of
the minor premises ` ( G ` k ) ` , then the binder types of constructor
` J ` after its parameters lifted over the motives and the minor premises
( ` kmlfsp ` : k17a's ` klfsp ` re-run at the block's universe levels, with
a lift count ` L ` in place of ` suc L ` ), then ` Y ` .  It is the
recursor type of ` J ` 's owner with the body after the parameters, the
motives and the minor premises replaced.  Writes k44b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, SPA
import k17a
from k41h import Pp, NF, Mm, USp, Cs, Fs, Ks, Os, Qe, B0
from k41a import Bs
from k41e import KMIDX_H, kmidx_out, IDXp
from k41f import RTGm, MOTH, CHG, NRm, NQ, MQ, A1z, HM, GM, GG, GH, KMRTGSH_H, KMRTGSH_C, R1, R2, R3, R4, SQ, chain
from k43b import GC, GCo
from karith import Arith

J = "J"
OJ = Os(J)
fJ = Fs(J)
QJ = Qe(OJ)
Cp = lambda j: INSL(Cs(j), USp)
KLO = "( ( KLv ` _om ) ^m _om )"

# ------------------------------------------------------------------ kmlfsp: k17a's klfsp at the block's levels, lifted over L
_src = open(k17a.__file__).read()
_K = _src[_src.index("NJc = "):_src.index("# ------------------------------------------------------------------ the rule telescope")]
_K = _K.replace("suc L", "L").replace('    sj = c.st("syl", [sL, p.st("peano2", [], "( L e. _om -> L e. _om )")], "L e. _om")\n', "    sj = sL\n")
_K = _K.replace('p.st("kexus"', 'p.st("kmexus"').replace('P("klfsp", ', 'P("kmlfsp", ').replace('p.st("klfsp", ', 'p.st("kmlfsp", ')
assert "sj = sL" in _K and _K.count('"kmlfsp"') == 2 and "suc L" not in _K
_NS = dict(k17a.__dict__)
_NS.update(Pp=Pp, Qq=QJ, J=J, fJ=fJ, Cs=Cs, Bs=Bs, Cp=Cp, USp=USp, KLO=KLO)
exec(compile(_K, "k17a-klfsp", "exec"), _NS)
gen_kmlfsp, kmlfsp_at = _NS["gen_klfsp"], _NS["klfsp_at"]
LOUT, LO1, NJc = _NS["LOUT"], _NS["LO1"], _NS["NJc"]

# ------------------------------------------------------------------ the rule telescope
NFM = "( %s +o %s )" % (NF, Mm)
LFJ = LIFT(BD(Cp(J), Pp), NFM, "(/)")
X3 = lambda Y: RC(LFJ, fJ, Y)
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
NL = "( %s +o %s )" % (SPM, fJ)
SQH, SQG = SQ(HM, NF), SQ(GM, Mm)
TEL = lambda Y: RC(A1z, Pp, RC(SQH, NF, RC(SQG, Mm, X3(Y))))
assert MOTH == RC(SQH, NF, CHG) and CHG == RC(SQG, Mm, IDXp) and RTGm == RC(A1z, Pp, MOTH)
assert LOUT.count(LIFT(BD(Cp(J), Pp), "L", "(/)")) > 0
RT = tinst(RTGm, {"E": OJ})
KMTEL_H = (tinst(KMRTGSH_H, {"E": OJ}), (GC, ("J e. %s" % Mm, "Y e. KEx")))
TL1 = "( %s = %s /\\ %s e. KEx /\\ %s )" % (TEL("Y"), RC(RT, SPM, X3("Y")), X3("Y"), KPS(X3("Y"), fJ))
TL2 = "( %s e. KEx /\\ %s /\\ %s = Y )" % (TEL("Y"), KPS(TEL("Y"), NL), BD(TEL("Y"), NL))
TL3 = "( A. k e. %s %s = %s /\\ %s = %s /\\ A. k e. %s %s = %s )" % (SPM, DM(TEL("Y"), "k"), DM(RT, "k"), BD(TEL("Y"), SPM), X3("Y"), fJ, DM(X3("Y"), "k"), DM(LFJ, "k"))
TLOUT = "( %s /\\ %s /\\ %s )" % (TL1, TL2, TL3)


def gen_kmtel():
    p = P("kmtel", "The telescope of rule ` J ` of a mutual block: the recursor type of ` J ` 's owner with the body after the parameters, the "
          "motives and the minor premises replaced by the fields of constructor ` J ` (lifted over the motives and the minor premises) and ` Y ` .")
    c = Ctx(p, KMTEL_H)
    g = c.get
    sP, sM, sN, gc, jM, sY = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF), g(GC), g("J e. %s" % Mm), g("Y e. KEx")
    sQ = g("%s e. _om" % QJ)
    TB = lambda x: tinst(x, {"E": OJ})
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    r1, r2 = c.st("simp1d", [kr], TB(R1)), c.st("simp2d", [kr], TB(R2))
    r34 = c.st("simp3d", [kr], "( %s /\\ %s )" % (TB(R3), TB(R4)))
    r3, r4 = c.st("simpld", [r34], TB(R3)), c.st("simprd", [r34], TB(R4))
    IDX = TB(IDXp)
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RT), c.st("simprd", [r1], KPS(RT, TB(NRm)))
    MOT, CH = TB(MOTH), TB(CHG)
    bdR = c.st("simprd", [r2], "%s = %s" % (BD(RT, Pp), MOT))
    mK, kpM = c.st("simp1d", [r3], "%s e. KEx" % MOT), c.st("simp2d", [r3], KPS(MOT, TB(NQ)))
    bdM = c.st("simprd", [c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (NF, DM(MOT, "k"), HM("k"), BD(MOT, NF), CH))], "%s = %s" % (BD(MOT, NF), CH))
    chK, kpCH = c.st("simp1d", [r4], "%s e. KEx" % CH), c.st("simp2d", [r4], KPS(CH, TB(MQ)))
    O1, O2, O3, O4, O5 = [TB(o) for o in kmidx_out()]
    ko = kasm.apply(p, c, "kmidx", TB(KMIDX_H), "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5), {})
    a1K, kpA1P = g("%s e. KEx" % A1z), g(KPS(A1z, Pp))
    idK = c.st("simp1d", [c.st("simpld", [c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))], O4)], "%s e. KEx" % IDX)
    # the chains
    SH_, shK, kpSH, _ = chain(p, c, HM, NF, sN, g(GH))
    SG_, sgK, kpSG, _ = chain(p, c, GM, Mm, sM, g(GG))
    assert SH_ == SQH and SG_ == SQG
    # the lifted fields ( kmlfsp at L = NF + M )
    A = Arith(p, c, {Pp: sP, NF: sN, Mm: sM})
    nfm = A.mem(NFM)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    kpC, spB = c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))
    lf = kmlfsp_at(p, c, NFM, nfm, [sP, sQ, sC, sF, kpC, spB])
    lo1 = c.st("simp1d", [lf], trep(LO1, "L", NFM))
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    KD3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = Y ) )" % (X3("Y"), KPS(X3("Y"), fJ), fJ, DM(X3("Y"), "k"), DM(LFJ, "k"), BD(X3("Y"), fJ))
    kd3 = c.st("syl2anc", [c.st("3jca", [lK, sF, kpL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LFJ, fJ, KPS(LFJ, fJ))), sY,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ Y e. KEx ) -> %s )" % (LFJ, fJ, KPS(LFJ, fJ), KD3))], KD3)
    x3K, kpX3 = c.st("simp1d", [kd3], "%s e. KEx" % X3("Y")), c.st("simp2d", [kd3], KPS(X3("Y"), fJ))
    kd33 = c.st("simp3d", [kd3], "( A. k e. %s %s = %s /\\ %s = Y )" % (fJ, DM(X3("Y"), "k"), DM(LFJ, "k"), BD(X3("Y"), fJ)))
    dmX3, bdX3 = c.st("simpld", [kd33], "A. k e. %s %s = %s" % (fJ, DM(X3("Y"), "k"), DM(LFJ, "k"))), c.st("simprd", [kd33], "%s = Y" % BD(X3("Y"), fJ))
    kexss = lambda lab, e: c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), lab], "%s e. LW" % e)
    x3L = kexss(x3K, X3("Y"))
    A.labs[fJ] = sF
    A.labs[QJ] = sQ
    # KPS facts of the prefixes
    kps_sub = lambda E_, N1_, N2_, lab: c.st("mpd", [lab, c.st("syl", [A.le(N1_, N2_), p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (N1_, N2_, KPS(E_, N2_), KPS(E_, N1_)))], "( %s -> %s )" % (KPS(E_, N2_), KPS(E_, N1_)))], KPS(E_, N1_))
    kpRP = kps_sub(RT, Pp, TB(NRm), kpRT)
    kpRS = kps_sub(RT, SPM, TB(NRm), kpRT)
    kpMN = kps_sub(MOT, NF, TB(NQ), kpM)
    kpMm = kps_sub(MOT, NFM, TB(NQ), kpM)
    kpCm = kps_sub(CH, Mm, TB(MQ), kpCH)
    # RC ( CH , M , X3 ) = RC ( SQG , M , X3 )
    W3 = RC(CH, Mm, X3("Y"))
    w3K = c.st("syl2anc", [c.st("3jca", [chK, sM, kpCm], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CH, Mm, KPS(CH, Mm))), x3K,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s e. KEx )" % (CH, Mm, KPS(CH, Mm), X3("Y"), W3))], "%s e. KEx" % W3)
    i3 = c.st("syl2anc", [c.st("3jca", [sgK, sM, kpSG], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (SQG, Mm, KPS(SQG, Mm))), c.st("jca", [idK, x3L], "( %s e. KEx /\\ %s e. LW )" % (IDX, X3("Y"))),
                          p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (SQG, Mm, KPS(SQG, Mm), IDX, X3("Y"), RC(CH, Mm, X3("Y")), RC(SQG, Mm, X3("Y"))))],
               "%s = %s" % (W3, RC(SQG, Mm, X3("Y"))))
    # RC ( MOT , NF + M , X3 ) = RC ( MOT , NF , RC ( BD ( MOT , NF ) , M , X3 ) ) = RC ( SQH , NF , RC ( SQG , M , X3 ) )
    kpBM = c.st("syl2anc", [c.st("jca", [mK, kpMm], "( %s e. KEx /\\ %s )" % (MOT, KPS(MOT, NFM))), c.st("jca", [sN, sM], "( %s e. _om /\\ %s e. _om )" % (NF, Mm)),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (MOT, KPS(MOT, NFM), NF, Mm, KPS(BD(MOT, NF), Mm)))], KPS(BD(MOT, NF), Mm))
    rr2 = c.st("syl2anc", [c.st("3jca", [mK, sN, kpMN], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (MOT, NF, KPS(MOT, NF))), c.st("3jca", [sM, kpBM, x3K], "( %s e. _om /\\ %s /\\ %s e. KEx )" % (Mm, KPS(BD(MOT, NF), Mm), X3("Y"))),
                           p.st("krcrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s /\\ %s e. KEx ) ) -> %s = %s )" % (MOT, NF, KPS(MOT, NF), Mm, KPS(BD(MOT, NF), Mm), X3("Y"),
                                                                                                                                           RC(MOT, NFM, X3("Y")), RC(MOT, NF, RC(BD(MOT, NF), Mm, X3("Y")))))],
                "%s = %s" % (RC(MOT, NFM, X3("Y")), RC(MOT, NF, RC(BD(MOT, NF), Mm, X3("Y")))))
    e21 = c.st("fveq2d", [c.st("opeq2d", [c.st("fveq1d", [c.st("fveq2d", [bdM], "( KRc ` %s ) = ( KRc ` %s )" % (BD(MOT, NF), CH))], "%s = %s" % (RC(BD(MOT, NF), Mm, X3("Y")), W3))],
                                          "<. %s , %s >. = <. %s , %s >." % (NF, RC(BD(MOT, NF), Mm, X3("Y")), NF, W3))], "%s = %s" % (RC(MOT, NF, RC(BD(MOT, NF), Mm, X3("Y"))), RC(MOT, NF, W3)))
    w3L = kexss(w3K, W3)
    i2 = c.st("syl2anc", [c.st("3jca", [shK, sN, kpSH], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (SQH, NF, KPS(SQH, NF))), c.st("jca", [chK, w3L], "( %s e. KEx /\\ %s e. LW )" % (CH, W3)),
                          p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (SQH, NF, KPS(SQH, NF), CH, W3, RC(MOT, NF, W3), RC(SQH, NF, W3)))],
               "%s = %s" % (RC(MOT, NF, W3), RC(SQH, NF, W3)))
    e22 = c.st("fveq2d", [c.st("opeq2d", [i3], "<. %s , %s >. = <. %s , %s >." % (NF, W3, NF, RC(SQG, Mm, X3("Y"))))], "%s = %s" % (RC(SQH, NF, W3), RC(SQH, NF, RC(SQG, Mm, X3("Y")))))
    INN = RC(SQH, NF, RC(SQG, Mm, X3("Y")))
    assert RC(A1z, Pp, INN) == TEL("Y")
    m2 = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [rr2, e21], "%s = %s" % (RC(MOT, NFM, X3("Y")), RC(MOT, NF, W3))), i2], "%s = %s" % (RC(MOT, NFM, X3("Y")), RC(SQH, NF, W3))), e22],
               "%s = %s" % (RC(MOT, NFM, X3("Y")), INN))
    # RC ( RT , P + ( NF + M ) , X3 ) = RC ( RT , P , RC ( MOT , NF + M , X3 ) ) = RC ( A1z , P , INN )
    kpBR = c.st("syl2anc", [c.st("jca", [rtK, kpRT], "( %s e. KEx /\\ %s )" % (RT, KPS(RT, TB(NRm)))), c.st("jca", [sP, A.mem(TB(NQ))], "( %s e. _om /\\ %s e. _om )" % (Pp, TB(NQ))),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (RT, KPS(RT, TB(NRm)), Pp, TB(NQ), KPS(BD(RT, Pp), TB(NQ))))], KPS(BD(RT, Pp), TB(NQ)))
    assert TB(NRm) == "( %s +o %s )" % (Pp, TB(NQ))
    kpBRm = kps_sub(BD(RT, Pp), NFM, TB(NQ), kpBR)
    rr1 = c.st("syl2anc", [c.st("3jca", [rtK, sP, kpRP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RT, Pp, KPS(RT, Pp))), c.st("3jca", [nfm, kpBRm, x3K], "( %s e. _om /\\ %s /\\ %s e. KEx )" % (NFM, KPS(BD(RT, Pp), NFM), X3("Y"))),
                           p.st("krcrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s /\\ %s e. KEx ) ) -> %s = %s )" % (RT, Pp, KPS(RT, Pp), NFM, KPS(BD(RT, Pp), NFM), X3("Y"),
                                                                                                                                           RC(RT, "( %s +o %s )" % (Pp, NFM), X3("Y")), RC(RT, Pp, RC(BD(RT, Pp), NFM, X3("Y")))))],
                "%s = %s" % (RC(RT, "( %s +o %s )" % (Pp, NFM), X3("Y")), RC(RT, Pp, RC(BD(RT, Pp), NFM, X3("Y")))))
    W1 = RC(MOT, NFM, X3("Y"))
    e11 = c.st("fveq2d", [c.st("opeq2d", [c.st("fveq1d", [c.st("fveq2d", [bdR], "( KRc ` %s ) = ( KRc ` %s )" % (BD(RT, Pp), MOT))], "%s = %s" % (RC(BD(RT, Pp), NFM, X3("Y")), W1))],
                                          "<. %s , %s >. = <. %s , %s >." % (Pp, RC(BD(RT, Pp), NFM, X3("Y")), Pp, W1))], "%s = %s" % (RC(RT, Pp, RC(BD(RT, Pp), NFM, X3("Y"))), RC(RT, Pp, W1)))
    w1K = c.st("syl2anc", [c.st("3jca", [mK, nfm, kpMm], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (MOT, NFM, KPS(MOT, NFM))), x3K,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s e. KEx )" % (MOT, NFM, KPS(MOT, NFM), X3("Y"), W1))], "%s e. KEx" % W1)
    id1 = c.st("syl2anc", [c.st("3jca", [a1K, sP, kpA1P], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A1z, Pp, KPS(A1z, Pp))), c.st("jca", [mK, kexss(w1K, W1)], "( %s e. KEx /\\ %s e. LW )" % (MOT, W1)),
                           p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (A1z, Pp, KPS(A1z, Pp), MOT, W1, RC(RT, Pp, W1), RC(A1z, Pp, W1)))],
                "%s = %s" % (RC(RT, Pp, W1), RC(A1z, Pp, W1)))
    e12 = c.st("fveq2d", [c.st("opeq2d", [m2], "<. %s , %s >. = <. %s , %s >." % (Pp, W1, Pp, INN))], "%s = %s" % (RC(A1z, Pp, W1), TEL("Y")))
    PNM = "( %s +o %s )" % (Pp, NFM)
    t1 = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [rr1, e11], "%s = %s" % (RC(RT, PNM, X3("Y")), RC(RT, Pp, W1))), id1], "%s = %s" % (RC(RT, PNM, X3("Y")), RC(A1z, Pp, W1))), e12],
               "%s = %s" % (RC(RT, PNM, X3("Y")), TEL("Y")))
    e0 = c.st("fveq2d", [c.st("opeq1d", [A.eq(PNM, SPM)], "<. %s , %s >. = <. %s , %s >." % (PNM, X3("Y"), SPM, X3("Y")))], "%s = %s" % (RC(RT, PNM, X3("Y")), RC(RT, SPM, X3("Y"))))
    teq = c.st("eqtr3d", [t1, e0], "%s = %s" % (TEL("Y"), RC(RT, SPM, X3("Y"))))
    # facts of RC ( RT , SPM , X3 )
    EE = RC(RT, SPM, X3("Y"))
    spm = A.mem(SPM)
    KDE = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (EE, KPS(EE, SPM), SPM, DM(EE, "k"), DM(RT, "k"), BD(EE, SPM), X3("Y"))
    kde = c.st("syl2anc", [c.st("3jca", [rtK, spm, kpRS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RT, SPM, KPS(RT, SPM))), x3K,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (RT, SPM, KPS(RT, SPM), X3("Y"), KDE))], KDE)
    eK, kpE = c.st("simp1d", [kde], "%s e. KEx" % EE), c.st("simp2d", [kde], KPS(EE, SPM))
    kde3 = c.st("simp3d", [kde], "( A. k e. %s %s = %s /\\ %s = %s )" % (SPM, DM(EE, "k"), DM(RT, "k"), BD(EE, SPM), X3("Y")))
    dmE, bdE = c.st("simpld", [kde3], "A. k e. %s %s = %s" % (SPM, DM(EE, "k"), DM(RT, "k"))), c.st("simprd", [kde3], "%s = %s" % (BD(EE, SPM), X3("Y")))
    kpX3b, _ = rw(p, c, kpX3, KPS(X3("Y"), fJ), c.st("eqcomd", [bdE], "%s = %s" % (X3("Y"), BD(EE, SPM))), X3("Y"), BD(EE, SPM))
    kpEN = c.st("syl2anc", [c.st("3jca", [eK, spm, kpE], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (EE, SPM, KPS(EE, SPM))), c.st("jca", [sF, kpX3b], "( %s e. _om /\\ %s )" % (fJ, KPS(BD(EE, SPM), fJ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s ) ) -> %s )" % (EE, SPM, KPS(EE, SPM), fJ, KPS(BD(EE, SPM), fJ), KPS(EE, NL)))], KPS(EE, NL))
    bc = c.st("syl2anc", [c.st("jca", [eK, kpE], "( %s e. KEx /\\ %s )" % (EE, KPS(EE, SPM))), c.st("jca", [spm, sF], "( %s e. _om /\\ %s e. _om )" % (SPM, fJ)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (EE, KPS(EE, SPM), SPM, fJ, BD(BD(EE, SPM), fJ), BD(EE, NL)))], "%s = %s" % (BD(BD(EE, SPM), fJ), BD(EE, NL)))
    bdN = c.st("eqtr3d", [bc, c.st("eqtrd", [c.st("fveq1d", [c.st("fveq2d", [bdE], "( KBd ` %s ) = ( KBd ` %s )" % (BD(EE, SPM), X3("Y")))], "%s = %s" % (BD(BD(EE, SPM), fJ), BD(X3("Y"), fJ))), bdX3], "%s = Y" % BD(BD(EE, SPM), fJ))],
               "%s = Y" % BD(EE, NL))
    # transfer to TEL ( X3 )
    tq = c.st("eqcomd", [teq], "%s = %s" % (EE, TEL("Y")))
    tK, _ = rw(p, c, eK, "%s e. KEx" % EE, tq, EE, TEL("Y"))
    tkp, _ = rw(p, c, kpEN, KPS(EE, NL), tq, EE, TEL("Y"))
    tbd, _ = rw(p, c, bdN, "%s = Y" % BD(EE, NL), tq, EE, TEL("Y"))
    tdm, _ = rw(p, c, dmE, "A. k e. %s %s = %s" % (SPM, DM(EE, "k"), DM(RT, "k")), tq, EE, TEL("Y"))
    tbs, _ = rw(p, c, bdE, "%s = %s" % (BD(EE, SPM), X3("Y")), tq, EE, TEL("Y"))
    c.st("3jca", [c.st("3jca", [teq, x3K, kpX3], TL1), c.st("3jca", [tK, tkp, tbd], TL2), c.st("3jca", [tdm, tbs, dmX3], TL3)], TLOUT)
    p.done()


if __name__ == "__main__":
    gen_kmlfsp()
    gen_kmtel()
    open("k44b.msrc", "w").write("\n".join(kh.L) + "\n")
