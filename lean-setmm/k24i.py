#!/usr/bin/env python3
"""Step 4b (k24, ninth part): the label of the tree a constructor builds.
At a valuation ` z ` reached through the constructor's binders at constant
values ` U ` , the label ` <. J , ( ZR KTu f ) >. ` is a label over the
parameter valuation (the shift of ` z ` by the number of fields), with
valuation ` ZR ` ( klabcb ), under the semantic hypotheses of kzrxt at
every parameter valuation.  Writes k24i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import rsp_at
from k15b import R0
from k24a import ONE, KCU, KXT, SH, Bo, UT, LB, LBbody, VQ, ZR, LAB
from k24b import Aa, Pp, Qq, Mm, Co, fo, NN, G3, UTD3, KVQXT_H, one_fd, g3_at, kxtsh_q
from k24f import ZRn, SNR, SRC, KZR_H
from k24g import KVQEQ_H
from k24h import KSP_H, CONC as KSP_C

CJ, fJ, BJ = Co("J"), fo("J"), Bo("D", "J")
PF = "( %s +o %s )" % (Pp, fJ)
UTt = UT("D", "T")
SHv = SH("z", fJ)
SHw = "( w e. _om |-> ( z ` ( %s +o w ) ) )" % fJ
HSEM = "A. m e. %s ( %s /\\ %s )" % (KXT(CJ, Pp, "S", R0, "U"), tsub(SNR, {"Z": "m"}), tsub(SRC, {"Z": "m"}))
KLAB_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
          (("D e. _V", "J e. %s" % Mm, UTD3), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)), (G3, "%s e. KEx" % CJ, KPS(CJ, PF))),
          (HSEM, "z e. %s" % KXT(CJ, PF, "S", R0, "U")))
LABz = LAB("D", "J", "z")
ZRz = ZR("D", "J", "z")
KLAB_C = "( %s e. %s /\\ %s = %s )" % (LABz, LB("D", "S", "T", SHv), VQ("D", "S", "T", SHv, LABz), ZRz)


def gen_klabcb():
    p = P("klabcb", "The label of the tree built by a constructor is a label over the parameter valuation, with the blanked field valuation as its valuation.")
    c = Ctx(p, KLAB_H)
    g = c.get
    sS, sT, sU, sD, jM, ut, sA, sP, sQ, kpa, g3, cK, kpc, hs, zX = (g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm), g(UTD3),
                                                                  g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN)), g(G3), g("%s e. KEx" % CJ), g(KPS(CJ, PF)),
                                                                  g(HSEM), g("z e. %s" % KXT(CJ, PF, "S", R0, "U")))
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    m = {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}
    ks = kasm.apply(p, c, "kxtsplit", tinst(KSP_H, m), tsub(KSP_C, m), {"%s e. %s" % (R0, D2): r0, "%s e. KEx" % tsub("( ( KBd ` E ) ` N )", m): bK, "%s e. _om" % fJ: fO})
    cbv = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
    s1 = c.st("simpld", [ks], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")))
    XTv = KXT(BJ, fJ, "S", SHw, "U")
    s2 = c.st("simprd", [ks], "z e. %s" % XTv)
    # semantic hypotheses at the parameter valuation
    sem = rsp_at(p, c, "m", SHw, KXT(CJ, Pp, "S", R0, "U"), lambda mm: "( %s /\\ %s )" % (tsub(SNR, {"Z": mm}), tsub(SRC, {"Z": mm})), hs, s1)
    snr, src = c.st("simpld", [sem], tsub(SNR, {"Z": SHw})), c.st("simprd", [sem], tsub(SRC, {"Z": SHw}))
    zD = c.st("simpld", [kxtsh_q(p, c, CJ, cK, R0, r0, PF, c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF), kpc, "U", sU, "z", zX)],
              "z e. %s" % D2)
    shd = c.st("syl2anc", [zD, fO, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))
    kz = kasm.apply(p, c, "kzrxt", tinst(KZR_H, {"Z": SHw}), "A. x e. %s %s e. %s" % (XTv, ZRn(fJ, "x"), KXT(BJ, fJ, "S", SHw, UTt)),
                    {"%s e. %s" % (SHw, D2): shd, "%s e. KEx" % BJ: bK, "%s e. _om" % fJ: fO, KPS(BJ, fJ): kpb, tsub(SNR, {"Z": SHw}): snr, tsub(SRC, {"Z": SHw}): src})
    assert ZRn(fJ, "z") == ZRz
    zr = rsp_at(p, c, "x", "z", XTv, lambda x: "%s e. %s" % (ZRn(fJ, x), KXT(BJ, fJ, "S", SHw, UTt)), kz, s2)
    XTU = KXT(BJ, fJ, "S", SHw, UTt)
    # the tuple lies in the iterated lambda
    ofd = one_fd(p, c)
    CT = "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)
    BODY = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, fJ), KXT(e, fJ, "S", r, UTt), ONE, fJ, KCU(e, fJ, ONE, "S", r, UTt))
    kt = p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (fJ, CT, D2, BODY("e", "r")))
    al = c.st("sylc", [fO, c.st("jca", [c.st("jca", [sS, ut], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), ofd], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BJ, BODY("e", "r"), BODY(BJ, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (SHw, BODY(BJ, "r"), BODY(BJ, SHw)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BJ, SHw, D2, D2, BODY("e", "r"), BODY(BJ, SHw)))
    b1 = c.st("mpd", [kpb, c.st("sylc", [c.st("jca", [bK, shd], "( %s e. KEx /\\ %s e. %s )" % (BJ, SHw, D2)), al, r2], BODY(BJ, SHw))],
              "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (XTU, ONE, fJ, KCU(BJ, fJ, ONE, "S", SHw, UTt)))
    b2 = rsp_at(p, c, "q", ZRz, XTU, lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, q, q, fJ, KCU(BJ, fJ, ONE, "S", SHw, UTt)), b1, zr)
    zd2 = c.st("simpld", [kxtsh_q(p, c, BJ, bK, SHw, shd, fJ, fO, kpb, UTt, ut, ZRz, zr)], "%s e. %s" % (ZRz, D2))
    o1 = c.st("syl", [zd2, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZRz), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                 "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZRz, D2, ONE, ZRz))], "( %s ` %s ) = 1o" % (ONE, ZRz))
    e0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` %s )" % (ONE, ZRz))
    TU = "( %s KTu %s )" % (ZRz, fJ)
    tin = c.st("mpd", [e0, b2], "%s e. %s" % (TU, KCU(BJ, fJ, ONE, "S", SHw, UTt)))
    LBB = LBbody("D", "S", "T", SHw)
    BOo = lambda o: KCU(Bo("D", o), fo(o), ONE, "S", SHw, UTt)
    ol = c.st("syl2anc", [jM, tin, p.st("opellaml", [p.st("!cong", [], "( o = J -> %s = %s )" % (BOo("o"), BOo("J")))], "( ( J e. %s /\\ %s e. %s ) -> <. J , %s >. e. %s )" % (Mm, TU, BOo("J"), TU, LBB))],
              "<. J , %s >. e. %s" % (TU, LBB))
    lv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [shd], "%s e. _V" % SHw),
                           p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHw, LB("D", "S", "T", SHw), LBB))], "%s = %s" % (LB("D", "S", "T", SHw), LBB))
    assert LABz == "<. J , %s >." % TU
    lab = c.st("eleqtrrd", [ol, lv], "%s e. %s" % (LABz, LB("D", "S", "T", SHw)))
    # its valuation
    jV = c.st("elexd", [jM], "J e. _V")
    tV = c.st("a1i", [p.st("ovex", [], "%s e. _V" % TU)], "%s e. _V" % TU)
    p1 = c.st("syl2anc", [jV, tV, p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (TU, LABz))], "( 1st ` %s ) = J" % LABz)
    p2 = c.st("syl2anc", [jV, tV, p.st("op2ndg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (TU, LABz, TU))], "( 2nd ` %s ) = %s" % (LABz, TU))
    o1s = "( 1st ` %s )" % LABz
    XQ1 = KXT(Bo("D", o1s), fo(o1s), "S", SHw, UTt)
    q1 = c.st("mpbird", [zr, c.st("syl", [p1, p.st("!cong", [], "( %s = J -> ( %s e. %s <-> %s e. %s ) )" % (o1s, ZRz, XQ1, ZRz, XTU))], "( %s e. %s <-> %s e. %s )" % (ZRz, XQ1, ZRz, XTU))],
              "%s e. %s" % (ZRz, XQ1))
    t0 = c.st("syl", [p1, p.st("!cong", [], "( %s = J -> ( %s KTu %s ) = %s )" % (o1s, ZRz, fo(o1s), TU))], "( %s KTu %s ) = %s" % (ZRz, fo(o1s), TU))
    t1 = c.st("eqtr4d", [p2, t0], "( 2nd ` %s ) = ( %s KTu %s )" % (LABz, ZRz, fo(o1s)))
    VQH = tinst(KVQXT_H, {"Z": SHw, "X": LABz})
    vqe = kasm.apply(p, c, "kvqeq", (VQH, tsub("Q e. %s" % KXT(Bo("D", "( 1st ` X )"), fo("( 1st ` X )"), "S", "Z", UTt), {"Z": SHw, "X": LABz, "Q": ZRz}),
                                     tsub("( 2nd ` X ) = ( Q KTu %s )" % fo("( 1st ` X )"), {"Z": SHw, "X": LABz, "Q": ZRz})),
                     "%s = %s" % (VQ("D", "S", "T", SHw, LABz), ZRz),
                     {"%s e. %s" % (SHw, D2): shd, "%s e. %s" % (LABz, LB("D", "S", "T", SHw)): lab, "%s e. %s" % (ZRz, XQ1): q1, "( 2nd ` %s ) = ( %s KTu %s )" % (LABz, ZRz, fo(o1s)): t1})
    ev = c.st("a1i", [cbv], "%s = %s" % (SHw, SHv))
    labv = c.st("mpbid", [lab, c.st("syl", [ev, p.st("!cong", [], "( %s = %s -> ( %s e. %s <-> %s e. %s ) )" % (SHw, SHv, LABz, LB("D", "S", "T", SHw), LABz, LB("D", "S", "T", SHv)))],
                                     "( %s e. %s <-> %s e. %s )" % (LABz, LB("D", "S", "T", SHw), LABz, LB("D", "S", "T", SHv)))], "%s e. %s" % (LABz, LB("D", "S", "T", SHv)))
    vqv = c.st("eqtr3d", [c.st("syl", [ev, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHw, SHv, VQ("D", "S", "T", SHw, LABz), VQ("D", "S", "T", SHv, LABz)))],
                                 "%s = %s" % (VQ("D", "S", "T", SHw, LABz), VQ("D", "S", "T", SHv, LABz))), vqe], "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz))
    c.st("jca", [labv, vqv], KLAB_C)
    p.done()


if __name__ == "__main__":
    gen_klabcb()
    open("k24i.msrc", "w").write("\n".join(kh.L) + "\n")
