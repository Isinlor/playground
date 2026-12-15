#!/usr/bin/env python3
"""v3 (k103, fourth part): the original constructors with the block's
parameters (k70b-k70c without ` VNP ` ).  The generators are k70's, loaded
as variants (kvar.py).  kontcfap, kontcfnp: an original constructor's field
at a valuation ` Q ` of its fields reached from ` Z ` (the auxiliary field
through ` krecdomp ` , as kontofap; ` kontop ` for the preimage).
kontypp: k70c's ` kontyp ` , whose original constructor ` X ` is the
declared type's body after the parameters, a telescope over the fields
reached from ` Z ` : ` kxtcnvr2 ` makes the converted valuation ` W ` a
fields valuation of the auxiliary constructor reached from ` Z ` , which
` kxtjoin ` joins to ` Z ` 's into Step 4c's binder valuation (for
` kmvcbfc ` ), and ` kresx ` gives the result type the same value at ` W `
and at ` X ` 's valuation (both shift to ` Z ` ).  Writes k103d.msrc."""
import kh
import kvar
import k103b

R70B = [
    ("from k68b import KRECDOM_H, KRECDOM_C, VNIK\n", "from k68b import VNIK\nfrom k103a import KRECDOMP_H, KRECDOMP_C, krecdomp_at\n", 1),
    ("from k69b import GI,", "from k69bv import XTWF, fresh, GI,", 1),
    ("from k69d import KONTO_H, EU\n", "from k69dv import KONTO_H, EU\n", 1),
    ("from k69e import KONTOF\n", "from k69ev import KONTOF\n", 1),
    ('KONTCFA_H = (KONTC_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), AUX(FX)))',
     'KONTCFA_H = (KONTC_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2), XTWF), AUX(FX)))', 1),
    ('P("kontcfa", "v1, ', 'P("kontcfap", "v3, ', 1),
    ('P("kontcfn", "v1, ', 'P("kontcfnp", "v3, ', 1),
    ('kasm.apply(p, c, "konto", KONTO_H,', 'kasm.apply(p, c, "kontop", KONTO_H,', 1),
    ('    fr = dict(pj)\n'
     '    fr.update({"%s e. %s" % (FX, RPJ): tR, "%s e. %s" % (WRQ(FX), D2): wD, VNIt: vn})\n'
     '    KRH = tinst(KRECDOM_H, mR)\n'
     '    miss = kasm.missing(c, KRH, fr)\n'
     '    assert not miss, [m_[:200] for m_ in miss]\n'
     '    kr = kasm.apply(p, c, "krecdom", KRH, tinst(KRECDOM_C, mR), fr)\n',
     '    fr = {"%s e. %s" % (FX, RPJ): tR, VNIt: vn}\n'
     '    kr = krecdomp_at(p, c, pj, FX, tR, WRQ(FX), g(XTWF), fr, fresh(c.H, tstr(KRECDOMP_H), WRQ(FX)))\n', 1),
    ("assert tinst(KRECDOM_C, mR) == ", "assert tinst(KRECDOMP_C, mR) == ", 1),
]

V3PREP = '''    # v3: Z is reached through the parameters; the result type's facts
    sP = g("%s e. _om" % Pp)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ZXP = "Z e. %s" % KXT(CJ, Pp, "S", R0, "U")
    kpf = pj[KPS(CJ, PF)]
    kpp = c.st("mpd", [kpf, c.st("syl", [c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF)),
                                        p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    nPF = c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF)
    bjK = c.st("syl3anc", [cK, nPF, kpf, p.st("kbdex", [], "( ( %s e. KEx /\\\\ %s e. _om /\\\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    JA1 = "( S e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)
    JA2 = "( %s e. KEx /\\\\ %s /\\\\ ( %s e. _om /\\\\ %s e. _om ) )" % (CJ, KPS(CJ, Pp), Pp, fJ)
    j12 = c.st("jca", [c.st("3jca", [sS, r0, sU], JA1), c.st("3jca", [cK, kpp, c.st("jca", [sP, fO], "( %s e. _om /\\\\ %s e. _om )" % (Pp, fJ))], JA2)], "( %s /\\\\ %s )" % (JA1, JA2))
    assert XTC == KXT(CJ, "( %s +o %s )" % (Pp, fJ), "S", R0, "U")
'''

WCJ = '''        JH = "( ( ( %s /\\\\ %s ) /\\\\ ( %s /\\\\ %s e. %s ) ) -> %s e. %s )" % (JA1, JA2, ZXP, W, XTh(fJ, "U"), W, XTC)
        wC = cq.st("syl2anc", [L(j12, "( %s /\\\\ %s )" % (JA1, JA2)), cq.st("jca", [L(pj[ZXP], ZXP), kx], "( %s /\\\\ %s e. %s )" % (ZXP, W, XTh(fJ, "U"))), p.st("kxtjoin", [], JH)],
                   "%s e. %s" % (W, XTC))
'''

KRESXB = '''        AGW = lambda w_: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (W, fJ, w_, qv, fJ, w_)
        wv = [v for v in ("a'", "b'", "d'", "f'", "g'", "h'", "l'", "m'") if v not in set(cq.H.split()) | set(W.split()) | set([qv])][0]
        SHT = lambda u: "A. t e. _om ( %s ` ( %s +o t ) ) = ( Z ` t )" % (u, fJ)

        def agw(cw):
            M = lambda lab, st: up(p, lab, st, [cq.H, cw.H])
            wP = cw.get("%s e. %s" % (wv, Pp))
            wo = cw.st("syl2anc", [wP, M(L(sP, "%s e. _om" % Pp), "%s e. _om" % Pp), p.st("elnn", [], "( ( %s e. %s /\\\\ %s e. _om ) -> %s e. _om )" % (wv, Pp, Pp, wv))], "%s e. _om" % wv)
            sw = rsp_at(p, cw, "t", wv, "_om", lambda t: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (W, fJ, t, t), M(cq.st("simprd", [ws], SHT(W)), SHT(W)), wo)
            sq = rsp_at(p, cw, "t", wv, "_om", lambda t: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (qv, fJ, t, t), M(cq.st("simprd", [qs], SHT(qv)), SHT(qv)), wo)
            return cw.st("eqtr4d", [sw, sq], AGW(wv))
        aw = ral_intro(p, cq, "w", wv, Pp, AGW, agw)
        mX = {"R": W, "Q": qv}
        fx = {"%s e. %s" % (W, D2): wD, "%s e. %s" % (qv, D2): qD, "%s e. KEx" % Bj: L(bjK, "%s e. KEx" % Bj), "%s e. _om" % Pp: L(sP, "%s e. _om" % Pp),
              "%s e. _om" % fJ: L(fO, "%s e. _om" % fJ), SPJ: L(pj[SPJ], SPJ), VNIo: L(vno, VNIo), "A. w e. %s %s" % (Pp, AGW("w")): aw}
        assert tinst(KRESX_H[2], mX) == "A. w e. %s %s" % (Pp, AGW("w"))
        kk = kasm.apply(p, cq, "kresx", tinst(KRESX_H, mX), tinst(KRESX_C, mX), fx)
'''

R70C = [
    ("from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C\n", "from k64b import RB, XTL\nfrom k93a import KXTCNVR2_H as KXTCNVR_H, KXTCNVR2_C as KXTCNVR_C\n", 1),
    ("from k69b import GI,", "from k69bv import XTWF, GI,", 1),
    ("from k69d import KONTO_H\n", "from k69dv import KONTO_H\n", 1),
    ("from k68b import VNP\n", "", 1),
    ("from k70a import KMVCBFC_C, KCODOM_H, KCODOM_C, VNIo\n", "from k70a import KMVCBFC_C, VNIo\nfrom k103c import KRESX_H, KRESX_C\nfrom k42m import SPJ\n", 1),
    ("from k70b import KONTC_CTX,", "from k70bv import KONTC_CTX,", 1),
    ('P("kontyp", "v1: ', 'P("kontypp", "v3: ', 1),
    ([("    vnp = g(VNP)\n")], "    # the owner has no indices\n", ""),
    ([("    # the auxiliary constructor's binders' valuations\n")], "    # the body at every valuation of X 's fields\n", V3PREP),
    ('cd = Ctx(p, (ct.t, "%s e. %s" % (tinst(CVI(FX, PFQ(FX)), mQ), D2)))', 'cd = Ctx(p, (ct.t, ("%s e. %s" % (tinst(CVI(FX, PFQ(FX)), mQ), D2), tinst(XTWF, mQ))))', 1),
    ('ra = kasm.apply(p, ca, "kontcfa",', 'ra = kasm.apply(p, ca, "kontcfap",', 1),
    ('rn = kasm.apply(p, cn, "kontcfn",', 'rn = kasm.apply(p, cn, "kontcfnp",', 1),
    ('return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(KONTOF_C, mQ)))',
     'return p.st("ex", [r], "( %s -> ( ( %s e. %s /\\\\ %s ) -> %s ) )" % (ct.H, tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(XTWF, mQ), tinst(KONTOF_C, mQ)))', 1),
    ('assert BODY(FX) == "( %s e. %s -> %s )" % (tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(KONTOF_C, mQ))',
     'assert BODY(FX) == "( ( %s e. %s /\\\\ %s ) -> %s )" % (tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(XTWF, mQ), tinst(KONTOF_C, mQ))', 1),
    ('kx = kasm.apply(p, cq, "kxtcnvr",', 'kx = kasm.apply(p, cq, "kxtcnvr2",', 1),
    ('        wC = cq.st("eleqtrd", [kx, L(xte, "%s = %s" % (XTh(fJ, "U"), XTC))], "%s e. %s" % (W, XTC))\n', WCJ, 1),
    ([("        fcd = dict((k_, L(v_, k_)) for k_, v_ in pj.items())\n")], "        cx = cq.st(", KRESXB),
]
K70B = kvar.variant("k70b", "k70bv", R70B)
K70C = kvar.variant("k70c", "k70cv", R70C)
del kh.L[:]
assert k103b.K69B.XTWF == K70B.XTWF


if __name__ == "__main__":
    K70B.gen_kontcfa()
    K70B.gen_kontcfn()
    K70C.gen_kontyp()
    open("k103d.msrc", "w").write("\n".join(kh.L) + "\n")
