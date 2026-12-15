#!/usr/bin/env python3
"""v3 (k103, second part): ` KTo ` onto with the block's parameters
(k69b-k69e without ` VNP ` ).  The generators are k69's, loaded as variants
(kvar.py) with these changes: the context drops ` VNP ` ; an auxiliary
field's step (kontofap) uses ` krecdomp ` at the converted earlier values
rebased onto ` Z ` , which the per-field hypothesis now gives as a fields
valuation reached from ` Z ` (` kxtcnvr2 ` , k93a, in konto1p); the
constructor's tree is ` kontreep ` 's.  kontoqap, kontofnp, kontogp,
konto2p and kontop are k69's proofs in the context without ` VNP ` .
Writes k103b.msrc."""
import kh
import kvar

R69B = [
    ("from k68b import KRECDOM_H, KRECDOM_C, VNP, VNIK\n", "from k68b import VNIK\nfrom k103a import KRECDOMP_H, KRECDOMP_C, krecdomp_at\n", 1),
    ("KONTOF_CTX = (KTOIN_H, ((MINJ, VNI, VNP), nest(NL)),", "KONTOF_CTX = (KTOIN_H, ((MINJ, VNI), nest(NL)),", 1),
    ('KONTOFA_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), AUX(FX)))',
     'XTWF = "%s e. %s" % (WRQ(FX), XTL(BJ, FX, "S", "Z", "U"))\n'
     'KONTOFA_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2), XTWF), AUX(FX)))', 1),
    ('"kontoqa"', '"kontoqap"', 3),
    ('P("kontoqap", "v1, ', 'P("kontoqap", "v3, ', 1),
    ('P("kontofa", "v1, ', 'P("kontofap", "v3, ', 1),
    ('P("kontofn", "v1, ', 'P("kontofnp", "v3, ', 1),
    ('P("kontog", "v1, ', 'P("kontogp", "v3, ', 1),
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
R69C = [
    ("from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C\n", "from k64b import RB, XTL\nfrom k93a import KXTCNVR2_H as KXTCNVR_H, KXTCNVR2_C as KXTCNVR_C\n", 1),
    ("from k68c import EXTRA, KONT_H, KONT_C\n", "from k68cv import EXTRA, KONT_H, KONT_C\n", 1),
    ("from k69b import (KONTOF_CTX,", "from k69bv import (XTWF, KONTOF_CTX,", 1),
    ('P("konto1", "v1: ', 'P("konto1p", "v3: ', 1),
    ('assert BODY(FX) == "( %s e. %s -> %s )" % (CVI(FX, PFQ(FX)), D2, KONTOF_C)',
     'assert BODY(FX) == "( ( %s e. %s /\\\\ %s ) -> %s )" % (CVI(FX, PFQ(FX)), D2, XTWF, KONTOF_C)', 1),
    ('cd = Ctx(p, (ct.t, "%s e. %s" % (CVI(FX, PFQ(FX)), D2)))', 'cd = Ctx(p, (ct.t, ("%s e. %s" % (CVI(FX, PFQ(FX)), D2), XTWF)))', 1),
    ('return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, KONTOF_C))',
     'return p.st("ex", [r], "( %s -> ( ( %s e. %s /\\\\ %s ) -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, XTWF, KONTOF_C))', 1),
    ('"kontofa"', '"kontofap"', 1),
    ('"kontofn"', '"kontofnp"', 1),
    ('"kontog"', '"kontogp"', 1),
    ('"kontree"', '"kontreep"', 1),
    ('"kxtcnvr"', '"kxtcnvr2"', 1),
]
R69D = [
    ("from k68b import VNP\n", "", 1),
    ("KONTO_H = (KTOIN_H, ((MINJ, MSURJ), (VNI, VNP)),", "KONTO_H = (KTOIN_H, ((MINJ, MSURJ), VNI),", 1),
    ("from k69b import PRE, IHQ, KONTOF_CTX\n", "from k69bv import PRE, IHQ, KONTOF_CTX\n", 1),
    ("from k69c import KONTO1_H, KONTO1_C\n", "from k69cv import KONTO1_H, KONTO1_C\n", 1),
    ('P("konto2", "v1, ', 'P("konto2p", "v3, ', 1),
    ('"konto1"', '"konto1p"', 1),
]
R69E = [
    ("from k69d import", "from k69dv import", 1),
    ('P("konto", "v1: ', 'P("kontop", "v3: ', 1),
    ('"konto2"', '"konto2p"', 1),
]
K69B = kvar.variant("k69b", "k69bv", R69B)
K69C = kvar.variant("k69c", "k69cv", R69C)
K69D = kvar.variant("k69d", "k69dv", R69D)
K69E = kvar.variant("k69e", "k69ev", R69E)
del kh.L[:]


if __name__ == "__main__":
    K69B.gen_kontoqa()
    K69B.gen_kontofa()
    K69B.gen_kontofn()
    K69B.gen_kontog()
    K69C.gen_konto1()
    K69D.gen_konto2()
    K69E.gen_konto()
    open("k103b.msrc", "w").write("\n".join(kh.L) + "\n")
