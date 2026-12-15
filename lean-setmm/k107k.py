#!/usr/bin/env python3
"""v3 (k107, eleventh part): ` KTw ` onto with the block's parameters, first
part (k93b-k93c without ` VNP ` ).  The generators are k93's, loaded as
variants (kvar.py) with k103b's changes for ` KTo ` : the context drops
` VNP ` ; an auxiliary field's step (kontofawp) uses ` krecdomp ` at the
converted earlier values rebased onto ` Z ` , which the per-field
hypothesis now gives as a fields valuation reached from ` Z `
( ` kxtcnvr2 ` , in kontowp).  kontoqawp, kontofnwp, kontogwp and kontowp
are k93's proofs in the context without ` VNP ` .  Writes k107k.msrc."""
import kh
import kvar

R93B = [
    ("from k68b import KRECDOM_H, KRECDOM_C, VNP, VNIK\n", "from k68b import VNIK\nfrom k103a import KRECDOMP_H, KRECDOMP_C, krecdomp_at\n", 1),
    ("KONTOF_CTX = (KTWIN_H, ((MINJ, VNI, VNP), nest(NLW)),", "KONTOF_CTX = (KTWIN_H, ((MINJ, VNI), nest(NLW)),", 1),
    ('KONTOFA_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), AUX(FX)))',
     'XTWF = "%s e. %s" % (WRQ(FX), XTL(BJ, FX, "S", "Z", "U"))\n'
     'KONTOFA_H = (KONTOF_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2), XTWF), AUX(FX)))', 1),
    ('_H0 = set(tstr(KTWIN_H).split()) | set(" ".join(NLW + [MINJ, VNI, VNP]).split())', '_H0 = set(tstr(KTWIN_H).split()) | set(" ".join(NLW + [MINJ, VNI]).split())', 1),
    ('"kontoqaw"', '"kontoqawp"', 3),
    ('P("kontoqawp", "v2, ', 'P("kontoqawp", "v3, ', 1),
    ('P("kontofaw", "v2, ', 'P("kontofawp", "v3, ', 1),
    ('P("kontofnw", "v2, ', 'P("kontofnwp", "v3, ', 1),
    ('P("kontogw", "v2, ', 'P("kontogwp", "v3, ', 1),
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
R93C = [
    ("from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C\n", "from k64b import RB, XTL\nfrom k93a import KXTCNVR2_H as KXTCNVR_H, KXTCNVR2_C as KXTCNVR_C\n", 1),
    ("from k93b import KONTOF_CTX,", "from k93bv import XTWF, KONTOF_CTX,", 1),
    ('P("kontow", "v2, ', 'P("kontowp", "v3, ', 1),
    ('assert BODY(FX) == "( %s e. %s -> %s )" % (CVI(FX, PFQ(FX)), D2, KONTOF_C)',
     'assert BODY(FX) == "( ( %s e. %s /\\\\ %s ) -> %s )" % (CVI(FX, PFQ(FX)), D2, XTWF, KONTOF_C)', 1),
    ('cd = Ctx(p, (ct.t, "%s e. %s" % (CVI(FX, PFQ(FX)), D2)))', 'cd = Ctx(p, (ct.t, ("%s e. %s" % (CVI(FX, PFQ(FX)), D2), XTWF)))', 1),
    ('return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, KONTOF_C))',
     'return p.st("ex", [r], "( %s -> ( ( %s e. %s /\\\\ %s ) -> %s ) )" % (ct.H, CVI(FX, PFQ(FX)), D2, XTWF, KONTOF_C))', 1),
    ('"kontofaw"', '"kontofawp"', 1),
    ('"kontofnw"', '"kontofnwp"', 1),
    ('"kontogw"', '"kontogwp"', 1),
    ('"kxtcnvr"', '"kxtcnvr2"', 1),
]
K93B = kvar.variant("k93b", "k93bv", R93B)
K93C = kvar.variant("k93c", "k93cv", R93C)
del kh.L[:]


if __name__ == "__main__":
    K93B.gen_kontoqaw()
    K93B.gen_kontofaw()
    K93B.gen_kontofnw()
    K93B.gen_kontogw()
    K93C.gen_kontow()
    open("k107k.msrc", "w").write("\n".join(kh.L) + "\n")
