#!/usr/bin/env python3
"""v3 (k107, thirteenth part): ` KTw ` onto with the block's parameters,
third part (k93h, k93i, k93k, k93l without ` VNP ` ).  kfldkicp, kontob2p,
konto2wp, kontwp: k93's proofs in the context without ` VNP ` , with the
v3 lemmas of k107k-k107l; ` konihw ` does not mention ` VNP ` and is used
as it is.  kontwp: every value of the template of an auxiliary former at
the parameters' valuation ` Z ` is ` KTw ` of a coherent tree of the
former.  Writes k107m.msrc."""
import kh
import kvar
import k107l

assert (k107l.K93F.__name__, k107l.K92O.__name__, k107l.K93E.__name__) == ("k93fv", "k92ov", "k93ev")
R93H = [
    ("from k68b import VNP\n", "", 1),
    ("from k93b import NLW,", "from k93bv import NLW,", 1),
    ("((MINJ, VNI, VNP), nest(NLW))", "((MINJ, VNI), nest(NLW))", 1),
    ('P("kfldkic", "v2: ', 'P("kfldkicp", "v3: ', 1),
]
R93I = [
    ("from k68b import VNP\n", "", 1),
    ("((MINJ, VNI, VNP), nest(NLW))", "((MINJ, VNI), nest(NLW))", 1),
    ("from k92o import EXTRA\n", "from k92ov import EXTRA\n", 1),
    ("from k93b import NLW,", "from k93bv import NLW,", 1),
    ("from k93f import", "from k93fv import", 1),
    ("from k93h import", "from k93hv import", 1),
    ('P("kontob2", "v2: ', 'P("kontob2p", "v3: ', 1),
    ('"kfldkic"', '"kfldkicp"', 1),
    ('"kontob1"', '"kontob1p"', 1),
]
R93K = [
    ("from k68b import VNP\n", "", 1),
    ("KONTOW_H = (KTWIN_H, ((MINJ, MSURJ), (VNI, VNP)),", "KONTOW_H = (KTWIN_H, ((MINJ, MSURJ), VNI),", 1),
    ("from k93b import PRE,", "from k93bv import PRE,", 1),
    ("from k93e import", "from k93ev import", 1),
    ("from k93i import KONTOB2_H", "from k93iv import KONTOB2_H", 1),
    ("from k93i import LBE", "from k93iv import LBE", 1),
    ('P("konto2w", "v2, ', 'P("konto2wp", "v3, ', 1),
    ('"konto1a"', '"konto1ap"', 1),
    ('"kontob2"', '"kontob2p"', 1),
]
R93L = [
    ("from k93b import PRE", "from k93bv import PRE", 1),
    ("from k93k import", "from k93kv import", 1),
    ('P("kontw", "v2: ', 'P("kontwp", "v3: ', 1),
    ('"konto2w"', '"konto2wp"', 1),
]
K93H = kvar.variant("k93h", "k93hv", R93H)
K93I = kvar.variant("k93i", "k93iv", R93I)
K93K = kvar.variant("k93k", "k93kv", R93K)
K93L = kvar.variant("k93l", "k93lv", R93L)
del kh.L[:]


if __name__ == "__main__":
    K93H.gen_kfldkic()
    K93I.gen_kontob2()
    K93K.gen_konto2w()
    K93L.gen_kontw()
    open("k107m.msrc", "w").write("\n".join(kh.L) + "\n")
