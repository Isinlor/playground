#!/usr/bin/env python3
"""v3 (k107, twelfth part): ` KTw ` onto with the block's parameters, second
part (k93d, k92o, k93e, k93f without ` VNP ` ).  kontreeap, kontreebp: the
constructor trees of k93d and k92o at a fields valuation ` H ` reached from
the parameters' valuation ` Z ` : the fields valuation joined to the
parameters' is Step 4c's binder valuation ( ` kxtjoin ` , as k103a's
` kontreep ` ) where v2 used ` Z = R0 ` .  konto1ap, kontob1p: k93e's and
k93f's proofs with ` kontowp ` (k107k) and these trees.  Writes
k107l.msrc."""
import kh
import kvar
import k107k
from k103a import V3JOIN

assert (k107k.K93B.__name__, k107k.K93C.__name__) == ("k93bv", "k93cv")
V3JOINH = V3JOIN.replace('B3 = "B e. %s"', 'B3 = "H e. %s"')
assert V3JOINH.count('B3 = "H e. %s"') == 1


def tree_reps(name, desc_old, desc_new, kont_old, kont_new):
    return [
        ("from k13b import D1, D2, D3, up, trep, rw, eq_sub\n", "from k13b import D1, D2, D3, KPS, up, trep, rw, eq_sub\n", 1),
        ("from k42c import CJ, fJ, BJ, Pp, Mm\n", "from k42c import CJ, fJ, BJ, Pp, Mm, PF as PFJ\n", 1),
        (kont_old, kont_new, 1),
        ('P("%s", "%s' % (name, desc_old), 'P("%sp", "%s' % (name, desc_new), 1),
        ('    vnp, nOJ, bX, npr = g(VNP), g("-. %s e. N" % Os("J")), g(XTB), g("-. %s" % PRs)\n', '    nOJ, bX, npr = g("-. %s e. N" % Os("J")), g(XTB), g("-. %s" % PRs)\n', 1),
        ('        if l in need or l == "Z e. %s" % KXT(CJ, Pp, "S", R0, "U"):\n', '        if l in need or l == "Z e. %s" % KXT(CJ, Pp, "S", R0, "U") or l == KPS(CJ, PFJ):\n', 1),
        ([("    # no parameters: Z is the base, BJ is CJ, and the binders are the fields\n")], '    assert B3 == "H e. %s" % XTC, B3[:300]\n', V3JOINH),
    ]


R93D = tree_reps("kontreea", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose",
                 "v3: at a fields valuation of an auxiliary constructor reached from the parameters' valuation ` Z ` whose",
                 'KONTA_H = (KTWIN_H, nest(EXTRA), (VNP, ("-. %s e. N" % Os("J"), "-. %s e. K" % Os("J")), XTB))',
                 'KONTA_H = (KTWIN_H, nest(EXTRA), (("-. %s e. N" % Os("J"), "-. %s e. K" % Os("J")), XTB))')
R92O = tree_reps("kontreeb", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose",
                 "v3: at a fields valuation of an auxiliary constructor reached from the parameters' valuation ` Z ` whose",
                 'KONT_H = (KTWIN_H, nest(EXTRA), (VNP, ("-. %s e. N" % Os("J"), "%s e. K" % Os("J")), XTB))',
                 'KONT_H = (KTWIN_H, nest(EXTRA), (("-. %s e. N" % Os("J"), "%s e. K" % Os("J")), XTB))')
R93E = [
    ("from k93b import KONTOF_CTX\n", "from k93bv import KONTOF_CTX\n", 1),
    ("from k93c import KONTOW_H,", "from k93cv import KONTOW_H,", 1),
    ("from k93d import EXTRA,", "from k93dv import EXTRA,", 1),
    ('P("konto1a", "v2: ', 'P("konto1ap", "v3: ', 1),
    ('"kontow"', '"kontowp"', 1),
    ('"kontreea"', '"kontreeap"', 1),
]
R93F = [
    ("from k93b import KONTOF_CTX\n", "from k93bv import KONTOF_CTX\n", 1),
    ("from k93c import KONTOW_H,", "from k93cv import KONTOW_H,", 1),
    ("from k92o import EXTRA,", "from k92ov import EXTRA,", 1),
    ('P("kontob1", "v2: ', 'P("kontob1p", "v3: ', 1),
    ('"kontow"', '"kontowp"', 1),
    ('"kontreeb"', '"kontreebp"', 1),
]
K93D = kvar.variant("k93d", "k93dv", R93D)
K92O = kvar.variant("k92o", "k92ov", R92O)
K93E = kvar.variant("k93e", "k93ev", R93E)
K93F = kvar.variant("k93f", "k93fv", R93F)
del kh.L[:]


if __name__ == "__main__":
    K93D.gen_kontreea()
    K92O.gen_kontreeb()
    K93E.gen_konto1a()
    K93F.gen_kontob1()
    open("k107l.msrc", "w").write("\n".join(kh.L) + "\n")
