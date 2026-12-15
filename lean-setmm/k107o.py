#!/usr/bin/env python3
"""v3 copy of k97g (k107, fifteenth part): the model facts F1 at Step 4c's
model ` U ` of the auxiliary block with parameters, at a valuation ` Z `
reached through the formers' parameter binders ( ` ZXA ` ) in ` kontwp ` 's
context.  An auxiliary former's value at ` U ` applied to ` Z ` is its set of
coherent trees at ` Z ` (kaxup, k107n), so ` ktwin ` gives khm1wp ( ` KTw `
maps it into the template's value at ` Z ` ), ` ktwinj ` uniqueness, and
with ` L' ` the preimage map ` kontwp ` gives khjwp (every template value in
` LW ` is ` KTw ` of its preimage) and khjiwp (the preimage of ` KTw ` of a
tree is the tree).  k97g loaded as a variant with ` AX ` the former's value
applied to ` Z ` (k105b) and ` kaxup ` in place of ` kaxu ` with ` Z = R0 ` .
Writes k107o.msrc."""
import kh
import kvar
import k107m

assert k107m.K93K.__name__ == "k93kv"
R97G = [
    ("from k95a import AX\n", "from k105b import AX, AXA\n", 1),
    ("from k93k import KONTOW_H as KONTO_H, KONTOW_C as KONTO_C\n", "from k93kv import KONTOW_H as KONTO_H, KONTOW_C as KONTO_C\n", 1),
    ("from k80f import KAXU_H, KAXU_C, REC0R\n", "from k107n import KAXUP_H, KAXUP_C, ZXE\n", 1),
    ("import k97f\n", "import k107j as k97f\n", 1),
    ("set(k97f.KRMIORST_C.split()) | set(tstr(KAXU_H).split())", "set(k97f.KRMH_C.split()) | set(tstr(KAXUP_H).split())", 1),
    ('KF1_H = (KONTO_H, "Z = %s" % R0)', 'ZXA = "A. e e. dom ( 1st ` D ) %s" % tinst(ZXE, {"E": "e"})\nKF1_H = (KONTO_H, ("%s e. _om" % Pp, ZXA))', 1),
    ('AXUb = lambda e: "( ( U ` %s ) ` S ) = %s" % (Ie(e), REC0Z(e))', 'AXUb = lambda e: "%s = %s" % (AXA("U", e), REC0Z(e))', 1),
    ('        self.zr = g("Z = %s" % R0)\n', '', 1),
    (['        facts = {"%s e. KEx" % Ae(x): '], '    def in_ax(self, cc, chain, x, xD, w, wAX):\n',
     '        KPN = "A. k e. ( %s +o %s ) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % (Pp, Qe(x), Ae(x))\n'
     '        zx = rsp_at(p, cc, "e", x, "dom ( 1st ` D )", lambda e: tinst(ZXE, {"E": e}), g(ZXA), xD)\n'
     '        facts = {"%s e. KEx" % Ae(x): cc.st("simp1d", [al], "%s e. KEx" % Ae(x)), "%s e. _om" % Qe(x): cc.st("simp2d", [al], "%s e. _om" % Qe(x)),\n'
     '                 KPN: cc.st("simp3d", [al], KPN), tinst(ZXE, {"E": x}): zx, UIVb(x): ui, VNIb(x): vq, "%s e. dom ( 1st ` D )" % x: xD}\n'
     '        return kasm.apply(p, cc, "kaxup", tinst(KAXUP_H, {"E": x}), tinst(KAXUP_C, {"E": x}), facts)\n\n'),
    ('        wU = cc.st("elin1d", [wAX], "%s e. ( ( U ` %s ) ` S )" % (w, Ie(x)))', '        wU = cc.st("elin1d", [wAX], "%s e. %s" % (w, AXA("U", x)))', 1),
    ('        wU = cc.st("eleqtrrd", [wR, self.axu(cc, chain, x, xD)], "%s e. ( ( U ` %s ) ` S )" % (w, Ie(x)))', '        wU = cc.st("eleqtrrd", [wR, self.axu(cc, chain, x, xD)], "%s e. %s" % (w, AXA("U", x)))', 1),
    ('"kaxuallw"', '"kaxuallwp"', 2),
    ('P("kaxuallwp", "v2: ` kaxu ` for every former, in ` kontw ` \'s context with ` Z = R0 ` .")',
     'P("kaxuallwp", "v3: ` kaxup ` for every former, in ` kontwp ` \'s context with ` Z ` reached through the formers\' parameter binders.")', 1),
    ('P("khm1w", "v2: ', 'P("khm1wp", "v3: ', 1),
    ('P("khjw", "v2: ', 'P("khjwp", "v3: ', 1),
    ('P("khjiw", "v2: ', 'P("khjiwp", "v3: ', 1),
    ('"kontw"', '"kontwp"', 1),
]
K97G = kvar.variant("k97g", "k97gv", R97G)
del kh.L[:]


if __name__ == "__main__":
    K97G.gen_kaxuallw()
    K97G.gen_khm1w()
    K97G.gen_khjw()
    K97G.gen_khjiw()
    open("k107o.msrc", "w").write("\n".join(kh.L) + "\n")
