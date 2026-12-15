#!/usr/bin/env python3
"""v2 (k102, first part): a structure declaration records its block among
the Step 4a blocks, so that a structure (as Lean's ` Array ` ) can be the
container of a nested occurrence.  krec4a0: k88b's krec4a without the
recursor's value (the structure's model, ` kmodsg ` , gives the former and
the constructor their canonical values and agrees with the old model, but
says nothing of the recursor); krecdss: the record of a block holds for any
larger set of declared names; kyhsr: an environment in the invariant ` YH `
with its records, extended by a structure declaration that passes Lean's
checks (with its projections and entries), is in the invariant with the
structure's block added to the record of Step 4a blocks (the block's
record at the extension by the type former, constructor and recursor,
moved to the names of the extension with the projections).  ` KEnvH ` 's
clause for it and ` kenvhaddsr ` are in k91d.  Writes k102a.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst, tsub, leaves
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k19a import PM
from k44m import conj_split
import k20c as K20
import k21c as K21C
import k57t
import k57u
import k57v
import k58
import k88b
from k88a import RECd, REC, BODY, BODYt, CNA, Id, cd, CSd, KRECUN_H, KRECUN_C
from k88d import first_s, der_s, BXU, DQB, bx4a, RESTS
from k91c import gen_step_h
del kh.L[:]

# ------------------------------------------------------------------ krec4a0
KREC4A0_H = (K21C.KINDXA_H, ("u e. %s" % D3, (k88b.AGT, (k88b.UIV, k88b.UCV))))
assert k88b.KREC4A_H == (K21C.KINDXA_H, ("u e. %s" % D3, (k88b.AGT, (k88b.UIV, k88b.UCV), k88b.UR)))
KREC4A0_C = k88b.KREC4A_C
DEX4A = "dom ( 1st ` %s )" % K20.EXT
assert KREC4A0_C == RECd(DEX4A, "D", "u")


def gen_krec4a0():
    k88b.gen_krec4a("krec4a0", KREC4A0_H, "A model of the extension by an inductive declaration that passes Lean's checks, agreeing with the given model on the old names and giving the former and the constructors their canonical values, gives the declaration's block its record in the extended environment.")


# ------------------------------------------------------------------ krecdss
KRECDSS_H = ("Y C_ Z", RECd("Y", "W", "T"))
KRECDSS_C = RECd("Z", "W", "T")


def gen_krecdss():
    p = P("krecdss", "The record of a block holds for any larger set of declared names.")
    c = Ctx(p, KRECDSS_H)
    g = c.get
    used = set(c.H.split()) | set(KRECDSS_C.split())
    YV, JV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][:2]
    BY = lambda y: BODY("Y", "W", "T", y)
    BZ = lambda y: BODY("Z", "W", "T", y)
    cb = p.st("cbvrexvw", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BY("y0"), BY(YV)))], "( %s <-> E. %s e. %s %s )" % (RECd("Y", "W", "T"), YV, PM, BY(YV)))
    ex = c.st("sylib", [g(RECd("Y", "W", "T")), cb], "E. %s e. %s %s" % (YV, PM, BY(YV)))
    c3 = Ctx(p, (c.t, "%s e. %s" % (YV, PM)))
    c4 = Ctx(p, (c3.t, BODYt("Y", "W", "T", YV)))
    f = {x: c4.get(x) for x in leaves(BODYt("Y", "W", "T", YV))}
    yP = up(p, c3.get("%s e. %s" % (YV, PM)), "%s e. %s" % (YV, PM), [c3.H, c4.H])
    zz = up(p, g("Y C_ Z"), "Y C_ Z", [c.H, c3.H, c4.H])
    yZ = c4.st("sstrd", [f["%s C_ Y" % YV], zz], "%s C_ Z" % YV)
    iZ = c4.st("sseldd", [zz, f["%s e. Y" % Id("W")]], "%s e. Z" % Id("W"))
    MD = "dom %s" % CSd("W")

    def pcz(c5):
        jD = c5.get("%s e. %s" % (JV, MD))
        cy = rsp_at(p, c5, "d1", JV, MD, lambda j: "%s e. Y" % cd("W", j), up(p, f[CNA("W", "Y")], CNA("W", "Y"), [c4.H, c5.H]), jD)
        return c5.st("sseldd", [up(p, zz, "Y C_ Z", [c4.H, c5.H]), cy], "%s e. Z" % cd("W", JV))
    cnz = ral_intro(p, c4, "d1", JV, MD, lambda j: "%s e. Z" % cd("W", j), pcz)
    fz = {"%s C_ Z" % YV: yZ, "%s e. Z" % Id("W"): iZ, CNA("W", "Z"): cnz}
    for x in leaves(BODYt("Z", "W", "T", YV)):
        if x not in fz:
            fz[x] = f[x]
    bz = kasm.build(p, c4, BODYt("Z", "W", "T", YV), fz)
    ez = c4.st("syl2anc", [yP, bz, p.st("rspcev", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BZ("y0"), BZ(YV)))],
                                                 "( ( %s e. %s /\\ %s ) -> %s )" % (YV, PM, BZ(YV), KRECDSS_C))], KRECDSS_C)
    im = p.st("ex", [ez], "( %s -> ( %s -> %s ) )" % (c3.H, BY(YV), KRECDSS_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, YV, PM, BY(YV), KRECDSS_C))
    c.st("mpd", [ex, rl], KRECDSS_C)
    p.done()


# ------------------------------------------------------------------ kyhsr
EXT, EXTS = K20.EXT, k57t.EXTS
KGS = ("kmodsg", k57u.KMODS_H, k57u.KMODSG, "t")
SB = {"T": "g1", "u": "h1"}
QHS = conj_split(tsub(tsub(KGS[2], {"T": "g1"})[len("E. t e. %s " % D3):], {"t": "h1"}))[1]
_q = conj_split(QHS)
assert _q == [tinst(k88b.AGT, SB), tinst(k88b.UIV, SB), tinst(k88b.UCV, SB)], _q
for _l in leaves(KREC4A0_H):
    assert "h1" not in _l.split() and "g1" not in _l.split(), _l[:200]
for _l in leaves(K21C.KINDXA_H):
    assert _l in leaves(k57u.KMODS_H), _l[:200]


def rec4a_s(p, cm, fetch, mf, rh, rq, DEX):
    """( cm.H -> REC ( DEX , ( B u. { D } ) , h1 ) ) : krec4a0 gives the structure's block its record at the names of 4a's extension ,
    krecdss moves it to the names of the structure's extension , krecun adds it ; the Step 4b record unchanged"""
    assert DEX == "dom ( 1st ` %s )" % EXTS
    q3 = _q
    ql = mf[QHS]
    fk = {"g1 KMod E": mf["g1 KMod E"], "h1 e. %s" % D3: mf["h1 e. %s" % D3],
          q3[0]: cm.st("simp1d", [ql], q3[0]), q3[1]: cm.st("simp2d", [ql], q3[1]), q3[2]: cm.st("simp3d", [ql], q3[2])}
    H4 = tinst(KREC4A0_H, SB)
    for l in leaves(H4):
        if l not in fk:
            fk[l] = fetch(l)
    nb = kasm.apply(p, cm, "krec4a0", H4, tsub(KREC4A0_C, SB), fk)
    a1V, b1V, o1, o2 = k57v.exts_sets(p)
    A1S = k57v.A1S
    e1 = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` %s ) C_ %s" % (EXT, A1S)), o1], "( 1st ` %s ) C_ ( 1st ` %s )" % (EXT, EXTS))
    dd = p.st("ax-mp", [e1, p.st("dmss", [], "( ( 1st ` %s ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXT, EXTS, DEX4A, DEX))], "%s C_ %s" % (DEX4A, DEX))
    sd = {"Y": DEX4A, "Z": DEX, "W": "D", "T": "h1"}
    nb2 = kasm.apply(p, cm, "krecdss", tinst(KRECDSS_H, sd), tsub(KRECDSS_C, sd), {"%s C_ %s" % (DEX4A, DEX): cm.st("a1i", [dd], "%s C_ %s" % (DEX4A, DEX)), tsub(RECd("Y", "W", "T"), sd): nb})
    su = {"Y": DEX, "T": "h1", "W": "D"}
    fu = {tsub(REC("Y", "B", "T"), su): rh, "D e. _V": fetch("D e. _V"), tsub(RECd("Y", "W", "T"), su): nb2}
    return kasm.apply(p, cm, "krecun", tinst(KRECUN_H, su), tsub(KRECUN_C, su), fu), rq


def gen_kyhsr():
    gen_step_h("kyhsr", "v2: an environment in the invariant with its records, extended by a structure declaration that passes Lean's checks, with its projections and entries, is in the invariant with the structure's block added to the record of Step 4a blocks.",
               RESTS, EXTS, ("kenvfstep", k58.KSTEPS_H), der_s, KGS, Bx=BXU, extra=[DQB], record=rec4a_s, bx_fn=bx4a, first_fn=first_s)


if __name__ == "__main__":
    gen_krec4a0()
    gen_krecdss()
    gen_kyhsr()
    open("k102a.msrc", "w").write("\n".join(kh.L) + "\n")
