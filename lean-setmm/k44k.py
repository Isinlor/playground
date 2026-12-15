#!/usr/bin/env python3
"""Step 4c, M5 (k44, eleventh part): ` kmhhg ` (k30l's ` khhg ` for a
mutual block): for a valuation ` Z ` reached through the binders of the
recursor type of a mutual block whose entries past the indices and the major
premise are those of a valuation ` V ` reached through the first
` ( P + n ) + M ` binders, the minor premises', the motives' and the
parameters' part ` HH ( Z ) ` of ` Z ` is ` V ` (both continue with the
tail ` R0 ` ).  The minor premise map is called ` G ` in ` RTGm ` , so the
valuation is called ` V ` .  Writes k44k.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at
from k15b import R0
from k41h import Pp, NF, Mm
from k41e import Qq
from k41f import RTGm, NRm
from k16c import XTl
from k16d import xtshr_g, kps_le_n, fvmpt_at, elnn_l
import k43a
from karith import Arith

RTG2 = RTGm
NR = NRm
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
HHz = k43a.HH.replace("z'", "Z")
X1z = k43a.X1.replace("z'", "Z")


ZG = "A. v e. %s ( Z ` ( suc %s +o v ) ) = ( V ` v )" % (SPM, Qq)


KHHG_H = ((("s e. %s" % D1, "U e. %s" % D3), (("%s e. _om" % Pp, "%s e. _om" % Qq), ("%s e. _om" % Mm, "%s e. _om" % NF))), ("%s e. KEx" % RTG2, KPS(RTG2, NR)),
          ("Z e. %s" % XTl(RTG2, NR, R0, "s", "U"), "V e. %s" % XTl(RTG2, SPM, R0, "s", "U"), ZG))


KHHG_C = "%s = V" % HHz


def gen_kmhhg():
    p = P("kmhhg", "A valuation reached through the recursor type's binders whose entries past the indices and the major premise are those of a valuation "
          "reached through the parameters, the motive and the minor premises has that valuation as its part past the indices and the major premise.")
    c = Ctx(p, KHHG_H)
    g = c.get
    sS, sU, sP, sQ, sM, sN, rK, kpR, zX, gX, zg = [g(x) for x in leaves_of(KHHG_H)]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    A0 = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN})
    nrO, spmO = A0.mem(NR), A0.mem(SPM)
    kpS = kps_le_n(p, c, RTG2, SPM, NR, None, None, A0.le(SPM, NR), kpR)
    zsh = xtshr_g(p, c, RTG2, rK, NR, nrO, kpR, R0, r0, "Z", zX, "s", sS, "U", sU)
    gsh = xtshr_g(p, c, RTG2, rK, SPM, spmO, kpS, R0, r0, "V", gX, "s", sS, "U", sU)
    zT = "A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v )" % (NR, R0)
    gT = "A. v e. _om ( V ` ( %s +o v ) ) = ( %s ` v )" % (SPM, R0)
    zt, gt = c.st("simprd", [zsh], zT), c.st("simprd", [gsh], gT)
    gD = c.st("simpld", [gsh], "V e. %s" % D2)
    cv = Ctx(p, (c.t, "t' e. _om"))
    ch = [c.H, cv.H]
    L = lambda lab, s_: up(p, lab, s_, ch)
    tO = cv.get("t' e. _om")
    A = Arith(p, cv, {Pp: L(sP, "%s e. _om" % Pp), Qq: L(sQ, "%s e. _om" % Qq), Mm: L(sM, "%s e. _om" % Mm), NF: L(sN, "%s e. _om" % NF), "t'": tO})
    QT = "( %s +o t' )" % Qq
    f1 = fvmpt_at(p, cv, "u'", X1z, lambda u: "( Z ` ( 1o +o %s ) )" % u, QT, A.mem(QT), p.st("fvex", [], "( Z ` ( 1o +o %s ) ) e. _V" % QT))
    f2 = cv.st("fveq2d", [A.eq("( 1o +o %s )" % QT, "( suc %s +o t' )" % Qq)], "( Z ` ( 1o +o %s ) ) = ( Z ` ( suc %s +o t' ) )" % (QT, Qq))
    zv = cv.st("eqtrd", [f1, f2], "( %s ` %s ) = ( Z ` ( suc %s +o t' ) )" % (X1z, QT, Qq))
    GOAL = "( %s ` %s ) = ( V ` t' )" % (X1z, QT)
    # t' e. SPM
    c1 = Ctx(p, (cv.t, "t' e. %s" % SPM))
    a1 = rsp_at(p, c1, "v", "t'", SPM, lambda v: "( Z ` ( suc %s +o %s ) ) = ( V ` %s )" % (Qq, v, v), up(p, zg, ZG, [c.H, cv.H, c1.H]), c1.get("t' e. %s" % SPM))
    g1 = c1.st("eqtrd", [up(p, zv, "( %s ` %s ) = ( Z ` ( suc %s +o t' ) )" % (X1z, QT, Qq), [cv.H, c1.H]), a1], GOAL)
    # -. t' e. SPM : t' = SPM + u
    c2 = Ctx(p, (cv.t, "-. t' e. %s" % SPM))
    ch2 = [c.H, cv.H, c2.H]
    spm2, t2 = up(p, spmO, "%s e. _om" % SPM, ch2), up(p, tO, "t' e. _om", [cv.H, c2.H])
    ss = c2.st("mpbird", [c2.get("-. t' e. %s" % SPM), c2.st("syl2anc", [c2.st("syl", [spm2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (SPM, SPM))], "%s e. On" % SPM),
                                                                     c2.st("syl", [t2, p.st("nnon", [], "( t' e. _om -> t' e. On )")], "t' e. On"),
                                                                     p.st("ontri1", [], "( ( %s e. On /\\ t' e. On ) -> ( %s C_ t' <-> -. t' e. %s ) )" % (SPM, SPM, SPM))],
                                                     "( %s C_ t' <-> -. t' e. %s )" % (SPM, SPM))], "%s C_ t'" % SPM)
    EX = "E. u e. _om ( %s +o u ) = t'" % SPM
    ex = c2.st("mpbid", [ss, c2.st("syl2anc", [spm2, t2, p.st("nnawordex", [], "( ( %s e. _om /\\ t' e. _om ) -> ( %s C_ t' <-> %s ) )" % (SPM, SPM, EX))], "( %s C_ t' <-> %s )" % (SPM, EX))], EX)
    c3 = Ctx(p, (((cv.t, "-. t' e. %s" % SPM), "u e. _om"), "( %s +o u ) = t'" % SPM))
    ch3 = [c.H, cv.H, c2.H, c3.H]
    uO, ue = c3.get("u e. _om"), c3.get("( %s +o u ) = t'" % SPM)
    A3 = Arith(p, c3, {Pp: up(p, sP, "%s e. _om" % Pp, [c.H, c3.H]), Qq: up(p, sQ, "%s e. _om" % Qq, [c.H, c3.H]), Mm: up(p, sM, "%s e. _om" % Mm, [c.H, c3.H]), NF: up(p, sN, "%s e. _om" % NF, [c.H, c3.H]), "u": uO})
    e1 = c3.st("fveq2d", [c3.st("oveq2d", [c3.st("eqcomd", [ue], "t' = ( %s +o u )" % SPM)], "( suc %s +o t' ) = ( suc %s +o ( %s +o u ) )" % (Qq, Qq, SPM))],
               "( Z ` ( suc %s +o t' ) ) = ( Z ` ( suc %s +o ( %s +o u ) ) )" % (Qq, Qq, SPM))
    e2 = c3.st("fveq2d", [A3.eq("( suc %s +o ( %s +o u ) )" % (Qq, SPM), "( %s +o u )" % NR)], "( Z ` ( suc %s +o ( %s +o u ) ) ) = ( Z ` ( %s +o u ) )" % (Qq, SPM, NR))
    e3 = rsp_at(p, c3, "v", "u", "_om", lambda v: "( Z ` ( %s +o %s ) ) = ( %s ` %s )" % (NR, v, R0, v), up(p, zt, zT, [c.H, c3.H]), uO)
    e4 = rsp_at(p, c3, "v", "u", "_om", lambda v: "( V ` ( %s +o %s ) ) = ( %s ` %s )" % (SPM, v, R0, v), up(p, gt, gT, [c.H, c3.H]), uO)
    e5 = c3.st("fveq2d", [ue], "( V ` ( %s +o u ) ) = ( V ` t' )" % SPM)
    zr = c3.st("eqtrd", [c3.st("eqtrd", [e1, e2], "( Z ` ( suc %s +o t' ) ) = ( Z ` ( %s +o u ) )" % (Qq, NR)), e3], "( Z ` ( suc %s +o t' ) ) = ( %s ` u )" % (Qq, R0))
    gr = c3.st("eqtr3d", [e5, e4], "( V ` t' ) = ( %s ` u )" % R0)
    g3 = c3.st("eqtr4d", [c3.st("eqtrd", [up(p, zv, "( %s ` %s ) = ( Z ` ( suc %s +o t' ) )" % (X1z, QT, Qq), [cv.H, c2.H, c3.H]), zr], "( %s ` %s ) = ( %s ` u )" % (X1z, QT, R0)), gr], GOAL)
    g3e = p.st("rexlimdva2", [g3], "( ( %s /\\ -. t' e. %s ) -> ( %s -> %s ) )" % (cv.H, SPM, EX, GOAL))
    g2 = c2.st("mpd", [ex, g3e], GOAL)
    gv = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (cv.H, GOAL))
    mp = p.st("mpteq2dva", [gv], "( %s -> %s = ( t' e. _om |-> ( V ` t' ) ) )" % (c.H, HHz))
    gfn = c.st("syl", [c.st("syl", [gD, p.st("elmapi", [], "( V e. %s -> V : _om --> LW )" % D2)], "V : _om --> LW"), p.st("ffn", [], "( V : _om --> LW -> V Fn _om )")], "V Fn _om")
    gm = c.st("sylib", [gfn, p.st("dffn5", [], "( V Fn _om <-> V = ( t' e. _om |-> ( V ` t' ) ) )")], "V = ( t' e. _om |-> ( V ` t' ) )")
    c.st("eqtr4d", [mp, gm], KHHG_C)
    p.done()


def leaves_of(t):
    from kasm import leaves
    return leaves(t)


if __name__ == "__main__":
    gen_kmhhg()
    open("k44k.msrc", "w").write("\n".join(kh.L) + "\n")
