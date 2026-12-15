#!/usr/bin/env python3
"""Step 4d (k88, fourth part): the invariant of the environments with nested
declarations ( ` YG ` of k88c) is kept by the other declarations, with the
record unchanged: an inductive declaration with one type former ( kyg4a ;
kyg4ar also records its block when the block lies in ` KBLK ` ), with
recursive fields ( kyg4b ), a mutual block ( kygm ), a structure ( kygs ).
Each step's model agrees with the given one on the old names ( k60b's
` kindexag ` , ` kindexarg ` , ` kmindexarg ` , ` kmodsg ` ), so it keeps
the record ( ` krecag ` ); the extended environment is in the invariant
by the environment steps of KEnvC to KEnvF.  Deduction form, as
` knenvestep ` .  Writes k88d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D3, up
from k19a import PM
from k33a import split_tree
from k44m import conj_split
import k20c as K20
import k20d as K20D
import k21c as K21C
import k22a as A
import k22b as B
import k33b
import k35a
import k36b
import k37a
import k37b
import k48b
import k51b
import k52a
import k52b
import k52c
import k57t
import k57u
import k57v
import k58
from k88a import REC, RECd, KRECAG_H, KRECAG_C, KRECUN_H, KRECUN_C
from k88b import KREC4A_H, KREC4A_C
from k88c import YC, YGb, YG, KBLK, H3
del kh.L[:]

EV, EV1, EV2, PGS, CLEf = A.EV, A.EV1, A.EV2, A.PGS, A.CLEf
DE = "dom ( 1st ` E )"
YPM = "%s e. %s" % (DE, PM)


def first_sub(p, c, F, ext, evl):
    """( c.H -> ( 1st ` F ) C_ ( 1st ` ext ) ) for ext = <. ( ( 1st ` F ) u. X ) , B1 >. from evl : ( c.H -> ext e. EV )"""
    t = ext.split()
    assert t[0] == "<." and t[-1] == ">."
    pre = "( ( 1st ` %s ) u. " % F
    inner = ext[3:-3]
    depth, i = 0, 0
    toks = inner.split(" ")
    for i, tk in enumerate(toks):
        if tk in ("(", "<.", "{"):
            depth += 1
        elif tk in (")", ">.", "}"):
            depth -= 1
        elif tk == "," and depth == 0:
            break
    A1, B1 = " ".join(toks[:i]), " ".join(toks[i + 1:])
    assert ext == "<. %s , %s >." % (A1, B1) and A1.startswith(pre)
    both = c.st("sylib", [evl, p.st("opelxp", [], "( %s e. %s <-> ( %s e. ~P %s /\\ %s e. ~P %s ) )" % (ext, EV, A1, EV1, B1, EV2))], "( %s e. ~P %s /\\ %s e. ~P %s )" % (A1, EV1, B1, EV2))
    aV = c.st("elexd", [c.st("simpld", [both], "%s e. ~P %s" % (A1, EV1))], "%s e. _V" % A1)
    bV = c.st("elexd", [c.st("simprd", [both], "%s e. ~P %s" % (B1, EV2))], "%s e. _V" % B1)
    o1 = c.st("syl2anc", [aV, bV, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (A1, B1, ext, A1))], "( 1st ` %s ) = %s" % (ext, A1))
    return c.st("sseqtrrd", [c.st("a1i", [p.st("ssun1", [], "( 1st ` %s ) C_ %s" % (F, A1))], "( 1st ` %s ) C_ %s" % (F, A1)), o1], "( 1st ` %s ) C_ ( 1st ` %s )" % (F, ext))


def yc_ev(p, c, X, ycl):
    """( c.H -> X e. EV ) from ( c.H -> X e. YC )"""
    s = p.st("sstri", [p.st("ssrab2", [], "%s C_ %s" % (YC, PGS)), p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    return c.st("sseldd", [c.st("a1i", [s], "%s C_ %s" % (YC, EV)), ycl], "%s e. %s" % (X, EV))


def yg_member(p, c, ext, Bx, ycl, bpl, exm):
    """( c.H -> <. ext , Bx >. e. YG ) from ext e. YC , Bx e. ~P KBLK and the model keeping the record"""
    body = c.st("jca", [c.st("jca", [ycl, bpl], "( %s e. %s /\\ %s e. ~P %s )" % (ext, YC, Bx, KBLK)), exm], YGb(ext, Bx, "t0"))
    eV = c.st("elexd", [ycl], "%s e. _V" % ext)
    bV = c.st("elexd", [bpl], "%s e. _V" % Bx)
    eq1 = p.st("!cong", [], "( i0 = %s -> ( %s <-> %s ) )" % (ext, YGb("i0", "j0", "t0"), YGb(ext, "j0", "t0")))
    eq2 = p.st("!cong", [], "( j0 = %s -> ( %s <-> %s ) )" % (Bx, YGb(ext, "j0", "t0"), YGb(ext, Bx, "t0")))
    M = "<. %s , %s >. e. %s" % (ext, Bx, YG)
    op = p.st("opelopabg", [eq1, eq2], "( ( %s e. _V /\\ %s e. _V ) -> ( %s <-> %s ) )" % (ext, Bx, M, YGb(ext, Bx, "t0")))
    return c.st("mpbird", [body, c.st("syl2anc", [eV, bV, op], "( %s <-> %s )" % (M, YGb(ext, Bx, "t0")))], M)


def old_env(p, c, f):
    """the old environment's facts from E e. YC : E e. EV , E e. KScp , its names , CLEp"""
    y = c.st("sylib", [f["E e. %s" % YC], B.el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), B.el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, B.PG("E")))
    eE = c.st("simpld", [pg], "E e. %s" % EV)
    f["E e. %s" % EV] = eE
    f["E e. KScp"] = c.st("simpld", [c.st("simprd", [pg], B.PG("E"))], "E e. KScp")
    f[YPM] = B.dom_pm(p, c, eE)


def gen_step(name, desc, REST_t, ext, yc, derive, model, Bx="B", extra=(), record=None, bx_fn=None, first_fn=None):
    """the invariant step for a declaration: REST_t the step's hypotheses besides E e. YC ( one hypothesis ( ph -> tstr ( REST_t ) ) ) ;
    yc = ( lemma , H_t ) concluding ext e. YC ; derive ( p , c , f ) adds derived facts ; model = ( lemma , H_t , concl , var ) ,
    concl = E. var e. D3 ( var KMod ext /\\ Q ( var ) ) with the agreement first in Q , at T := g1 ; for a new record Bx : bx_fn gives Bx e. ~P KBLK
    and record ( p , cm , fetch , mf , rh , DEX ) the record with the new block from rh : REC ( DEX , B , h1 ) ; first_fn : ( 1st ` E ) C_ ( 1st ` ext ) when ext is not
    an extension of E itself"""
    hx = ["E e. %s" % YC, "B e. ~P %s" % KBLK, H3, tstr(REST_t)] + list(extra)
    hl, labs = [], {}
    for x in hx:
        lab = "%s.%d" % (name, len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P(name, desc, hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[tstr(REST_t)], REST_t)
    for x in hx:
        f[x] = labs[x]
    old_env(p, c, f)
    derive(p, c, f)
    ycl = kasm.apply(p, c, yc[0], yc[1], "%s e. %s" % (ext, YC), f)
    evx = yc_ev(p, c, ext, ycl)
    DEX = "dom ( 1st ` %s )" % ext
    fs = first_sub(p, c, "E", ext, evx) if first_fn is None else first_fn(p, c, f, evx)
    dd = c.st("syl", [fs, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (ext, DE, DEX))], "%s C_ %s" % (DE, DEX))
    # a model keeping the record
    MX = ("g1 KMod E", REC(DE, "B", "g1"))
    cx = Ctx(p, ("ph", MX))
    fx = {"g1 KMod E": cx.get("g1 KMod E")}
    lem, MH, MC, v = model
    MHg, MCg = tinst(MH, {"T": "g1"}), tsub(MC, {"T": "g1"})
    for l in kasm.leaves(MHg):
        if l not in fx:
            fx[l] = cx.st("syl", [cx.get("ph"), f[l]], l)
    km = kasm.apply(p, cx, lem, MHg, MCg, fx)
    GPRE = "E. %s e. %s " % (v, D3)
    assert MCg.startswith(GPRE)
    GB = lambda u: tsub(MCg[len(GPRE):], {v: u})
    kh1 = cx.st("sylib", [km, p.st("cbvrexvw", [p.st("!cong", [], "( %s = h1 -> ( %s <-> %s ) )" % (v, GB(v), GB("h1")))], "( %s <-> E. h1 e. %s %s )" % (MCg, D3, GB("h1")))], "E. h1 e. %s %s" % (D3, GB("h1")))
    cl1 = Ctx(p, (cx.t, "h1 e. %s" % D3))
    cm = Ctx(p, (cl1.t, GB("h1")))
    chm = [cx.H, cl1.H, cm.H]
    hm_, Qh = conj_split(GB("h1"))
    assert hm_ == "h1 KMod %s" % ext
    qs = conj_split(Qh)
    AGg = "A. o e. %s ( g1 ` o ) = ( h1 ` o )" % DE
    assert qs[0] == AGg
    qlab = cm.st("simprd", [cm.get(GB("h1"))], Qh)
    ag = cm.st("simpld" if len(qs) == 2 else "simp1d", [qlab], AGg)
    gD = cm.st("syl", [up(p, cx.get("g1 KMod E"), "g1 KMod E", chm), p.st("kmodd3", [], "( g1 KMod E -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    fr = {"g1 e. %s" % D3: gD, "h1 e. %s" % D3: up(p, cl1.get("h1 e. %s" % D3), "h1 e. %s" % D3, [cl1.H, cm.H]), "%s C_ %s" % (DE, DEX): cm.st("syl", [cm.get("ph"), dd], "%s C_ %s" % (DE, DEX)),
          AGg: ag, REC(DE, "B", "g1"): cm.get(REC(DE, "B", "g1"))}
    sbr = {"T": "g1", "U": "h1", "Y": DE, "Z": DEX}
    rh = kasm.apply(p, cm, "krecag", tinst(KRECAG_H, sbr), tsub(KRECAG_C, sbr), fr)
    if record is not None:
        fetch = lambda x: cm.st("syl", [cm.get("ph"), f[x]], x)
        mf = {"g1 KMod E": up(p, cx.get("g1 KMod E"), "g1 KMod E", chm), "h1 e. %s" % D3: fr["h1 e. %s" % D3], Qh: qlab}
        rh = record(p, cm, fetch, mf, rh, DEX)
    EXM = "E. t0 ( t0 KMod %s /\\ %s )" % (ext, REC(DEX, Bx, "t0"))
    BX = lambda u: "( %s KMod %s /\\ %s )" % (u, ext, REC(DEX, Bx, u))
    hm = cm.st("simpld", [cm.get(GB("h1"))], "h1 KMod %s" % ext)
    ex = cm.st("syl", [cm.st("jca", [hm, rh], BX("h1")), p.st("spcev", [p.st("vex", [], "h1 e. _V"), p.st("!cong", [], "( t0 = h1 -> ( %s <-> %s ) )" % (BX("t0"), BX("h1")))], "( %s -> %s )" % (BX("h1"), EXM))], EXM)
    r1 = p.st("rexlimdva", [p.st("ex", [ex], "( %s -> ( %s -> %s ) )" % (cl1.H, GB("h1"), EXM))], "( %s -> ( E. h1 e. %s %s -> %s ) )" % (cx.H, D3, GB("h1"), EXM))
    mx = cx.st("mpd", [kh1, r1], EXM)
    ME = tstr(MX)
    exm = c.st("mpd", [f[H3], p.st("exlimdv", [p.st("ex", [mx], "( ph -> ( %s -> %s ) )" % (ME, EXM))], "( ph -> ( %s -> %s ) )" % (H3, EXM))], EXM)
    bpl = f["B e. ~P %s" % KBLK] if bx_fn is None else bx_fn(p, c, f)
    yg_member(p, c, ext, Bx, ycl, bpl, exm)
    p.done()


# ------------------------------------------------------------------ the derived facts of the steps
def der_none(p, c, f):
    return


def der_r(p, c, f):
    YY = "%s C_ %s" % (DE, DE)
    f[YY] = c.st("a1i", [p.st("ssid", [], YY)], YY)
    f[k35a.MKALL] = kasm.apply(p, c, "kmkall", tinst(k35a.KMKALL_H, {"Y": DE}), k35a.MKALL, f)
    rx = kasm.apply(p, c, "krtgx", tinst(k35a.KRTGX_H, {"Y": DE}), k35a.KRTGX, f)
    RK = "%s e. KEx" % k35a.RTG2
    KP = conj_split(conj_split(k35a.KRTGX)[1])[1]
    f[k35a.GGM] = c.st("simpld", [rx], k35a.GGM)
    r2 = c.st("simprd", [rx], "( %s /\\ %s )" % (RK, KP))
    f[RK] = c.st("simpld", [r2], RK)
    f[KP] = c.st("simprd", [r2], KP)


def der_m(p, c, f):
    YY = "%s C_ %s" % (DE, DE)
    f[YY] = c.st("a1i", [p.st("ssid", [], YY)], YY)
    f[k52b.MKALL] = kasm.apply(p, c, "kmmkall", k52b.KMMKALL_H, k52b.MKALL, f)
    f[k52b.PEREXF] = kasm.apply(p, c, "kmperex", k52b.KMPEREX_H, k52b.PEREXF, f)
    split_tree(p, c, kasm.apply(p, c, "kmrtgx", k52b.KMRTGX_H, k52b.KMRTGX, f), k52b.grp([k52b.GG2, k52b.GH2, k52b.A1K, k52b.A1P]), f)


def der_s(p, c, f):
    ev = kasm.apply(p, c, "kextev", A.KEXTEV_H, "%s e. %s" % (K20.EXT, EV), f)
    f["%s e. %s" % (K20.EXT, EV)] = ev
    f["%s e. ~P _om" % k57u.DM1] = k57v.dom_pm_x(p, c, K20.EXT, ev)


# ------------------------------------------------------------------ the steps
EXT, EXTR, EXTM, EXTS = K20.EXT, k37a.EXTR, k52a.EXTM, k57t.EXTS
REST4A = (("L e. _om", "M e. _om"), A.ADM_t)
REST4B = (("L e. _om", "M e. _om"), k37b.ADMR_t)
RESTM = (("L e. _om", "M e. _om"), k52c.ADMM_t)
RESTS = (("L e. _om", "M e. _om"), ("N e. _V", k58.ADMS_t))
assert B.KSTEP_H == (("E e. %s" % YC, "L e. _om", "M e. _om"), A.ADM_t)
assert k37b.KSTEPR_H == (("E e. %s" % YC, "L e. _om", "M e. _om"), k37b.ADMR_t)
assert k52c.KSTEPM_H == (("E e. %s" % YC, "L e. _om", "M e. _om"), k52c.ADMM_t)
assert k58.KSTEPS_H == (("E e. %s" % YC, "L e. _om", "M e. _om"), ("N e. _V", k58.ADMS_t))
KG4A = ("kindexag", K21C.KINDXA_H, "E. u e. %s ( u KMod %s /\\ %s )" % (D3, EXT, K20D.BODYU("u")), "u")
DQB = "D e. %s" % KBLK
BXU = "( B u. { D } )"


def rec4a(p, cm, fetch, mf, rh, DEX):
    """( cm.H -> REC ( DEX , ( B u. { D } ) , h1 ) ) : krec4a gives the new block its record , krecun adds it"""
    sb = {"T": "g1", "u": "h1"}
    H4 = tinst(KREC4A_H, sb)
    fk = dict(mf)
    for l in kasm.leaves(H4):
        if l not in fk and l not in kasm.leaves(tinst(KREC4A_H[1][1], sb)):
            fk[l] = fetch(l)
    nb = kasm.apply(p, cm, "krec4a", H4, tsub(KREC4A_C, sb), fk)
    su = {"Y": DEX, "T": "h1", "W": "D"}
    fu = {tsub(REC("Y", "B", "T"), su): rh, "D e. _V": fetch("D e. _V"), tsub(RECd("Y", "W", "T"), su): nb}
    return kasm.apply(p, cm, "krecun", tinst(KRECUN_H, su), tsub(KRECUN_C, su), fu)


def bx4a(p, c, f):
    """( ph -> ( B u. { D } ) e. ~P KBLK )"""
    bP = f["B e. ~P %s" % KBLK]
    bs = c.st("syl", [bP, p.st("elpwi", [], "( B e. ~P %s -> B C_ %s )" % (KBLK, KBLK))], "B C_ %s" % KBLK)
    ds = c.st("snssd", [f[DQB]], "{ D } C_ %s" % KBLK)
    us = c.st("unssd", [bs, ds], "%s C_ %s" % (BXU, KBLK))
    uV = c.st("unexd", [c.st("elexd", [bP], "B e. _V"), c.st("a1i", [p.st("snex", [], "{ D } e. _V")], "{ D } e. _V")], "%s e. _V" % BXU)
    return c.st("mpbird", [us, c.st("syl", [uV, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (BXU, BXU, KBLK, BXU, KBLK))], "( %s e. ~P %s <-> %s C_ %s )" % (BXU, KBLK, BXU, KBLK))],
                    "%s e. ~P %s" % (BXU, KBLK))


def first_s(p, c, f, evx):
    """( ph -> ( 1st ` E ) C_ ( 1st ` EXTS ) ) through 4a's extension"""
    return c.st("sstrd", [first_sub(p, c, "E", EXT, f["%s e. %s" % (EXT, EV)]), first_sub(p, c, EXT, EXTS, evx)], "( 1st ` E ) C_ ( 1st ` %s )" % EXTS)


def gen_all():
    gen_step("kyg4a", "v1: an environment in the invariant with its record, extended by an inductive declaration that passes Lean's checks, is in the invariant with the same record.",
             REST4A, EXT, ("kenvcstep", B.KSTEP_H), der_none, KG4A)
    gen_step("kyg4b", "v1: an environment in the invariant with its record, extended by a declaration with recursive fields that passes Lean's checks, is in the invariant with the same record.",
             REST4B, EXTR, ("kenvdstep", k37b.KSTEPR_H), der_r, ("kindexarg", k36b.KADM_H, k33b.KINDXRG(), "n"))
    gen_step("kygm", "v1: an environment in the invariant with its record, extended by a mutual block that passes Lean's checks, is in the invariant with the same record.",
             RESTM, EXTM, ("kmenvestep", k52c.KSTEPM_H), der_m, ("kmindexarg", k51b.KMADM_H, k48b.KMINDXRG(), "n"))
    gen_step("kygs", "v1: an environment in the invariant with its record, extended by a structure declaration that passes Lean's checks, with its projections and entries, is in the invariant with the same record.",
             RESTS, EXTS, ("kenvfstep", k58.KSTEPS_H), der_s, ("kmodsg", k57u.KMODS_H, k57u.KMODSG, "t"), first_fn=first_s)
    gen_step("kyg4ar", "v1: an environment in the invariant with its record, extended by an inductive declaration that passes Lean's checks, is in the invariant with the declaration's block added to the record.",
             REST4A, EXT, ("kenvcstep", B.KSTEP_H), der_none, KG4A, Bx=BXU, extra=[DQB], record=rec4a, bx_fn=bx4a)


if __name__ == "__main__":
    gen_all()
    open("k88d.msrc", "w").write("\n".join(kh.L) + "\n")
