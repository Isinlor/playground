#!/usr/bin/env python3
"""v2 (k91, third part): the invariant of the environments with records of
Step 4a and Step 4b blocks.  ` YH ` : the triples ` <. <. e , b >. , q >. `
of a scoped environment with a model and closed entries, a record ` b ` of
Step 4a blocks and a record ` q ` of Step 4b blocks (both in ` KBLK ` ),
with a model that keeps both records ( ` REC ` , ` REC4b ` ).  The steps,
as k88d's for ` YG ` , with both records kept by the steps' models
( ` krecag ` , ` krec4bag ` ): an inductive declaration with one type
former ( kyh4a ; kyh4ar records its block among the Step 4a blocks), with
recursive fields ( kyh4b ; kyh4br records its block among the Step 4b
blocks, ` krec4b ` ), a mutual block ( kyhm ), a structure ( kyhs ), a
nested declaration ( kyhn , v1: its auxiliary formers' blocks recorded
among the Step 4a blocks), definitions and opaque declarations ( kyhdef ),
and the environments with structures with empty records ( kyhbase ).
Deduction form, as k88d.  Writes k91c.msrc."""
import kh
from kh import P, D1
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k19a import PM
from k33a import split_tree
from k44m import conj_split, grp
import k6b
import k20c as K20
import k22a as A
import k22b as B
import k33b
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
import k58
import k86c
import k87k
import k87m
import k87n
import k88c
import k88d
import k88e
from k88a import REC, KRECAG_H, KRECAG_C
from k88c import YC, KBLK, ADMNG, ADMNG_t, KRECW_H, KRECW_C, WBC
from k88d import first_sub, yc_ev, old_env, der_none, der_r, der_m, der_s, rec4a, bx4a, first_s, KG4A, DQB, BXU
from k91a import REC4b, KREC4BAG_H, KREC4BAG_C, KREC4BUN_H, KREC4BUN_C, RECd4b
from k91b import KREC4B_H, KREC4B_C
del kh.L[:]

EV, PGS, CLEf = A.EV, A.PGS, A.CLEf
DE = "dom ( 1st ` E )"
YPM = "%s e. %s" % (DE, PM)
RECS = lambda Y, b, q, t: "( %s /\\ %s )" % (REC(Y, b, t), REC4b(Y, q, t))
YHb = lambda e, b, q, t: "( ( %s e. %s /\\ %s e. ~P %s ) /\\ ( %s e. ~P %s /\\ E. %s ( %s KMod %s /\\ %s ) ) )" % (e, YC, b, KBLK, q, KBLK, t, t, e, RECS("dom ( 1st ` %s )" % e, b, q, t))
YH = "{ <. <. i0 , j0 >. , l0 >. | %s }" % YHb("i0", "j0", "l0", "t0")
H3H = "E. g1 ( g1 KMod E /\\ %s )" % RECS(DE, "B", "Q", "g1")
EXMf = lambda ext, b, q: "E. t0 ( t0 KMod %s /\\ %s )" % (ext, RECS("dom ( 1st ` %s )" % ext, b, q, "t0"))
TRIPLE = lambda e, b, q, x: "<. <. %s , %s >. , %s >. e. %s" % (e, b, q, x)
for _v in ("i0", "j0", "l0", "t0", "g1", "h1", "Q"):
    assert _v not in ADMNG.split() and _v not in k86c.EXTN.split(), _v


def yh_member(p, c, ext, Bx, Qx, ycl, bpl, qpl, exm):
    """( c.H -> <. <. ext , Bx >. , Qx >. e. YH ) from ext e. YC , Bx , Qx e. ~P KBLK and the model keeping the records"""
    body = c.st("jca", [c.st("jca", [ycl, bpl], "( %s e. %s /\\ %s e. ~P %s )" % (ext, YC, Bx, KBLK)), c.st("jca", [qpl, exm], "( %s e. ~P %s /\\ %s )" % (Qx, KBLK, EXMf(ext, Bx, Qx)))],
                  YHb(ext, Bx, Qx, "t0"))
    eV = c.st("elexd", [ycl], "%s e. _V" % ext)
    bV = c.st("elexd", [bpl], "%s e. _V" % Bx)
    qV = c.st("elexd", [qpl], "%s e. _V" % Qx)
    eq1 = p.st("!cong", [], "( i0 = %s -> ( %s <-> %s ) )" % (ext, YHb("i0", "j0", "l0", "t0"), YHb(ext, "j0", "l0", "t0")))
    eq2 = p.st("!cong", [], "( j0 = %s -> ( %s <-> %s ) )" % (Bx, YHb(ext, "j0", "l0", "t0"), YHb(ext, Bx, "l0", "t0")))
    eq3 = p.st("!cong", [], "( l0 = %s -> ( %s <-> %s ) )" % (Qx, YHb(ext, Bx, "l0", "t0"), YHb(ext, Bx, Qx, "t0")))
    M = TRIPLE(ext, Bx, Qx, YH)
    op = p.st("eloprabg", [eq1, eq2, eq3], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _V ) -> ( %s <-> %s ) )" % (ext, Bx, Qx, M, YHb(ext, Bx, Qx, "t0")))
    return c.st("mpbird", [body, c.st("syl3anc", [eV, bV, qV, op], "( %s <-> %s )" % (M, YHb(ext, Bx, Qx, "t0")))], M)


def keep(p, cm, h, labs, DEo, DEX):
    """( cm.H -> REC ( DEX , B , h ) ) and ( cm.H -> REC4b ( DEX , Q , h ) ) from labs : g1 e. D3 , h e. D3 , DEo C_ DEX , the agreement of g1 and h on DEo ,
    REC ( DEo , B , g1 ) , REC4b ( DEo , Q , g1 )"""
    sbr = {"T": "g1", "U": h, "Y": DEo, "Z": DEX}
    AGg = "A. o e. %s ( g1 ` o ) = ( %s ` o )" % (DEo, h)
    base = {k: labs[k] for k in ("g1 e. %s" % D3, "%s e. %s" % (h, D3), "%s C_ %s" % (DEo, DEX), AGg)}
    fr = dict(base)
    fr[REC(DEo, "B", "g1")] = labs[REC(DEo, "B", "g1")]
    rh = kasm.apply(p, cm, "krecag", tinst(KRECAG_H, sbr), tsub(KRECAG_C, sbr), fr)
    sbq = dict(sbr, B="Q")
    fq = dict(base)
    fq[REC4b(DEo, "Q", "g1")] = labs[REC4b(DEo, "Q", "g1")]
    rq = kasm.apply(p, cm, "krec4bag", tinst(KREC4BAG_H, sbq), tsub(KREC4BAG_C, sbq), fq)
    return rh, rq


def exm_intro(p, cm, ext, Bx, Qx, h, hV, hm, rh, rq):
    """( cm.H -> EXMf ( ext , Bx , Qx ) ) from h KMod ext and the records at h"""
    DEX = "dom ( 1st ` %s )" % ext
    EXM = EXMf(ext, Bx, Qx)
    BX = lambda u: "( %s KMod %s /\\ %s )" % (u, ext, RECS(DEX, Bx, Qx, u))
    both = cm.st("jca", [hm, cm.st("jca", [rh, rq], RECS(DEX, Bx, Qx, h))], BX(h))
    return cm.st("syl", [both, p.st("spcev", [hV, p.st("!cong", [], "( t0 = %s -> ( %s <-> %s ) )" % (h, BX("t0"), BX(h)))], "( %s -> %s )" % (BX(h), EXM))], EXM)


def gen_step_h(name, desc, REST_t, ext, yc, derive, model, Bx="B", Qx="Q", extra=(), record=None, bx_fn=None, qx_fn=None, first_fn=None):
    """k88d's gen_step for YH : the hypotheses E e. YC , B e. ~P KBLK , Q e. ~P KBLK , H3H , ( ph -> tstr ( REST_t ) ) and extra ;
    record ( p , cm , fetch , mf , rh , rq , DEX ) gives the records at h1 with the new block ; bx_fn , qx_fn the new records' membership in ~P KBLK"""
    hx = ["E e. %s" % YC, "B e. ~P %s" % KBLK, "Q e. ~P %s" % KBLK, H3H, tstr(REST_t)] + list(extra)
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
    # a model keeping the records
    MX = ("g1 KMod E", (REC(DE, "B", "g1"), REC4b(DE, "Q", "g1")))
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
    hD = up(p, cl1.get("h1 e. %s" % D3), "h1 e. %s" % D3, [cl1.H, cm.H])
    labs_k = {"g1 e. %s" % D3: gD, "h1 e. %s" % D3: hD, "%s C_ %s" % (DE, DEX): cm.st("syl", [cm.get("ph"), dd], "%s C_ %s" % (DE, DEX)), AGg: ag,
              REC(DE, "B", "g1"): cm.get(REC(DE, "B", "g1")), REC4b(DE, "Q", "g1"): cm.get(REC4b(DE, "Q", "g1"))}
    rh, rq = keep(p, cm, "h1", labs_k, DE, DEX)
    if record is not None:
        fetch = lambda x: cm.st("syl", [cm.get("ph"), f[x]], x)
        mf = {"g1 KMod E": up(p, cx.get("g1 KMod E"), "g1 KMod E", chm), "h1 e. %s" % D3: hD, Qh: qlab}
        rh, rq = record(p, cm, fetch, mf, rh, rq, DEX)
    EXM = EXMf(ext, Bx, Qx)
    hm = cm.st("simpld", [cm.get(GB("h1"))], "h1 KMod %s" % ext)
    ex = exm_intro(p, cm, ext, Bx, Qx, "h1", p.st("vex", [], "h1 e. _V"), hm, rh, rq)
    r1 = p.st("rexlimdva", [p.st("ex", [ex], "( %s -> ( %s -> %s ) )" % (cl1.H, GB("h1"), EXM))], "( %s -> ( E. h1 e. %s %s -> %s ) )" % (cx.H, D3, GB("h1"), EXM))
    mx = cx.st("mpd", [kh1, r1], EXM)
    ME = tstr(MX)
    exm = c.st("mpd", [f[H3H], p.st("exlimdv", [p.st("ex", [mx], "( ph -> ( %s -> %s ) )" % (ME, EXM))], "( ph -> ( %s -> %s ) )" % (H3H, EXM))], EXM)
    bpl = f["B e. ~P %s" % KBLK] if bx_fn is None else bx_fn(p, c, f)
    qpl = f["Q e. ~P %s" % KBLK] if qx_fn is None else qx_fn(p, c, f)
    yh_member(p, c, ext, Bx, Qx, ycl, bpl, qpl, exm)
    p.done()


def rec4a_h(p, cm, fetch, mf, rh, rq, DEX):
    """the Step 4a record with the new block ( k88d's rec4a ) , the Step 4b record unchanged"""
    return rec4a(p, cm, fetch, mf, rh, DEX), rq


QXU = "( Q u. { D } )"
KG4B = ("kindexarg", k36b.KADM_H, k33b.KINDXRG(), "n")
QH4B = conj_split(tsub(tsub(KG4B[2], {"T": "g1"})[len("E. n e. %s " % D3):], {"n": "h1"}))[1]
for _l in kasm.leaves((KREC4B_H[0], KREC4B_H[1])):
    assert "n" not in _l.split() and "h1" not in _l.split(), _l[:200]


def rec4b_h(p, cm, fetch, mf, rh, rq, DEX):
    """( cm.H -> REC4b ( DEX , ( Q u. { D } ) , h1 ) ) : krec4b gives the new block its record , krec4bun adds it"""
    sb = {"T": "g1", "n": "h1"}
    H4 = tinst(KREC4B_H, sb)
    Qh = QH4B
    AGq, UIq, KCq = tinst(KREC4B_H[2][1], sb), tinst(KREC4B_H[2][2][0], sb), tinst(KREC4B_H[2][2][1], sb)
    q3 = conj_split(Qh)
    assert q3[0] == AGq and q3[1] == "( %s /\\ %s )" % (UIq, KCq)
    fk = split_tree(p, cm, mf[Qh], (q3[0], (UIq, KCq), q3[2]))
    fk.update({k: mf[k] for k in ("g1 KMod E", "h1 e. %s" % D3)})
    for l in kasm.leaves(H4):
        if l not in fk:
            fk[l] = fetch(l)
    nb = kasm.apply(p, cm, "krec4b", H4, tsub(KREC4B_C, sb), fk)
    su = {"Y": DEX, "T": "h1", "W": "D", "B": "Q"}
    fu = {tsub(REC4b("Y", "B", "T"), su): rq, "D e. _V": fetch("D e. _V"), tsub(RECd4b("Y", "W", "T"), su): nb}
    return rh, kasm.apply(p, cm, "krec4bun", tinst(KREC4BUN_H, su), tsub(KREC4BUN_C, su), fu)


def qx4b(p, c, f):
    """( ph -> ( Q u. { D } ) e. ~P KBLK )"""
    qP = f["Q e. ~P %s" % KBLK]
    qs = c.st("syl", [qP, p.st("elpwi", [], "( Q e. ~P %s -> Q C_ %s )" % (KBLK, KBLK))], "Q C_ %s" % KBLK)
    ds = c.st("snssd", [f[DQB]], "{ D } C_ %s" % KBLK)
    us = c.st("unssd", [qs, ds], "%s C_ %s" % (QXU, KBLK))
    uV = c.st("unexd", [c.st("elexd", [qP], "Q e. _V"), c.st("a1i", [p.st("snex", [], "{ D } e. _V")], "{ D } e. _V")], "%s e. _V" % QXU)
    return c.st("mpbird", [us, c.st("syl", [uV, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (QXU, QXU, KBLK, QXU, KBLK))], "( %s e. ~P %s <-> %s C_ %s )" % (QXU, KBLK, QXU, KBLK))],
                    "%s e. ~P %s" % (QXU, KBLK))


EXT, EXTR, EXTM, EXTS = K20.EXT, k37a.EXTR, k52a.EXTM, k57t.EXTS
REST4A, REST4B, RESTM, RESTS = k88d.REST4A, k88d.REST4B, k88d.RESTM, k88d.RESTS


def gen_steps():
    gen_step_h("kyh4a", "v2: an environment in the invariant with its records, extended by an inductive declaration that passes Lean's checks, is in the invariant with the same records.",
               REST4A, EXT, ("kenvcstep", B.KSTEP_H), der_none, KG4A)
    gen_step_h("kyh4b", "v2: an environment in the invariant with its records, extended by a declaration with recursive fields that passes Lean's checks, is in the invariant with the same records.",
               REST4B, EXTR, ("kenvdstep", k37b.KSTEPR_H), der_r, KG4B)
    gen_step_h("kyhm", "v2: an environment in the invariant with its records, extended by a mutual block that passes Lean's checks, is in the invariant with the same records.",
               RESTM, EXTM, ("kmenvestep", k52c.KSTEPM_H), der_m, ("kmindexarg", k51b.KMADM_H, k48b.KMINDXRG(), "n"))
    gen_step_h("kyhs", "v2: an environment in the invariant with its records, extended by a structure declaration that passes Lean's checks, with its projections and entries, is in the invariant with the same records.",
               RESTS, EXTS, ("kenvfstep", k58.KSTEPS_H), der_s, ("kmodsg", k57u.KMODS_H, k57u.KMODSG, "t"), first_fn=first_s)
    gen_step_h("kyh4ar", "v2: an environment in the invariant with its records, extended by an inductive declaration that passes Lean's checks, is in the invariant with the declaration's block added to the record of Step 4a blocks.",
               REST4A, EXT, ("kenvcstep", B.KSTEP_H), der_none, KG4A, Bx=BXU, extra=[DQB], record=rec4a_h, bx_fn=bx4a)
    gen_step_h("kyh4br", "v2: an environment in the invariant with its records, extended by a declaration with recursive fields that passes Lean's checks, is in the invariant with the declaration's block added to the record of Step 4b blocks.",
               REST4B, EXTR, ("kenvdstep", k37b.KSTEPR_H), der_r, KG4B, Qx=QXU, extra=[DQB], record=rec4b_h, qx_fn=qx4b)


# ------------------------------------------------------------------ the nested step
EXTN, XN1, XN2 = k86c.EXTN, k86c.XN1, k86c.XN2
DEN = "dom ( 1st ` %s )" % EXTN
KYHN_L = ["E e. %s" % YC, "B e. ~P %s" % KBLK, "Q e. ~P %s" % KBLK, H3H, ADMNG]
KYHN_C = TRIPLE(EXTN, "B", "Q", YH)


def gen_kyhn():
    hl, labs = [], {}
    for x in KYHN_L:
        lab = "kyhn.%d" % (len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P("kyhn", "v2: an environment in the invariant with its records, extended by a nested inductive declaration that meets the environment relation's conditions (v1: its auxiliary formers' blocks recorded among the Step 4a blocks), is in the invariant with the same records.", hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[ADMNG], ADMNG_t)
    for x in KYHN_L:
        f[x] = labs[x]
    y = c.st("sylib", [f["E e. %s" % YC], B.el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), B.el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, B.PG("E")))
    eE = c.st("simpld", [pg], "E e. %s" % EV)
    f["E e. %s" % EV] = eE
    f["E e. KScp"] = c.st("simpld", [c.st("simprd", [pg], B.PG("E"))], "E e. KScp")
    f[YPM] = B.dom_pm(p, c, eE)
    f[A.CLEp("E")] = c.st("sylib", [c.st("simprd", [y], CLEf("E")), p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    f[k52b.MKALL] = kasm.apply(p, c, "kmmkall", k52b.KMMKALL_H, k52b.MKALL, f)
    f[k52b.PEREXF] = kasm.apply(p, c, "kmperex", k52b.KMPEREX_H, k52b.PEREXF, f)
    split_tree(p, c, kasm.apply(p, c, "kmrtgx", k52b.KMRTGX_H, k52b.KMRTGX, f), grp([k52b.GG2, k52b.GH2, k52b.A1K, k52b.A1P]), f)
    ev = kasm.apply(p, c, "kndev", k87n.KNDEV_H, k87n.KNDEV_C, f)
    sc = kasm.apply(p, c, "kndscp", k87m.KNDSCP_H, k87m.KNDSCP_C, f)
    cl = kasm.apply(p, c, "kndcl", k87n.KNDCL_H, k87n.KNDCL_C, f)
    # a model of the extended environment that keeps the records
    MX = ("g1 KMod E", (REC(DE, "B", "g1"), REC4b(DE, "Q", "g1")))
    cx = Ctx(p, ("ph", MX))
    fetch = lambda x: cx.st("syl", [cx.get("ph"), f[x]], x)
    kw = kasm.apply(p, cx, "krecw", tinst(KRECW_H, {"Y": DE, "T": "g1"}), tinst(KRECW_C, {"T": "g1"}), {WBC: fetch(WBC), REC(DE, "B", "g1"): cx.get(REC(DE, "B", "g1"))})
    RTg, RCg = tsub(k88c.RECT, {"T": "g1"}), tsub(k88c.RECTC, {"T": "g1"})
    sp = {RTg: cx.st("simpld", [kw], RTg), RCg: cx.st("simprd", [kw], RCg), "g1 KMod E": cx.get("g1 KMod E")}
    refs = []
    for x in k87k.ADMN:
        xg = tsub(x, {"T": "g1"})
        refs.append(sp[xg] if xg in sp else fetch(x))
    GK = tsub(k87k.GOAL, {"T": "g1"})
    GPRE = "E. l e. %s " % D3
    assert GK.startswith(GPRE)
    GB = lambda v: tsub(GK[len(GPRE):], {"l": v})
    ks = p.st("knstep", refs, "( %s -> %s )" % (cx.H, GK))
    kh1 = cx.st("sylib", [ks, p.st("cbvrexvw", [p.st("!cong", [], "( l = h1 -> ( %s <-> %s ) )" % (GB("l"), GB("h1")))], "( %s <-> E. h1 e. %s %s )" % (GK, D3, GB("h1")))], "E. h1 e. %s %s" % (D3, GB("h1")))
    cl1 = Ctx(p, (cx.t, "h1 e. %s" % D3))
    cm = Ctx(p, (cl1.t, GB("h1")))
    chm = [cx.H, cl1.H, cm.H]
    AGg = "A. o e. %s ( g1 ` o ) = ( h1 ` o )" % DE
    assert GB("h1") == "( h1 KMod %s /\\ %s )" % (EXTN, AGg)
    gD = cm.st("syl", [up(p, cx.get("g1 KMod E"), "g1 KMod E", chm), p.st("kmodd3", [], "( g1 KMod E -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    A1 = "( ( 1st ` E ) u. %s )" % XN1
    B1 = "( ( 2nd ` E ) u. %s )" % XN2
    assert EXTN == "<. %s , %s >." % (A1, B1)
    x1V, x2V = k87m.sets(p, c, f["N e. _V"])
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = c.st("syl2anc", [a1V, b1V, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (A1, B1, EXTN, A1))], "( 1st ` %s ) = %s" % (EXTN, A1))
    e1 = c.st("sseqtrrd", [c.st("a1i", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1)], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXTN)
    dd = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXTN, DE, DEN))], "%s C_ %s" % (DE, DEN))
    labs_k = {"g1 e. %s" % D3: gD, "h1 e. %s" % D3: up(p, cl1.get("h1 e. %s" % D3), "h1 e. %s" % D3, [cl1.H, cm.H]), "%s C_ %s" % (DE, DEN): cm.st("syl", [cm.get("ph"), dd], "%s C_ %s" % (DE, DEN)),
              AGg: cm.st("simprd", [cm.get(GB("h1"))], AGg), REC(DE, "B", "g1"): cm.get(REC(DE, "B", "g1")), REC4b(DE, "Q", "g1"): cm.get(REC4b(DE, "Q", "g1"))}
    rh, rq = keep(p, cm, "h1", labs_k, DE, DEN)
    EXM = EXMf(EXTN, "B", "Q")
    hm = cm.st("simpld", [cm.get(GB("h1"))], "h1 KMod %s" % EXTN)
    ex = exm_intro(p, cm, EXTN, "B", "Q", "h1", p.st("vex", [], "h1 e. _V"), hm, rh, rq)
    r1 = p.st("rexlimdva", [p.st("ex", [ex], "( %s -> ( %s -> %s ) )" % (cl1.H, GB("h1"), EXM))], "( %s -> ( E. h1 e. %s %s -> %s ) )" % (cx.H, D3, GB("h1"), EXM))
    mx = cx.st("mpd", [kh1, r1], EXM)
    ME = tstr(MX)
    exm = c.st("mpd", [f[H3H], p.st("exlimdv", [p.st("ex", [mx], "( ph -> ( %s -> %s ) )" % (ME, EXM))], "( ph -> ( %s -> %s ) )" % (H3H, EXM))], EXM)
    # the extended environment is in YC
    KX = "E. t0 t0 KMod %s" % EXTN
    km = c.st("syl", [exm, p.st("exsimpl", [], "( %s -> %s )" % (EXM, KX))], KX)
    KXt = "E. t t KMod %s" % EXTN
    kt = c.st("sylib", [km, p.st("cbvexvw", [p.st("!cong", [], "( t0 = t -> ( t0 KMod %s <-> t KMod %s ) )" % (EXTN, EXTN))], "( %s <-> %s )" % (KX, KXt))], KXt)
    assert B.PG(EXTN) == "( %s e. KScp /\\ %s )" % (EXTN, KXt)
    pgs = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sc, kt], B.PG(EXTN))], "( %s e. %s /\\ %s )" % (EXTN, EV, B.PG(EXTN))), c.st("a1i", [k52c.el_pgsz(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, PGS, EXTN, EV, B.PG(EXTN)))], "%s e. %s" % (EXTN, PGS))
    yc = c.st("mpbird", [c.st("jca", [pgs, cl], "( %s e. %s /\\ %s )" % (EXTN, PGS, k52a.CLEq(EXTN))), c.st("a1i", [k52c.el_ycq(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, YC, EXTN, PGS, k52a.CLEq(EXTN)))], "%s e. %s" % (EXTN, YC))
    yh_member(p, c, EXTN, "B", "Q", yc, f["B e. ~P %s" % KBLK], f["Q e. ~P %s" % KBLK], exm)
    p.done()


# ------------------------------------------------------------------ definitions and opaque declarations ; the base
DEw = "dom ( 1st ` w )"
VC_, VK, VY, VV = k88e.VC_, k88e.VK, k88e.VY, k88e.VV
JDER, DOKB, EDg, EOg, REST = k88e.JDER, k88e.DOKB, k88e.EDg, k88e.EOg, k88e.REST
CLx, NMw, QB, QP, Z0 = k88e.CLx, k88e.NMw, k88e.QB, k88e.QP, k88e.Z0
H3Hw = tsub(H3H, {"E": "w"})
KYHDEF_L = ["w e. %s" % YC, "B e. ~P %s" % KBLK, "Q e. ~P %s" % KBLK, H3Hw, tstr(REST)]
KYHDEF_C = "( %s /\\ %s )" % (TRIPLE(EDg, "B", "Q", YH), TRIPLE(EOg, "B", "Q", YH))


def gen_kyhdef():
    hl, labs = [], {}
    for x in KYHDEF_L:
        lab = "kyhdef.%d" % (len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P("kyhdef", "v2: an environment in the invariant with its records, extended by a definition or an opaque declaration, is in the invariant with the same records.", hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[tstr(REST)], REST)
    f.update(labs)
    y = c.st("sylib", [f["w e. %s" % YC], B.el_yc(p, "w")], "( w e. %s /\\ %s )" % (PGS, CLEf("w")))
    eP, cl = c.st("simpld", [y], "w e. %s" % PGS), c.st("simprd", [y], CLEf("w"))
    pg = c.st("sylib", [eP, B.el_pgs(p, "w")], "( w e. %s /\\ %s )" % (EV, B.PG("w")))
    eE = c.st("simpld", [pg], "w e. %s" % EV)
    sc = c.st("simpld", [c.st("simprd", [pg], B.PG("w"))], "w e. KScp")
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( w e. %s -> ( 1st ` w ) e. ~P %s )" % (EV, A.EV1))], "( 1st ` w ) e. ~P %s" % A.EV1), p.st("elpwi", [], "( ( 1st ` w ) e. ~P %s -> ( 1st ` w ) C_ %s )" % (A.EV1, A.EV1))],
              "( 1st ` w ) C_ %s" % A.EV1)
    d1 = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` w ) C_ %s -> %s C_ dom %s )" % (A.EV1, DEw, A.EV1))], "%s C_ dom %s" % (DEw, A.EV1))
    deo = c.st("sstrd", [d1, c.st("a1i", [p.st("dmxpss", [], "dom %s C_ _om" % A.EV1)], "dom %s C_ _om" % A.EV1)], "%s C_ _om" % DEw)
    HYPw = "( ( w e. %s /\\ w e. KScp ) /\\ %s )" % (EV, CLEf("w"))
    hw = c.st("jca", [c.st("jca", [eE, sc], "( w e. %s /\\ w e. KScp )" % EV), cl], HYPw)
    CL2 = "( %s /\\ %s )" % (CLx(VY), CLx(VV))
    CLNM = "( %s /\\ ( %s /\\ %s ) )" % (CL2, NMw(VY), NMw(VV))
    jd = c.st("simprd", [f[DOKB]], JDER)
    nd = c.st("simpld", [f[DOKB]], "-. %s e. %s" % (VC_, DEw))
    cn = c.st("syl2anc", [hw, jd, p.st("kderclo", [], "( ( %s /\\ %s ) -> %s )" % (HYPw, JDER, CLNM))], CLNM)
    dok = c.st("3jca", [nd, jd, cn], k6b.DOKf("w", VC_, VY, VV))
    q = c.st("a1i", [p.st("kenvcl", [], QP)], QP)
    BW = "A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % QB("w", "c", "k", "a", "b")
    q = c.st("mpd", [eP, c.st("syl", [q, p.st("rsp", [], "( %s -> ( w e. %s -> %s ) )" % (QP, PGS, BW))], "( w e. %s -> %s )" % (PGS, BW))], BW)
    q = rsp_at(p, c, "c", VC_, "_om", lambda x: "A. k e. _om A. a e. KEx A. b e. KEx %s" % QB("w", x, "k", "a", "b"), q, f["%s e. _om" % VC_])
    q = rsp_at(p, c, "k", VK, "_om", lambda x: "A. a e. KEx A. b e. KEx %s" % QB("w", VC_, x, "a", "b"), q, f["%s e. _om" % VK])
    q = rsp_at(p, c, "a", VY, "KEx", lambda x: "A. b e. KEx %s" % QB("w", VC_, VK, x, "b"), q, f["%s e. KEx" % VY])
    q = rsp_at(p, c, "b", VV, "KEx", lambda x: QB("w", VC_, VK, VY, x), q, f["%s e. KEx" % VV])
    PQ = "( %s e. %s /\\ %s e. %s )" % (EDg, PGS, EOg, PGS)
    pq = c.st("mpd", [dok, q], PQ)
    clab = c.st("simpld", [cn], CL2)
    KC = "( %s /\\ %s )" % (CLEf(EDg), CLEf(EOg))
    kc = c.st("syl2anc", [cl, clab, p.st("kcledef", [], "( ( %s /\\ %s ) -> %s )" % (CLEf("w"), CL2, KC))], KC)
    ycs = []
    for X, r_ in ((EDg, "simpld"), (EOg, "simprd")):
        m = c.st("jca", [c.st(r_, [pq], "%s e. %s" % (X, PGS)), c.st(r_, [kc], CLEf(X))], "( %s e. %s /\\ %s )" % (X, PGS, CLEf(X)))
        ycs.append(c.st("mpbird", [m, c.st("a1i", [B.el_yc(p, X)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, YC, X, PGS, CLEf(X)))], "%s e. %s" % (X, YC)))
    dds = []
    for X, ycl in zip((EDg, EOg), ycs):
        DEX = "dom ( 1st ` %s )" % X
        fs = first_sub(p, c, "w", X, yc_ev(p, c, X, ycl))
        dds.append(c.st("syl", [fs, p.st("dmss", [], "( ( 1st ` w ) C_ ( 1st ` %s ) -> %s C_ %s )" % (X, DEw, DEX))], "%s C_ %s" % (DEw, DEX)))
    # the model updated at the new name keeps the records
    MX = ("g1 KMod w", (REC(DEw, "B", "g1"), REC4b(DEw, "Q", "g1")))
    cx = Ctx(p, ("ph", MX))
    lc = lambda lab, x: cx.st("syl", [cx.get("ph"), lab], x)
    gk = cx.get("g1 KMod w")
    SEM = k6b.SEMVf("g1", VY, VV)
    SPRE = "A. z e. %s " % D1
    assert SEM.startswith(SPRE)
    SB = lambda z: tsub(SEM[len(SPRE):], {"z": z})
    VZ = k6b.VS("u0", Z0, "g1")

    def psem(c2):
        ch2 = [cx.H, c2.H]
        zz = c2.get("u0 e. %s" % D1)
        zd = c2.st("a1i", [p.st("simpri", [p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, kh.D2))], "%s e. %s" % (Z0, kh.D2))], "%s e. %s" % (Z0, kh.D2))
        ZZ = "( u0 e. %s /\\ %s e. %s )" % (D1, Z0, kh.D2)
        IVb, IVa = k6b.IV(VV, VZ), k6b.IV(VY, VZ)
        R = "( %s = %s /\\ %s e. %s )" % (IVb, IVb, IVb, IVa)
        vb, va = p.st("vex", [], "%s e. _V" % VV), p.st("vex", [], "%s e. _V" % VY)
        kn = c2.st("syl3anc", [up(p, gk, "g1 KMod w", ch2), up(p, lc(jd, JDER), JDER, ch2), c2.st("jca", [zz, zd], ZZ),
                               p.st("knilsem", [vb, vb, va], "( ( g1 KMod w /\\ %s /\\ %s ) -> %s )" % (JDER, ZZ, R))], R)
        assert SB("u0") == "%s e. %s" % (IVb, IVa)
        return c2.st("simprd", [kn], SB("u0"))
    sem = ral_intro(p, cx, "z", "u0", D1, SB, psem)
    HD = k6b.HDtf("g1", "w", VC_, VK, VY, VV)
    hl_ = {"g1 KMod w": gk, "w e. KScp": lc(sc, "w e. KScp"), "%s e. _om" % VC_: lc(f["%s e. _om" % VC_], "%s e. _om" % VC_), "-. %s e. %s" % (VC_, DEw): lc(nd, "-. %s e. %s" % (VC_, DEw)),
           "%s e. _om" % VK: lc(f["%s e. _om" % VK], "%s e. _om" % VK), "%s e. KEx" % VY: lc(f["%s e. KEx" % VY], "%s e. KEx" % VY), "%s e. KEx" % VV: lc(f["%s e. KEx" % VV], "%s e. KEx" % VV),
           CLx(VY): lc(c.st("simpld", [clab], CLx(VY)), CLx(VY)), CLx(VV): lc(c.st("simprd", [clab], CLx(VV)), CLx(VV)), SEM: sem}
    nmab = c.st("simprd", [cn], "( %s /\\ %s )" % (NMw(VY), NMw(VV)))
    hl_[NMw(VY)] = lc(c.st("simpld", [nmab], NMw(VY)), NMw(VY))
    hl_[NMw(VV)] = lc(c.st("simprd", [nmab], NMw(VV)), NMw(VV))
    hd = k88e.build_cj(p, cx, HD, hl_)
    TPg = k6b.TPf(VC_, VV, "g1")
    vc = p.st("vex", [], "%s e. _V" % VC_)
    tpV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % TPg)
    AGt = "A. o e. %s ( g1 ` o ) = ( %s ` o )" % (DEw, TPg)
    ag = cx.st("syl2anc", [lc(deo, "%s C_ _om" % DEw), lc(nd, "-. %s e. %s" % (VC_, DEw)),
                           p.st("kdefagr", [], "( ( %s C_ _om /\\ -. %s e. %s ) -> %s )" % (DEw, VC_, DEw, AGt))], AGt)
    gD = cx.st("syl", [gk, p.st("kmodd3", [], "( g1 KMod w -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    rb, r4 = cx.st("simpld", [cx.get(tstr(MX[1]))], REC(DEw, "B", "g1")), cx.st("simprd", [cx.get(tstr(MX[1]))], REC4b(DEw, "Q", "g1"))
    exms = []
    for X, lem, dd in ((EDg, "kdefmod", dds[0]), (EOg, "kopqmod", dds[1])):
        DEX = "dom ( 1st ` %s )" % X
        km = cx.st("syl", [hd, p.st(lem, [vc], "( %s -> %s KMod %s )" % (str(HD), TPg, X))], "%s KMod %s" % (TPg, X))
        tD = cx.st("syl", [km, p.st("kmodd3", [], "( %s KMod %s -> %s e. %s )" % (TPg, X, TPg, D3))], "%s e. %s" % (TPg, D3))
        labs_k = {"g1 e. %s" % D3: gD, "%s e. %s" % (TPg, D3): tD, "%s C_ %s" % (DEw, DEX): lc(dd, "%s C_ %s" % (DEw, DEX)), AGt: ag,
                  REC(DEw, "B", "g1"): rb, REC4b(DEw, "Q", "g1"): r4}
        rh, rq = keep(p, cx, TPg, labs_k, DEw, DEX)
        exms.append((EXMf(X, "B", "Q"), exm_intro(p, cx, X, "B", "Q", TPg, tpV, km, rh, rq)))
    BOTH = "( %s /\\ %s )" % (exms[0][0], exms[1][0])
    both = cx.st("jca", [exms[0][1], exms[1][1]], BOTH)
    ME = tstr(MX)
    bm = c.st("mpd", [f[H3Hw], p.st("exlimdv", [p.st("ex", [both], "( ph -> ( %s -> %s ) )" % (ME, BOTH))], "( ph -> ( %s -> %s ) )" % (H3Hw, BOTH))], BOTH)
    bpl, qpl = f["B e. ~P %s" % KBLK], f["Q e. ~P %s" % KBLK]
    m1 = yh_member(p, c, EDg, "B", "Q", ycs[0], bpl, qpl, c.st("simpld", [bm], exms[0][0]))
    m2 = yh_member(p, c, EOg, "B", "Q", ycs[1], bpl, qpl, c.st("simprd", [bm], exms[1][0]))
    c.st("jca", [m1, m2], KYHDEF_C)
    p.done()


KYHBASE_C = TRIPLE("E", "(/)", "(/)", YH)


def gen_kyhbase():
    p = P("kyhbase", "v2: an environment with structures with empty records is in the invariant of the environments with records of Step 4a and Step 4b blocks.")
    c = Ctx(p, "E e. KEnvF")
    g = c.get
    yc = c.st("syl", [g("E e. KEnvF"), p.st("sseli", [p.st("kenvfss", [], "KEnvF C_ %s" % YC)], "( E e. KEnvF -> E e. %s )" % YC)], "E e. %s" % YC)
    bp = c.st("a1i", [p.st("0elpw", [], "(/) e. ~P %s" % KBLK)], "(/) e. ~P %s" % KBLK)
    mo = c.st("simprd", [c.st("syl", [g("E e. KEnvF"), p.st("kenvfind", [], "( E e. KEnvF -> ( E e. KScp /\\ E. t t KMod E ) )")], "( E e. KScp /\\ E. t t KMod E )")], "E. t t KMod E")
    m0 = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = t0 -> ( t KMod E <-> t0 KMod E ) )")], "( E. t t KMod E <-> E. t0 t0 KMod E )")], "E. t0 t0 KMod E")
    R0 = RECS(DE, "(/)", "(/)", "t0")
    r0 = p.st("pm3.2i", [p.st("ral0", [], REC(DE, "(/)", "t0")), p.st("ral0", [], REC4b(DE, "(/)", "t0"))], R0)
    jr = p.st("jctr", [r0], "( t0 KMod E -> ( t0 KMod E /\\ %s ) )" % R0)
    EXM = EXMf("E", "(/)", "(/)")
    ex = c.st("syl", [m0, p.st("eximi", [jr], "( E. t0 t0 KMod E -> %s )" % EXM)], EXM)
    yh_member(p, c, "E", "(/)", "(/)", yc, bp, bp, ex)
    p.done()


if __name__ == "__main__":
    gen_steps()
    gen_kyhn()
    gen_kyhdef()
    gen_kyhbase()
    open("k91c.msrc", "w").write("\n".join(kh.L) + "\n")
