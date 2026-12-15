#!/usr/bin/env python3
"""Step 4d (k88, third part): the invariant of the environments with nested
declarations and the nested step.  An environment comes with a record of
blocks ( ` B ` , blocks of Step 4a's form in the set ` KBLK ` ); the
invariant ` YG ` : the environment is scoped, has a model and closed
entries, and some model keeps the record ( ` REC ` ).  ADMNG: the nested
declaration's conditions as the environment relation states them (Step
4c's admissibility of the auxiliary block as for a mutual block, the
nested data's conditions, every recorded block of an auxiliary former in
the record, the recursors' level count a natural number).  krecw: the
recorded blocks' formers and constructors have their canonical values at a
model that keeps the record.  knenvestep: an environment in the invariant
with its record, extended by a nested declaration that meets ADMNG, is in
the invariant with the same record ( ` kndev ` , ` kndscp ` , ` kndcl ` ,
` knstep ` with the agreement on the old names, ` krecag ` ).  Deduction
form: the hypotheses are ` ( ph -> A ) ` , so the steps carry the short
antecedent ` ph ` .  Writes k88c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k19a import PM
from k33a import split_tree
from k44m import grp
from k41h import NF
import k22a as A
import k22b as B
import k51b
import k52a
import k52b
import k52c
from k82c import DE
from k86c import XN1, XN2, EXTN
from k87h import WB, RECT, RECTC, RG
import k87k
import k87m
import k87n
from k88a import REC, RECd, BODY, IVb, CVA, KRECAG_H, KRECAG_C
del kh.L[:]

EV, YC, PGS, CLEf = A.EV, A.YC, A.PGS, A.CLEf
KBLK = "( ( _om X. KEx ) X. ( ( _om X. _om ) X. ( _om X. ~P ( _om X. ( _om X. ( KEx X. _om ) ) ) ) ) )"
YGb = lambda e, b, t: "( ( %s e. %s /\\ %s e. ~P %s ) /\\ E. %s ( %s KMod %s /\\ %s ) )" % (e, YC, b, KBLK, t, t, e, REC("dom ( 1st ` %s )" % e, b, t))
YG = "{ <. i0 , j0 >. | %s }" % YGb("i0", "j0", "t0")
WBC = "A. t1 e. %s ( -. t1 e. N -> %s e. B )" % (NF, WB("t1"))
KDQ = 'K" e. _om'
ADMN = k87k.ADMN
KMX = set(k51b.KMADM_L)
NESTED = [x for x in ADMN if x not in KMX and x not in (RECT, RECTC)]
assert RECT in ADMN and RECTC in ADMN
ADMNG_L = []
for _x in list(k52c.ADMM_L) + NESTED + [WBC, KDQ]:
    if _x not in ADMNG_L:
        ADMNG_L.append(_x)
ADMNG_t = grp(ADMNG_L)
ADMNG = tstr(ADMNG_t)
for _v in ("i0", "j0", "t0", "g1", "h1"):
    assert _v not in ADMNG.split() and _v not in EXTN.split(), _v

# ------------------------------------------------------------------ krecw
KRECW_H = (WBC, REC("Y", "B", "T"))
KRECW_C = "( %s /\\ %s )" % (RECT, RECTC)
assert RECT == RG(IVb(WB("t1"), "T")) and RECTC == RG(CVA(WB("t1"), "T"))


def gen_krecw():
    p = P("krecw", "The recorded blocks of a nested declaration's auxiliary formers have their canonical values at a model that keeps the record.")
    c = Ctx(p, KRECW_H)
    used = set(c.H.split()) | set(KRECW_C.split())
    TV, YV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][:2]
    W = WB(TV)
    C2 = "( %s /\\ %s )" % (IVb(W, "T"), CVA(W, "T"))
    s3 = p.st("simp3", [], "( %s -> %s )" % (BODY("Y", W, "T", YV), C2))
    cb = p.st("cbvrexvw", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BODY("Y", W, "T", "y0"), BODY("Y", W, "T", YV)))], "( %s <-> E. %s e. %s %s )" % (RECd("Y", W, "T"), YV, PM, BODY("Y", W, "T", YV)))
    rl = p.st("rexlimiv", [p.st("a1i", [s3], "( %s e. %s -> ( %s -> %s ) )" % (YV, PM, BODY("Y", W, "T", YV), C2))], "( E. %s e. %s %s -> %s )" % (YV, PM, BODY("Y", W, "T", YV), C2))
    rc = p.st("sylbi", [cb, rl], "( %s -> %s )" % (RECd("Y", W, "T"), C2))
    outs = {}

    def part(sel, F):
        def pr(c2):
            G = "-. %s e. N" % TV
            c3 = Ctx(p, (c2.t, G))
            wb = rsp_at(p, c3, "t1", TV, NF, lambda t: "( -. %s e. N -> %s e. B )" % (t, WB(t)), c3.get(WBC), c3.get("%s e. %s" % (TV, NF)))
            wB = c3.st("mpd", [c3.get(G), wb], "%s e. B" % W)
            rd = rsp_at(p, c3, "w0", W, "B", lambda w: RECd("Y", w, "T"), c3.get(REC("Y", "B", "T")), wB)
            x = c3.st(sel, [c3.st("syl", [rd, rc], C2)], F(TV))
            return p.st("ex", [x], "( %s -> ( %s -> %s ) )" % (c2.H, G, F(TV)))
        return ral_intro(p, c, "t1", TV, NF, lambda t: "( -. %s e. N -> %s )" % (t, F(t)), pr)
    outs[RECT] = part("simpld", lambda t: IVb(WB(t), "T"))
    outs[RECTC] = part("simprd", lambda t: CVA(WB(t), "T"))
    c.st("jca", [outs[RECT], outs[RECTC]], KRECW_C)
    p.done()


# ------------------------------------------------------------------ knenvestep
DEN = "dom ( 1st ` %s )" % EXTN
EXM = "E. t0 ( t0 KMod %s /\\ %s )" % (EXTN, REC(DEN, "B", "t0"))
H3 = "E. g1 ( g1 KMod E /\\ %s )" % REC(DE, "B", "g1")
KNENV_L = ["E e. %s" % YC, "B e. ~P %s" % KBLK, H3, ADMNG]
KNENV_C = "<. %s , B >. e. %s" % (EXTN, YG)


def gen_knenvestep():
    hl, labs = [], {}
    for x in KNENV_L:
        lab = "knenvestep.%d" % (len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P("knenvestep", "v1: an environment in the invariant with its record of blocks, extended by a nested inductive declaration that meets the environment relation's conditions, is in the invariant with the same record.", hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[ADMNG], ADMNG_t)
    for x in KNENV_L:
        f[x] = labs[x]
    # the old environment
    y = c.st("sylib", [f["E e. %s" % YC], B.el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), B.el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, B.PG("E")))
    eE = c.st("simpld", [pg], "E e. %s" % EV)
    f["E e. %s" % EV] = eE
    f["E e. KScp"] = c.st("simpld", [c.st("simprd", [pg], B.PG("E"))], "E e. KScp")
    f["%s e. %s" % (DE, PM)] = B.dom_pm(p, c, eE)
    f[A.CLEp("E")] = c.st("sylib", [c.st("simprd", [y], CLEf("E")), p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    f[k52b.MKALL] = kasm.apply(p, c, "kmmkall", k52b.KMMKALL_H, k52b.MKALL, f)
    f[k52b.PEREXF] = kasm.apply(p, c, "kmperex", k52b.KMPEREX_H, k52b.PEREXF, f)
    split_tree(p, c, kasm.apply(p, c, "kmrtgx", k52b.KMRTGX_H, k52b.KMRTGX, f), grp([k52b.GG2, k52b.GH2, k52b.A1K, k52b.A1P]), f)
    # the extended environment
    ev = kasm.apply(p, c, "kndev", k87n.KNDEV_H, k87n.KNDEV_C, f)
    sc = kasm.apply(p, c, "kndscp", k87m.KNDSCP_H, k87m.KNDSCP_C, f)
    cl = kasm.apply(p, c, "kndcl", k87n.KNDCL_H, k87n.KNDCL_C, f)
    # a model of the extended environment that keeps the record
    MX = ("g1 KMod E", REC(DE, "B", "g1"))
    cx = Ctx(p, ("ph", MX))
    fetch = lambda x: cx.st("syl", [cx.get("ph"), f[x]], x)
    kw = kasm.apply(p, cx, "krecw", tinst(KRECW_H, {"Y": DE, "T": "g1"}), tinst(KRECW_C, {"T": "g1"}), {WBC: fetch(WBC), REC(DE, "B", "g1"): cx.get(REC(DE, "B", "g1"))})
    RTg, RCg = tsub(RECT, {"T": "g1"}), tsub(RECTC, {"T": "g1"})
    sp = {RTg: cx.st("simpld", [kw], RTg), RCg: cx.st("simprd", [kw], RCg), "g1 KMod E": cx.get("g1 KMod E")}
    refs = []
    for x in ADMN:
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
    fr = {"g1 e. %s" % D3: gD, "h1 e. %s" % D3: up(p, cl1.get("h1 e. %s" % D3), "h1 e. %s" % D3, [cl1.H, cm.H]), "%s C_ %s" % (DE, DEN): cm.st("syl", [cm.get("ph"), dd], "%s C_ %s" % (DE, DEN)),
          AGg: cm.st("simprd", [cm.get(GB("h1"))], AGg), REC(DE, "B", "g1"): cm.get(REC(DE, "B", "g1"))}
    sbr = {"T": "g1", "U": "h1", "Y": DE, "Z": DEN}
    rh = kasm.apply(p, cm, "krecag", tinst(KRECAG_H, sbr), tsub(KRECAG_C, sbr), fr)
    BX = lambda v: "( %s KMod %s /\\ %s )" % (v, EXTN, REC(DEN, "B", v))
    hm = cm.st("simpld", [cm.get(GB("h1"))], "h1 KMod %s" % EXTN)
    ex = cm.st("syl", [cm.st("jca", [hm, rh], BX("h1")), p.st("spcev", [p.st("vex", [], "h1 e. _V"), p.st("!cong", [], "( t0 = h1 -> ( %s <-> %s ) )" % (BX("t0"), BX("h1")))], "( %s -> %s )" % (BX("h1"), EXM))], EXM)
    r1 = p.st("rexlimdva", [p.st("ex", [ex], "( %s -> ( %s -> %s ) )" % (cl1.H, GB("h1"), EXM))], "( %s -> ( E. h1 e. %s %s -> %s ) )" % (cx.H, D3, GB("h1"), EXM))
    mx = cx.st("mpd", [kh1, r1], EXM)
    ME = "( g1 KMod E /\\ %s )" % REC(DE, "B", "g1")
    exm = c.st("mpd", [f[H3], p.st("exlimdv", [p.st("ex", [mx], "( ph -> ( %s -> %s ) )" % (ME, EXM))], "( ph -> ( %s -> %s ) )" % (H3, EXM))], EXM)
    # the invariant
    KX = "E. t0 t0 KMod %s" % EXTN
    km = c.st("syl", [exm, p.st("exsimpl", [], "( %s -> %s )" % (EXM, KX))], KX)
    KXt = "E. t t KMod %s" % EXTN
    kt = c.st("sylib", [km, p.st("cbvexvw", [p.st("!cong", [], "( t0 = t -> ( t0 KMod %s <-> t KMod %s ) )" % (EXTN, EXTN))], "( %s <-> %s )" % (KX, KXt))], KXt)
    assert B.PG(EXTN) == "( %s e. KScp /\\ %s )" % (EXTN, KXt)
    pgs = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sc, kt], B.PG(EXTN))], "( %s e. %s /\\ %s )" % (EXTN, EV, B.PG(EXTN))), c.st("a1i", [k52c.el_pgsz(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, PGS, EXTN, EV, B.PG(EXTN)))], "%s e. %s" % (EXTN, PGS))
    yc = c.st("mpbird", [c.st("jca", [pgs, cl], "( %s e. %s /\\ %s )" % (EXTN, PGS, k52a.CLEq(EXTN))), c.st("a1i", [k52c.el_ycq(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, YC, EXTN, PGS, k52a.CLEq(EXTN)))], "%s e. %s" % (EXTN, YC))
    body = c.st("jca", [c.st("jca", [yc, f["B e. ~P %s" % KBLK]], "( %s e. %s /\\ B e. ~P %s )" % (EXTN, YC, KBLK)), exm], YGb(EXTN, "B", "t0"))
    bV = c.st("syl", [f["B e. ~P %s" % KBLK], p.st("elex", [], "( B e. ~P %s -> B e. _V )" % KBLK)], "B e. _V")
    eq1 = p.st("!cong", [], "( i0 = %s -> ( %s <-> %s ) )" % (EXTN, YGb("i0", "j0", "t0"), YGb(EXTN, "j0", "t0")))
    eq2 = p.st("!cong", [], "( j0 = B -> ( %s <-> %s ) )" % (YGb(EXTN, "j0", "t0"), YGb(EXTN, "B", "t0")))
    op = p.st("opelopabg", [eq1, eq2], "( ( %s e. _V /\\ B e. _V ) -> ( %s <-> %s ) )" % (EXTN, KNENV_C, YGb(EXTN, "B", "t0")))
    eqv = c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % EXTN)], "%s e. _V" % EXTN), bV, op], "( %s <-> %s )" % (KNENV_C, YGb(EXTN, "B", "t0")))
    c.st("mpbird", [body, eqv], KNENV_C)
    p.done()


if __name__ == "__main__":
    gen_krecw()
    gen_knenvestep()
    open("k88c.msrc", "w").write("\n".join(kh.L) + "\n")
