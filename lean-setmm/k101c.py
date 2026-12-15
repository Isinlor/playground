#!/usr/bin/env python3
"""v2 (k101, third part): the nested step for the environments with records
of Step 4a and Step 4b blocks, with auxiliary formers whose blocks are
recorded among the Step 4b blocks ( ` K ` ).

ADMNGW: the nested declaration's conditions as the environment relation
states them: Step 4c's admissibility of the auxiliary block as for a
mutual block, the syntactic conditions of ` knstepw ` , every auxiliary
former outside ` K ` with its block in the record of Step 4a blocks and
every one in ` K ` with its block in the record of Step 4b blocks, the
recursors' level count a natural number.  krecwn: the recorded Step 4a
blocks' formers and constructors have their canonical values at a model
that keeps the record.  kchw: a model that keeps the record of Step 4b
blocks has a witness for every auxiliary former in ` K ` , chosen as one
function on the formers (the axiom of choice, ac6sg ).  kyhnw: an
environment in the invariant with its records, extended by a nested
declaration that meets ADMNGW, is in the invariant with the same records
( knstepw with the witnesses, krec4bk at each former in ` K ` , and the
records kept as in k91c's kyhn ).  Deduction form: the hypotheses are
` ( ph -> A ) ` .  Writes k101c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D3, up
from k13c import ral_intro, rsp_at
from k19a import PM
from k33a import split_tree
from k44m import grp
from k41h import NF, Os
import k22a as A
import k22b as B
import k52a
import k52b
import k52c
import k86c
import k87m
import k87n
from k87h import WB
from k88a import REC, RECd, BODY, IVb, CVA
from k88c import YC, KBLK, KDQ
from k91a import REC4b, RECd4b, BODY4b, BODY4bt
from k91c import YH, H3H, EXMf, TRIPLE, keep, exm_intro, yh_member
from k100f import GN, GK, RGg, RECTn, RECTCn, RECTk, RECTCk, SW
import k100g
import k100h
import k100j
import k101b
del kh.L[:]

EV, PGS, CLEf = A.EV, A.PGS, A.CLEf
DE = "dom ( 1st ` E )"
YPM = "%s e. %s" % (DE, PM)

# ------------------------------------------------------------------ the conditions
ADMN = k100j.ADMN
KMX = set(k100j.KMADM_L)
SEM = [x for x in ADMN if x not in KMX and {"T", 'S"'} & set(x.split())]
NESTEDW = [x for x in ADMN if x not in KMX and x not in SEM]
OJ = Os("j1")
S72 = RGg(GK, "%s e. %s" % (SW("t1"), D3))
S57 = "A. j1 e. dom ( 2nd ` ( 2nd ` D ) ) ( %s -> %s e. %s )" % (GK(OJ), SW(OJ), D3)
SEMX = ["T e. %s" % D3, RECTn, RECTCn, RECTk, RECTCk, k100g.XEQk, S72, S57] + list(k100h.GENS)
assert sorted(SEM) == sorted(SEMX), [x[:80] for x in set(SEM) ^ set(SEMX)]
assert "T KMod E" in KMX and not [x for x in KMX if x != "T KMod E" and {"T", 'S"'} & set(x.split())]
WBCn = RGg(GN, "%s e. B" % WB("t1"))
WBCk = RGg(GK, "%s e. Q" % WB("t1"))
ADMNGW_L = []
for _x in list(k52c.ADMM_L) + NESTEDW + [WBCn, WBCk, KDQ]:
    if _x not in ADMNGW_L:
        ADMNGW_L.append(_x)
ADMNGW_t = grp(ADMNGW_L)
ADMNGW = tstr(ADMNGW_t)
CND7 = "A. o e. dom ( 2nd ` ( 2nd ` D ) ) %s e. %s" % (Os("o"), NF)
assert CND7 in ADMN
assert "Q" in ADMNGW.split()
for _v in ("i0", "j0", "l0", "t0", "g1", "h1", 'S"', "T"):
    assert _v not in ADMNGW.split() and _v not in k86c.EXTN.split(), _v

# ------------------------------------------------------------------ krecwn
KRECWN_H = (WBCn, REC("Y", "B", "T"))
KRECWN_C = "( %s /\\ %s )" % (RECTn, RECTCn)
assert RECTn == RGg(GN, IVb(WB("t1"), "T")) and RECTCn == RGg(GN, CVA(WB("t1"), "T"))


def gen_krecwn():
    p = P("krecwn", "v2: the recorded blocks of a nested declaration's auxiliary formers outside ` K ` have their canonical values at a model that keeps the record of Step 4a blocks.")
    c = Ctx(p, KRECWN_H)
    used = set(c.H.split()) | set(KRECWN_C.split())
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
            G = GN(TV)
            c3 = Ctx(p, (c2.t, G))
            wb = rsp_at(p, c3, "t1", TV, NF, lambda t: "( %s -> %s e. B )" % (GN(t), WB(t)), c3.get(WBCn), c3.get("%s e. %s" % (TV, NF)))
            wB = c3.st("mpd", [c3.get(G), wb], "%s e. B" % W)
            rd = rsp_at(p, c3, "w0", W, "B", lambda w: RECd("Y", w, "T"), c3.get(REC("Y", "B", "T")), wB)
            x = c3.st(sel, [c3.st("syl", [rd, rc], C2)], F(TV))
            return p.st("ex", [x], "( %s -> ( %s -> %s ) )" % (c2.H, G, F(TV)))
        return ral_intro(p, c, "t1", TV, NF, lambda t: "( %s -> %s )" % (GN(t), F(t)), pr)
    outs[RECTn] = part("simpld", lambda t: IVb(WB(t), "T"))
    outs[RECTCn] = part("simprd", lambda t: CVA(WB(t), "T"))
    c.st("jca", [outs[RECTn], outs[RECTCn]], KRECWN_C)
    p.done()


# ------------------------------------------------------------------ kchw
FVS = [v for v in ("v1", "q1", "k1", "p1", "w1", "x1", "f1", "s1")
       if v not in set(ADMNGW.split()) | set(" ".join(ADMN).split()) | set(k100j.GOAL.split()) | set(BODY4b("Y", WB("t1"), "s0", "T", "y0").split())]
FV = FVS[0]
FT = lambda t: "( %s ` %s )" % (FV, t)
RX = lambda t, s, y: BODY4b("Y", WB(t), s, "T", y)
assert "s0" not in RX("t1", FT("t1"), "y0").split() and FV not in RX("t1", "s0", "y0").split()
PROPb = lambda t, s: "( %s -> E. y0 e. %s %s )" % (GK(t), PM, RX(t, s, "y0"))
PROP = "A. t1 e. %s %s" % (NF, PROPb("t1", FT("t1")))
FFN = "%s : %s --> %s" % (FV, NF, D3)
KCHW_H = (WBCk, REC4b("Y", "Q", "T"), "T e. %s" % D3)
KCHW_C = "E. %s ( %s /\\ %s )" % (FV, FFN, PROP)


def gen_kchw():
    p = P("kchw", "v2: a model that keeps the record of Step 4b blocks has, for the auxiliary formers in ` K ` of a nested declaration, witnesses chosen by one function on the formers.")
    c = Ctx(p, KCHW_H)
    g = c.get
    used = set(c.H.split()) | set(KCHW_C.split())
    TV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][0]
    n0 = c.st("syl", [g("T e. %s" % D3), p.st("ne0i", [], "( T e. %s -> %s =/= (/) )" % (D3, D3))], "%s =/= (/)" % D3)
    R2 = lambda t: "E. s0 e. %s E. y0 e. %s %s" % (D3, PM, RX(t, "s0", "y0"))
    EXS = lambda t: "E. s0 e. %s %s" % (D3, PROPb(t, "s0"))

    def pt(c2):
        c3 = Ctx(p, (c2.t, GK(TV)))
        wb = rsp_at(p, c3, "t1", TV, NF, lambda t: "( %s -> %s e. Q )" % (GK(t), WB(t)), c3.get(WBCk), c3.get("%s e. %s" % (TV, NF)))
        wQ = c3.st("mpd", [c3.get(GK(TV)), wb], "%s e. Q" % WB(TV))
        rd = rsp_at(p, c3, "w0", WB(TV), "Q", lambda w: RECd4b("Y", w, "T"), c3.get(REC4b("Y", "Q", "T")), wQ)
        R1 = RECd4b("Y", WB(TV), "T")
        assert R1 == "E. y0 e. %s E. s0 e. %s %s" % (PM, D3, RX(TV, "s0", "y0"))
        rc = c3.st("sylib", [rd, p.st("rexcom", [], "( %s <-> %s )" % (R1, R2(TV)))], R2(TV))
        i1 = p.st("ex", [rc], "( %s -> ( %s -> %s ) )" % (c2.H, GK(TV), R2(TV)))
        EQ = "( %s <-> ( %s -> %s ) )" % (EXS(TV), GK(TV), R2(TV))
        eq = c2.st("syl", [up(p, n0, "%s =/= (/)" % D3, [c.H, c2.H]), p.st("r19.37zv", [], "( %s =/= (/) -> %s )" % (D3, EQ))], EQ)
        return c2.st("mpbird", [i1, eq], EXS(TV))
    al = ral_intro(p, c, "t1", TV, NF, EXS, pt)
    nv = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    ALL = "A. t1 e. %s %s" % (NF, EXS("t1"))
    ac = p.st("ac6sg", [p.st("!cong", [], "( s0 = %s -> ( %s <-> %s ) )" % (FT("t1"), PROPb("t1", "s0"), PROPb("t1", FT("t1"))))],
              "( %s e. _V -> ( %s -> %s ) )" % (NF, ALL, KCHW_C))
    c.st("syl", [al, p.st("ax-mp", [nv, ac], "( %s -> %s )" % (ALL, KCHW_C))], KCHW_C)
    p.done()


# ------------------------------------------------------------------ kyhnw
EXTN, XN1, XN2 = k86c.EXTN, k86c.XN1, k86c.XN2
DEN = "dom ( 1st ` %s )" % EXTN
KYHNW_L = ["E e. %s" % YC, "B e. ~P %s" % KBLK, "Q e. ~P %s" % KBLK, H3H, ADMNGW]
KYHNW_C = TRIPLE(EXTN, "B", "Q", YH)
SM = {"T": "g1", 'S"': FV}
GOALW = tsub(k100j.GOAL, SM)
assert 'S"' not in k100j.GOAL.split()
# krec4bk at a former t of K , with the chosen witness
KMt = lambda t, y: {"Y": DE, "W": WB(t), "S": FT(t), "T": "g1", "y": y}
KR6 = lambda t: tinst(grp(k101b.KR4K_L), KMt(t, "y0"))
assert tinst(k101b.KR4K_H[0], KMt("t1", "y0")) == BODY4bt(DE, WB("t1"), FT("t1"), "g1", "y0")
KR6L = lambda t: leaves(KR6(t))
assert [RGg(GK, x) for x in (KR6L("t1")[0], KR6L("t1")[1])] == [tsub(RECTk, SM), tsub(RECTCk, SM)]
assert [RGg(GK, x) for x in KR6L("t1")[3:]] == [tsub(x, SM) for x in k100h.GENS]
XQB = KR6L("t1")[2]
assert XQB.startswith("A. z0 e. %s " % D1)
XQBb = XQB[len("A. z0 e. %s " % D1):]
assert tsub(k100g.XEQk, SM) == "A. z0 e. %s %s" % (D1, RGg(GK, XQBb))


def proj(p, t, x):
    """|- ( tstr ( t ) -> x ) for a leaf x of the tuple tree t"""
    if isinstance(t, str):
        assert t == x
        return p.st("id", [], "( %s -> %s )" % (x, x))
    for i, s in enumerate(t):
        if x in leaves(s):
            rule = ("simpl", "simpr")[i] if len(t) == 2 else ("simp1", "simp2", "simp3")[i]
            first = p.st(rule, [], "( %s -> %s )" % (tstr(t), tstr(s)))
            return first if isinstance(s, str) else p.st("syl", [first, proj(p, s, x)], "( %s -> %s )" % (tstr(t), x))
    raise KeyError(x[:200])


def wit_d3(p, c2, t, tl):
    """( c2.H -> ( GK ( t ) -> ( FV ` t ) e. D3 ) ) from tl : ( c2.H -> t e. NF ) and the choice in c2"""
    fv = c2.st("syl2anc", [c2.get(FFN), tl, p.st("ffvelcdm", [], "( ( %s /\\ %s e. %s ) -> %s e. %s )" % (FFN, t, NF, FT(t), D3))], "%s e. %s" % (FT(t), D3))
    return c2.st("a1d", [fv], "( %s -> %s e. %s )" % (GK(t), FT(t), D3))


def gen_kyhnw():
    hl, labs = [], {}
    for x in KYHNW_L:
        lab = "kyhnw.%d" % (len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P("kyhnw", "v2: an environment in the invariant with its records, extended by a nested inductive declaration that meets the environment relation's conditions (the blocks of its auxiliary formers in ` K ` recorded among the Step 4b blocks, of the others among the Step 4a blocks), is in the invariant with the same records.", hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[ADMNGW], ADMNGW_t)
    for x in KYHNW_L:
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
    # a model of the old environment that keeps the records
    MX = ("g1 KMod E", (REC(DE, "B", "g1"), REC4b(DE, "Q", "g1")))
    cx = Ctx(p, ("ph", MX))
    fetch = lambda x: cx.st("syl", [cx.get("ph"), f[x]], x)
    gD = cx.st("syl", [cx.get("g1 KMod E"), p.st("kmodd3", [], "( g1 KMod E -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    RTg, RCg = tsub(RECTn, {"T": "g1"}), tsub(RECTCn, {"T": "g1"})
    kw = kasm.apply(p, cx, "krecwn", tinst(KRECWN_H, {"Y": DE, "T": "g1"}), "( %s /\\ %s )" % (RTg, RCg), {WBCn: fetch(WBCn), REC(DE, "B", "g1"): cx.get(REC(DE, "B", "g1"))})
    MCH = {"Y": DE, "T": "g1"}
    CHO = tsub(KCHW_C, MCH)
    chl = kasm.apply(p, cx, "kchw", tinst(KCHW_H, MCH), CHO, {WBCk: fetch(WBCk), REC4b(DE, "Q", "g1"): cx.get(REC4b(DE, "Q", "g1")), "g1 e. %s" % D3: gD})
    PROPg = tsub(PROP, MCH)
    assert CHO == "E. %s ( %s /\\ %s )" % (FV, FFN, PROPg)
    # the witnesses chosen
    cf = Ctx(p, (cx.t, (FFN, PROPg)))
    chf = [cx.H, cf.H]
    sp = {"g1 KMod E": cf.get("g1 KMod E"), "g1 e. %s" % D3: up(p, gD, "g1 e. %s" % D3, chf), RTg: cf.st("simpld", [up(p, kw, "( %s /\\ %s )" % (RTg, RCg), chf)], RTg),
          RCg: cf.st("simprd", [up(p, kw, "( %s /\\ %s )" % (RTg, RCg), chf)], RCg)}
    # fresh names apart from the hypotheses' , which ph stands for where kyhnw is applied
    used = set(cf.H.split()) | set(" ".join(KR6L("t1")).split()) | set(tstr(k101b.KR4K_H).split()) | set(k101b.KR4K_C.split()) | set(" ".join(KYHNW_L).split())
    TV, YV, JV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1", "w1", "s1", "f1") if v not in used][:3]
    PRb = lambda t: "( %s -> E. y0 e. %s %s )" % (GK(t), PM, BODY4b(DE, WB(t), FT(t), "g1", "y0"))
    assert PROPg == "A. t1 e. %s %s" % (NF, PRb("t1"))
    K6 = lambda t: "( %s -> %s )" % (GK(t), tstr(KR6(t)))

    def pk(c2):
        ch2 = [c.H, cx.H, cf.H, c2.H]
        c3 = Ctx(p, (c2.t, GK(TV)))
        pr = rsp_at(p, c3, "t1", TV, NF, PRb, c3.get(PROPg), c3.get("%s e. %s" % (TV, NF)))
        BY = lambda yv: BODY4b(DE, WB(TV), FT(TV), "g1", yv)
        e0 = c3.st("mpd", [c3.get(GK(TV)), pr], "E. y0 e. %s %s" % (PM, BY("y0")))
        e1 = c3.st("sylib", [e0, p.st("cbvrexvw", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BY("y0"), BY(YV)))], "( E. y0 e. %s %s <-> E. %s e. %s %s )" % (PM, BY("y0"), YV, PM, BY(YV)))],
                    "E. %s e. %s %s" % (YV, PM, BY(YV)))
        c4a = Ctx(p, (c3.t, "%s e. %s" % (YV, PM)))
        c4 = Ctx(p, (c4a.t, BODY4bt(DE, WB(TV), FT(TV), "g1", YV)))
        ch4 = ch2 + [c3.H, c4a.H, c4.H]
        KC = tstr(tinst(grp(k101b.KR4K_L), KMt(TV, YV)))
        facts = {YPM: up(p, f[YPM], YPM, ch4), "%s e. _V" % WB(TV): c4.st("a1i", [p.st("fvex", [], "%s e. _V" % WB(TV))], "%s e. _V" % WB(TV)),
                 "g1 e. %s" % D3: up(p, sp["g1 e. %s" % D3], "g1 e. %s" % D3, [cf.H, c2.H, c3.H, c4a.H, c4.H])}
        kr = kasm.apply(p, c4, "krec4bk", tinst(k101b.KR4K_H, KMt(TV, YV)), KC, facts)
        assert KC == tstr(KR6(TV))
        k1 = p.st("ex", [kr], "( %s -> ( %s -> %s ) )" % (c4a.H, BY(YV), KC))
        k2 = p.st("rexlimdva", [k1], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c3.H, YV, PM, BY(YV), KC))
        k3 = c3.st("mpd", [e1, k2], KC)
        return p.st("ex", [k3], "( %s -> ( %s -> %s ) )" % (c2.H, GK(TV), KC))
    k6 = ral_intro(p, cf, "t1", TV, NF, K6, pk)
    K6A = "A. t1 e. %s %s" % (NF, K6("t1"))
    KL = KR6L("t1")
    got = []
    for x in KL:
        pr = p.st("imim2i", [proj(p, KR6("t1"), x)], "( %s -> ( %s -> %s ) )" % (K6("t1"), GK("t1"), x))
        G1 = RGg(GK, x)
        got.append(cf.st("syl", [k6, p.st("ralimi", [pr], "( %s -> %s )" % (K6A, G1))], G1))
    for i in (0, 1, 3, 4, 5):
        sp[RGg(GK, KL[i])] = got[i]
    # the parameter valuations : the level valuation outermost
    XB = lambda t: "( %s -> %s )" % (GK(t), XQBb)
    R21 = p.st("r19.21v", [], "( A. z0 e. %s %s <-> ( %s -> %s ) )" % (D1, XB("t1"), GK("t1"), XQB))
    AZ = "A. t1 e. %s A. z0 e. %s %s" % (NF, D1, XB("t1"))
    xz = cf.st("sylibr", [got[2], p.st("ralbii", [R21], "( %s <-> %s )" % (AZ, RGg(GK, XQB)))], AZ)
    XEQg = tsub(k100g.XEQk, SM)
    sp[XEQg] = cf.st("sylib", [xz, p.st("ralcom", [], "( %s <-> %s )" % (AZ, XEQg))], XEQg)
    # the witnesses lie in D3
    sp[tsub(S72, SM)] = ral_intro(p, cf, "t1", TV, NF, lambda t: "( %s -> %s e. %s )" % (GK(t), FT(t), D3), lambda c2: wit_d3(p, c2, TV, c2.get("%s e. %s" % (TV, NF))))
    MJ = "dom ( 2nd ` ( 2nd ` D ) )"
    c7 = up(p, fetch(CND7), CND7, [cx.H, cf.H])

    def pj(c2):
        oN = rsp_at(p, c2, "o", JV, MJ, lambda o: "%s e. %s" % (Os(o), NF), up(p, c7, CND7, [cf.H, c2.H]), c2.get("%s e. %s" % (JV, MJ)))
        return wit_d3(p, c2, Os(JV), oN)
    sp[tsub(S57, SM)] = ral_intro(p, cf, "j1", JV, MJ, lambda j: "( %s -> %s e. %s )" % (GK(Os(j)), FT(Os(j)), D3), pj)
    assert sorted(sp) == sorted(tsub(x, SM) for x in SEM + ["T KMod E"])
    refs = []
    for x in ADMN:
        refs.append(sp[tsub(x, SM)] if x in SEM or x == "T KMod E" else up(p, fetch(x), x, [cx.H, cf.H]))
    ks = p.st("knstepw", refs, "( %s -> %s )" % (cf.H, GOALW))
    e1 = p.st("ex", [ks], "( %s -> ( ( %s /\\ %s ) -> %s ) )" % (cx.H, FFN, PROPg, GOALW))
    e2 = p.st("exlimdv", [e1], "( %s -> ( %s -> %s ) )" % (cx.H, CHO, GOALW))
    gw = cx.st("mpd", [chl, e2], GOALW)
    # a model of the extended environment that keeps the records ( as kyhn )
    GPRE = "E. l e. %s " % D3
    assert GOALW.startswith(GPRE)
    GB = lambda v: tsub(GOALW[len(GPRE):], {"l": v})
    kh1 = cx.st("sylib", [gw, p.st("cbvrexvw", [p.st("!cong", [], "( l = h1 -> ( %s <-> %s ) )" % (GB("l"), GB("h1")))], "( %s <-> E. h1 e. %s %s )" % (GOALW, D3, GB("h1")))], "E. h1 e. %s %s" % (D3, GB("h1")))
    cl1 = Ctx(p, (cx.t, "h1 e. %s" % D3))
    cm = Ctx(p, (cl1.t, GB("h1")))
    chm = [cx.H, cl1.H, cm.H]
    AGg = "A. o e. %s ( g1 ` o ) = ( h1 ` o )" % DE
    assert GB("h1") == "( h1 KMod %s /\\ %s )" % (EXTN, AGg)
    gDm = cm.st("syl", [up(p, cx.get("g1 KMod E"), "g1 KMod E", chm), p.st("kmodd3", [], "( g1 KMod E -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    A1 = "( ( 1st ` E ) u. %s )" % XN1
    B1 = "( ( 2nd ` E ) u. %s )" % XN2
    assert EXTN == "<. %s , %s >." % (A1, B1)
    x1V, x2V = k87m.sets(p, c, f["N e. _V"])
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = c.st("syl2anc", [a1V, b1V, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (A1, B1, EXTN, A1))], "( 1st ` %s ) = %s" % (EXTN, A1))
    e1s = c.st("sseqtrrd", [c.st("a1i", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1)], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXTN)
    dd = c.st("syl", [e1s, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXTN, DE, DEN))], "%s C_ %s" % (DE, DEN))
    labs_k = {"g1 e. %s" % D3: gDm, "h1 e. %s" % D3: up(p, cl1.get("h1 e. %s" % D3), "h1 e. %s" % D3, [cl1.H, cm.H]), "%s C_ %s" % (DE, DEN): cm.st("syl", [cm.get("ph"), dd], "%s C_ %s" % (DE, DEN)),
              AGg: cm.st("simprd", [cm.get(GB("h1"))], AGg), REC(DE, "B", "g1"): cm.get(REC(DE, "B", "g1")), REC4b(DE, "Q", "g1"): cm.get(REC4b(DE, "Q", "g1"))}
    rh, rq = keep(p, cm, "h1", labs_k, DE, DEN)
    EXM = EXMf(EXTN, "B", "Q")
    hm = cm.st("simpld", [cm.get(GB("h1"))], "h1 KMod %s" % EXTN)
    exh = exm_intro(p, cm, EXTN, "B", "Q", "h1", p.st("vex", [], "h1 e. _V"), hm, rh, rq)
    r1 = p.st("rexlimdva", [p.st("ex", [exh], "( %s -> ( %s -> %s ) )" % (cl1.H, GB("h1"), EXM))], "( %s -> ( E. h1 e. %s %s -> %s ) )" % (cx.H, D3, GB("h1"), EXM))
    mx = cx.st("mpd", [kh1, r1], EXM)
    ME = tstr(MX)
    exm = c.st("mpd", [f[H3H], p.st("exlimdv", [p.st("ex", [mx], "( ph -> ( %s -> %s ) )" % (ME, EXM))], "( ph -> ( %s -> %s ) )" % (H3H, EXM))], EXM)
    # the extended environment is in YC
    KXe = "E. t0 t0 KMod %s" % EXTN
    km = c.st("syl", [exm, p.st("exsimpl", [], "( %s -> %s )" % (EXM, KXe))], KXe)
    KXt = "E. t t KMod %s" % EXTN
    kt = c.st("sylib", [km, p.st("cbvexvw", [p.st("!cong", [], "( t0 = t -> ( t0 KMod %s <-> t KMod %s ) )" % (EXTN, EXTN))], "( %s <-> %s )" % (KXe, KXt))], KXt)
    assert B.PG(EXTN) == "( %s e. KScp /\\ %s )" % (EXTN, KXt)
    pgs = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sc, kt], B.PG(EXTN))], "( %s e. %s /\\ %s )" % (EXTN, EV, B.PG(EXTN))), c.st("a1i", [k52c.el_pgsz(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, PGS, EXTN, EV, B.PG(EXTN)))], "%s e. %s" % (EXTN, PGS))
    yc = c.st("mpbird", [c.st("jca", [pgs, cl], "( %s e. %s /\\ %s )" % (EXTN, PGS, k52a.CLEq(EXTN))), c.st("a1i", [k52c.el_ycq(p, EXTN)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTN, YC, EXTN, PGS, k52a.CLEq(EXTN)))], "%s e. %s" % (EXTN, YC))
    yh_member(p, c, EXTN, "B", "Q", yc, f["B e. ~P %s" % KBLK], f["Q e. ~P %s" % KBLK], exm)
    p.done()


if __name__ == "__main__":
    gen_krecwn()
    gen_kchw()
    gen_kyhnw()
    open("k101c.msrc", "w").write("\n".join(kh.L) + "\n")
