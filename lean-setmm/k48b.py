#!/usr/bin/env python3
"""Step 4c, M5 (k48, second part): the assignment for an environment
extended by a mutual block exists ( k33b's ` kindur ` for a mutual block).
` kmupdi ` , ` kmupdc ` , ` kmupdr ` : changing an assignment at the
formers' names, the constructors' names or the recursors' names (injective
families of fresh names) to given values; ` kmindur ` : the assignment is
built in three stages, each from the previous one: the formers' values
` KMvi ` from the old assignment ` T ` ( ` U0 ` ), the constructors' values
` KMvc ` at ` U0 ` ( ` U1 ` ), and the recursors' values ` KMvrb ` at ` U1 `
( ` UU ` ); the values computed at an earlier stage equal those at the final
assignment because they depend only on the names the block's types mention
( ` kmvcbnm ` , ` kmvrbnm ` ).  The semantic hypotheses that mention the
assignment are stated for every assignment that agrees with ` T ` on the
old names and gives the formers their values ( ` HSEMm ` ).
Writes k48b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM
from k16c import KIl
from k16d import elnn_l
from k19a import NM, NMv, PM, knmtel_at, NTELR
from k20a import NMS, AGR
import k20d as K20D
from k20d import W_, CV1, Z0
from k33a import split_tree
from k33b import mem_cv1g, nun, nsn, pm_of, un_om
import k40a
import k40d
import k41g
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Ie, Ae, Qe, USp
from k41f import KMRTGSH_H, KMRTGSH_C, R1, RTGm
import k42a
import k43b
import k43e
import k43g
import k44m
import k44v
import k45d
import k46a
import k47a
import k47b
import k48a
from k48a import (L0, LE, LSE, LJ, LSJ, CVJ, CVE, LV, CJ, CE, UKm, URm, KMINDR_H, PERJ, PERE, SEMSR, SEMB, AGRt, nm_as_e, rtr_facts, KRTe, KMINDMR_H, Y_)
from k45b import pick

grp, conj_split = k44m.grp, k44m.conj_split
GC, GCo, OWN, FORM = k43b.GC, k43b.GCo, k43b.OWN, k45d.FORM
MVI = lambda e, t="T": k40a.MVI("D", t, e)
MVC = lambda j, u: k40a.MVC("D", j, "T", u)
MVRB = lambda e, u: k42a.MVRB("D", e, "T", u)
AGRx = lambda u: "A. o e. Y ( T ` o ) = ( %s ` o )" % u
UIVx = lambda u: "A. e e. %s ( %s ` %s ) = %s" % (NF, u, Ie("e"), MVI("e"))
UKx = lambda u, j: "( %s ` %s ) = %s" % (u, Ks(j), MVC(j, u))
KVCALLx = lambda u: "A. j e. %s %s" % (Mm, UKx(u, "j"))
URx = lambda u, e: "( %s ` ( R ` %s ) ) = %s" % (u, e, MVRB(e, u))
URAx = lambda u: "A. e e. %s %s" % (NF, URx(u, "e"))
assert UIVx("U") in L0 and AGRx("U") == AGRt and UKx("U", "J") == UKm and URx("U", "E") == URm
UKZE = [l for l in LSE if "U" in l.split() and "KMvc" in l]
assert len(UKZE) == 1
UKZE = UKZE[0]
L0X = [l for l in L0 if "U" not in l.split()]
assert set(L0) - set(L0X) == {"U e. %s" % D3, UIVx("U"), AGRx("U")}
LEX = [l for l in LE if "U" not in l.split()]
assert set(LE) - set(LEX) == {URm}
LJX = [l for l in LJ if "U" not in l.split()]
assert set(LJ) - set(LJX) == {UKm}
LSE0 = [l for l in LSE if "U" not in l.split()]
LSEU = [l for l in LSE if "U" in l.split() and l != UKZE]
LSJ0 = [l for l in LSJ if "U" not in l.split()]
LSJU = [l for l in LSJ if "U" in l.split()]
MPI = "( r' e. %s |-> %s )" % (NF, Ie("r'"))
MPK = "( r' e. %s |-> %s )" % (Mm, Ks("r'"))
MPR = "( r' e. %s |-> ( R ` r' ) )" % NF
YI = "( Y u. ran %s )" % MPI
YC = "( %s u. ran %s )" % (YI, MPK)
INJf = lambda dom, N: "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (dom, dom, N("j"), N("k"))
NIf, NKf, NRf = Ie, Ks, lambda e: "( R ` %s )" % e
FRESHM = ["A. j e. %s -. %s e. Y" % (NF, NIf("j")), "A. j e. %s -. %s e. Y" % (Mm, NKf("j")), "A. j e. %s -. %s e. Y" % (NF, NRf("j")),
          INJf(NF, NIf), INJf(Mm, NKf), INJf(NF, NRf),
          "A. j e. %s A. k e. %s -. %s = %s" % (Mm, NF, NKf("j"), NIf("k")), "A. j e. %s A. k e. %s -. %s = %s" % (NF, NF, NRf("j"), NIf("k")),
          "A. j e. %s A. k e. %s -. %s = %s" % (NF, Mm, NRf("j"), NKf("k"))]
NMCR = "A. j e. %s %s" % (Mm, NM(Cs("j"), YI))
PERJX = "A. %s e. %s %s" % (CVJ, Mm, CJ(LJX, CVJ))
PEREX = "A. %s e. %s %s" % (CVE, NF, CE(LEX, CVE))
assert not LSJ0 and LSE0
SEMTB = lambda z: "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSE0, CVE), {"S": z}))
SEMT = "A. %s e. %s %s" % (LV, D1, SEMTB(LV))
HBt = lambda u, z: grp(["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJU, CVJ), {"S": z, "U": u})), "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSEU, CVE), {"S": z, "U": u}))])
HB = lambda u, z: tstr(HBt(u, z))
GV = "g'"
HSB = lambda u: "( ( %s /\\ %s ) -> A. %s e. %s %s )" % (AGRx(u), UIVx(u), LV, D1, HB(u, LV))
HSEM = "A. %s e. %s %s" % (GV, D3, HSB(GV))
KMINDUR_L = ["T e. %s" % D3] + L0X + [PERJX, PEREX, NMCR] + FRESHM + [SEMT, HSEM]
KMINDUR_H = grp(KMINDUR_L)
NV = "n"
BODYUR = lambda u: "( %s /\\ ( %s /\\ %s ) /\\ %s )" % (AGRx(u), UIVx(u), KVCALLx(u), URAx(u))
KMINDUR = "E. %s e. %s %s" % (NV, D3, BODYUR(NV))
assert NV not in tstr(KMINDUR_H).split() and GV not in tstr(KMINDR_H).split()


# ------------------------------------------------------------------ changing an assignment at a family of names
def MUPD(DOM, N, X, nv="d'", bv="b'"):
    EXK = lambda x: "E. %s e. %s %s = %s" % (bv, DOM, x, N(bv))
    IOT = lambda x: "( iota_ %s e. %s %s = %s )" % (bv, DOM, x, N(bv))
    IF1 = lambda x: "if ( %s , %s , ( V ` %s ) )" % (EXK(x), W_(X(IOT(x))), x)
    UV = "( %s e. _om |-> %s )" % (nv, IF1(nv))
    H = (("V e. %s" % D3, "Y e. %s" % PM), ("A. j e. %s %s e. _om" % (DOM, N("j")), "A. j e. %s -. %s e. Y" % (DOM, N("j"))), INJf(DOM, N))
    C = lambda j: "( %s ` %s ) = %s" % (UV, N(j), W_(X(j)))
    CON = "( %s e. %s /\\ A. j e. %s %s /\\ A. o e. Y ( %s ` o ) = ( V ` o ) )" % (UV, D3, DOM, C("j"), UV)
    return dict(EXK=EXK, IOT=IOT, IF1=IF1, UV=UV, H=H, C=C, CON=CON)


def gen_mupd(name, desc, DOM, N, X, nvx, nv="d'", bv="b'"):
    """written with the bound variables d' , b' ; the lines of the theorem are then renamed to nv , bv"""
    n0 = len(kh.L)
    m = MUPD(DOM, N, X)
    EXK, IOT, IF1, UV = m["EXK"], m["IOT"], m["IF1"], m["UV"]
    p = P(name, desc)
    c = Ctx(p, m["H"])
    wl = lambda Xt: p.st("kwlw", [], "%s e. %s" % (W_(Xt), CV1))
    wv = lambda Xt: p.st("elexi", [wl(Xt)], "%s e. _V" % W_(Xt))
    vx_ = lambda x: p.st("ifex", [wv(X(IOT(x))), p.st("fvex", [], "( V ` %s ) e. _V" % x)], "%s e. _V" % IF1(x))
    fvx = lambda x: K20D.fv_mpt(p, "d'", UV, IF1, x, vx_(x))
    CVu = nvx

    def pv(c2):
        x = "d'"
        return c2.st("syl2anc", [c2.st("a1i", [wl(X(IOT(x)))], "%s e. %s" % (W_(X(IOT(x))), CV1)), K20D.tval(p, c2, c2.get("V e. %s" % D3), x, c2.get("d' e. _om"), "V"),
                                 p.st("ifcl", [], "( ( %s e. %s /\\ ( V ` %s ) e. %s ) -> %s e. %s )" % (W_(X(IOT(x))), CV1, x, CV1, IF1(x), CV1))], "%s e. %s" % (IF1(x), CV1))
    d3 = K20D.d3_of(p, c, UV, "d'", IF1, pv)

    def pc(c2):
        mM = c2.get("%s e. %s" % (CVu, DOM))
        kw = rsp_at(p, c2, "j", CVu, DOM, lambda j: "%s e. _om" % N(j), c2.get("A. j e. %s %s e. _om" % (DOM, N("j"))), mM)
        K0 = N(CVu)
        f1 = c2.st("syl", [kw, fvx(K0)], "( %s ` %s ) = %s" % (UV, K0, IF1(K0)))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CVu, K0, N("b'"), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> %s )" % (CVu, DOM, K0, K0, EXK(K0)))], EXK(K0))
        f3 = c2.st("syl", [ex, p.st("iftrue", [], "( %s -> %s = %s )" % (EXK(K0), IF1(K0), W_(X(IOT(K0)))))], "%s = %s" % (IF1(K0), W_(X(IOT(K0)))))
        cb = Ctx(p, (c2.t, "b' e. %s" % DOM))
        bM = cb.get("b' e. %s" % DOM)
        inj = rsp_at(p, cb, "k", "b'", DOM, lambda k: "( %s = %s -> %s = %s )" % (K0, N(k), CVu, k),
                     rsp_at(p, cb, "j", CVu, DOM, lambda j: "A. k e. %s ( %s = %s -> %s = k )" % (DOM, N(j), N("k"), j), cb.get(INJf(DOM, N)), up(p, mM, "%s e. %s" % (CVu, DOM), [c2.H, cb.H])), bM)
        fw = cb.st("imbitrdi", [inj, p.st("eqcom", [], "( %s = b' <-> b' = %s )" % (CVu, CVu))], "( %s = %s -> b' = %s )" % (K0, N("b'"), CVu))
        bw0 = p.st("mpbiri", [p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CVu, K0, N("b'"), K0, K0))], "( b' = %s -> %s = %s )" % (CVu, K0, N("b'")))
        bi = cb.st("impbid", [fw, cb.st("a1i", [bw0], "( b' = %s -> %s = %s )" % (CVu, K0, N("b'")))], "( %s = %s <-> b' = %s )" % (K0, N("b'"), CVu))
        io = p.st("riota5", [mM, bi], "( %s -> %s = %s )" % (c2.H, IOT(K0), CVu))
        f4 = c2.st("syl", [io, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IOT(K0), CVu, W_(X(IOT(K0))), W_(X(CVu))))], "%s = %s" % (W_(X(IOT(K0))), W_(X(CVu))))
        return c2.st("eqtrd", [c2.st("eqtrd", [f1, f3], "( %s ` %s ) = %s" % (UV, K0, W_(X(IOT(K0))))), f4], m["C"](CVu))
    rc = ral_intro(p, c, "j", CVu, DOM, m["C"], pc)

    def po(c2):
        oY = c2.get("o e. Y")
        yo = c2.st("syl", [c2.get("Y e. %s" % PM), p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
        oo = c2.st("sseldd", [yo, oY], "o e. _om")

        def pb(c3):
            nk = rsp_at(p, c3, "j", "b'", DOM, lambda j: "-. %s e. Y" % N(j), c3.get("A. j e. %s -. %s e. Y" % (DOM, N("j"))), c3.get("b' e. %s" % DOM))
            return c3.st("neneqd", [c3.st("syl2anc", [up(p, oY, "o e. Y", [c2.H, c3.H]), nk, p.st("nelne2", [], "( ( o e. Y /\\ -. %s e. Y ) -> o =/= %s )" % (N("b'"), N("b'")))], "o =/= %s" % N("b'"))], "-. o = %s" % N("b'"))
        rb = ral_intro(p, c2, "b'", "b'", DOM, lambda b: "-. o = %s" % N(b), pb)
        nx = c2.st("sylib", [rb, p.st("ralnex", [], "( A. b' e. %s -. o = %s <-> -. %s )" % (DOM, N("b'"), EXK("o")))], "-. %s" % EXK("o"))
        f1 = c2.st("syl", [oo, fvx("o")], "( %s ` o ) = %s" % (UV, IF1("o")))
        f3 = c2.st("syl", [nx, p.st("iffalse", [], "( -. %s -> %s = ( V ` o ) )" % (EXK("o"), IF1("o")))], "%s = ( V ` o )" % IF1("o"))
        return c2.st("eqtrd", [f1, f3], "( %s ` o ) = ( V ` o )" % UV)
    ro = ral_intro(p, c, "o", "o", "Y", lambda o: "( %s ` %s ) = ( V ` %s )" % (UV, o, o), po)
    c.st("3jca", [d3, rc, ro], m["CON"])
    p.done()
    rn = {"d'": nv, "b'": bv}
    for i in range(n0, len(kh.L)):
        toks = kh.L[i].split()
        assert (nv == "d'" or nv not in toks) and (bv == "b'" or bv not in toks), kh.L[i][:100]
        kh.L[i] = " ".join(rn.get(t, t) for t in kh.L[i].split(" "))
    assert MUPD(DOM, N, X, nv, bv)["CON"] in kh.L[-3], name


# the bound variables of the three updates occur neither in KMINDUR's context nor in KMvrb's body ( kmvrbval )
MUI = MUPD(NF, NIf, lambda e: MVI(e))
MUC = MUPD(Mm, NKf, lambda j: MVC(j, "V"), "f'", "z'")
MUR = MUPD(NF, NRf, lambda e: MVRB(e, "V"), "h'", "p'")


def gen_mupds():
    gen_mupd("kmupdi", "The assignment that gives the formers of a mutual block the values of ` KMvi ` (made total) and keeps the values of ` V ` elsewhere.", NF, NIf, lambda e: MVI(e), "m'")
    gen_mupd("kmupdc", "The assignment that gives the constructors of a mutual block the values of ` KMvc ` at ` V ` (made total) and keeps the values of ` V ` elsewhere.", Mm, NKf, lambda j: MVC(j, "V"), "m'", "f'", "z'")
    gen_mupd("kmupdr", "The assignment that gives the recursors of a mutual block the values of ` KMvrb ` at ` V ` (made total) and keeps the values of ` V ` elsewhere.", NF, NRf, lambda e: MVRB(e, "V"), "m'", "h'", "p'")


# ------------------------------------------------------------------ helpers in KMINDUR's context
def perj_facts(p, c, cx, chain, m, YY="Y"):
    """the per-constructor leaves (without the assignment) at m , and the per-former ones at its owner"""
    jl = cx.get("%s e. %s" % (m, Mm))
    PJ = tsub(PERJX, {"Y": YY})
    al = rsp_at(p, cx, CVJ, m, Mm, lambda j: tsub(CJ(LJX, j), {"Y": YY}), up(p, c.get(PJ), PJ, chain), jl)
    out = split_tree(p, cx, al, grp([tsub(l, {"J": m, "Y": YY}) for l in LJX]))
    out["%s e. %s" % (m, Mm)] = jl
    om = rsp_at(p, cx, "o", m, Mm, lambda o: "%s e. %s" % (Os(o), NF), up(p, c.get(OWN), OWN, chain), jl)
    out.update(pere_facts(p, c, cx, chain, Os(m), om, YY))
    return out


def pere_facts(p, c, cx, chain, e, el, YY="Y"):
    PE = tsub(PEREX, {"Y": YY})
    ae = rsp_at(p, cx, CVE, e, NF, lambda x: tsub(CE(LEX, x), {"Y": YY}), up(p, c.get(PE), PE, chain), el)
    out = split_tree(p, cx, ae, grp([tsub(l, {"E": e, "Y": YY}) for l in LEX]))
    out["%s e. %s" % (e, NF)] = el
    return out


def semt_facts(p, c, cx, chain, z, zl, YY="Y", m=None, es=()):
    ST = tsub(SEMT, {"Y": YY})
    ae = rsp_at(p, cx, LV, z, D1, lambda zz: tsub(SEMTB(zz), {"Y": YY}), up(p, c.get(ST), ST, chain), zl)
    out = {}
    for (e, el) in es:
        x = rsp_at(p, cx, CVE, e, NF, lambda y: tsub(CE(LSE0, y), {"S": z, "Y": YY}), ae, el)
        out.update(split_tree(p, cx, x, grp([tsub(l, {"E": e, "S": z, "Y": YY}) for l in LSE0])))
    return out


def hsem_facts(p, c, cx, chain, u, ul, agl, uivl, z, zl, YY="Y", m=None, es=()):
    """the semantic leaves at the assignment u (agreeing with T on the old names, the formers' values at their names) and the level z"""
    HS = tsub(HSEM, {"Y": YY})
    h = rsp_at(p, cx, GV, u, D3, lambda uu: tsub(HSB(uu), {"Y": YY}), up(p, c.get(HS), HS, chain), ul)
    PR = "( %s /\\ %s )" % (tsub(AGRx(u), {"Y": YY}), UIVx(u))
    a = cx.st("mpd", [cx.st("jca", [agl, uivl], PR), h], "A. %s e. %s %s" % (LV, D1, tsub(HB(u, LV), {"Y": YY})))
    b = rsp_at(p, cx, LV, z, D1, lambda zz: tsub(HB(u, zz), {"Y": YY}), a, zl)
    AJ = "A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJU, CVJ), {"S": z, "U": u, "Y": YY}))
    AE = "A. %s e. %s %s" % (CVE, NF, tsub(CE(LSEU, CVE), {"S": z, "U": u, "Y": YY}))
    aj, ae = cx.st("simpld", [b], AJ), cx.st("simprd", [b], AE)
    out = {}
    if m is not None:
        al = rsp_at(p, cx, CVJ, m[0], Mm, lambda j: tsub(CJ(LSJU, j), {"S": z, "U": u, "Y": YY}), aj, m[1])
        out.update(split_tree(p, cx, al, grp([tsub(l, {"J": m[0], "S": z, "U": u, "Y": YY}) for l in LSJU])))
    for (e, el) in es:
        x = rsp_at(p, cx, CVE, e, NF, lambda y: tsub(CE(LSEU, y), {"S": z, "U": u, "Y": YY}), ae, el)
        out.update(split_tree(p, cx, x, grp([tsub(l, {"E": e, "S": z, "U": u, "Y": YY}) for l in LSEU])))
    return out


def ukz_fact(p, cx, u, kvcl, z, e, zv, YY="Y"):
    """the per-former leaf giving the constructors their values, from KVCALL"""
    s = tsub(UKZE, {"S": z, "U": u, "Y": YY, "E": e})
    assert s.startswith("A. z e. ")
    i = s.index(" A. m e. %s " % Mm)
    XP = s[len("A. z e. "):i]
    BM = "A. m e. %s %s" % (Mm, UKx(u, "m"))
    assert s == "A. z e. %s %s" % (XP, BM), s[i:i + 200]
    cb = cx.st("sylib", [kvcl, p.st("cbvralvw", [p.st("!cong", [], "( j = m -> ( %s <-> %s ) )" % (UKx(u, "j"), UKx(u, "m")))], "( %s <-> %s )" % (KVCALLx(u), BM))], BM)
    lab = ral_intro(p, cx, "z", zv, XP, lambda _z: BM, lambda c5: up(p, cb, BM, [cx.H, c5.H]))
    return s, lab


def ran_mem(p, c, MP, dom, j, jl):
    """( H -> body(j) e. ran MP ) for MP = ( r' e. dom |-> body(r') )"""
    hdr = "( r' e. %s |-> " % dom
    assert MP.startswith(hdr)
    body = lambda v: tsub(MP[len(hdr):-2], {"r'": v})
    K0 = body(j)
    er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. ran %s <-> E. r' e. %s %s = %s ) )" % (K0, K0, MP, dom, K0, body("r'")))],
               "( %s e. ran %s <-> E. r' e. %s %s = %s )" % (K0, MP, dom, K0, body("r'")))
    ex = c.st("sylancl", [jl, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( r' = %s -> ( %s = %s <-> %s = %s ) )" % (j, K0, body("r'"), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> E. r' e. %s %s = %s )" % (j, dom, K0, K0, dom, K0, body("r'")))],
               "E. r' e. %s %s = %s" % (dom, K0, body("r'")))
    return c.st("mpbird", [ex, c.st("a1i", [er], "( %s e. ran %s <-> E. r' e. %s %s = %s )" % (K0, MP, dom, K0, body("r'")))], "%s e. ran %s" % (K0, MP))


def not_ran(p, c, x, xV, MP, dom, ne_fn, tok):
    """( H -> -. x e. ran MP ) from ne_fn(c2, v) : ( c2.H -> -. x = body(v) ) in c2 = c + v e. dom"""
    hdr = "( r' e. %s |-> " % dom
    body = lambda v: tsub(MP[len(hdr):-2], {"r'": v})
    v = pick(tok | set(MP.split()) | set(x.split()))[0]
    rk = ral_intro(p, c, "r'", v, dom, lambda r: "-. %s = %s" % (x, body(r)), lambda c2: ne_fn(c2, v))
    nex = c.st("sylib", [rk, p.st("ralnex", [], "( A. r' e. %s -. %s = %s <-> -. E. r' e. %s %s = %s )" % (dom, x, body("r'"), dom, x, body("r'")))], "-. E. r' e. %s %s = %s" % (dom, x, body("r'")))
    er = c.st("a1i", [p.st("ax-mp", [xV, p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. ran %s <-> E. r' e. %s %s = %s ) )" % (x, x, MP, dom, x, body("r'")))],
                            "( %s e. ran %s <-> E. r' e. %s %s = %s )" % (x, MP, dom, x, body("r'")))], "( %s e. ran %s <-> E. r' e. %s %s = %s )" % (x, MP, dom, x, body("r'")))
    return c.st("mtbird", [nex, er], "-. %s e. ran %s" % (x, MP))



def cbv_all(p, c, lab, dom, f, v_old, v_new):
    """( H -> A. v_new e. dom f(v_new) ) from ( H -> A. v_old e. dom f(v_old) )"""
    if v_old == v_new:
        return lab
    return c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v_old, v_new, f(v_old), f(v_new)))],
                                    "( A. %s e. %s %s <-> A. %s e. %s %s )" % (v_old, dom, f(v_old), v_new, dom, f(v_new)))], "A. %s e. %s %s" % (v_new, dom, f(v_new)))


def rn_sub(p, c, MP, dom, allom, v):
    """( H -> ran MP C_ _om ) from ( H -> A. v e. dom body(v) e. _om )"""
    hdr = "( r' e. %s |-> " % dom
    body = lambda x: tsub(MP[len(hdr):-2], {"r'": x})
    a = cbv_all(p, c, allom, dom, lambda x: "%s e. _om" % body(x), v, "r'")
    return c.st("syl", [a, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( A. r' e. %s %s e. _om -> ran %s C_ _om )" % (dom, body("r'"), MP))], "ran %s C_ _om" % MP)


# ------------------------------------------------------------------ the shape condition with a larger set of names
import k40c
import k42h
from k42d import SPKp
SPKA, TGFA, G3R, BDF = k45d.SPKA, k45d.TGFA, k45d.G3R, k45d.BDF
KMSPKM_H = (("Y e. %s" % PM, "M e. %s" % PM, "Y C_ M"), ("%s e. _om" % Pp, FORM), (G3R, TGFA, SPKA))
KMSPKM_C = tsub(SPKA, {"Y": "M"})


def gen_kmspkm():
    p = P("kmspkm", "The shape condition of the recursive fields of a mutual block, with the names of the index arguments in ` Y ` , holds with any larger set of names ( ` kspkm ` for a mutual block).")
    c = Ctx(p, KMSPKM_H)
    toks = set(tstr(c.t).split()) | set(KMSPKM_C.split())
    AV, BV, OV = pick(toks, 3)
    SPj = lambda j, Y: tsub(tinst(SPKp, {"J": j}), {"Y": Y})
    assert SPKA == "A. j' e. %s %s" % (Mm, SPj("j'", "Y")) and KMSPKM_C == "A. j' e. %s %s" % (Mm, SPj("j'", "M"))
    DM3, NY3, RP3 = k40c.DM, k40c.NY, k40c.RP
    G3Rb = lambda o, kk: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, kk), NY3(DM3("D", o, kk)), KPS(DM3("D", o, kk), NY3(DM3("D", o, kk)), "j"))
    assert G3R == "A. o e. %s A. k e. %s %s" % (Mm, RP3("D", "o"), G3Rb("o", "k"))
    TGFb = lambda j, k: "%s e. %s" % (tinst(k42h.TGk(k), {"J": j}), NF)
    assert TGFA == "A. j' e. %s A. k e. %s %s" % (Mm, RP3("D", "j'"), TGFb("j'", "k"))
    assert FORM == "A. e e. %s %s" % (NF, BDF("e"))
    SPb = lambda j, k, Y: tsub(tinst(k42h.SPKb(k), {"J": j}), {"Y": Y})
    assert SPj(AV, "Y") == "A. k e. %s %s" % (RP3("D", AV), SPb(AV, "k", "Y"))
    sP = c.get("%s e. _om" % Pp)
    Yl, Ml, ssl = c.get("Y e. %s" % PM), c.get("M e. %s" % PM), c.get("Y C_ M")

    def pj(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (AV, Mm))
        RPa = RP3("D", AV)
        spa = rsp_at(p, c2, "j'", AV, Mm, lambda j: SPj(j, "Y"), up(p, c.get(SPKA), SPKA, ch2), aM)
        g3a = rsp_at(p, c2, "o", AV, Mm, lambda o: "A. k e. %s %s" % (RP3("D", o), G3Rb(o, "k")), up(p, c.get(G3R), G3R, ch2), aM)
        tga = rsp_at(p, c2, "j'", AV, Mm, lambda j: "A. k e. %s %s" % (RP3("D", j), TGFb(j, "k")), up(p, c.get(TGFA), TGFA, ch2), aM)

        def pk(c3):
            ch3 = [c2.H, c3.H]
            ch13 = [c.H, c2.H, c3.H]
            kR = c3.get("%s e. %s" % (BV, RPa))
            sk = rsp_at(p, c3, "k", BV, RPa, lambda k: SPb(AV, k, "Y"), up(p, spa, SPj(AV, "Y"), ch3), kR)
            gk = rsp_at(p, c3, "k", BV, RPa, lambda k: G3Rb(AV, k), up(p, g3a, "A. k e. %s %s" % (RPa, G3Rb(AV, "k")), ch3), kR)
            tk = rsp_at(p, c3, "k", BV, RPa, lambda k: TGFb(AV, k), up(p, tga, "A. k e. %s %s" % (RPa, TGFb(AV, "k")), ch3), kR)
            dm = DM3("D", AV, BV)
            ny = NY3(dm)
            BKs = tinst(k42h.BK(BV), {"J": AV})
            assert BKs == "( ( KBd ` %s ) ` %s )" % (dm, ny), BKs
            TGs = tinst(k42h.TGk(BV), {"J": AV})
            Qs = k42h.Dq["Q"](TGs)
            NNs = "( %s +o %s )" % (Pp, Qs)
            assert NNs == tinst(k42h.NNk(BV), {"J": AV})
            ICs = tinst(k42h.ICk(BV), {"J": AV})
            A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NNs, BKs)
            B_ = "( %s KSp %s ) = %s" % (BKs, NNs, ICs)
            C_ = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >." % (Pp, BKs, Qs, ny, BV)
            D_ = lambda Y: "A. o e. %s %s" % (NNs, NM("( %s KAg o )" % BKs, Y))
            assert "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_("Y")) == SPb(AV, BV, "Y")
            assert "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_("M")) == SPb(AV, BV, "M")
            ab = c3.st("simpld", [sk], "( %s /\\ %s )" % (A_, B_))
            cd = c3.st("simprd", [sk], "( %s /\\ %s )" % (C_, D_("Y")))
            spn, cw, nmY = c3.st("simpld", [ab], A_), c3.st("simpld", [cd], C_), c3.st("simprd", [cd], D_("Y"))
            dK, nyo = c3.st("simp1d", [gk], "%s e. KEx" % dm), c3.st("simp2d", [gk], "%s e. _om" % ny)
            kpj = c3.st("simp3d", [gk], KPS(dm, ny, "j"))
            kpk = c3.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dm, dm))],
                                                "( %s <-> %s )" % (KPS(dm, ny, "j"), KPS(dm, ny)))], KPS(dm, ny))
            bK = c3.st("syl3anc", [dK, nyo, kpk, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dm, ny, KPS(dm, ny), BKs))], "%s e. KEx" % BKs)
            fo = rsp_at(p, c3, "e", TGs, NF, BDF, up(p, c.get(FORM), FORM, ch13), tk)
            qo = c3.st("simp2d", [fo], "%s e. _om" % Qs)
            nn = c3.st("syl2anc", [up(p, sP, "%s e. _om" % Pp, ch13), qo, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qs, NNs))], "%s e. _om" % NNs)
            kx = c3.st("syl3anc", [bK, nn, spn, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BKs, NNs, A_, BKs, NNs, NNs, BKs))],
                       "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BKs, NNs, NNs, BKs))
            AGK = "A. o e. %s ( %s KAg o ) e. KEx" % (NNs, BKs)
            agK = c3.st("simprd", [kx], AGK)
            AGo = lambda o: "( %s KAg %s )" % (BKs, o)

            def po(c4):
                ch4 = [c3.H, c4.H]
                ch14 = [c.H, c2.H, c3.H, c4.H]
                oN = c4.get("%s e. %s" % (OV, NNs))
                nY = rsp_at(p, c4, "o", OV, NNs, lambda o: NM(AGo(o), "Y"), up(p, nmY, D_("Y"), ch4), oN)
                aK = rsp_at(p, c4, "o", OV, NNs, lambda o: "%s e. KEx" % AGo(o), up(p, agK, AGK, ch4), oN)
                return K20D.knmss_at(p, c4, AGo(OV), aK, up(p, Yl, "Y e. %s" % PM, ch14), up(p, Ml, "M e. %s" % PM, ch14), up(p, ssl, "Y C_ M", ch14), nY)
            nmM = ral_intro(p, c3, "o", OV, NNs, lambda o: NM(AGo(o), "M"), po)
            return c3.st("jca", [ab, c3.st("jca", [cw, nmM], "( %s /\\ %s )" % (C_, D_("M")))], SPb(AV, BV, "M"))
        return ral_intro(p, c2, "k", BV, RPa, lambda k: SPb(AV, k, "M"), pk)
    ral_intro(p, c, "j'", AV, Mm, lambda j: SPj(j, "M"), pj)
    p.done()


def gen_kmindur():
    p = P("kmindur", "Under the semantic hypotheses and with fresh, distinct names, there is an assignment agreeing with a given one on the old names and giving the formers, "
          "the constructors and the recursors of a mutual block their values.")
    c = Ctx(p, KMINDUR_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KMINDUR.split()) | {"h'", "s", "o", "j", "j'", "k", "m", "z", "w'", "r'", "b'", "d'", "e"}
    UU0 = tsub(MUI["UV"], {"V": "T"})
    UU1 = tsub(MUC["UV"], {"V": UU0})
    UUU = tsub(MUR["UV"], {"V": UU1})
    toks |= set(UUU.split())
    cand = pick(toks, 9)
    body = set(k42a.MVRBbody("D", "E", "T", "U").split()) | set(k40a.MVCbody("D", "J", "T", "U").split())
    ZV = cand[0]
    MV = [x for x in cand[1:] if x not in body][0]
    WV, QV = [x for x in cand[1:] if x != MV][:2]
    tD, yP, sD = g("T e. %s" % D3), g("Y e. %s" % PM), g("D e. _V")
    sP, sNF, sM = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm)
    tV = c.st("elexd", [tD], "T e. _V")
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    yo = c.st("syl", [yP, p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
    zD = "%s e. %s" % (ZV, D1)
    mMt, eNt = "%s e. %s" % (MV, Mm), "%s e. %s" % (MV, NF)
    iom = cbv_all(p, c, g(k45d.IXA), NF, lambda x: "%s e. _om" % Ie(x), "e", "j")
    RA = "A. e e. %s ( R ` e ) e. _om" % NF
    rom = cbv_all(p, c, g(RA), NF, lambda x: "( R ` %s ) e. _om" % x, "e", "j")
    G2c = lambda j: k43b.GCo(j)

    def pko(c2):
        gcj = rsp_at(p, c2, "j'", MV, Mm, GCo, c2.get(GC), c2.get(mMt))
        g2 = conj_split(GCo(MV))[1]
        return c2.st("simp1d", [c2.st("simprd", [gcj], g2)], "%s e. _om" % Ks(MV))
    kom = ral_intro(p, c, "j", MV, Mm, lambda j: "%s e. _om" % Ks(j), pko)
    # stage 1: the formers
    def tvi(c2, e, el, ch):
        zl = c2.get(zD)
        f = pere_facts(p, c, c2, ch, e, el)
        f.update(semt_facts(p, c, c2, ch, ZV, zl, es=[(e, el)]))
        f["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, ch)
        f[zD] = zl
        mE = {"S": ZV, "E": e}
        HV = tinst(k40d.KVIB_H, mE)
        miss = kasm.missing(c2, HV, f)
        assert not miss, [m_[:150] for m_ in miss]
        vi = kasm.apply(p, c2, "kmvibtyp", HV, tsub(k48a.VIBC, mE), f)
        return K20D.lw_of(p, c2, "( %s ` %s )" % (MVI(e), ZV), Ae(e), f["%s e. KEx" % Ae(e)], ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch), "T", f["T e. %s" % D3], vi)

    def pvi(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        VB = k40a.MVIbody("D", "T", MV)
        vb = c2.st("syl3anc", [up(p, sD, "D e. _V", ch), up(p, tV, "T e. _V", ch), c2.st("elexd", [el], "%s e. _V" % MV),
                               p.st("kmvival", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (MV, MVI(MV), VB))], "%s = %s" % (MVI(MV), VB))
        return mem_cv1g(p, c2, MVI(MV), vb, VB, lambda c3: tvi(c3, MV, up(p, el, eNt, [c2.H, c3.H]), ch + [c3.H]), ZV)
    vic = ral_intro(p, c, "e", MV, NF, lambda e: "%s e. %s" % (MVI(e), CV1), pvi)
    m0 = {"V": "T", "Y": "Y"}
    FR = FRESHM
    u0 = kasm.apply(p, c, "kmupdi", tinst(MUI["H"], m0), tsub(MUI["CON"], m0), {"T e. %s" % D3: tD, "Y e. %s" % PM: yP, "A. j e. %s %s e. _om" % (NF, Ie("j")): iom})
    U0C = "A. j e. %s %s" % (NF, tsub(MUI["C"]("j"), m0))
    U0O = "A. o e. Y ( %s ` o ) = ( T ` o )" % UU0
    u0D, u0C, u0O = c.st("simp1d", [u0], "%s e. %s" % (UU0, D3)), c.st("simp2d", [u0], U0C), c.st("simp3d", [u0], U0O)

    def puiv0(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        a = rsp_at(p, c2, "j", MV, NF, lambda j: tsub(MUI["C"](j), m0), up(p, u0C, U0C, ch), el)
        vc = rsp_at(p, c2, "e", MV, NF, lambda e: "%s e. %s" % (MVI(e), CV1), up(p, vic, "A. e e. %s %s e. %s" % (NF, MVI("e"), CV1), ch), el)
        w = c2.st("syl", [vc, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (MVI(MV), CV1, W_(MVI(MV)), MVI(MV)))], "%s = %s" % (W_(MVI(MV)), MVI(MV)))
        return c2.st("eqtrd", [a, w], "( %s ` %s ) = %s" % (UU0, Ie(MV), MVI(MV)))
    uiv0 = ral_intro(p, c, "e", MV, NF, lambda e: "( %s ` %s ) = %s" % (UU0, Ie(e), MVI(e)), puiv0)
    assert "A. e e. %s ( %s ` %s ) = %s" % (NF, UU0, Ie("e"), MVI("e")) == UIVx(UU0)
    agr0 = ral_intro(p, c, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UU0, o),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "o", WV, "Y", lambda o: "( %s ` %s ) = ( T ` %s )" % (UU0, o, o), up(p, u0O, U0O, [c.H, c2.H]), c2.get("%s e. Y" % WV))],
                                      "( T ` %s ) = ( %s ` %s )" % (WV, UU0, WV)))
    # the old names and the formers'
    isub = rn_sub(p, c, MPI, NF, iom, "j")
    yisub = un_om(p, c, "Y", "ran %s" % MPI, yo, isub)
    yiP = pm_of(p, c, YI, yisub)

    def pkyi(c2):
        ch = [c.H, c2.H]
        mM = c2.get(mMt)
        a = rsp_at(p, c2, "j", MV, Mm, lambda j: "-. %s e. Y" % Ks(j), up(p, g(FR[1]), FR[1], ch), mM)
        b = not_ran(p, c2, Ks(MV), p.st("fvex", [], "%s e. _V" % Ks(MV)), MPI, NF,
                    lambda c3, v: rsp_at(p, c3, "k", v, NF, lambda k: "-. %s = %s" % (Ks(MV), Ie(k)),
                                         rsp_at(p, c3, "j", MV, Mm, lambda j: "A. k e. %s -. %s = %s" % (NF, Ks(j), Ie("k")), up(p, g(FR[6]), FR[6], ch + [c3.H]), up(p, mM, mMt, [c2.H, c3.H])),
                                         c3.get("%s e. %s" % (v, NF))), toks)
        return nun(p, c2, Ks(MV), "Y", "ran %s" % MPI, a, b)
    nKYI = ral_intro(p, c, "j", MV, Mm, lambda j: "-. %s e. %s" % (Ks(j), YI), pkyi)
    # stage 2: the constructors
    def tvc(c3, m, ml, ch):
        zl = c3.get(zD)
        f = perj_facts(p, c, c3, ch, m)
        ol = f["%s e. %s" % (Os(m), NF)]
        f.update(semt_facts(p, c, c3, ch, ZV, zl, es=[(Os(m), ol)]))
        u0l, ag0, ui0 = up(p, u0D, "%s e. %s" % (UU0, D3), ch), up(p, agr0, AGRx(UU0), ch), up(p, uiv0, UIVx(UU0), ch)
        f.update(hsem_facts(p, c, c3, ch, UU0, u0l, ag0, ui0, ZV, zl, m=(m, ml), es=[(Os(m), ol)]))
        f.update({"%s e. %s" % (UU0, D3): u0l, AGRx(UU0): ag0, UIVx(UU0): ui0, "T e. %s" % D3: up(p, tD, "T e. %s" % D3, ch), zD: zl})
        mJ = {"S": ZV, "J": m, "U": UU0}
        HC = tinst(k43g.KVCB_H, mJ)
        miss = kasm.missing(c3, HC, f)
        assert not miss, [m_[:150] for m_ in miss]
        vc = kasm.apply(p, c3, "kmvcbtyp", HC, tsub(k43g.KVCB_C, mJ), f)
        return K20D.lw_of(p, c3, "( %s ` %s )" % (MVC(m, UU0), ZV), Cs(m), f["%s e. KEx" % Cs(m)], ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch), UU0, u0l, vc)

    def pvc(c2):
        ch = [c.H, c2.H]
        ml = c2.get(mMt)
        VB = k40a.MVCbody("D", MV, "T", UU0)
        vb = c2.st("syl2anc", [c2.st("jca", [up(p, sD, "D e. _V", ch), c2.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV)], "( D e. _V /\\ %s e. _V )" % MV),
                               c2.st("jca", [up(p, tV, "T e. _V", ch), c2.st("elexd", [up(p, u0D, "%s e. %s" % (UU0, D3), ch)], "%s e. _V" % UU0)], "( T e. _V /\\ %s e. _V )" % UU0),
                               p.st("kmvcval", [], "( ( ( D e. _V /\\ %s e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (MV, UU0, MVC(MV, UU0), VB))], "%s = %s" % (MVC(MV, UU0), VB))
        return mem_cv1g(p, c2, MVC(MV, UU0), vb, VB, lambda c3: tvc(c3, MV, up(p, ml, mMt, [c2.H, c3.H]), ch + [c3.H]), ZV)
    vcc = ral_intro(p, c, "j", MV, Mm, lambda j: "%s e. %s" % (MVC(j, UU0), CV1), pvc)
    m1 = {"V": UU0, "Y": YI}
    u1 = kasm.apply(p, c, "kmupdc", tinst(MUC["H"], m1), tsub(MUC["CON"], m1),
                    {"%s e. %s" % (UU0, D3): u0D, "%s e. %s" % (YI, PM): yiP, "A. j e. %s %s e. _om" % (Mm, Ks("j")): kom, "A. j e. %s -. %s e. %s" % (Mm, Ks("j"), YI): nKYI})
    U1C = "A. j e. %s %s" % (Mm, tsub(MUC["C"]("j"), m1))
    U1O = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YI, UU1, UU0)
    u1D, u1C, u1O = c.st("simp1d", [u1], "%s e. %s" % (UU1, D3)), c.st("simp2d", [u1], U1C), c.st("simp3d", [u1], U1O)
    # stage 3: the recursors
    ksub = rn_sub(p, c, MPK, Mm, kom, "j")
    ycsub = un_om(p, c, YI, "ran %s" % MPK, yisub, ksub)
    ycP = pm_of(p, c, YC, ycsub)

    def prc(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        R_ = NRf(MV)
        rV = p.st("fvex", [], "%s e. _V" % R_)
        a = rsp_at(p, c2, "j", MV, NF, lambda j: "-. %s e. Y" % NRf(j), up(p, g(FR[2]), FR[2], ch), el)
        b = not_ran(p, c2, R_, rV, MPI, NF,
                    lambda c3, v: rsp_at(p, c3, "k", v, NF, lambda k: "-. %s = %s" % (R_, Ie(k)),
                                         rsp_at(p, c3, "j", MV, NF, lambda j: "A. k e. %s -. %s = %s" % (NF, NRf(j), Ie("k")), up(p, g(FR[7]), FR[7], ch + [c3.H]), up(p, el, eNt, [c2.H, c3.H])),
                                         c3.get("%s e. %s" % (v, NF))), toks)
        k_ = not_ran(p, c2, R_, rV, MPK, Mm,
                     lambda c3, v: rsp_at(p, c3, "k", v, Mm, lambda k: "-. %s = %s" % (R_, Ks(k)),
                                          rsp_at(p, c3, "j", MV, NF, lambda j: "A. k e. %s -. %s = %s" % (Mm, NRf(j), Ks("k")), up(p, g(FR[8]), FR[8], ch + [c3.H]), up(p, el, eNt, [c2.H, c3.H])),
                                          c3.get("%s e. %s" % (v, Mm))), toks)
        return nun(p, c2, R_, YI, "ran %s" % MPK, nun(p, c2, R_, "Y", "ran %s" % MPI, a, b), k_)
    nRYC = ral_intro(p, c, "j", MV, NF, lambda j: "-. %s e. %s" % (NRf(j), YC), prc)
    m2 = {"V": UU1, "Y": YC}
    uu = kasm.apply(p, c, "kmupdr", tinst(MUR["H"], m2), tsub(MUR["CON"], m2),
                    {"%s e. %s" % (UU1, D3): u1D, "%s e. %s" % (YC, PM): ycP, "A. j e. %s %s e. _om" % (NF, NRf("j")): rom, "A. j e. %s -. %s e. %s" % (NF, NRf("j"), YC): nRYC})
    UUC = "A. j e. %s %s" % (NF, tsub(MUR["C"]("j"), m2))
    UUO = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YC, UUU, UU1)
    uuD, uuC, uuO = c.st("simp1d", [uu], "%s e. %s" % (UUU, D3)), c.st("simp2d", [uu], UUC), c.st("simp3d", [uu], UUO)
    # the agreements
    AGRC = AGR(UU1, UUU, YC)
    agrC = ral_intro(p, c, "o", WV, YC, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU1, o, UUU, o),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "o", WV, YC, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UUU, o, UU1, o), up(p, uuO, UUO, [c.H, c2.H]), c2.get("%s e. %s" % (WV, YC)))],
                                      "( %s ` %s ) = ( %s ` %s )" % (UU1, WV, UUU, WV)))
    AGRI = AGR(UU0, UUU, YI)

    def pagI(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. %s" % (WV, YI))
        wC = c2.st("syl", [wY, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (WV, YI, WV, YC))], "%s e. %s" % (WV, YC))
        e1 = rsp_at(p, c2, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU1, o, UU0, o), up(p, u1O, U1O, ch), wY)
        e2 = rsp_at(p, c2, "o", WV, YC, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU1, o, UUU, o), up(p, agrC, AGRC, ch), wC)
        return c2.st("eqtr3d", [e1, e2], "( %s ` %s ) = ( %s ` %s )" % (UU0, WV, UUU, WV))
    agrI = ral_intro(p, c, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU0, o, UUU, o), pagI)

    def pagr(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. Y" % WV)
        e1 = rsp_at(p, c2, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UU0, o), up(p, agr0, AGRx(UU0), ch), wY)
        wI = c2.st("syl", [wY, p.st("elun1", [], "( %s e. Y -> %s e. %s )" % (WV, WV, YI))], "%s e. %s" % (WV, YI))
        e2 = rsp_at(p, c2, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU0, o, UUU, o), up(p, agrI, AGRI, ch), wI)
        return c2.st("eqtrd", [e1, e2], "( T ` %s ) = ( %s ` %s )" % (WV, UUU, WV))
    agr = ral_intro(p, c, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UUU, o), pagr)

    def iyi(c2, e, el):
        a = ran_mem(p, c2, MPI, NF, e, el)
        return c2.st("syl", [a, p.st("elun2", [], "( %s e. ran %s -> %s e. %s )" % (Ie(e), MPI, Ie(e), YI))], "%s e. %s" % (Ie(e), YI))

    def puiv(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        e0 = rsp_at(p, c2, "o", Ie(MV), YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU0, o, UUU, o), up(p, agrI, AGRI, ch), iyi(c2, MV, el))
        e1 = rsp_at(p, c2, "e", MV, NF, lambda e: "( %s ` %s ) = %s" % (UU0, Ie(e), MVI(e)), up(p, uiv0, UIVx(UU0), ch), el)
        return c2.st("eqtr3d", [e0, e1], "( %s ` %s ) = %s" % (UUU, Ie(MV), MVI(MV)))
    uiv = ral_intro(p, c, "e", MV, NF, lambda e: "( %s ` %s ) = %s" % (UUU, Ie(e), MVI(e)), puiv)
    # the constructors' values
    def pkv(c3):
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        mM = c3.get(mMt)
        gcj = rsp_at(p, c3, "j'", MV, Mm, GCo, L3(g(GC), GC), mM)
        g1 = c3.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))
        cK, sF = c3.st("simpld", [g1], "%s e. KEx" % Cs(MV)), c3.st("simprd", [g1], "%s e. _om" % Fs(MV))
        NJm = "( %s +o %s )" % (Pp, Fs(MV))
        g2 = conj_split(GCo(MV))[1]
        kpC = c3.st("simp2d", [c3.st("simprd", [gcj], g2)], KPS(Cs(MV), NJm))
        kC = ran_mem(p, c3, MPK, Mm, MV, mM)
        kYC = c3.st("syl", [kC, p.st("elun2", [], "( %s e. ran %s -> %s e. %s )" % (Ks(MV), MPK, Ks(MV), YC))], "%s e. %s" % (Ks(MV), YC))
        e1 = c3.st("eqcomd", [rsp_at(p, c3, "o", Ks(MV), YC, lambda o: "( %s ` %s ) = ( %s ` %s )" % (UU1, o, UUU, o), L3(agrC, AGRC), kYC)], "( %s ` %s ) = ( %s ` %s )" % (UUU, Ks(MV), UU1, Ks(MV)))
        e2 = rsp_at(p, c3, "j", MV, Mm, lambda j: tsub(MUC["C"](j), m1), L3(u1C, U1C), mM)
        VC0, VCU = MVC(MV, UU0), MVC(MV, UUU)
        vcm = rsp_at(p, c3, "j", MV, Mm, lambda j: "%s e. %s" % (MVC(j, UU0), CV1), L3(vcc, "A. j e. %s %s e. %s" % (Mm, MVC("j", UU0), CV1)), mM)
        wc = c3.st("syl", [vcm, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VC0, CV1, W_(VC0), VC0))], "%s = %s" % (W_(VC0), VC0))
        nmc = rsp_at(p, c3, "j", MV, Mm, lambda j: NM(Cs(j), YI), L3(g(NMCR), NMCR), mM)
        nj = c3.st("syl2anc", [L3(sP, "%s e. _om" % Pp), sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(MV), NJm))], "%s e. _om" % NJm)
        tel = c3.st("mpbid", [nmc, knmtel_at(p, c3, Cs(MV), cK, NJm, nj, kpC, YI, L3(yiP, "%s e. %s" % (YI, PM)))], NTELR(Cs(MV), YI, NJm))
        nms = c3.st("sylib", [c3.st("simpld", [tel], "A. o e. %s %s" % (NJm, NM(DM(Cs(MV), "o"), YI))),
                              p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( %s <-> %s ) )" % (NM(DM(Cs(MV), "o"), YI), NM(DM(Cs(MV), "k"), YI)))],
                                   "( A. o e. %s %s <-> %s )" % (NJm, NM(DM(Cs(MV), "o"), YI), NMS(Cs(MV), NJm, YI)))], NMS(Cs(MV), NJm, YI))
        mn = {"J": MV, "U": UU0, "V": UUU, "Y": YI}
        vn = kasm.apply(p, c3, "kmvcbnm", tinst(k47a.KMVCBNM_H, mn), tsub(k47a.KMVCBNM_C, mn),
                        {"%s e. _V" % MV: c3.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV), "T e. _V": L3(tV, "T e. _V"), "%s e. %s" % (UU0, D3): L3(u0D, "%s e. %s" % (UU0, D3)),
                         "%s e. %s" % (UUU, D3): L3(uuD, "%s e. %s" % (UUU, D3)), "%s e. %s" % (YI, PM): L3(yiP, "%s e. %s" % (YI, PM)), AGRI: L3(agrI, AGRI),
                         "%s e. KEx" % Cs(MV): cK, "%s e. _om" % NJm: nj, KPS(Cs(MV), NJm): kpC, NMS(Cs(MV), NJm, YI): nms})
        assert tsub(k47a.KMVCBNM_C, mn) == "%s = %s" % (VC0, VCU)
        x1 = c3.st("eqtrd", [e1, e2], "( %s ` %s ) = %s" % (UUU, Ks(MV), W_(VC0)))
        x2 = c3.st("eqtrd", [x1, wc], "( %s ` %s ) = %s" % (UUU, Ks(MV), VC0))
        return c3.st("eqtrd", [x2, vn], UKx(UUU, MV))
    kvc = ral_intro(p, c, "j", MV, Mm, lambda j: UKx(UUU, j), pkv)
    # the names for the recursors' values
    yiyc = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (YI, YC))], "%s C_ %s" % (YI, YC))
    yyc = c.st("a1i", [p.st("sstri", [p.st("ssun1", [], "Y C_ %s" % YI), p.st("ssun1", [], "%s C_ %s" % (YI, YC))], "Y C_ %s" % YC)], "Y C_ %s" % YC)
    SPYC = tsub(SPKA, {"Y": YC})
    assert tsub(KMSPKM_C, {"M": YC}) == SPYC
    spyc = kasm.apply(p, c, "kmspkm", tinst(KMSPKM_H, {"M": YC}), SPYC, {"Y e. %s" % PM: yP, "%s e. %s" % (YC, PM): ycP, "Y C_ %s" % YC: yyc})

    def pna(c2):
        ch = [c.H, c2.H]
        el = c2.get(eNt)
        f = pere_facts(p, c, c2, ch, MV, el)
        na = nm_as_e(p, c2, f, MV)
        return K20D.knmss_at(p, c2, Ae(MV), f["%s e. KEx" % Ae(MV)], up(p, yP, "Y e. %s" % PM, ch), up(p, ycP, "%s e. %s" % (YC, PM), ch), up(p, yyc, "Y C_ %s" % YC, ch), na, Y="Y", M=YC)
    NMAAc = "A. e e. %s %s" % (NF, NM(Ae("e"), YC))
    nmaa = ral_intro(p, c, "e", MV, NF, lambda e: NM(Ae(e), YC), pna)

    def pnc(c2):
        ch = [c.H, c2.H]
        mM = c2.get(mMt)
        gcj = rsp_at(p, c2, "j'", MV, Mm, GCo, up(p, g(GC), GC, ch), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))], "%s e. KEx" % Cs(MV))
        nmc = rsp_at(p, c2, "j", MV, Mm, lambda j: NM(Cs(j), YI), up(p, g(NMCR), NMCR, ch), mM)
        return K20D.knmss_at(p, c2, Cs(MV), cK, up(p, yiP, "%s e. %s" % (YI, PM), ch), up(p, ycP, "%s e. %s" % (YC, PM), ch), up(p, yiyc, "%s C_ %s" % (YI, YC), ch), nmc, Y=YI, M=YC)
    nmca = ral_intro(p, c, "j'", MV, Mm, lambda j: NM(Cs(j), YC), pnc)
    isa = ral_intro(p, c, "e", MV, NF, lambda e: "%s e. %s" % (Ie(e), YC),
                    lambda c2: c2.st("sseldd", [up(p, yiyc, "%s C_ %s" % (YI, YC), [c.H, c2.H]), iyi(c2, MV, c2.get(eNt))], "%s e. %s" % (Ie(MV), YC)))
    ksa = ral_intro(p, c, "j'", MV, Mm, lambda j: "%s e. %s" % (Ks(j), YC),
                    lambda c2: c2.st("syl", [ran_mem(p, c2, MPK, Mm, MV, c2.get(mMt)), p.st("elun2", [], "( %s e. ran %s -> %s e. %s )" % (Ks(MV), MPK, Ks(MV), YC))], "%s e. %s" % (Ks(MV), YC)))
    NMH = [tsub(l, {"M": YC}) for l in (k46a.NMAA, k46a.NMCA, k46a.ISA, k46a.KSA)]
    assert NMH[0] == NMAAc, (NMH[0][:100], NMAAc[:100])
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    # the recursors' values
    def tvr(c3, e, el, ch):
        zl = c3.get(zD)
        f = pere_facts(p, c, c3, ch, e, el)
        f.update(semt_facts(p, c, c3, ch, ZV, zl, es=[(e, el)]))
        uul, agl, uil = up(p, uuD, "%s e. %s" % (UUU, D3), ch), up(p, agr, AGRx(UUU), ch), up(p, uiv, UIVx(UUU), ch)
        f.update(hsem_facts(p, c, c3, ch, UUU, uul, agl, uil, ZV, zl, es=[(e, el)]))
        s_, lab = ukz_fact(p, c3, UUU, up(p, kvc, KVCALLx(UUU), ch), ZV, e, QV)
        f[s_] = lab
        f.update({"%s e. %s" % (UUU, D3): uul, AGRx(UUU): agl, UIVx(UUU): uil, "T e. %s" % D3: up(p, tD, "T e. %s" % D3, ch), zD: zl})
        mE = {"s": ZV, "E": e, "U": UUU}
        HR = tinst(k43e.KVT_H, mE)
        miss = kasm.missing(c3, HR, f)
        assert not miss, [m_[:150] for m_ in miss]
        vr = kasm.apply(p, c3, "kmvrbtyp", HR, tsub(k43e.KMVRBTYP_C, mE), f)
        fx = dict(f)
        rK, _ = rtr_facts(p, c3, fx, e, ZV, zl)
        return K20D.lw_of(p, c3, "( %s ` %s )" % (MVRB(e, UUU), ZV), KRTe(e), rK, ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch), UUU, uul, vr)

    def pur(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        el = c2.get(eNt)
        mr = {"S": Z0, "E": MV, "U": UU1, "V": UUU, "Y": YC}
        fr = {"%s e. %s" % (Z0, D1): L2(z0, "%s e. %s" % (Z0, D1)), "%s e. %s" % (MV, NF): el, "%s e. %s" % (YC, PM): L2(ycP, "%s e. %s" % (YC, PM)),
              NMH[0]: L2(nmaa, NMH[0]), NMH[1]: L2(nmca, NMH[1]), NMH[2]: L2(isa, NMH[2]), NMH[3]: L2(ksa, NMH[3]),
              "%s e. %s" % (UU1, D3): L2(u1D, "%s e. %s" % (UU1, D3)), "%s e. %s" % (UUU, D3): L2(uuD, "%s e. %s" % (UUU, D3)), AGRC: L2(agrC, AGRC), SPYC: L2(spyc, SPYC)}
        KH = tinst(k47b.KMVRBNM_H, mr)
        miss = kasm.missing(c2, KH, fr)
        assert not miss, [m_[:150] for m_ in miss]
        vrn = kasm.apply(p, c2, "kmvrbnm", KH, tsub(k47b.KMVRBNM_C, mr), fr)
        VR1, VRU = MVRB(MV, UU1), MVRB(MV, UUU)
        assert tsub(k47b.KMVRBNM_C, mr) == "%s = %s" % (VR1, VRU)
        VB = k42a.MVRBbody("D", MV, "T", UUU)
        vb = c2.st("syl2anc", [c2.st("jca", [L2(sD, "D e. _V"), c2.st("elexd", [el], "%s e. _V" % MV)], "( D e. _V /\\ %s e. _V )" % MV),
                               c2.st("jca", [L2(tV, "T e. _V"), c2.st("elexd", [L2(uuD, "%s e. %s" % (UUU, D3))], "%s e. _V" % UUU)], "( T e. _V /\\ %s e. _V )" % UUU),
                               p.st("kmvrbval", [], "( ( ( D e. _V /\\ %s e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (MV, UUU, VRU, VB))], "%s = %s" % (VRU, VB))
        vru = mem_cv1g(p, c2, VRU, vb, VB, lambda c3: tvr(c3, MV, up(p, el, eNt, [c2.H, c3.H]), ch + [c3.H]), ZV)
        vr1c = c2.st("eqeltrd", [vrn, vru], "%s e. %s" % (VR1, CV1))
        wr = c2.st("syl", [vr1c, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VR1, CV1, W_(VR1), VR1))], "%s = %s" % (W_(VR1), VR1))
        uR = rsp_at(p, c2, "j", MV, NF, lambda j: tsub(MUR["C"](j), m2), L2(uuC, UUC), el)
        return c2.st("eqtrd", [c2.st("eqtrd", [uR, wr], "( %s ` %s ) = %s" % (UUU, NRf(MV), VR1)), vrn], URx(UUU, MV))
    ura = ral_intro(p, c, "e", MV, NF, lambda e: URx(UUU, e), pur)
    body = c.st("3jca", [agr, c.st("jca", [uiv, kvc], "( %s /\\ %s )" % (UIVx(UUU), KVCALLx(UUU))), ura], BODYUR(UUU))
    c.st("syl2anc", [uuD, body, p.st("rspcev", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (NV, UUU, BODYUR(NV), BODYUR(UUU)))], "( ( %s e. %s /\\ %s ) -> %s )" % (UUU, D3, BODYUR(UUU), KMINDUR))], KMINDUR)
    p.done()


# ------------------------------------------------------------------ the extended environment has a model
EXTM = k48a.EXTM
KMINDXR_L = ["T KMod E", "E e. KScp"] + [tsub(l, {"Y": Y_}) for l in KMINDUR_L[1:]]
KMINDXR_H = grp(KMINDXR_L)
KMINDXR = "E. l l KMod %s" % EXTM
assert "l" not in tstr(KMINDXR_H).split() and "l" not in EXTM.split() and "U" not in EXTM.split() and NV not in EXTM.split()


def KMINDXRG():
    """kmindexrg's conclusion (k60b): the model with the witness's facts"""
    return "E. %s e. %s ( %s KMod %s /\\ %s )" % (NV, D3, NV, EXTM, tsub(BODYUR(NV), {"Y": Y_}))


def gen_kmindexr(name="kmindexr", strong=False):
    """strong: kmindexrg (k60b), the model with the witness's facts"""
    if strong:
        p = P(name, "An environment with a model, extended by a mutual block with fresh names that meets the semantic hypotheses, has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    else:
        p = P(name, "An environment with a model, extended by a mutual block with fresh names that meets the semantic hypotheses, has a model ( ` kindexr ` for a mutual block).")
    KX = KMINDXRG() if strong else KMINDXR
    c = Ctx(p, KMINDXR_H)
    toks = set(tstr(c.t).split()) | set(KMINDXR.split()) | {NV, "s", "o", "j", "z", "m", "e", CVJ, CVE, LV}
    ZV, MV, EV, QV = pick(toks, 4)
    mY = {"Y": Y_}
    tD = c.st("syl", [c.get("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    ex = kasm.apply(p, c, "kmindur", tinst(KMINDUR_H, mY), tsub(KMINDUR, mY), {"T e. %s" % D3: tD})
    nD_ = "%s e. %s" % (NV, D3)
    c2 = Ctx(p, (c.t, nD_))
    BD_ = tsub(BODYUR(NV), mY)
    c3 = Ctx(p, (c2.t, BD_))
    AG, UI, KC, URA_ = tsub(AGRx(NV), mY), UIVx(NV), KVCALLx(NV), URAx(NV)
    bd = c3.get(BD_)
    agl = c3.st("simp1d", [bd], AG)
    ukl = c3.st("simp2d", [bd], "( %s /\\ %s )" % (UI, KC))
    uil, kcl = c3.st("simpld", [ukl], UI), c3.st("simprd", [ukl], KC)
    url = c3.st("simp3d", [bd], URA_)
    nD = c3.get(nD_)
    mMt, eNt = "%s e. %s" % (MV, Mm), "%s e. %s" % (EV, NF)
    sm = {"Y": Y_, "U": NV}

    def pperj(c4):
        ch4 = [c.H, c2.H, c3.H, c4.H]
        f = perj_facts(p, c, c4, ch4, MV, Y_)
        f[UKx(NV, MV)] = rsp_at(p, c4, "j", MV, Mm, lambda j: UKx(NV, j), up(p, kcl, KC, [c3.H, c4.H]), f[mMt])
        return kasm.build(p, c4, grp([tsub(l, {"J": MV, "Y": Y_, "U": NV}) for l in LJ]), f)
    perj = ral_intro(p, c3, CVJ, MV, Mm, lambda j: tsub(CJ(LJ, j), sm), pperj)

    def ppere(c4):
        ch4 = [c.H, c2.H, c3.H, c4.H]
        el = c4.get(eNt)
        f = pere_facts(p, c, c4, ch4, EV, el, Y_)
        f[URx(NV, EV)] = rsp_at(p, c4, "e", EV, NF, lambda e: URx(NV, e), up(p, url, URA_, [c3.H, c4.H]), el)
        return kasm.build(p, c4, grp([tsub(l, {"E": EV, "Y": Y_, "U": NV}) for l in LE]), f)
    pere = ral_intro(p, c3, CVE, EV, NF, lambda e: tsub(CE(LE, e), sm), ppere)

    def psem(c4):
        zl = c4.get("%s e. %s" % (ZV, D1))
        ch34 = [c3.H, c4.H]

        def pj(c5):
            ch5 = [c.H, c2.H, c3.H, c4.H, c5.H]
            ch45 = [c4.H, c5.H]
            ml = c5.get(mMt)
            f = hsem_facts(p, c, c5, ch5, NV, up(p, nD, nD_, ch34 + [c5.H]), up(p, agl, AG, ch34 + [c5.H]), up(p, uil, UI, ch34 + [c5.H]), ZV, up(p, zl, "%s e. %s" % (ZV, D1), ch45), Y_, m=(MV, ml))
            return kasm.build(p, c5, grp([tsub(l, {"J": MV, "S": ZV, "Y": Y_, "U": NV}) for l in LSJ]), f)
        aj = ral_intro(p, c4, CVJ, MV, Mm, lambda j: tsub(CJ(LSJ, j), {"S": ZV, "Y": Y_, "U": NV}), pj)

        def pe(c5):
            ch5 = [c.H, c2.H, c3.H, c4.H, c5.H]
            ch45 = [c4.H, c5.H]
            el = c5.get(eNt)
            z5 = up(p, zl, "%s e. %s" % (ZV, D1), ch45)
            f = semt_facts(p, c, c5, ch5, ZV, z5, Y_, es=[(EV, el)])
            f.update(hsem_facts(p, c, c5, ch5, NV, up(p, nD, nD_, ch34 + [c5.H]), up(p, agl, AG, ch34 + [c5.H]), up(p, uil, UI, ch34 + [c5.H]), ZV, z5, Y_, es=[(EV, el)]))
            s_, lab = ukz_fact(p, c5, NV, up(p, kcl, KC, ch34 + [c5.H]), ZV, EV, QV, Y_)
            f[s_] = lab
            return kasm.build(p, c5, grp([tsub(l, {"E": EV, "S": ZV, "Y": Y_, "U": NV}) for l in LSE]), f)
        ae = ral_intro(p, c4, CVE, EV, NF, lambda e: tsub(CE(LSE, e), {"S": ZV, "Y": Y_, "U": NV}), pe)
        S2 = tsub(SEMB(ZV), sm)
        assert S2 == "( A. %s e. %s %s /\\ A. %s e. %s %s )" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), {"S": ZV, "Y": Y_, "U": NV}), CVE, NF, tsub(CE(LSE, CVE), {"S": ZV, "Y": Y_, "U": NV}))
        return c4.st("jca", [aj, ae], S2)
    sem = ral_intro(p, c3, LV, ZV, D1, lambda z: tsub(SEMB(z), sm), psem)
    PERJn, PEREn, SEMn = tsub(PERJ, sm), tsub(PERE, sm), tsub(SEMSR, sm)
    KM = tinst(KMINDMR_H, {"U": NV})
    MOD = "%s KMod %s" % (NV, EXTM)
    km = kasm.apply(p, c3, "kmindmodr", KM, MOD, {nD_: nD, AG: agl, UI: uil, PERJn: perj, PEREn: pere, SEMn: sem})
    if strong:
        assert tsub(KMINDUR, mY) == "E. %s e. %s %s" % (NV, D3, BD_)
        bj = c3.st("jca", [km, c3.get(BD_)], "( %s /\\ %s )" % (MOD, BD_))
        e = p.st("ex", [bj], "( %s -> ( %s -> ( %s /\\ %s ) ) )" % (c2.H, BD_, MOD, BD_))
        r = p.st("reximdva", [e], "( %s -> ( %s -> %s ) )" % (c.H, tsub(KMINDUR, mY), KX))
    else:
        e = c3.st("syl", [km, p.st("spcev", [p.st("vex", [], "%s e. _V" % NV), p.st("!cong", [], "( l = %s -> ( l KMod %s <-> %s ) )" % (NV, EXTM, MOD))], "( %s -> %s )" % (MOD, KMINDXR))], KMINDXR)
        r = p.st("rexlimdva", [p.st("ex", [e], "( %s -> ( %s -> %s ) )" % (c2.H, BD_, KMINDXR))], "( %s -> ( %s -> %s ) )" % (c.H, tsub(KMINDUR, mY), KMINDXR))
    c.st("mpd", [ex, r], KX)
    p.done()


if __name__ == "__main__":
    gen_mupds()
    gen_kmspkm()
    gen_kmindur()
    gen_kmindexr()
    open("k48b.msrc", "w").write("\n".join(kh.L) + "\n")
