#!/usr/bin/env python3
"""v2 (k91, first part): the record of Step 4b blocks.  ` REC4b ( Y , B , T ) ` :
every recorded block ` w0 e. B ` (an inductive declaration with recursive
fields, in Step 4b's form) has a set ` y0 ` of names among the declared
names ` Y ` that its constructors' types mention (with the shape facts
` kvcbnm ` needs) and the admissibility of the block ( ` KAdmR ` , k37a's
` ADMR ` ) in a scoped environment ` e1 ` whose declared names are ` y0 `
outside the former's name and of which the witness below is a model, its former's and constructors' names are declared, and
for some constant values ` s0 ` that agree with ` T ` on ` y0 ` outside
the former's name, ` T ` gives the former and the constructors their
canonical values ` KVib ` at ` s0 ` and ` KVcb ` at ` s0 ` and ` T ` .
The witness ` s0 ` (the model before the block was declared) makes the
record independent of how ` KVib ` depends on its constant values.
krec4bag: the record is kept by a model that agrees with ` T ` on ` Y ` ,
for any larger set of names ( ` kvcbnm ` for the constructors);
krec4bun: adding a block.  df-kadmr: ` KAdmR ` , the pairs of an
environment and a block that passes ` ADMR ` there at some levels and
recursor name; kadmreq: its membership.  Writes k91a.msrc."""
import re
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k15b import dpr
from k19a import PM
from k24a import VIB, VCB
from k32a import KVCBNM_H, KVCBNM_C
from k33a import split_tree
import k37a
del kh.L[:]

Id = lambda d: dpr(d)["I"]
CSd = lambda d: dpr(d)["CS"]
cd = lambda d, j: dpr(d)["c"](j)
CB4t = lambda d, j, y: tinst((KVCBNM_H[1][1], KVCBNM_H[1][2]), {"D": d, "J": j, "Y": y})
CB4A = lambda d, y: "A. d1 e. dom %s %s" % (CSd(d), tstr(CB4t(d, "d1", y)))
CNA = lambda d, Y: "A. d1 e. dom %s %s e. %s" % (CSd(d), cd(d, "d1"), Y)
AGXb = lambda s, U, o: "( %s ` %s ) = ( %s ` %s )" % (s, o, U, o)
AGX = lambda d, s, U, y: "A. o e. ( %s \\ { %s } ) %s" % (y, Id(d), AGXb(s, U, "o"))
# the admissibility of a block in an environment, at some levels and recursor name
ADMRf = lambda e, d, l, r: tinst(tstr(k37a.ADMR_t), {"E": e, "D": d, "L": l, "R": r})
KADMRB = lambda e, d: "E. l1 E. r1 %s" % ADMRf(e, d, "l1", "r1")
KADMR_DEF = "KAdmR = { <. i0 , j0 >. | %s }" % KADMRB("i0", "j0")
assert not {"i0", "j0", "l1", "r1", "e1"} & set(tstr(k37a.ADMR_t).split())
ADM4 = lambda d, s, y: "E. e1 ( ( dom ( 1st ` e1 ) = ( %s \\ { %s } ) /\\ %s KMod e1 /\\ e1 e. KScp ) /\\ <. e1 , %s >. e. KAdmR )" % (y, Id(d), s, d)
KADMREQ = "( ( E e. _V /\\ D e. _V ) -> ( <. E , D >. e. KAdmR <-> %s ) )" % KADMRB("E", "D")
IVB = lambda d, s, U: "( %s ` %s ) = %s" % (U, Id(d), VIB(d, s))
CVB = lambda d, j, s, U: "( %s ` %s ) = %s" % (U, cd(d, j), VCB(d, j, s, U))
CVBA = lambda d, s, U: "A. d1 e. dom %s %s" % (CSd(d), CVB(d, "d1", s, U))
BODY4bt = lambda Y, d, s, U, y: (("%s C_ %s" % (y, Y), CB4A(d, y), ADM4(d, s, y)), ("%s e. %s" % (Id(d), Y), CNA(d, Y)), (AGX(d, s, U, y), (IVB(d, s, U), CVBA(d, s, U))))
BODY4b = lambda Y, d, s, U, y: tstr(BODY4bt(Y, d, s, U, y))
RECd4bs = lambda Y, d, U, y: "E. s0 e. %s %s" % (D3, BODY4b(Y, d, "s0", U, y))
RECd4b = lambda Y, d, U: "E. y0 e. %s %s" % (PM, RECd4bs(Y, d, U, "y0"))
REC4b = lambda Y, B, T: "A. w0 e. %s %s" % (B, RECd4b(Y, "w0", T))
for _l in leaves(CB4t("D", "J", "Y")):
    assert not {"w0", "y0", "s0", "d1", "o"} & set(_l.split()), _l
AGY = "A. o e. Y ( T ` o ) = ( U ` o )"
KREC4BAG_H = (("T e. %s" % D3, "U e. %s" % D3), ("Y C_ Z", AGY), REC4b("Y", "B", "T"))
KREC4BAG_C = REC4b("Z", "B", "U")


def gen_krec4bag():
    p = P("krec4bag", "The record of Step 4b blocks is kept by a model that agrees with the given one on the declared names, for a larger set of declared names.")
    c = Ctx(p, KREC4BAG_H)
    g = c.get
    used = set(c.H.split()) | set(KREC4BAG_C.split())
    WV, YV, SV, JV, OV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1", "u1") if v not in used][:5]

    def pw(c2):
        wB = c2.get("%s e. B" % WV)
        rd = rsp_at(p, c2, "w0", WV, "B", lambda w: RECd4b("Y", w, "T"), c2.get(REC4b("Y", "B", "T")), wB)
        RY = lambda y: RECd4bs("Y", WV, "T", y)
        RZ = lambda y: RECd4bs("Z", WV, "U", y)
        cb = p.st("cbvrexvw", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, RY("y0"), RY(YV)))], "( %s <-> E. %s e. %s %s )" % (RECd4b("Y", WV, "T"), YV, PM, RY(YV)))
        ex = c2.st("sylib", [rd, cb], "E. %s e. %s %s" % (YV, PM, RY(YV)))
        c3 = Ctx(p, (c2.t, "%s e. %s" % (YV, PM)))
        c3r = Ctx(p, (c3.t, RY(YV)))
        BY = lambda s: BODY4b("Y", WV, s, "T", YV)
        BZ = lambda s: BODY4b("Z", WV, s, "U", YV)
        cb3 = p.st("cbvrexvw", [p.st("!cong", [], "( s0 = %s -> ( %s <-> %s ) )" % (SV, BY("s0"), BY(SV)))], "( %s <-> E. %s e. %s %s )" % (RY(YV), SV, D3, BY(SV)))
        ex3 = c3r.st("sylib", [c3r.get(RY(YV)), cb3], "E. %s e. %s %s" % (SV, D3, BY(SV)))
        c4 = Ctx(p, (c3r.t, "%s e. %s" % (SV, D3)))
        c5 = Ctx(p, (c4.t, BODY4bt("Y", WV, SV, "T", YV)))
        ch5 = [c.H, c2.H, c3.H, c3r.H, c4.H, c5.H]
        L5 = lambda lab, x: up(p, lab, x, ch5)
        f = {x: c5.get(x) for x in leaves(BODY4bt("Y", WV, SV, "T", YV))}
        zz = L5(g("Y C_ Z"), "Y C_ Z")
        agy = L5(g(AGY), AGY)
        yP = up(p, c3.get("%s e. %s" % (YV, PM)), "%s e. %s" % (YV, PM), [c3.H, c3r.H, c4.H, c5.H])
        sD = up(p, c4.get("%s e. %s" % (SV, D3)), "%s e. %s" % (SV, D3), [c4.H, c5.H])
        tD = L5(g("T e. %s" % D3), "T e. %s" % D3)
        uD = L5(g("U e. %s" % D3), "U e. %s" % D3)
        yy = f["%s C_ Y" % YV]
        yZ = c5.st("sstrd", [yy, zz], "%s C_ Z" % YV)
        iZ = c5.st("sseldd", [zz, f["%s e. Y" % Id(WV)]], "%s e. Z" % Id(WV))
        MD = "dom %s" % CSd(WV)

        def pcz(c6):
            jD = c6.get("%s e. %s" % (JV, MD))
            cy = rsp_at(p, c6, "d1", JV, MD, lambda j: "%s e. Y" % cd(WV, j), up(p, f[CNA(WV, "Y")], CNA(WV, "Y"), [c5.H, c6.H]), jD)
            return c6.st("sseldd", [up(p, zz, "Y C_ Z", [c5.H, c6.H]), cy], "%s e. Z" % cd(WV, JV))
        cnz = ral_intro(p, c5, "d1", JV, MD, lambda j: "%s e. Z" % cd(WV, j), pcz)
        YI = "( %s \\ { %s } )" % (YV, Id(WV))

        def pag(c6):
            ch6 = [c5.H, c6.H]
            oI = c6.get("%s e. %s" % (OV, YI))
            oY = c6.st("sseldd", [up(p, yy, "%s C_ Y" % YV, ch6), c6.st("eldifad", [oI], "%s e. %s" % (OV, YV))], "%s e. Y" % OV)
            st = rsp_at(p, c6, "o", OV, YI, lambda o: AGXb(SV, "T", o), up(p, f[AGX(WV, SV, "T", YV)], AGX(WV, SV, "T", YV), ch6), oI)
            tu = rsp_at(p, c6, "o", OV, "Y", lambda o: AGXb("T", "U", o), up(p, agy, AGY, ch6), oY)
            return c6.st("eqtrd", [st, tu], AGXb(SV, "U", OV))
        agx = ral_intro(p, c5, "o", OV, YI, lambda o: AGXb(SV, "U", o), pag)
        at = rsp_at(p, c5, "o", Id(WV), "Y", lambda o: AGXb("T", "U", o), agy, f["%s e. Y" % Id(WV)])
        iv = c5.st("eqtr3d", [at, f[IVB(WV, SV, "T")]], IVB(WV, SV, "U"))
        AGRy = "A. o e. %s ( T ` o ) = ( U ` o )" % YV
        agr = c5.st("mpd", [agy, c5.st("syl", [yy, p.st("ssralv", [], "( %s C_ Y -> ( %s -> %s ) )" % (YV, AGY, AGRy))], "( %s -> %s )" % (AGY, AGRy))], AGRy)

        def pcv(c6):
            ch6 = [c5.H, c6.H]
            L6 = lambda lab, x: up(p, lab, x, ch6)
            jD = c6.get("%s e. %s" % (JV, MD))
            cy = rsp_at(p, c6, "d1", JV, MD, lambda j: "%s e. Y" % cd(WV, j), L6(f[CNA(WV, "Y")], CNA(WV, "Y")), jD)
            tv = rsp_at(p, c6, "d1", JV, MD, lambda j: CVB(WV, j, SV, "T"), L6(f[CVBA(WV, SV, "T")], CVBA(WV, SV, "T")), jD)
            cbj = rsp_at(p, c6, "d1", JV, MD, lambda j: tstr(CB4t(WV, j, YV)), L6(f[CB4A(WV, YV)], CB4A(WV, YV)), jD)
            sb = {"D": WV, "J": JV, "T": SV, "U": "T", "V": "U", "Y": YV}
            fk = split_tree(p, c6, cbj, CB4t(WV, JV, YV))
            fk["%s e. _V" % WV] = c6.st("a1i", [p.st("vex", [], "%s e. _V" % WV)], "%s e. _V" % WV)
            fk["%s e. _V" % JV] = c6.st("a1i", [p.st("vex", [], "%s e. _V" % JV)], "%s e. _V" % JV)
            fk["%s e. _V" % SV] = c6.st("elexd", [L6(sD, "%s e. %s" % (SV, D3))], "%s e. _V" % SV)
            fk["T e. %s" % D3] = L6(tD, "T e. %s" % D3)
            fk["U e. %s" % D3] = L6(uD, "U e. %s" % D3)
            fk["%s e. ~P _om" % YV] = L6(yP, "%s e. %s" % (YV, PM))
            fk[AGRy] = L6(agr, AGRy)
            vcn = kasm.apply(p, c6, "kvcbnm", tinst(KVCBNM_H, sb), tinst(KVCBNM_C, sb), fk)
            at6 = rsp_at(p, c6, "o", cd(WV, JV), "Y", lambda o: AGXb("T", "U", o), L6(agy, AGY), cy)
            return c6.st("eqtrd", [c6.st("eqtr3d", [at6, tv], "( U ` %s ) = %s" % (cd(WV, JV), VCB(WV, JV, SV, "T"))), vcn], CVB(WV, JV, SV, "U"))
        cvu = ral_intro(p, c5, "d1", JV, MD, lambda j: CVB(WV, j, SV, "U"), pcv)
        bz = kasm.build(p, c5, BODY4bt("Z", WV, SV, "U", YV), {"%s C_ Z" % YV: yZ, CB4A(WV, YV): f[CB4A(WV, YV)], ADM4(WV, SV, YV): f[ADM4(WV, SV, YV)], "%s e. Z" % Id(WV): iZ, CNA(WV, "Z"): cnz,
                                                            AGX(WV, SV, "U", YV): agx, IVB(WV, SV, "U"): iv, CVBA(WV, SV, "U"): cvu})
        es = c5.st("syl2anc", [sD, bz, p.st("rspcev", [p.st("!cong", [], "( s0 = %s -> ( %s <-> %s ) )" % (SV, BZ("s0"), BZ(SV)))], "( ( %s e. %s /\\ %s ) -> %s )" % (SV, D3, BZ(SV), RZ(YV)))], RZ(YV))
        ey = c5.st("syl2anc", [yP, es, p.st("rspcev", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, RZ("y0"), RZ(YV)))], "( ( %s e. %s /\\ %s ) -> %s )" % (YV, PM, RZ(YV), RECd4b("Z", WV, "U")))],
                   RECd4b("Z", WV, "U"))
        im4 = p.st("ex", [ey], "( %s -> ( %s -> %s ) )" % (c4.H, BY(SV), RECd4b("Z", WV, "U")))
        rl4 = p.st("rexlimdva", [im4], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c3r.H, SV, D3, BY(SV), RECd4b("Z", WV, "U")))
        e3 = c3r.st("mpd", [ex3, rl4], RECd4b("Z", WV, "U"))
        im3 = p.st("ex", [e3], "( %s -> ( %s -> %s ) )" % (c3.H, RY(YV), RECd4b("Z", WV, "U")))
        rl3 = p.st("rexlimdva", [im3], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c2.H, YV, PM, RY(YV), RECd4b("Z", WV, "U")))
        return c2.st("mpd", [ex, rl3], RECd4b("Z", WV, "U"))
    ral_intro(p, c, "w0", WV, "B", lambda w: RECd4b("Z", w, "U"), pw)
    p.done()


KREC4BUN_H = (REC4b("Y", "B", "T"), "W e. _V", RECd4b("Y", "W", "T"))
KREC4BUN_C = REC4b("Y", "( B u. { W } )", "T")


def gen_krec4bun():
    p = P("krec4bun", "Adding a Step 4b block with its record to the record of Step 4b blocks.")
    c = Ctx(p, KREC4BUN_H)
    g = c.get
    RW = lambda w: RECd4b("Y", w, "T")
    sg = p.st("ralsng", [p.st("!cong", [], "( w0 = W -> ( %s <-> %s ) )" % (RW("w0"), RW("W")))], "( W e. _V -> ( A. w0 e. { W } %s <-> %s ) )" % (RW("w0"), RW("W")))
    sn = c.st("mpbird", [g(RW("W")), c.st("syl", [g("W e. _V"), sg], "( A. w0 e. { W } %s <-> %s )" % (RW("w0"), RW("W")))], "A. w0 e. { W } %s" % RW("w0"))
    both = c.st("jca", [g(REC4b("Y", "B", "T")), sn], "( %s /\\ A. w0 e. { W } %s )" % (REC4b("Y", "B", "T"), RW("w0")))
    c.st("sylibr", [both, p.st("ralunb", [], "( %s <-> ( %s /\\ A. w0 e. { W } %s ) )" % (KREC4BUN_C, REC4b("Y", "B", "T"), RW("w0")))], KREC4BUN_C)
    p.done()


def gen_kadmr():
    toks = sorted(set(x for x in KADMR_DEF.split() if re.fullmatch(r"[a-z](['\"]|[01])?", x)))
    kh.L.extend([
        "$( The pairs of an environment and a declaration with recursive fields",
        "   that passes the checks of Lean4Lean ( ` ADMR ` ) there, at some level",
        "   count and recursor name. $)",
        "$c KAdmR $.",
        "$( Extend class notation with the admissible declarations with recursive",
        "   fields. $)",
        "ckadmr $a class KAdmR $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the admissible declarations with recursive fields. $)",
        "  df-kadmr $a |- %s $." % KADMR_DEF,
        "$}",
        ""])
    p = P("kadmreq", "Membership in ` KAdmR ` : the declaration passes the checks in the environment at some level count and recursor name.")
    OP = KADMR_DEF[len("KAdmR = "):]
    e1 = p.st("!cong", [], "( i0 = E -> ( %s <-> %s ) )" % (KADMRB("i0", "j0"), KADMRB("E", "j0")))
    e2 = p.st("!cong", [], "( j0 = D -> ( %s <-> %s ) )" % (KADMRB("E", "j0"), KADMRB("E", "D")))
    op = p.st("opelopabg", [e1, e2], "( ( E e. _V /\\ D e. _V ) -> ( <. E , D >. e. %s <-> %s ) )" % (OP, KADMRB("E", "D")))
    el = p.st("eleq2i", [p.st("df-kadmr", [], KADMR_DEF)], "( <. E , D >. e. KAdmR <-> <. E , D >. e. %s )" % OP)
    p.st("bitrid", [el, op], KADMREQ)
    p.done()


if __name__ == "__main__":
    gen_kadmr()
    gen_krec4bag()
    gen_krec4bun()
    open("k91a.msrc", "w").write("\n".join(kh.L) + "\n")
