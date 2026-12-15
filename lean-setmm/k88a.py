#!/usr/bin/env python3
"""Step 4d (k88, first part): the record of blocks for the environment
invariant with nested declarations.  ` REC ( Y , B , T ) ` : every recorded
block ` w0 e. B ` (an inductive declaration with one type former, in Step
4a's form) has a set ` y0 ` of names, among the declared names ` Y ` , that
its types mention (with the shape facts ` kvinm ` and ` kvcnm ` need), its
former's and constructors' names are declared, and ` T ` gives them their
canonical values ( ` KVi ` , ` KVc ` ).  krecag: the record is kept by a
model that agrees with ` T ` on ` Y ` , for any larger set of names (the
canonical values depend only on the values at ` y0 ` ); krecun: adding a
block.  Writes k88a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k15b import dpr, VI, VC
from k19a import PM
from k20a import KVCNM_H, KVCNM
from k33a import split_tree
from k44m import grp
from k87h import V_LV, C_LV, KVINM_H, KVINM_C
del kh.L[:]

DQ = lambda d: dpr(d)
Id = lambda d: DQ(d)["I"]
CSd = lambda d: DQ(d)["CS"]
cd = lambda d, j: DQ(d)["c"](j)
VDt = lambda d, y: grp([tinst(l, {"D": d, "Y": y}) for l in V_LV])
CDt = lambda d, j, y: grp([tinst(l, {"D": d, "J": j, "Y": y}) for l in C_LV])
CDA = lambda d, y: "A. d1 e. dom %s %s" % (CSd(d), tstr(CDt(d, "d1", y)))
CNA = lambda d, Y: "A. d1 e. dom %s %s e. %s" % (CSd(d), cd(d, "d1"), Y)
CVb = lambda d, j, T: "( %s ` %s ) = %s" % (T, cd(d, j), VC(d, j, T))
CVA = lambda d, T: "A. d1 e. dom %s %s" % (CSd(d), CVb(d, "d1", T))
IVb = lambda d, T: "( %s ` %s ) = %s" % (T, Id(d), VI(d, T))
BODYt = lambda Y, d, T, y: (("%s C_ %s" % (y, Y), tstr(VDt(d, y)), CDA(d, y)), ("%s e. %s" % (Id(d), Y), CNA(d, Y)), (IVb(d, T), CVA(d, T)))
BODY = lambda Y, d, T, y: tstr(BODYt(Y, d, T, y))
RECd = lambda Y, d, T: "E. y0 e. %s %s" % (PM, BODY(Y, d, T, "y0"))
REC = lambda Y, B, T: "A. w0 e. %s %s" % (B, RECd(Y, "w0", T))
for _l in V_LV + C_LV:
    assert not {"w0", "y0", "d1"} & set(_l.split()), _l
AGY = "A. o e. Y ( T ` o ) = ( U ` o )"
KRECAG_H = (("T e. %s" % D3, "U e. %s" % D3), ("Y C_ Z", AGY), REC("Y", "B", "T"))
KRECAG_C = REC("Z", "B", "U")


def gen_krecag():
    p = P("krecag", "The record of blocks is kept by a model that agrees with the given one on the declared names, for a larger set of declared names.")
    c = Ctx(p, KRECAG_H)
    g = c.get
    used = set(c.H.split()) | set(KRECAG_C.split())
    WV, YV, JV = [v for v in ("k1", "v1", "p1", "q1", "z1", "x1") if v not in used][:3]

    def pw(c2):
        ch2 = [c.H, c2.H]
        wB = c2.get("%s e. B" % WV)
        rd = rsp_at(p, c2, "w0", WV, "B", lambda w: RECd("Y", w, "T"), c2.get(REC("Y", "B", "T")), wB)
        BY = lambda y: BODY("Y", WV, "T", y)
        BZ = lambda y: BODY("Z", WV, "U", y)
        cb = p.st("cbvrexvw", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BY("y0"), BY(YV)))], "( %s <-> E. %s e. %s %s )" % (RECd("Y", WV, "T"), YV, PM, BY(YV)))
        ex = c2.st("sylib", [rd, cb], "E. %s e. %s %s" % (YV, PM, BY(YV)))
        c3 = Ctx(p, (c2.t, "%s e. %s" % (YV, PM)))
        c4 = Ctx(p, (c3.t, BODYt("Y", WV, "T", YV)))
        ch4 = ch2 + [c3.H, c4.H]
        L4 = lambda lab, x: up(p, lab, x, ch4)
        f = {x: c4.get(x) for x in leaves(BODYt("Y", WV, "T", YV))}
        split_tree(p, c4, f[tstr(VDt(WV, YV))], VDt(WV, YV), f)
        yP = up(p, c3.get("%s e. %s" % (YV, PM)), "%s e. %s" % (YV, PM), [c3.H, c4.H])
        zz = L4(g("Y C_ Z"), "Y C_ Z")
        agy = L4(g(AGY), AGY)
        yZ = c4.st("sstrd", [f["%s C_ Y" % YV], zz], "%s C_ Z" % YV)
        iZ = c4.st("sseldd", [zz, f["%s e. Y" % Id(WV)]], "%s e. Z" % Id(WV))

        def pcz(c5):
            jD = c5.get("%s e. dom %s" % (JV, CSd(WV)))
            cy = rsp_at(p, c5, "d1", JV, "dom %s" % CSd(WV), lambda j: "%s e. Y" % cd(WV, j), up(p, f[CNA(WV, "Y")], CNA(WV, "Y"), [c4.H, c5.H]), jD)
            return c5.st("sseldd", [up(p, zz, "Y C_ Z", [c4.H, c5.H]), cy], "%s e. Z" % cd(WV, JV))
        cnz = ral_intro(p, c4, "d1", JV, "dom %s" % CSd(WV), lambda j: "%s e. Z" % cd(WV, j), pcz)
        # the agreement on y0
        AGo = "A. o e. %s ( T ` o ) = ( U ` o )" % YV
        AG1 = "A. u1 e. %s ( T ` u1 ) = ( U ` u1 )" % YV
        ago = c4.st("mpd", [agy, c4.st("syl", [f["%s C_ Y" % YV], p.st("ssralv", [], "( %s C_ Y -> ( %s -> %s ) )" % (YV, AGY, AGo))], "( %s -> %s )" % (AGY, AGo))], AGo)
        ag1 = c4.st("sylib", [ago, p.st("cbvralvw", [p.st("!cong", [], "( o = u1 -> ( ( T ` o ) = ( U ` o ) <-> ( T ` u1 ) = ( U ` u1 ) ) )")], "( %s <-> %s )" % (AGo, AG1))], AG1)
        base = {"%s e. _V" % WV: c4.st("a1i", [p.st("vex", [], "%s e. _V" % WV)], "%s e. _V" % WV), "T e. %s" % D3: L4(g("T e. %s" % D3), "T e. %s" % D3),
                "U e. %s" % D3: L4(g("U e. %s" % D3), "U e. %s" % D3), "%s e. %s" % (YV, PM): yP}
        fv = dict(base)
        fv[AG1] = ag1
        for l in leaves(VDt(WV, YV)):
            fv[l] = f[l]
        vin = kasm.apply(p, c4, "kvinm", tinst(KVINM_H, {"D": WV, "Y": YV}), tinst(KVINM_C, {"D": WV, "Y": YV}), fv)
        at = rsp_at(p, c4, "o", Id(WV), "Y", lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), agy, f["%s e. Y" % Id(WV)])
        iv = c4.st("eqtrd", [c4.st("eqtr3d", [at, f[IVb(WV, "T")]], "( U ` %s ) = %s" % (Id(WV), VI(WV, "T"))), vin], IVb(WV, "U"))

        def pcv(c5):
            ch5 = [c4.H, c5.H]
            L5 = lambda lab, x: up(p, lab, x, ch5)
            jD = c5.get("%s e. dom %s" % (JV, CSd(WV)))
            cy = rsp_at(p, c5, "d1", JV, "dom %s" % CSd(WV), lambda j: "%s e. Y" % cd(WV, j), L5(f[CNA(WV, "Y")], CNA(WV, "Y")), jD)
            tv = rsp_at(p, c5, "d1", JV, "dom %s" % CSd(WV), lambda j: CVb(WV, j, "T"), L5(f[CVA(WV, "T")], CVA(WV, "T")), jD)
            cdj = rsp_at(p, c5, "d1", JV, "dom %s" % CSd(WV), lambda j: tstr(CDt(WV, j, YV)), L5(f[CDA(WV, YV)], CDA(WV, YV)), jD)
            fc = split_tree(p, c5, cdj, CDt(WV, JV, YV))
            for k_, v_ in base.items():
                fc[k_] = L5(v_, k_)
            fc[AGo] = L5(ago, AGo)
            sb = {"D": WV, "J": JV, "Y": YV}
            vcn = kasm.apply(p, c5, "kvcnm", tinst(KVCNM_H, sb), tinst(KVCNM, sb), fc)
            at5 = rsp_at(p, c5, "o", cd(WV, JV), "Y", lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), L5(agy, AGY), cy)
            return c5.st("eqtrd", [c5.st("eqtr3d", [at5, tv], "( U ` %s ) = %s" % (cd(WV, JV), VC(WV, JV, "T"))), vcn], CVb(WV, JV, "U"))
        cvu = ral_intro(p, c4, "d1", JV, "dom %s" % CSd(WV), lambda j: CVb(WV, j, "U"), pcv)
        bz = kasm.build(p, c4, BODYt("Z", WV, "U", YV), {"%s C_ Z" % YV: yZ, "%s e. Z" % Id(WV): iZ, CNA(WV, "Z"): cnz, IVb(WV, "U"): iv, CVA(WV, "U"): cvu,
                                                        tstr(VDt(WV, YV)): f[tstr(VDt(WV, YV))], CDA(WV, YV): f[CDA(WV, YV)]})
        ez = c4.st("syl2anc", [yP, bz, p.st("rspcev", [p.st("!cong", [], "( y0 = %s -> ( %s <-> %s ) )" % (YV, BZ("y0"), BZ(YV)))], "( ( %s e. %s /\\ %s ) -> %s )" % (YV, PM, BZ(YV), RECd("Z", WV, "U")))],
                   RECd("Z", WV, "U"))
        im = p.st("ex", [ez], "( %s -> ( %s -> %s ) )" % (c3.H, BY(YV), RECd("Z", WV, "U")))
        rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c2.H, YV, PM, BY(YV), RECd("Z", WV, "U")))
        return c2.st("mpd", [ex, rl], RECd("Z", WV, "U"))
    ral_intro(p, c, "w0", WV, "B", lambda w: RECd("Z", w, "U"), pw)
    p.done()


KRECUN_H = (REC("Y", "B", "T"), "W e. _V", RECd("Y", "W", "T"))
KRECUN_C = REC("Y", "( B u. { W } )", "T")


def gen_krecun():
    p = P("krecun", "Adding a block with its record to the record of blocks.")
    c = Ctx(p, KRECUN_H)
    g = c.get
    RW = lambda w: RECd("Y", w, "T")
    sg = p.st("ralsng", [p.st("!cong", [], "( w0 = W -> ( %s <-> %s ) )" % (RW("w0"), RW("W")))], "( W e. _V -> ( A. w0 e. { W } %s <-> %s ) )" % (RW("w0"), RW("W")))
    sn = c.st("mpbird", [g(RW("W")), c.st("syl", [g("W e. _V"), sg], "( A. w0 e. { W } %s <-> %s )" % (RW("w0"), RW("W")))], "A. w0 e. { W } %s" % RW("w0"))
    both = c.st("jca", [g(REC("Y", "B", "T")), sn], "( %s /\\ A. w0 e. { W } %s )" % (REC("Y", "B", "T"), RW("w0")))
    c.st("sylibr", [both, p.st("ralunb", [], "( %s <-> ( %s /\\ A. w0 e. { W } %s ) )" % (KRECUN_C, REC("Y", "B", "T"), RW("w0")))], KRECUN_C)
    p.done()


if __name__ == "__main__":
    gen_krecag()
    gen_krecun()
    open("k88a.msrc", "w").write("\n".join(kh.L) + "\n")
