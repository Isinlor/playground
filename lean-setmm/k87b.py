#!/usr/bin/env python3
"""Step 4d (k87, second part): kn4cl, the members of the nested step's final
context that are Step 4c's facts at the auxiliary model ` U ` : each is a
fact of k48a's ` PERJ ` , ` PERE ` or ` SEMSR ` (the per-constructor,
per-former and per-level facts of Step 4c's typing lemmas, which
` kmindexrh ` gives) at a constructor, a former or a constructor's owner and
at a level valuation or the block's levels ` SGN ` of one, possibly under a
guard on the owner, or a conjunct of such a fact instantiated at the
parameters' valuation ` R0 ` (no parameters), or a fact of Step 4c's
admissibility with its bound variables renamed.  Writes k87b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k33a import split_tree
from k44m import grp
from k41h import NF, Mm, Os, USp
from k72c import SGs
from k81c import SGN
from k82a import ORC
import k48a
import kn4c
from kn4c import DE, UF, recipe, split_q, conj_parts, split_all, inst_prove, inst_fam, peel, unguard
del kh.L[:]

RECS = {i: recipe(l) for i, l in enumerate(UF)}
TGT = [i for i in RECS if RECS[i] and RECS[i][0] in ("ALL", "PJL", "ALPHA")]
assert len(TGT) == 82, len(TGT)
SEMu = tsub(k48a.SEMSR, {"Y": DE})
PERJu = tsub(k48a.PERJ, {"Y": DE})
PEREu = tsub(k48a.PERE, {"Y": DE})
CJY = lambda z, v: tsub(tsub(k48a.CJ(k48a.LSJ, v), {"S": z}), {"Y": DE})
CEY = lambda z, v: tsub(tsub(k48a.CE(k48a.LSE, v), {"S": z}), {"Y": DE})
CJ0 = lambda v: tsub(k48a.CJ(k48a.LJ, v), {"Y": DE})
CE0 = lambda v: tsub(k48a.CE(k48a.LE, v), {"Y": DE})
SEMBY = lambda z: "( A. j e. %s %s /\\ A. c e. %s %s )" % (Mm, CJY(z, "j"), NF, CEY(z, "c"))
assert SEMu == "A. l' e. %s %s" % (D1, SEMBY("l'")) and PERJu == "A. j e. %s %s" % (Mm, CJ0("j")) and PEREu == "A. c e. %s %s" % (NF, CE0("c"))
OJN = "A. o e. %s %s e. %s" % (Mm, Os("o"), NF)
PP0 = "( 1st ` ( 1st ` ( 2nd ` D ) ) ) = (/)"
assert OJN in kn4c.KMADM_L and PP0 in UF
ASRC = [RECS[i][1] for i in TGT if RECS[i][0] == "ALPHA"]
CK = lambda j: "( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` %s ) ) )" % j
NEED = sorted(set([(RECS[i][1], RECS[i][2]) for i in TGT if RECS[i][0] == "ALL"] + [("LSJ", RECS[i][1]) for i in TGT if RECS[i][0] == "PJL"] + [("LJ", 0)]))
VAR = {"LSJ": ("J", "j", Mm), "LJ": ("J", "j", Mm), "LSE": ("E", "c", NF), "LE": ("E", "c", NF)}


def Gs(fam, k):
    var, bv, dom = VAR[fam]
    if fam in ("LSJ", "LSE"):
        return "A. l' e. %s A. %s e. %s %s" % (D1, bv, dom, inst_fam(fam, k, var, bv, "l'"))
    return "A. %s e. %s %s" % (bv, dom, inst_fam(fam, k, var, bv, None))


def path_to(tree, leaf):
    if isinstance(tree, str):
        return [] if tree == leaf else None
    for ix, sub in enumerate(tree):
        r = path_to(sub, leaf)
        if r is not None:
            return [ix] + r
    return None


def extract(p, c, lab, tree, leaf):
    for ix in path_to(tree, leaf):
        rules = ("simpld", "simprd") if len(tree) == 2 else ("simp1d", "simp2d", "simp3d")
        tree = tree[ix]
        lab = c.st(rules[ix], [lab], tstr(tree))
    return lab


def gen_kn4g(name, src, fks):
    """( src -> the general facts Gs ( fam , k ) ) for ( fam , k ) in fks"""
    p = P(name, "Step 4c's facts at the auxiliary model, per constructor, former and level valuation, as separate statements (from ` %s ` of ` kmindexrh ` )." % {SEMu: "SEMSR", PERJu: "PERJ", PEREu: "PERE"}[src])
    c = Ctx(p, src)
    facts = {}
    for fam, k in fks:
        var, bv, dom = VAR[fam]
        used = set(c.H.split())
        ZV, QV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1") if v not in used][:2]
        if fam in ("LSJ", "LSE"):
            def ps(c2, fam=fam, k=k, var=var, bv=bv, dom=dom):
                zD = c2.get("%s e. %s" % (ZV, D1))

                def pq(c3):
                    qD = c3.get("%s e. %s" % (QV, dom))
                    sem = rsp_at(p, c3, "l'", ZV, D1, SEMBY, c3.get(SEMu), c3.get("%s e. %s" % (ZV, D1)))
                    if fam == "LSJ":
                        part = c3.st("simpld", [sem], "A. j e. %s %s" % (Mm, CJY(ZV, "j")))
                        inst = rsp_at(p, c3, "j", QV, Mm, lambda v: CJY(ZV, v), part, qD)
                        tree = tinst(tinst(grp([tsub(l, {"J": QV}) for l in k48a.LSJ]), {"S": ZV}), {"Y": DE})
                    else:
                        part = c3.st("simprd", [sem], "A. c e. %s %s" % (NF, CEY(ZV, "c")))
                        inst = rsp_at(p, c3, "c", QV, NF, lambda v: CEY(ZV, v), part, qD)
                        tree = tinst(tinst(grp([tsub(l, {"E": QV}) for l in k48a.LSE]), {"S": ZV}), {"Y": DE})
                    return extract(p, c3, inst, tree, inst_fam(fam, k, var, QV, ZV))
                return ral_intro(p, c2, bv, QV, dom, lambda v: inst_fam(fam, k, var, v, ZV), pq)
            facts[Gs(fam, k)] = ral_intro(p, c, "l'", ZV, D1, lambda z, fam=fam, k=k, var=var, bv=bv, dom=dom: "A. %s e. %s %s" % (bv, dom, inst_fam(fam, k, var, bv, z)), ps)
        else:
            def pq(c3, fam=fam, k=k, var=var, bv=bv, dom=dom):
                qD = c3.get("%s e. %s" % (QV, dom))
                if fam == "LJ":
                    inst = rsp_at(p, c3, "j", QV, Mm, CJ0, c3.get(PERJu), qD)
                    tree = tinst(grp([tsub(l, {"J": QV}) for l in k48a.LJ]), {"Y": DE})
                else:
                    inst = rsp_at(p, c3, "c", QV, NF, CE0, c3.get(PEREu), qD)
                    tree = tinst(grp([tsub(l, {"E": QV}) for l in k48a.LE]), {"Y": DE})
                return extract(p, c3, inst, tree, inst_fam(fam, k, var, QV, None))
            facts[Gs(fam, k)] = ral_intro(p, c, bv, QV, dom, lambda v, fam=fam, k=k, var=var: inst_fam(fam, k, var, v, None), pq)
    kasm.build(p, c, grp([Gs(f, k) for f, k in fks]), facts)
    p.done()


def gen_kn4t(name, tg, fks, desc):
    """the targets tg from the general facts of fks , OJN , PP0 and U e. D3"""
    p = P(name, desc)
    H = grp([Gs(f, k) for f, k in fks] + [OJN, PP0, "U e. %s" % D3] + [RECS[i][1] for i in tg if RECS[i][0] == "ALPHA"])
    c = Ctx(p, H)
    used0 = set(c.H.split()) | set(" ".join(UF[i] for i in tg).split())
    FRESH = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "g1", "h1", "m0", "l1", "d0", "e0") if v not in used0]

    def sgn_lab(cc, zs, zD):
        SGB = SGs[len("( n e. _om |-> "):-2]
        KLO = "( ( KLv ` _om ) ^m _om )"
        us = cc.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
        SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` %s ) )" % (USp, zs)
        sgj = cc.st("syl2anc", [zD, us, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (zs, D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
        SGz = tsub(SGN, {"s": zs})
        assert SGz == "( n1 e. _om |-> %s )" % tsub(SGB, {"n": "n1", "s": zs})
        ej = p.st("cbvmptv", [p.st("!cong", [], "( j = n1 -> ( ( KEv ` ( %s ` j ) ) ` %s ) = %s )" % (USp, zs, tsub(SGB, {"n": "n1", "s": zs})))], "%s = %s" % (SGj, SGz))
        return SGz, cc.st("eqeltrrd", [cc.st("a1i", [ej], "%s = %s" % (SGj, SGz)), sgj], "%s e. %s" % (SGz, D1))

    def fam_lab(cc, fam, k, val, valD, sig, sigD):
        var, bv, dom = VAR[fam]
        lab = cc.get(Gs(fam, k))
        if fam in ("LSJ", "LSE"):
            lab = rsp_at(p, cc, "l'", sig, D1, lambda z: "A. %s e. %s %s" % (bv, dom, inst_fam(fam, k, var, bv, z)), lab, sigD)
        return rsp_at(p, cc, bv, val, dom, lambda v: inst_fam(fam, k, var, v, sig), lab, valD)

    def r0_lab(cc, j, jM, sig, sigD):
        ck = fam_lab(cc, "LJ", 0, j, jM, None, None)
        assert inst_fam("LJ", 0, "J", j, None) == "%s e. KEx" % CK(j)
        XT0 = "( ( KXt ` %s ) ` <. (/) , <. %s , <. %s , U >. >. >. )" % (CK(j), sig, R0)
        DOM = "( ( KXt ` %s ) ` <. ( 1st ` ( 1st ` ( 2nd ` D ) ) ) , <. %s , <. %s , U >. >. >. )" % (CK(j), sig, R0)
        r0 = cc.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
        HX = "( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx )" % (sig, D1, R0, D2, D3, CK(j))
        h = cc.st("jca", [cc.st("3jca", [sigD, r0, cc.get("U e. %s" % D3)], "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (sig, D1, R0, D2, D3)), ck], HX)
        xe = cc.st("syl", [h, p.st("kxt0r", [], "( %s -> %s = { %s } )" % (HX, XT0, R0))], "%s = { %s }" % (XT0, R0))
        sn = cc.st("a1i", [p.st("snid", [p.st("elexi", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. _V" % R0)], "%s e. { %s }" % (R0, R0))], "%s e. { %s }" % (R0, R0))
        x0 = cc.st("eleqtrrd", [sn, xe], "%s e. %s" % (R0, XT0))
        cg = p.st("!cong", [], "( ( 1st ` ( 1st ` ( 2nd ` D ) ) ) = (/) -> ( %s e. %s <-> %s e. %s ) )" % (R0, DOM, R0, XT0))
        return cc.st("mpbird", [x0, cc.st("syl", [cc.get(PP0), cg], "( %s e. %s <-> %s e. %s )" % (R0, DOM, R0, XT0))], "%s e. %s" % (R0, DOM)), DOM

    def prove_target(i):
        t = UF[i]
        r = RECS[i]
        if r[0] == "ALPHA":
            return inst_prove(p, c, c.get(r[1]), r[1], t, ())
        pre, b = peel(t)
        sv = [v for v, d in pre if d == D1]
        qv = [(v, d) for v, d in pre if d != D1]
        assert len(qv) == 1, t[:120]
        qn, qdom = qv[0]
        tok = set(t.split()) | set(c.H.split())
        ZS, QV = [v for v in FRESH if v not in tok][:2]

        def body_t(zs, qq):
            m = {qn: qq}
            if sv:
                m[sv[0]] = zs
            return tsub(b, m)

        def core(cc, zs, qq):
            qD = cc.get("%s e. %s" % (qq, qdom))
            zD = cc.get("%s e. %s" % (zs, D1)) if sv else None
            jM = qD
            if qdom == ORC:
                jM = cc.st("syl", [qD, p.st("elrabi", [], "( %s e. %s -> %s e. %s )" % (qq, ORC, qq, Mm))], "%s e. %s" % (qq, Mm))
            if r[0] == "ALL":
                _, fam, k, how, sg, g = r
                sig, sigD = (None, None)
                if sg == "SGN":
                    sig, sigD = sgn_lab(cc, zs, zD)
                elif sg == "id":
                    sig, sigD = zs, zD
                if how == "O":
                    val = Os(qq)
                    valD = rsp_at(p, cc, "o", qq, Mm, lambda o: "%s e. %s" % (Os(o), NF), cc.get(OJN), jM)
                elif how == "J":
                    val, valD = qq, jM
                else:
                    val, valD = qq, qD
                lab = fam_lab(cc, fam, k, val, valD, sig, sigD)
                X = inst_fam(fam, k, "J" if fam in ("LSJ", "LJ") else "E", val, sig)
                if g:
                    G = tsub(g, {qn: qq})
                    X = "( %s -> %s )" % (G, X)
                    lab = cc.st("a1d", [lab], X)
                assert X == body_t(zs, qq), (X[:150], body_t(zs, qq)[:150])
                return lab
            _, k, sg, ci, al = r
            sig, sigD = sgn_lab(cc, zs, zD) if sg == "SGN" else (zs, zD)
            X2 = inst_fam("LSJ", k, "J", qq, sig)
            lab = fam_lab(cc, "LSJ", k, qq, jM, sig, sigD)
            mv, DOM0, BODY = split_q(X2)
            r0, DOM = r0_lab(cc, qq, jM, sig, sigD)
            assert DOM0 == DOM and mv == "m"
            lab2 = rsp_at(p, cc, "m", R0, DOM, lambda v: tsub(BODY, {"m": v}), lab, r0)
            B0 = tsub(BODY, {"m": R0})
            d = split_all(p, cc, lab2, B0, {})
            comp = conj_parts(B0)[ci]
            if al:
                return inst_prove(p, cc, d[comp], comp, body_t(zs, qq), (zs, qq))
            assert comp == body_t(zs, qq)
            return d[comp]

        def with_q(cc, zs):
            return ral_intro(p, cc, qn, QV, qdom, lambda v: body_t(zs, v), lambda c3: core(c3, zs, QV))
        if sv:
            return ral_intro(p, c, sv[0], ZS, D1, lambda z: "A. %s e. %s %s" % (qn, qdom, tsub(b, {sv[0]: z})), lambda c2: with_q(c2, ZS))
        return with_q(c, None)
    facts = {}
    for i in tg:
        facts[UF[i]] = prove_target(i)
    kasm.build(p, c, grp([UF[i] for i in tg]), facts)
    p.done()


def groups():
    """( name , targets , general facts , description )"""
    def fk(i):
        r = RECS[i]
        return (r[1], r[2]) if r[0] == "ALL" else ("LSJ", r[1])
    gj = [i for i in TGT if RECS[i][0] == "PJL" or (RECS[i][0] == "ALL" and RECS[i][1] in ("LJ", "LSJ"))]
    big = [i for i in TGT if RECS[i][0] == "ALL" and RECS[i][1] == "LE" and RECS[i][2] in (13, 14)]
    ge = [i for i in TGT if RECS[i][0] == "ALL" and RECS[i][1] in ("LE", "LSE") and i not in big]
    ga = [i for i in TGT if RECS[i][0] == "ALPHA"]
    assert sorted(gj + big + ge + ga) == sorted(TGT)
    out = []
    fj = sorted(set(fk(i) for i in gj) | {("LJ", 0)})
    out.append(("kn4j", gj, fj, "v1: the nested step's facts that are Step 4c's per-constructor facts at the auxiliary model (with the conjuncts at the parameters' valuation ` R0 ` ) at a constructor and a level valuation."))
    out.append(("kn4e", ge, sorted(set(fk(i) for i in ge)), "v1: the nested step's facts that are Step 4c's per-former facts at the auxiliary model at a former or a constructor's owner and a level valuation."))
    for i in big:
        out.append(("kn4e%d" % RECS[i][2], [i], [fk(i)], "v1: a nested step's fact that is Step 4c's per-former fact %d at the auxiliary model at a constructor's owner." % RECS[i][2]))
    out.append(("kn4al", ga, [], "The nested step's facts that are Step 4c's admissibility facts with their bound variables renamed."))
    return out


GROUPS = groups()
GSRC = [(SEMu, [x for x in NEED if x[0] in ("LSJ", "LSE")], "kn4gs"), (PERJu, [x for x in NEED if x[0] == "LJ"], "kn4gj"), (PEREu, [x for x in NEED if x[0] == "LE"], "kn4ge")]


if __name__ == "__main__":
    for src, fks, nm in GSRC:
        gen_kn4g(nm, src, fks)
    for nm, tg, fks, desc in GROUPS:
        gen_kn4t(nm, tg, fks, desc)
    open("k87b.msrc", "w").write("\n".join(kh.L) + "\n")
