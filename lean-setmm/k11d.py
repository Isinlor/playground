#!/usr/bin/env python3
"""Stage E, closedness and scope (part d): the semantic-style cores, one per
rule, for the invariant 'well-formed context => closed and scoped judgment',
the induction over derivations, and the result for the empty context.
Imports k11c (helpers).  Writes k11cd.msrc (helpers and all of part d)."""
from k11c import *
import kh

M_IN = "%s e. ~P _om" % M


class Core:
    def __init__(self, r):
        self.r = r
        self.name = r["name"]
        self.sorts = sorts_of(r)
        self.pvs = [VJ(q) for q in r["prem"]]
        self.p = P("kcsem" + self.name, "Rule ` %s ` preserves closedness and scope." % self.name)
        S_t = conj_t(self.sorts)
        self.C0_t = ((HYP_t, S_t), conj_t(self.pvs)) if self.pvs else (HYP_t, S_t)
        tag, comps = split_j(r["concl"])
        self.g = comps[0]
        self.C1_t = (self.C0_t, "y e. _om")
        self.C2_t = (self.C1_t, CG(self.g, "y"))
        self.c = Ctx(self.p, self.C2_t)
        p, c = self.p, self.c
        self.y = c.get("y e. _om")
        self.m = c.st("syl", [c.get("E e. %s" % EV), p.st("kevdm", [], "( E e. %s -> %s )" % (EV, M_IN))], M_IN)

    def st(self, rule, refs, x):
        return self.c.st(rule, refs, x)

    def cl(self, rule, x):
        return self.p.st(rule, [], x)

    def get(self, x):
        return self.c.get(x)

    def suc(self, lab, A):
        return self.st("syl", [lab, self.cl("peano2", "( %s e. _om -> suc %s e. _om )" % (A, A))], "suc %s e. _om" % A)

    def prem(self, k, nval, nlab):
        """( H -> RES(prem_k, nval) ) given CG(g_k, nval) proven separately: returns label of
        ( H -> ( CG(g_k, nval) -> RES(prem_k, nval) ) )"""
        f = self.pvs[k]
        lab = self.get(f)
        r, rf = rsp_inst(self.p, self.c, lab, f, [(nval, nlab)])
        return r

    def parts(self, lab, j, n):
        """lab: ( H -> RES(j, n) ); returns dict of labels for CL and NMk of each component"""
        tag, comps = split_j(j)
        out = {}
        if tag == "(/)":
            out["idx"] = self.st("simpld", [lab], "%s e. %s" % (comps[1], n))
            ok = self.st("simprd", [lab], OK(comps[2], n))
            out[("cl", comps[2])] = self.st("simpld", [ok], CL(comps[2], n))
            out[("nm", comps[2])] = self.st("simprd", [ok], NMk(comps[2], M))
            return out
        for x, rule in zip(comps[1:], ("simp1d", "simp2d", "simp3d")):
            ok = self.st(rule, [lab], OK(x, n))
            out.setdefault(("cl", x), self.st("simpld", [ok], CL(x, n)))
            out.setdefault(("nm", x), self.st("simprd", [ok], NMk(x, M)))
        return out

    def ok(self, x, n, cl, nm):
        return self.st("jca", [cl, nm], OK(x, n))

    def finish(self, res_lab):
        p, r = self.p, self.r
        concl = r["concl"]
        C1, C0 = tstr(self.C1_t), tstr(self.C0_t)
        e1 = p.st("ex", [res_lab], "( %s -> ( %s -> %s ) )" % (C1, CG(self.g, "y"), RES(concl, "y")))
        e2 = p.st("ralrimiva", [e1], "( %s -> A. y e. _om ( %s -> %s ) )" % (C0, CG(self.g, "y"), RES(concl, "y")))
        cg = p.st("!cong", [], "( y = n -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (CG(self.g, "y"), RES(concl, "y"), CG(self.g, "n"), RES(concl, "n")))
        e3 = p.st("cbvralvw", [cg], "( A. y e. _om ( %s -> %s ) <-> %s )" % (CG(self.g, "y"), RES(concl, "y"), VJ(concl)))
        e4 = p.st("sylib", [e2, e3], "( %s -> %s )" % (C0, VJ(concl)))
        if self.pvs:
            p.st("ex", [e4], "( %s -> ( %s -> %s ) )" % (tstr((HYP_t, conj_t(self.sorts))), conj(self.pvs), VJ(concl)))
        p.done()

    # ---- equations
    def kcl_eq(self, w, J, jlab):
        """( H -> ( ( KCl ` w ) ` J ) = value ) for a node w; returns (label, value)"""
        tk = w.split()
        tag = tk[1]
        p = self.p
        if tag == "(/)":
            x = " ".join(tk[3:-1])
            v = "if ( %s e. %s , 1o , (/) )" % (x, J)
            e = p.st("kclbv", [sethood(p, x)], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = %s )" % (J, w, J, v))
        elif tag in ("1o", "2o"):
            from kind import split_conj
            v = "1o"
            inner = " ".join(tk[3:-1])
            if tag == "1o":
                e = p.st("kclsv", [sethood(p, inner)], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = 1o )" % (J, w, J))
            else:
                a, b = pair(inner)
                e = p.st("kclcv", [sethood(p, a), sethood(p, b)], "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = 1o )" % (J, w, J))
        else:
            a, b = pair(" ".join(tk[3:-1]))
            J2 = J if tag == "3o" else "suc %s" % J
            v = "if ( ( %s /\\ %s ) , 1o , (/) )" % (CL(a, J), CL(b, J2))
            e = p.st({"3o": "kclav", "4o": "kcllv", "5o": "kclfv"}[tag], [sethood(p, a), sethood(p, b)],
                     "( %s e. _om -> ( ( KCl ` %s ) ` %s ) = %s )" % (J, w, J, v))
        return self.st("syl", [jlab, e], "( ( KCl ` %s ) ` %s ) = %s" % (w, J, v)), v

    def knm_eq(self, w):
        tk = w.split()
        tag = tk[1]
        p = self.p
        inner = " ".join(tk[3:-1])
        if tag in ("(/)", "1o"):
            v = "1o"
            e = p.st({"(/)": "knmbv", "1o": "knmsv"}[tag], [sethood(p, inner)], "( %s -> ( ( KNm ` %s ) ` %s ) = 1o )" % (M_IN, w, M))
        elif tag == "2o":
            a, b = pair(inner)
            v = "if ( %s e. %s , 1o , (/) )" % (a, M)
            e = p.st("knmcv", [sethood(p, a), sethood(p, b)], "( %s -> ( ( KNm ` %s ) ` %s ) = %s )" % (M_IN, w, M, v))
        else:
            a, b = pair(inner)
            v = "if ( ( %s /\\ %s ) , 1o , (/) )" % (NMk(a, M), NMk(b, M))
            e = p.st({"3o": "knmav", "4o": "knmlv", "5o": "knmfv"}[tag], [sethood(p, a), sethood(p, b)],
                     "( %s -> ( ( KNm ` %s ) ` %s ) = %s )" % (M_IN, w, M, v))
        return self.st("syl", [self.m, e], "( ( KNm ` %s ) ` %s ) = %s" % (w, M, v)), v

    def cl_val(self, w, J, jlab, labs=()):
        """( H -> CL(w, J) ) for a node w; labs: labels of the component conditions"""
        e, v = self.kcl_eq(w, J, jlab)
        if v == "1o":
            return e
        phi = v[len("if ( "):-len(" , 1o , (/) )")]
        ph = labs[0] if len(labs) == 1 else self.st("jca", list(labs), phi)
        return T(self.p).val(self.c.H, e, ph, "( ( KCl ` %s ) ` %s )" % (w, J), phi)

    def nm_val(self, w, labs=()):
        e, v = self.knm_eq(w)
        if v == "1o":
            return e
        phi = v[len("if ( "):-len(" , 1o , (/) )")]
        ph = labs[0] if len(labs) == 1 else self.st("jca", list(labs), phi)
        return T(self.p).val(self.c.H, e, ph, "( ( KNm ` %s ) ` %s )" % (w, M), phi)

    def cl_cond(self, w, J, jlab, lab):
        e, v = self.kcl_eq(w, J, jlab)
        phi = v[len("if ( "):-len(" , 1o , (/) )")]
        cc = T(self.p).cond(self.c.H, e, lab, "( ( KCl ` %s ) ` %s )" % (w, J), phi)
        if " /\\ " in phi and phi.startswith("( "):
            a, b = split2(phi)
            return self.st("simpld", [cc], a), self.st("simprd", [cc], b)
        return cc

    def nm_cond(self, w, lab):
        e, v = self.knm_eq(w)
        phi = v[len("if ( "):-len(" , 1o , (/) )")]
        cc = T(self.p).cond(self.c.H, e, lab, "( ( KNm ` %s ) ` %s )" % (w, M), phi)
        if phi.startswith("( ") and " /\\ " in phi:
            a, b = split2(phi)
            return self.st("simpld", [cc], a), self.st("simprd", [cc], b)
        return cc

    def rw(self, eq_lab, J1, J2, f, lab):
        """eq_lab: ( H -> J1 = J2 ), lab: ( H -> f(J1) ) => ( H -> f(J2) )"""
        cg = self.p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (J1, J2, f(J1), f(J2)))
        b = self.st("syl", [eq_lab, cg], "( %s <-> %s )" % (f(J1), f(J2)))
        return self.st("mpbid", [lab, b], f(J2))

    def cg_cons(self, a, g, cg_lab, cla_lab, nma_lab):
        """CG(a::g, suc y) from CG(g, y), CL(a, y), NMk(a, M)"""
        p = self.p
        sy = self.suc(self.y, "y")
        X = "<. 1o , <. %s , %s >. >." % (a, g)
        phi = "( ( suc y =/= (/) /\\ ( ( KCg ` %s ) ` <. U. suc y , %s >. ) = 1o ) /\\ ( %s /\\ %s ) )" % (g, M, CL(a, "U. suc y"), NMk(a, M))
        e = p.st("kcgcp", [sethood(p, a), sethood(p, g)], "( ( suc y e. _om /\\ %s ) -> ( ( KCg ` %s ) ` <. suc y , %s >. ) = if ( %s , 1o , (/) ) )" % (M_IN, X, M, phi))
        eb = self.st("syl2anc", [sy, self.m, e], "( ( KCg ` %s ) ` <. suc y , %s >. ) = if ( %s , 1o , (/) )" % (X, M, phi))
        us = self.st("syl", [self.y, self.cl("kuunisuc", "( y e. _om -> U. suc y = y )")], "U. suc y = y")
        us2 = self.st("eqcomd", [us], "y = U. suc y")
        cg2 = self.rw(us2, "y", "U. suc y", lambda n: "( ( KCg ` %s ) ` <. %s , %s >. ) = 1o" % (g, n, M), cg_lab)
        cl2 = self.rw(us2, "y", "U. suc y", lambda n: CL(a, n), cla_lab)
        n0 = self.st("a1i", [self.cl("nsuceq0", "suc y =/= (/)")], "suc y =/= (/)")
        j1 = self.st("jca", [n0, cg2], "( suc y =/= (/) /\\ ( ( KCg ` %s ) ` <. U. suc y , %s >. ) = 1o )" % (g, M))
        j2 = self.st("jca", [cl2, nma_lab], "( %s /\\ %s )" % (CL(a, "U. suc y"), NMk(a, M)))
        j = self.st("jca", [j1, j2], phi)
        return T(p).val(self.c.H, eb, j, "( ( KCg ` %s ) ` <. suc y , %s >. )" % (X, M), phi), sy

    def cg_uncons(self, a, g, lab):
        """from CG(a::g, y): ( y =/= (/) , CG(g, U. y), CL(a, U. y), NMk(a, M) ), plus U. y e. _om, suc U. y = y"""
        p = self.p
        X = "<. 1o , <. %s , %s >. >." % (a, g)
        phi = "( ( y =/= (/) /\\ ( ( KCg ` %s ) ` <. U. y , %s >. ) = 1o ) /\\ ( %s /\\ %s ) )" % (g, M, CL(a, "U. y"), NMk(a, M))
        e = p.st("kcgcp", [sethood(p, a), sethood(p, g)], "( ( y e. _om /\\ %s ) -> ( ( KCg ` %s ) ` <. y , %s >. ) = if ( %s , 1o , (/) ) )" % (M_IN, X, M, phi))
        eb = self.st("syl2anc", [self.y, self.m, e], "( ( KCg ` %s ) ` <. y , %s >. ) = if ( %s , 1o , (/) )" % (X, M, phi))
        cc = T(p).cond(self.c.H, eb, lab, "( ( KCg ` %s ) ` <. y , %s >. )" % (X, M), phi)
        c1 = self.st("simpld", [cc], "( y =/= (/) /\\ ( ( KCg ` %s ) ` <. U. y , %s >. ) = 1o )" % (g, M))
        c2 = self.st("simprd", [cc], "( %s /\\ %s )" % (CL(a, "U. y"), NMk(a, M)))
        ne = self.st("simpld", [c1], "y =/= (/)")
        out = dict(ne=ne, cg=self.st("simprd", [c1], "( ( KCg ` %s ) ` <. U. y , %s >. ) = 1o" % (g, M)),
                   cl=self.st("simpld", [c2], CL(a, "U. y")), nm=self.st("simprd", [c2], NMk(a, M)))
        un = self.st("syl2anc", [self.y, ne, self.cl("kuunin", "( ( y e. _om /\\ y =/= (/) ) -> ( U. y e. _om /\\ U. y e. y ) )")], "( U. y e. _om /\\ U. y e. y )")
        out["uom"] = self.st("simpld", [un], "U. y e. _om")
        out["suc"] = self.st("syl2anc", [self.y, ne, self.cl("kusucuni", "( ( y e. _om /\\ y =/= (/) ) -> suc U. y = y )")], "suc U. y = y")
        return out

    def lift_cl(self, x, J, jlab, cllab, target=None):
        """CL(lift x, suc J) from CL(x, J); target: optional term equal to suc J with label"""
        p = self.p
        LX = LIFT(x, "1o", "(/)")
        k = p.st("kcllift", [], "( ( ( %s e. KEx /\\ 1o e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (x, J, CL(x, J), CL(LX, "( 1o +o %s )" % J)))
        a = self.st("jca", [self.get("%s e. KEx" % x), self.st("a1i", [self.cl("1onn", "1o e. _om")], "1o e. _om")], "( %s e. KEx /\\ 1o e. _om )" % x)
        b = self.st("jca", [self.st("a1i", [self.cl("peano1", "(/) e. _om")], "(/) e. _om"), jlab], "( (/) e. _om /\\ %s e. _om )" % J)
        r = self.st("syl3anc", [a, b, cllab, k], CL(LX, "( 1o +o %s )" % J))
        e = self.st("syl", [jlab, self.cl("ku1oa", "( %s e. _om -> ( 1o +o %s ) = suc %s )" % (J, J, J))], "( 1o +o %s ) = suc %s" % (J, J))
        return self.rw(e, "( 1o +o %s )" % J, "suc %s" % J, lambda n: CL(LX, n), r)

    def lift_nm(self, x, nmlab):
        p = self.p
        LX = LIFT(x, "1o", "(/)")
        k = p.st("knmlift", [], "( ( ( %s e. KEx /\\ 1o e. _om ) /\\ ( %s /\\ (/) e. _om ) ) -> ( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s ) )" % (x, M_IN, LX, M, x, M))
        a = self.st("jca", [self.get("%s e. KEx" % x), self.st("a1i", [self.cl("1onn", "1o e. _om")], "1o e. _om")], "( %s e. KEx /\\ 1o e. _om )" % x)
        b = self.st("jca", [self.m, self.st("a1i", [self.cl("peano1", "(/) e. _om")], "(/) e. _om")], "( %s /\\ (/) e. _om )" % M_IN)
        r = self.st("syl2anc", [a, b, k], "( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s )" % (LX, M, x, M))
        return self.st("eqtrd", [r, nmlab], NMk(LX, M))

    def inst_cl(self, b, x, cl_b_sucy, cl_x_y):
        """CL(inst b x, y) from CL(b, suc y), CL(x, y)"""
        p = self.p
        IB = INST(b, x, "(/)")
        k = p.st("kclinst", [], "( ( ( %s e. KEx /\\ %s e. KEx ) /\\ ( y e. _om /\\ (/) e. _om ) /\\ ( %s /\\ %s ) ) -> %s )" % (
            b, x, CL(b, "suc ( y +o (/) )"), CL(x, "y"), CL(IB, "( y +o (/) )")))
        e0 = self.st("syl", [self.y, self.cl("nna0", "( y e. _om -> ( y +o (/) ) = y )")], "( y +o (/) ) = y")
        es = self.st("suceqd", [e0], "suc ( y +o (/) ) = suc y")
        es2 = self.st("eqcomd", [es], "suc y = suc ( y +o (/) )")
        cb = self.rw(es2, "suc y", "suc ( y +o (/) )", lambda n: CL(b, n), cl_b_sucy)
        a = self.st("jca", [self.get("%s e. KEx" % b), self.get("%s e. KEx" % x)], "( %s e. KEx /\\ %s e. KEx )" % (b, x))
        m = self.st("jca", [self.y, self.st("a1i", [self.cl("peano1", "(/) e. _om")], "(/) e. _om")], "( y e. _om /\\ (/) e. _om )")
        h = self.st("jca", [cb, cl_x_y], "( %s /\\ %s )" % (CL(b, "suc ( y +o (/) )"), CL(x, "y")))
        r = self.st("syl3anc", [a, m, h, k], CL(IB, "( y +o (/) )"))
        return self.rw(e0, "( y +o (/) )", "y", lambda n: CL(IB, n), r)

    def inst_nm(self, b, x, nm_b, nm_x):
        p = self.p
        IB = INST(b, x, "(/)")
        k = p.st("knminst", [], "( ( ( %s e. KEx /\\ %s e. KEx ) /\\ ( %s /\\ (/) e. _om ) /\\ ( %s /\\ %s ) ) -> %s )" % (
            b, x, M_IN, NMk(b, M), NMk(x, M), NMk(IB, M)))
        a = self.st("jca", [self.get("%s e. KEx" % b), self.get("%s e. KEx" % x)], "( %s e. KEx /\\ %s e. KEx )" % (b, x))
        m = self.st("jca", [self.m, self.st("a1i", [self.cl("peano1", "(/) e. _om")], "(/) e. _om")], "( %s /\\ (/) e. _om )" % M_IN)
        h = self.st("jca", [nm_b, nm_x], "( %s /\\ %s )" % (NMk(b, M), NMk(x, M)))
        return self.st("syl3anc", [a, m, h, k], NMk(IB, M))

    def mono0(self, t, cl0):
        """CL(t, y) from CL(t, (/))"""
        p = self.p
        k = p.st("kclmono", [], "( ( %s e. KEx /\\ ( (/) e. _om /\\ y e. _om ) /\\ ( (/) C_ y /\\ %s ) ) -> %s )" % (t, CL(t, "(/)"), CL(t, "y")))
        m = self.st("jca", [self.st("a1i", [self.cl("peano1", "(/) e. _om")], "(/) e. _om"), self.y], "( (/) e. _om /\\ y e. _om )")
        h = self.st("jca", [self.st("a1i", [self.cl("0ss", "(/) C_ y")], "(/) C_ y"), cl0], "( (/) C_ y /\\ %s )" % CL(t, "(/)"))
        return self.st("syl3anc", [self.get("%s e. KEx" % t), m, h, k], CL(t, "y"))

    def insl_cl(self, u, t, cl_t):
        p = self.p
        lw = self.st("sselid", [self.cl("kulvmap", "%s C_ %s" % (OMM, LWM)), self.get("%s e. %s" % (u, OMM))], "%s e. %s" % (u, LWM))
        k = p.st("kclinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ y e. _om ) -> ( ( KCl ` %s ) ` y ) = ( ( KCl ` %s ) ` y ) )" % (t, u, LWM, INSL(t, u), t))
        e = self.st("syl3anc", [self.get("%s e. KEx" % t), lw, self.y, k], "( ( KCl ` %s ) ` y ) = ( ( KCl ` %s ) ` y )" % (INSL(t, u), t))
        return self.st("eqtrd", [e, cl_t], CL(INSL(t, u), "y")), lw

    def insl_nm(self, u, t, nm_t, lw):
        p = self.p
        k = p.st("knminsl", [], "( ( ( %s e. %s /\\ %s ) /\\ %s e. KEx ) -> ( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s ) )" % (u, LWM, M_IN, t, INSL(t, u), M, t, M))
        a = self.st("jca", [lw, self.m], "( %s e. %s /\\ %s )" % (u, LWM, M_IN))
        e = self.st("syl2anc", [a, self.get("%s e. KEx" % t), k], "( ( KNm ` %s ) ` %s ) = ( ( KNm ` %s ) ` %s )" % (INSL(t, u), M, t, M))
        return self.st("eqtrd", [e, nm_t], NMk(INSL(t, u), M))


def pair(s):
    tk = s.split()
    assert tk[0] == "<." and tk[-1] == ">.", s
    depth = 0
    for i, x in enumerate(tk[1:-1], 1):
        if x in ("<.", "(", "{"):
            depth += 1
        elif x in (">.", ")", "}"):
            depth -= 1
        elif x == "," and depth == 0:
            return " ".join(tk[1:i]), " ".join(tk[i + 1:-1])
    raise ValueError(s)


def split2(phi):
    from kind import split_conj
    return split_conj(phi)


def res3(co, n, items):
    """( H -> RES ) for a defeq conclusion from {x: (cl, nm)} labels"""
    pass


def cores():
    R = {r["name"]: r for r in RULES}

    def dq_result(c, comps, labs):
        x, w, a = comps
        oks = [c.ok(t, "y", labs[t][0], labs[t][1]) for t in (x, w, a)]
        return c.st("3jca", oks, "( %s /\\ %s /\\ %s )" % (OK(x, "y"), OK(w, "y"), OK(a, "y")))

    # lk0
    c = Core(R["lk0"])
    u = c.cg_uncons("a", "g", c.get(CG("<. 1o , <. a , g >. >.", "y")))
    z = c.st("mpbird", [u["ne"], c.st("syl", [c.st("syl", [c.y, c.cl("nnon", "( y e. _om -> y e. On )")], "y e. On"),
                                             c.cl("on0eln0", "( y e. On -> ( (/) e. y <-> y =/= (/) ) )")], "( (/) e. y <-> y =/= (/) )")], "(/) e. y")
    lc = c.lift_cl("a", "U. y", u["uom"], u["cl"])
    lc2 = c.rw(u["suc"], "suc U. y", "y", lambda n: CL(LIFT("a", "1o", "(/)"), n), lc)
    ln = c.lift_nm("a", u["nm"])
    res = c.st("jca", [z, c.ok(LIFT("a", "1o", "(/)"), "y", lc2, ln)], RES(R["lk0"]["concl"], "y"))
    c.finish(res)

    # lks
    c = Core(R["lks"])
    u = c.cg_uncons("a", "g", c.get(CG("<. 1o , <. a , g >. >.", "y")))
    pr = c.prem(0, "U. y", u["uom"])
    pv = c.st("mpd", [u["cg"], pr], RES(R["lks"]["prem"][0], "U. y"))
    pp = c.parts(pv, R["lks"]["prem"][0], "U. y")
    ou = c.st("syl", [u["uom"], c.cl("nnord", "( U. y e. _om -> Ord U. y )")], "Ord U. y")
    se = c.st("syl", [ou, c.cl("ordsucelsuc", "( Ord U. y -> ( i e. U. y <-> suc i e. suc U. y ) )")], "( i e. U. y <-> suc i e. suc U. y )")
    si = c.st("mpbid", [pp["idx"], se], "suc i e. suc U. y")
    si2 = c.st("eleqtrd", [si, u["suc"]], "suc i e. y")
    lc = c.lift_cl("b", "U. y", u["uom"], pp[("cl", "b")])
    lc2 = c.rw(u["suc"], "suc U. y", "y", lambda n: CL(LIFT("b", "1o", "(/)"), n), lc)
    ln = c.lift_nm("b", pp[("nm", "b")])
    res = c.st("jca", [si2, c.ok(LIFT("b", "1o", "(/)"), "y", lc2, ln)], RES(R["lks"]["concl"], "y"))
    c.finish(res)

    # bvar
    c = Core(R["bvar"])
    pr = c.prem(0, "y", c.y)
    pv = c.st("mpd", [c.get(CG("g", "y")), pr], RES(R["bvar"]["prem"][0], "y"))
    pp = c.parts(pv, R["bvar"]["prem"][0], "y")
    BVi = "<. (/) , i >."
    cb = c.cl_val(BVi, "y", c.y, [pp["idx"]])
    nb = c.nm_val(BVi)
    res = dq_result(c, (BVi, BVi, "a"), {BVi: (cb, nb), "a": (pp[("cl", "a")], pp[("nm", "a")])})
    c.finish(res)

    # symm, trans, defeqdf, pirr: pure rearrangement
    for nm, picks in (("symm", None), ("trans", None), ("defeqdf", None), ("pirr", None)):
        r = R[nm]
        c = Core(r)
        allp = {}
        for k, q in enumerate(r["prem"]):
            tag, comps = split_j(q)
            pr = c.prem(k, "y", c.y)
            pv = c.st("mpd", [c.get(CG(comps[0], "y")), pr], RES(q, "y"))
            for key, lab in c.parts(pv, q, "y").items():
                allp.setdefault(key, lab)
        tag, comps = split_j(r["concl"])
        labs = {t: (allp[("cl", t)], allp[("nm", t)]) for t in comps[1:]}
        c.finish(dq_result(c, comps[1:], labs))

    # sortdf
    c = Core(R["sortdf"])
    tag, comps = split_j(R["sortdf"]["concl"])
    labs = {t: (c.cl_val(t, "y", c.y), c.nm_val(t)) for t in comps[1:]}
    c.finish(dq_result(c, comps[1:], labs))

    # constdf
    r = R["constdf"]
    c = Core(r)
    tag, comps = split_j(r["concl"])
    side = r["side"]
    ent = "<. c , <. k , t >. >. e. ( 1st ` E )"
    sd = c.get(side)
    en = c.st("simpld", [sd], ent)
    dm = c.st("syl", [en, c.p.st("opeldm", [sethood(c.p, "c"), sethood(c.p, "<. k , t >.")], "( %s -> c e. dom ( 1st ` E ) )" % ent)], "c e. dom ( 1st ` E )")
    labs = {}
    for t in comps[1:3]:
        labs[t] = (c.cl_val(t, "y", c.y), c.nm_val(t, [dm]))
    cle1 = c.get(CLE1)
    ci, cf = rsp_inst(c.p, c.c, cle1, CLE1, [("c", c.get("c e. _om")), ("k", c.get("k e. _om")), ("t", c.get("t e. KEx"))])
    cl0 = c.st("mpd", [en, ci], CL("t", "(/)"))
    clt = c.mono0("t", cl0)
    k = c.p.st("kscpnm1", [], "( ( ( E e. %s /\\ E e. KScp ) /\\ ( c e. _om /\\ k e. _om /\\ t e. KEx ) /\\ %s ) -> %s )" % (EV, ent, NMk("t", M)))
    a = c.get("( E e. %s /\\ E e. KScp )" % EV)
    b = c.st("3jca", [c.get("c e. _om"), c.get("k e. _om"), c.get("t e. KEx")], "( c e. _om /\\ k e. _om /\\ t e. KEx )")
    nmt = c.st("syl3anc", [a, b, en, k], NMk("t", M))
    ic, lw = c.insl_cl("u", "t", clt)
    inm = c.insl_nm("u", "t", nmt, lw)
    labs[comps[3]] = (ic, inm)
    c.finish(dq_result(c, comps[1:], labs))

    # extra
    r = R["extra"]
    c = Core(r)
    tag, comps = split_j(r["concl"])
    ent = r["side"]
    cle2 = c.get(CLE2)
    ci, cf = rsp_inst(c.p, c.c, cle2, CLE2, [("k", c.get("k e. _om")), ("l", c.get("l e. KEx")), ("r", c.get("r e. KEx")), ("t", c.get("t e. KEx"))])
    c3 = c.st("mpd", [c.get(ent), ci], "( %s /\\ %s /\\ %s )" % (CL("l", "(/)"), CL("r", "(/)"), CL("t", "(/)")))
    k = c.p.st("kscpnm2", [], "( ( ( E e. %s /\\ E e. KScp ) /\\ ( k e. _om /\\ ( l e. KEx /\\ r e. KEx /\\ t e. KEx ) ) /\\ %s ) -> ( %s /\\ %s /\\ %s ) )" % (
        EV, ent, NMk("l", M), NMk("r", M), NMk("t", M)))
    a = c.get("( E e. %s /\\ E e. KScp )" % EV)
    b0 = c.st("3jca", [c.get("l e. KEx"), c.get("r e. KEx"), c.get("t e. KEx")], "( l e. KEx /\\ r e. KEx /\\ t e. KEx )")
    b = c.st("jca", [c.get("k e. _om"), b0], "( k e. _om /\\ ( l e. KEx /\\ r e. KEx /\\ t e. KEx ) )")
    n3 = c.st("syl3anc", [a, b, c.get(ent), k], "( %s /\\ %s /\\ %s )" % (NMk("l", M), NMk("r", M), NMk("t", M)))
    labs = {}
    for t, s1, s2 in (("l", "simp1d", "simp1d"), ("r", "simp2d", "simp2d"), ("t", "simp3d", "simp3d")):
        cl0 = c.st(s1, [c3], CL(t, "(/)"))
        nm0 = c.st(s2, [n3], NMk(t, M))
        ic, lw = c.insl_cl("u", t, c.mono0(t, cl0))
        labs[INSL(t, "u")] = (ic, c.insl_nm("u", t, nm0, lw))
    c.finish(dq_result(c, comps[1:], labs))

    # appdf
    r = R["appdf"]
    c = Core(r)
    allp = {}
    for k_, q in enumerate(r["prem"]):
        pr = c.prem(k_, "y", c.y)
        pv = c.st("mpd", [c.get(CG("g", "y")), pr], RES(q, "y"))
        allp.update({kk: v for kk, v in c.parts(pv, q, "y").items() if kk not in allp})
    PI = node("pi", "a", "b")
    sy = c.suc(c.y, "y")
    cla, clb = c.cl_cond(PI, "y", c.y, allp[("cl", PI)])
    nma, nmb = c.nm_cond(PI, allp[("nm", PI)])
    tag, comps = split_j(r["concl"])
    labs = {}
    for t, f, x in ((comps[1], "o", "x"), (comps[2], "h", "w")):
        labs[t] = (c.cl_val(t, "y", c.y, [allp[("cl", f)], allp[("cl", x)]]), c.nm_val(t, [allp[("nm", f)], allp[("nm", x)]]))
    labs[comps[3]] = (c.inst_cl("b", "x", clb, allp[("cl", "x")]), c.inst_nm("b", "x", nmb, allp[("nm", "x")]))
    c.finish(dq_result(c, comps[1:], labs))

    # lamdf, pidf
    for nm in ("lamdf", "pidf"):
        r = R[nm]
        c = Core(r)
        q0, q1 = r["prem"]
        pr = c.prem(0, "y", c.y)
        pv = c.st("mpd", [c.get(CG("g", "y")), pr], RES(q0, "y"))
        p0 = c.parts(pv, q0, "y")
        cgc, sy = c.cg_cons("a", "g", c.get(CG("g", "y")), p0[("cl", "a")], p0[("nm", "a")])
        pr1 = c.prem(1, "suc y", sy)
        pv1 = c.st("mpd", [cgc, pr1], RES(q1, "suc y"))
        p1 = c.parts(pv1, q1, "suc y")
        tag, comps = split_j(r["concl"])
        labs = {}
        for t, A, B in ((comps[1], "a", "x"), (comps[2], "b", "w"), (comps[3], "a", "t" if nm == "lamdf" else None)):
            if B is None:
                labs[t] = (c.cl_val(t, "y", c.y), c.nm_val(t))
                continue
            labs[t] = (c.cl_val(t, "y", c.y, [p0[("cl", A)], p1[("cl", B)]]), c.nm_val(t, [p0[("nm", A)], p1[("nm", B)]]))
        c.finish(dq_result(c, comps[1:], labs))

    # beta
    r = R["beta"]
    c = Core(r)
    q0, q1 = r["prem"]
    pr = c.prem(1, "y", c.y)
    pv = c.st("mpd", [c.get(CG("g", "y")), pr], RES(q1, "y"))
    p1 = c.parts(pv, q1, "y")
    cgc, sy = c.cg_cons("a", "g", c.get(CG("g", "y")), p1[("cl", "a")], p1[("nm", "a")])
    pr0 = c.prem(0, "suc y", sy)
    pv0 = c.st("mpd", [cgc, pr0], RES(q0, "suc y"))
    p0 = c.parts(pv0, q0, "suc y")
    tag, comps = split_j(r["concl"])
    LAM = node("lam", "a", "x")
    cl_lam = c.cl_val(LAM, "y", c.y, [p1[("cl", "a")], p0[("cl", "x")]])
    nm_lam = c.nm_val(LAM, [p1[("nm", "a")], p0[("nm", "x")]])
    labs = {comps[1]: (c.cl_val(comps[1], "y", c.y, [cl_lam, p1[("cl", "w")]]), c.nm_val(comps[1], [nm_lam, p1[("nm", "w")]])),
            comps[2]: (c.inst_cl("x", "w", p0[("cl", "x")], p1[("cl", "w")]), c.inst_nm("x", "w", p0[("nm", "x")], p1[("nm", "w")])),
            comps[3]: (c.inst_cl("b", "w", p0[("cl", "b")], p1[("cl", "w")]), c.inst_nm("b", "w", p0[("nm", "b")], p1[("nm", "w")]))}
    c.finish(dq_result(c, comps[1:], labs))

    # eta
    r = R["eta"]
    c = Core(r)
    q0 = r["prem"][0]
    pr = c.prem(0, "y", c.y)
    pv = c.st("mpd", [c.get(CG("g", "y")), pr], RES(q0, "y"))
    p0 = c.parts(pv, q0, "y")
    PI = node("pi", "a", "b")
    cla, clb = c.cl_cond(PI, "y", c.y, p0[("cl", PI)])
    nma, nmb = c.nm_cond(PI, p0[("nm", PI)])
    sy = c.suc(c.y, "y")
    LX = LIFT("x", "1o", "(/)")
    lc = c.lift_cl("x", "y", c.y, p0[("cl", "x")])
    ln = c.lift_nm("x", p0[("nm", "x")])
    B0 = "<. (/) , (/) >."
    oy = c.st("syl", [c.y, c.cl("nnord", "( y e. _om -> Ord y )")], "Ord y")
    zs = c.st("syl", [oy, c.cl("0elsuc", "( Ord y -> (/) e. suc y )")], "(/) e. suc y")
    cb0 = c.cl_val(B0, "suc y", sy, [zs])
    nb0 = c.nm_val(B0)
    AP = node("app", LX, B0)
    cap = c.cl_val(AP, "suc y", sy, [lc, cb0])
    nap = c.nm_val(AP, [ln, nb0])
    tag, comps = split_j(r["concl"])
    labs = {comps[1]: (c.cl_val(comps[1], "y", c.y, [cla, cap]), c.nm_val(comps[1], [nma, nap])),
            "x": (p0[("cl", "x")], p0[("nm", "x")]), PI: (p0[("cl", PI)], p0[("nm", PI)])}
    c.finish(dq_result(c, comps[1:], labs))


cores()

# ------------------------------------------------------------------ glue
PJ = G.PJ
VALJ2 = "( ( ( 1st ` j ) = (/) -> %s ) /\\ ( ( 1st ` j ) = 1o -> %s ) )" % (VLK(PJ["G"], PJ["I"], PJ["A3"]), VDQ(PJ["G"], PJ["I"], PJ["Y"], PJ["A4"]))
SD2 = "{ j e. LW | %s }" % VALJ2


class Wr:
    """adapter giving genkd-style st(lab, refs, stmt) / raw on top of kh.L"""

    def __init__(self, name, desc, hyps=()):
        self.lines = ["@thm " + name, "@desc " + desc] + ["@hyp " + h for h in hyps]
        self.k = 0

    def st(self, lab, refs, stmt):
        self.k += 1
        n = "s%d" % self.k
        self.lines.append("%s %s %s :: |- %s" % (n, lab, " ".join(refs), stmt))
        return n

    def raw(self, s):
        self.lines.append(s)

    def end(self):
        kh.L.extend(self.lines + ["@end", ""])


def gen_sel2():
    import re
    from genk import top_split
    for kind in ("lk", "dq"):
        if kind == "lk":
            J = LK("G", "I", "A")
            hy = ["G", "I", "A"]
            target = VLK("G", "I", "A")
        else:
            J = DQ("G", "X", "Y", "A")
            hy = ["G", "X", "Y", "A"]
            target = VDQ("G", "X", "Y", "A")
        name = "kcv" + kind
        hyps = ["%s.%d |- %s e. _V" % (name, k + 1, v) for k, v in enumerate(hy)]
        w = Wr(name, "Membership of a %s judgment in the set of closed, scoped judgments." % ("lookup" if kind == "lk" else "definitional equality"), hyps)
        H = ["%s.%d" % (name, k + 1) for k in range(len(hy))]
        VJ_ = VALJ2.replace("( 1st ` j )", "( 1st ` %s )" % J).replace("( 2nd ` j )", "( 2nd ` %s )" % J)
        a = w.st("!cong", [], "( j = %s -> ( %s <-> %s ) )" % (J, VALJ2, VJ_))
        b = w.st("elrab", [a], "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (J, SD2, J, VJ_))
        inner = J.split(None, 3)[3]
        inner = inner[:-3].strip()
        cur = VJ_
        pairs = []
        x = inner
        while True:
            tt = x.split()
            if tt[0] == "<." and tt[-1] == ">.":
                pp = top_split(tt[1:-1], ",")
                if len(pp) == 2:
                    pairs.append((x, " ".join(pp[0]), " ".join(pp[1])))
                    x = " ".join(pp[1])
                    if len(pairs) == len(hy) - 1:
                        break
                    continue
            break
        tag = "(/)" if kind == "lk" else "1o"
        tagex = w.st("0ex" if kind == "lk" else "1oex", [], "%s e. _V" % tag)
        ex_inner = w.st("opex", [], "%s e. _V" % inner)
        e1 = w.st("op1st", [tagex, ex_inner], "( 1st ` %s ) = %s" % (J, tag))
        e2 = w.st("op2nd", [tagex, ex_inner], "( 2nd ` %s ) = %s" % (J, inner))
        eqs = [(e2, "( 2nd ` %s )" % J, inner)]
        for k, (pr, l, rr) in enumerate(pairs):
            lex = H[k]
            rex = H[k + 1] if k == len(pairs) - 1 else w.st("opex", [], "%s e. _V" % rr)
            p1 = w.st("op1st", [lex, rex], "( 1st ` %s ) = %s" % (pr, l))
            p2 = w.st("op2nd", [lex, rex], "( 2nd ` %s ) = %s" % (pr, rr))
            eqs.append((p2, "( 2nd ` %s )" % pr, rr))
            eqs.append((p1, "( 1st ` %s )" % pr, l))
        eqs.append((e1, "( 1st ` %s )" % J, tag))
        last = None
        for lab, lhs, rhs in eqs:
            nxt = cur.replace(lhs, rhs)
            if nxt == cur:
                continue
            cg = w.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (lhs, rhs, cur, nxt))
            bi = w.st("ax-mp", [lab, cg], "( %s <-> %s )" % (cur, nxt))
            last = bi if last is None else w.st("bitri", [last, bi], "( %s <-> %s )" % (VJ_, nxt))
            cur = nxt
        m = re.match(r"^\( \( %s = \(/\) -> (.*) \) /\\ \( %s = 1o -> (.*) \) \)$" % (re.escape(tag), re.escape(tag)), cur)
        Pp, Q = m.group(1), m.group(2)
        if kind == "lk":
            t1 = w.st("eqid", [], "(/) = (/)")
            t2 = w.st("pm5.5", [], "( (/) = (/) -> ( ( (/) = (/) -> %s ) <-> %s ) )" % (Pp, Pp))
            t3 = w.st("ax-mp", [t1, t2], "( ( (/) = (/) -> %s ) <-> %s )" % (Pp, Pp))
            f1 = w.st("1n0", [], "1o =/= (/)")
            f2 = w.st("necomi", [f1], "(/) =/= 1o")
            f3 = w.st("neii", [f2], "-. (/) = 1o")
            f4 = w.st("pm2.21i", [f3], "( (/) = 1o -> %s )" % Q)
            f5 = w.st("biantru", [f4], "( ( (/) = (/) -> %s ) <-> ( ( (/) = (/) -> %s ) /\\ ( (/) = 1o -> %s ) ) )" % (Pp, Pp, Q))
        else:
            f1 = w.st("1n0", [], "1o =/= (/)")
            f3 = w.st("neii", [f1], "-. 1o = (/)")
            f4 = w.st("pm2.21i", [f3], "( 1o = (/) -> %s )" % Pp)
            t1 = w.st("eqid", [], "1o = 1o")
            t2 = w.st("pm5.5", [], "( 1o = 1o -> ( ( 1o = 1o -> %s ) <-> %s ) )" % (Q, Q))
            t3 = w.st("ax-mp", [t1, t2], "( ( 1o = 1o -> %s ) <-> %s )" % (Q, Q))
            f5 = w.st("biantrur", [f4], "( ( 1o = 1o -> %s ) <-> ( ( 1o = (/) -> %s ) /\\ ( 1o = 1o -> %s ) ) )" % (Q, Pp, Q))
        g1 = w.st("bitr3i", [f5, t3], "( %s <-> %s )" % (cur, target))
        g2 = w.st("bitri", [last, g1], "( %s <-> %s )" % (VJ_, target))
        g3 = w.st("anbi2i", [g2], "( ( %s e. LW /\\ %s ) <-> ( %s e. LW /\\ %s ) )" % (J, VJ_, J, target))
        w.st("bitri", [b, g3], "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (J, SD2, J, target))
        w.end()


def vj2(j):
    tag, c = split_j(j)
    return VLK(*c) if tag == "(/)" else VDQ(*c)


def cs2(r):
    pv = [vj2(q) for q in r["prem"]]
    core = "( %s -> %s )" % (conj(pv), vj2(r["concl"])) if pv else vj2(r["concl"])
    return "( ( %s /\\ %s ) -> %s )" % (HYP, conj(sorts_of(r)), core)


def gen_snd2(r):
    name = r["name"]
    n = len(r["vars"])
    ctx = [HYP]
    for v, srt in r["vars"]:
        ctx.append("( %s /\\ %s e. %s )" % (ctx[-1], v, srt))
    Cn = ctx[-1]
    prems = ([r["side"]] if r["side"] else []) + ["%s e. %s" % (q, SD2) for q in r["prem"]]
    ante = conj(prems + ["%s e. LW" % r["concl"]])
    H = "( %s /\\ %s )" % (Cn, ante)
    w = Wr("kcsnd" + name, "Rule %s preserves closedness and scope of judgments." % name)
    facts = []
    for k, (v, srt) in enumerate(r["vars"]):
        lab = w.st("simpr", [], "( %s -> %s e. %s )" % (ctx[k + 1], v, srt))
        for kk in range(k + 2, n + 1):
            lab = w.st("adantr", [lab], "( %s -> %s e. %s )" % (ctx[kk], v, srt))
        lab = w.st("adantr", [lab], "( %s -> %s e. %s )" % (H, v, srt))
        facts.append((lab, "%s e. %s" % (v, srt)))
    km = w.st("simpl", [], "( %s -> %s )" % (H, Cn))
    for kk in range(n):
        km = w.st("simpld", [km], "( %s -> %s )" % (H, ctx[n - kk - 1]))
    ha = w.st("simpr", [], "( %s -> %s )" % (H, ante))
    items = prems + ["%s e. LW" % r["concl"]]
    lv = leaves(items, ha, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
    pos = 0
    if r["side"]:
        facts.append((lv[0], r["side"]))
        pos = 1
    pvs = []
    for q in r["prem"]:
        tag, comps = split_j(q)
        hs = [comp_ex(ct, "x%dc%d" % (pos, ci), w.raw) for ci, ct in enumerate(comps)]
        lem = "kcvlk" if tag == "(/)" else "kcvdq"
        bi = w.st(lem, hs, "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (q, SD2, q, vj2(q)))
        m = w.st("simprbi", [bi], "( %s e. %s -> %s )" % (q, SD2, vj2(q)))
        pvs.append((w.st("syl", [lv[pos], m], "( %s -> %s )" % (H, vj2(q))), vj2(q)))
        pos += 1
    clw = lv[pos]
    sl = build(facts, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
    ante2 = w.st("jca", [km, sl], "( %s -> ( %s /\\ %s ) )" % (H, HYP, conj(sorts_of(r))))
    core = w.st("kcsem" + name, [], cs2(r))
    if pvs:
        pv = build(pvs, H, lambda lab, refs, stmt: w.st(lab, refs, stmt))
        c1 = w.st("syl", [ante2, core], "( %s -> ( %s -> %s ) )" % (H, conj([x[1] for x in pvs]), vj2(r["concl"])))
        cv = w.st("mpd", [pv, c1], "( %s -> %s )" % (H, vj2(r["concl"])))
    else:
        cv = w.st("syl", [ante2, core], "( %s -> %s )" % (H, vj2(r["concl"])))
    tag, comps = split_j(r["concl"])
    hs = [comp_ex(ct, "y%d" % ci, w.raw) for ci, ct in enumerate(comps)]
    lem = "kcvlk" if tag == "(/)" else "kcvdq"
    bc = w.st(lem, hs, "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (r["concl"], SD2, r["concl"], vj2(r["concl"])))
    j = w.st("jca", [clw, cv], "( %s -> ( %s e. LW /\\ %s ) )" % (H, r["concl"], vj2(r["concl"])))
    c = w.st("sylibr", [j, bc], "( %s -> %s e. %s )" % (H, r["concl"], SD2))
    body = "( %s -> %s e. %s )" % (ante, r["concl"], SD2)
    e = w.st("ex", [c], "( %s -> %s )" % (Cn, body))
    for k in range(n, 0, -1):
        v, srt = r["vars"][k - 1]
        body = "A. %s e. %s %s" % (v, srt, body)
        e = w.st("ralrimiva", [e], "( %s -> %s )" % (ctx[k - 1], body))
    w.end()


def gen_tail2():
    CLS = conj([closure_conj(r, SD2) for r in RULES])
    w = Wr("kcsound", "Every judgment derivable in an environment with closed, scoped entries is closed and scoped where its context is well formed (Lean4Lean's ` IsDefEq.closedN' ` ).")
    a = w.st("simpl", [], "( %s -> ( E e. %s /\\ E e. KScp ) )" % (HYP, EV))
    b = w.st("simpld", [a], "( %s -> E e. %s )" % (HYP, EV))
    c = w.st("elexd", [b], "( %s -> E e. _V )" % HYP)
    d = w.st("ssrab2", [], "%s C_ LW" % SD2)
    d2 = w.st("a1i", [d], "( %s -> %s C_ LW )" % (HYP, SD2))
    parts = []
    for r in RULES:
        parts.append((w.st("kcsnd" + r["name"], [], "( %s -> %s )" % (HYP, closure_conj(r, SD2))), closure_conj(r, SD2)))
    cl = build(parts, HYP, lambda lab, refs, stmt: w.st(lab, refs, stmt))
    e = w.st("kderind", [], "( ( E e. _V /\\ %s C_ LW /\\ %s ) -> ( KDer ` E ) C_ %s )" % (SD2, CLS, SD2))
    w.st("syl3anc", [c, d2, cl, e], "( %s -> ( KDer ` E ) C_ %s )" % (HYP, SD2))
    w.end()


def gen_final():
    J = "<. 1o , <. %s , <. b , <. b , a >. >. >. >." % ZE
    p = P("kderclo", "A term derivable in the empty context has a closed type and value whose constants are declared, in an environment whose entries are closed and scoped.")
    c = Ctx(p, (HYP_t, "%s e. ( KDer ` E )" % J))
    s1 = c.st("syl", [c.get(HYP), p.st("kcsound", [], "( %s -> ( KDer ` E ) C_ %s )" % (HYP, SD2))], "( KDer ` E ) C_ %s" % SD2)
    s2 = c.st("sseldd", [s1, c.get("%s e. ( KDer ` E )" % J)], "%s e. %s" % (J, SD2))
    bi = p.st("kcvdq", [p.st("opex", [], "%s e. _V" % ZE), vex(p, "b"), vex(p, "b"), vex(p, "a")],
              "( %s e. %s <-> ( %s e. LW /\\ %s ) )" % (J, SD2, J, VDQ(ZE, "b", "b", "a")))
    s3 = c.st("sylib", [s2, bi], "( %s e. LW /\\ %s )" % (J, VDQ(ZE, "b", "b", "a")))
    s4 = c.st("simprd", [s3], VDQ(ZE, "b", "b", "a"))
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    r, rf = rsp_inst(p, c, s4, VDQ(ZE, "b", "b", "a"), [("(/)", z)])
    m = c.st("syl", [c.get("E e. %s" % EV), p.st("kevdm", [], "( E e. %s -> %s )" % (EV, M_IN))], M_IN)
    e = p.st("kcgnp", [p.st("0ex", [], "(/) e. _V")], "( ( (/) e. _om /\\ %s ) -> ( ( KCg ` %s ) ` <. (/) , %s >. ) = if ( (/) = (/) , 1o , (/) ) )" % (M_IN, ZE, M))
    eb = c.st("syl2anc", [z, m, e], "( ( KCg ` %s ) ` <. (/) , %s >. ) = if ( (/) = (/) , 1o , (/) )" % (ZE, M))
    q = c.st("a1i", [p.st("eqid", [], "(/) = (/)")], "(/) = (/)")
    cg0 = T(p).val(c.H, eb, q, "( ( KCg ` %s ) ` <. (/) , %s >. )" % (ZE, M), "(/) = (/)")
    res = c.st("mpd", [cg0, r], "( %s /\\ %s /\\ %s )" % (OK("b", "(/)"), OK("b", "(/)"), OK("a", "(/)")))
    okb = c.st("simp1d", [res], OK("b", "(/)"))
    oka = c.st("simp3d", [res], OK("a", "(/)"))
    out = {}
    for x, ok in (("a", oka), ("b", okb)):
        out[("cl", x)] = c.st("simpld", [ok], CL(x, "(/)"))
        nmk = c.st("simprd", [ok], NMk(x, M))
        k = p.st("knmdomr", [], "( ( %s /\\ %s ) -> %s )" % (M_IN, NMk(x, M), NM("E", x)))
        out[("nm", x)] = c.st("syl2anc", [m, nmk, k], NM("E", x))
    a1 = c.st("jca", [out[("cl", "a")], out[("cl", "b")]], "( %s /\\ %s )" % (CL("a", "(/)"), CL("b", "(/)")))
    a2 = c.st("jca", [out[("nm", "a")], out[("nm", "b")]], "( %s /\\ %s )" % (NM("E", "a"), NM("E", "b")))
    c.st("jca", [a1, a2], "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (CL("a", "(/)"), CL("b", "(/)"), NM("E", "a"), NM("E", "b")))
    p.done()


gen_sel2()
for r in RULES:
    gen_snd2(r)
gen_tail2()
gen_final()

if __name__ == "__main__":
    open("k11cd.msrc", "w").write("\n".join(kh.L) + "\n")
