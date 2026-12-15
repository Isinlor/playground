#!/usr/bin/env python3
"""v2 (k91, fifth part): KEnvG's pairs, with the empty record of Step 4b
blocks, are in KEnvH (kenvgh).  The class of pairs whose triple with the
empty record lies in KEnvH meets KEnvG's clauses: each step of KEnvG is the
step of KEnvH with the same name at the empty record of Step 4b blocks
( kenvhadd* ), the base is kenvfh.  Writes k91e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k44m import grp, conj_split
from k88c import YC, KBLK
import k88f
import k91d
from k91c import YH
del kh.L[:]

EVB, FAMG, CLG, CLGt, XG = k88f.EVB, k88f.FAMG, k88f.CLG, k88f.CLGt, k88f.XG
EVH, TR, YCX = k91d.EVH, k91d.TR, k91d.YCX
UV = "x0"
ZC = "{ %s e. %s | <. %s , (/) >. e. KEnvH }" % (UV, EVB, UV)
for _v in (UV,):
    assert _v not in FAMG.split() and _v not in k91d.FAMH.split(), _v
PAIRZ = lambda e, b: "<. %s , %s >. e. %s" % (e, b, ZC)


def z_in(p, c, e, b, lab):
    """( c.H -> <. e , b >. e. ZC ) from lab : ( c.H -> <. <. e , b >. , (/) >. e. KEnvH )"""
    EP = "<. %s , %s >." % (e, b)
    T3 = "<. %s , (/) >." % EP
    YB2 = "( %s X. ~P %s )" % (YC, KBLK)
    ss = p.st("sstri", [p.st("kenvhss", [], "KEnvH C_ %s" % YH), k91d.yh_sub(p)], "KEnvH C_ %s" % YCX)
    a = c.st("sseldd", [c.st("a1i", [ss], "KEnvH C_ %s" % YCX), lab], "%s e. %s" % (T3, YCX))
    b2 = c.st("simpld", [c.st("sylib", [a, p.st("opelxp", [], "( %s e. %s <-> ( %s e. %s /\\ (/) e. ~P %s ) )" % (T3, YCX, EP, YB2, KBLK))], "( %s e. %s /\\ (/) e. ~P %s )" % (EP, YB2, KBLK))],
                  "%s e. %s" % (EP, YB2))
    ycev = p.st("sstri", [p.st("ssrab2", [], "%s C_ %s" % (YC, k88f.PGS)), p.st("ssrab2", [], "%s C_ %s" % (k88f.PGS, k88f.EV))], "%s C_ %s" % (YC, k88f.EV))
    s1 = p.st("ax-mp", [ycev, p.st("xpss1", [], "( %s C_ %s -> %s C_ %s )" % (YC, k88f.EV, YB2, EVB))], "%s C_ %s" % (YB2, EVB))
    ev = c.st("sseldd", [c.st("a1i", [s1], "%s C_ %s" % (YB2, EVB)), b2], "%s e. %s" % (EP, EVB))
    el = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( <. %s , (/) >. e. KEnvH <-> %s e. KEnvH ) )" % (UV, EP, UV, T3))], "( %s e. %s <-> ( %s e. %s /\\ %s e. KEnvH ) )" % (EP, ZC, EP, EVB, T3))
    return c.st("sylibr", [c.st("jca", [ev, lab], "( %s e. %s /\\ %s e. KEnvH )" % (EP, EVB, T3)), el], "%s e. %s" % (EP, ZC))


def z_out(p, c, e, b, lab):
    """( c.H -> <. <. e , b >. , (/) >. e. KEnvH ) from lab : ( c.H -> <. e , b >. e. ZC )"""
    EP = "<. %s , %s >." % (e, b)
    T3 = "<. %s , (/) >." % EP
    el = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( <. %s , (/) >. e. KEnvH <-> %s e. KEnvH ) )" % (UV, EP, UV, T3))], "( %s e. %s <-> ( %s e. %s /\\ %s e. KEnvH ) )" % (EP, ZC, EP, EVB, T3))
    return c.st("simprd", [c.st("sylib", [lab, el], "( %s e. %s /\\ %s e. KEnvH )" % (EP, EVB, T3))], "%s e. KEnvH" % T3)


def add_stmt(sh):
    """the hypothesis tree and the conclusion of k91d's kenvhadd lemma for the step sh , at capitals"""
    inv = {"w": "E", "q0": "B", k91d.QV: "Q", "p": "C", "u": "K", "g": "Y", "x1": "V"} if sh is k91d.DEFS else dict((v, k) for k, v in k91d.VM.items())
    ANTt = tinst(sh.ant_t, inv)
    pre_h = ["%s e. %s" % (inv[v], d if d else "_V") for v, d in sh.pre]
    return (grp([k91d.PT] + pre_h), ANTt), tinst(sh.concl_fn("KEnvH"), inv), inv


def gen_kenvgh():
    p = P("kenvgh", "v2: an environment with nested declarations with its record, with the empty record of Step 4b blocks, is an environment with records of Step 4a and Step 4b blocks.")
    labs = {}
    cb = Ctx(p, "h0 e. KEnvF")
    fh = cb.st("syl", [cb.get("h0 e. KEnvF"), p.st("kenvfh", [], "( h0 e. KEnvF -> %s )" % TR("h0", "(/)", "(/)", "KEnvH"))], TR("h0", "(/)", "(/)", "KEnvH"))
    zb = z_in(p, cb, "h0", "(/)", fh)
    labs["base"] = p.st("rgen", [zb], k88f.CB(ZC))
    names = {"def": "kenvhadddef", "4a": "kenvhadd4a", "4ar": "kenvhadd4ar", "4b": "kenvhadd4b", "m": "kenvhaddm", "s": "kenvhadds", "n": "kenvhaddn"}
    for s in k88f.ALL:
        sh = k91d.DEFS if s is k88f.DEFS else k91d.SD[s.name]
        env = s.env
        H0 = PAIRZ(env, "q0")
        t = H0
        typed = [(v, d) for v, d in s.pre if d]
        for v, d in typed:
            t = (t, "%s e. %s" % (v, d))
        c = Ctx(p, (t, s.ant_t))
        Ht, Cc, inv = add_stmt(sh)
        m = {k: v for v, k in inv.items()}
        m["Q"] = "(/)"
        Hi, Ci = tinst(Ht, m), tsub(Cc, m)
        assert tstr(Hi[1]) == s.ANT
        facts = {TR(env, "q0", "(/)", "KEnvH"): z_out(p, c, env, "q0", c.get(H0)), s.ANT: c.get(s.ANT)}
        for v, d in s.pre:
            h = "%s e. %s" % (v, d if d else "_V")
            facts[h] = c.get(h) if d else c.st("a1i", [p.st("vex", [], h)], h)
        lab = kasm.apply(p, c, names[s.name], Hi, Ci, facts)
        G = s.concl_fn(ZC)
        if s is k88f.DEFS:
            parts = conj_split(Ci)
            outs = []
            for i, part in enumerate(parts):
                pl = c.st("simpld" if i == 0 else "simprd", [lab], part)
                T3 = part[:-len(" e. KEnvH")]
                assert T3.startswith("<. <. ") and T3.endswith(" , (/) >.")
                e_, b_ = split_pair(T3[len("<. "):-len(" , (/) >.")])
                outs.append(z_in(p, c, e_, b_, pl))
            gl = c.st("jca", outs, G)
        else:
            T3 = Ci[:-len(" e. KEnvH")]
            SFX = " e. %s" % ZC
            assert G.endswith(SFX) and G[:-len(SFX)] == T3[len("<. "):-len(" , (/) >.")], (G[:100], T3[:100])
            EP = T3[len("<. "):-len(" , (/) >.")]
            e_, b_ = split_pair(EP)
            gl = z_in(p, c, e_, b_, lab)
        cur = p.st("ex", [gl], "( %s -> ( %s -> %s ) )" % (tstr(t), s.ANT, G))
        inner = "( %s -> %s )" % (s.ANT, G)
        rem = list(s.pre)
        tt = t
        while rem:
            v, d = rem.pop()
            if d:
                tt = tt[0]
                inner = "A. %s e. %s %s" % (v, d, inner)
                cur = p.st("ralrimiva", [cur], "( %s -> %s )" % (tstr(tt), inner))
            else:
                inner = "A. %s %s" % (v, inner)
                cur = p.st("alrimiv", [cur], "( %s -> %s )" % (tstr(tt), inner))
        assert tt == H0 and inner == s.body(ZC)
        labs[s.name] = p.st("gen2", [cur], s.clause(ZC))
    CLAUSE = {"base": k88f.CB(ZC), "def": k88f.DEFS.clause(ZC)}
    CLAUSE.update({s.name: s.clause(ZC) for s in k88f.STEPS})

    def tre(node):
        return CLAUSE[node] if isinstance(node, str) else tuple(tre(n) for n in node)

    def comb(node):
        if isinstance(node, str):
            return labs[node]
        return p.st("pm3.2i" if len(node) == 2 else "3pm3.2i", [comb(n) for n in node], tstr(tre(node)))
    ORDER = (("base", "def"), ("4a", "4ar"), (("4b", "m"), ("s", "n")))
    assert tstr(tre(ORDER)) == CLG(ZC)
    cl = comb(ORDER)
    # ZC is in KEnvG's family , so KEnvG C_ ZC
    kb = k88f.kblk_ex(p)
    evb = p.st("xpex", [k88f.ev_ex(p), p.st("pwex", [kb], "~P %s e. _V" % KBLK)], "%s e. _V" % EVB)
    zs = p.st("ssrab2", [], "%s C_ %s" % (ZC, EVB))
    zV = p.st("ssexi", [evb, zs], "%s e. _V" % ZC)
    zp = p.st("mpbir", [zs, p.st("elpw", [zV], "( %s e. ~P %s <-> %s C_ %s )" % (ZC, EVB, ZC, EVB))], "%s e. ~P %s" % (ZC, EVB))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XG, ZC, CLG(XG), CLG(ZC)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (ZC, FAMG, ZC, EVB, CLG(ZC)))
    f3 = p.st("mpbir2an", [zp, cl, f2], "%s e. %s" % (ZC, FAMG))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (ZC, FAMG, FAMG, ZC))], "|^| %s C_ %s" % (FAMG, ZC))
    gz = p.st("eqsstri", [p.st("df-kenvg", [], "KEnvG = |^| %s" % FAMG), f5], "KEnvG C_ %s" % ZC)
    c = Ctx(p, "<. E , B >. e. KEnvG")
    z = c.st("sseldd", [c.st("a1i", [gz], "KEnvG C_ %s" % ZC), c.get("<. E , B >. e. KEnvG")], PAIRZ("E", "B"))
    z_out(p, c, "E", "B", z)
    p.done()


def split_pair(EP):
    """the components A , B of <. A , B >."""
    t = EP.split(" ")
    assert t[0] == "<." and t[-1] == ">."
    d = 0
    for i, tk in enumerate(t[1:-1], 1):
        if tk in ("(", "<.", "{"):
            d += 1
        elif tk in (")", ">.", "}"):
            d -= 1
        elif tk == "," and d == 0:
            return " ".join(t[1:i]), " ".join(t[i + 1:-1])
    raise ValueError(EP[:100])


if __name__ == "__main__":
    gen_kenvgh()
    open("k91e.msrc", "w").write("\n".join(kh.L) + "\n")
