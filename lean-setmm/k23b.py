#!/usr/bin/env python3
"""Step 4b (k23, second part): the value of an expression lifted over one
bound variable at position ` K ` does not depend on the valuation at ` K `
( kiind , from kilift ).  This is how the restriction R1 of DESIGN4b.md
(no field depends on an earlier recursive field) enters the model.  Writes
k23b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KI, W, up

LA = "( ( KLift ` A ) ` <. 1o , K >. )"
RU = "( w e. _om |-> if ( w = K , X , ( R ` w ) ) )"
IX = "if ( v e. K , v , ( 1o +o v ) )"
CMP = lambda r: "( v e. _om |-> ( %s ` %s ) )" % (r, IX)
KIIND_H = ("A e. KEx", ("K e. _om", "X e. LW"), ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3))
KIIND = "%s = %s" % (KI(LA, W("S", RU, "T")), KI(LA, W("S", "R", "T")))


def gen_kiind():
    p = P("kiind", "The value of an expression lifted by one at position ` K ` does not depend on the value of the bound variable ` K ` .")
    c = Ctx(p, KIIND_H)
    g = c.get
    # the updated valuation is a valuation
    c2 = Ctx(p, (c.t, "w e. _om"))
    rf = c.st("syl", [g("R e. %s" % D2), p.st("elmapi", [], "( R e. %s -> R : _om --> LW )" % D2)], "R : _om --> LW")
    rw_ = c2.st("ffvelcdmd", [up(p, rf, "R : _om --> LW", [c.H, c2.H]), c2.get("w e. _om")], "( R ` w ) e. LW")
    ic = c2.st("ifcld", [up(p, g("X e. LW"), "X e. LW", [c.H, c2.H]), rw_], "if ( w = K , X , ( R ` w ) ) e. LW")
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (RU, RU))], "( %s -> %s : _om --> LW )" % (c.H, RU))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"),
                       p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (RU, D2, RU))],
             "( %s e. %s <-> %s : _om --> LW )" % (RU, D2, RU))
    ru = c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : _om --> LW )" % (RU, D2, RU))], "%s e. %s" % (RU, D2))
    # the composed valuations agree: the index if ( v e. K , v , 1o +o v ) is never K
    c3 = Ctx(p, (c.t, "v e. _om"))
    ch3 = [c.H, c3.H]
    kO = c3.st("syl", [up(p, g("K e. _om"), "K e. _om", ch3), p.st("nnon", [], "( K e. _om -> K e. On )")], "K e. On")
    vO = c3.st("syl", [c3.get("v e. _om"), p.st("nnon", [], "( v e. _om -> v e. On )")], "v e. On")
    c4 = Ctx(p, (c3.t, "v e. K"))
    n1 = c4.st("syl", [c4.get("v e. K"), p.st("elneq", [], "( v e. K -> v =/= K )")], "v =/= K")
    c5 = Ctx(p, (c3.t, "-. v e. K"))
    ch5 = [c.H, c3.H, c5.H]
    one = c5.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    vv = up(p, c3.get("v e. _om"), "v e. _om", [c3.H, c5.H])
    cm = c5.st("syl2anc", [one, vv, p.st("nnacom", [], "( ( 1o e. _om /\\ v e. _om ) -> ( 1o +o v ) = ( v +o 1o ) )")], "( 1o +o v ) = ( v +o 1o )")
    sc = c5.st("syl", [up(p, vO, "v e. On", [c3.H, c5.H]), p.st("oa1suc", [], "( v e. On -> ( v +o 1o ) = suc v )")], "( v +o 1o ) = suc v")
    e1 = c5.st("eqtrd", [cm, sc], "( 1o +o v ) = suc v")
    tri = c5.st("syl2anc", [up(p, kO, "K e. On", [c3.H, c5.H]), up(p, vO, "v e. On", [c3.H, c5.H]), p.st("ontri1", [], "( ( K e. On /\\ v e. On ) -> ( K C_ v <-> -. v e. K ) )")], "( K C_ v <-> -. v e. K )")
    ks = c5.st("mpbird", [c5.get("-. v e. K"), tri], "K C_ v")
    os_ = c5.st("syl2anc", [up(p, kO, "K e. On", [c3.H, c5.H]), up(p, vO, "v e. On", [c3.H, c5.H]), p.st("onsssuc", [], "( ( K e. On /\\ v e. On ) -> ( K C_ v <-> K e. suc v ) )")], "( K C_ v <-> K e. suc v )")
    ke = c5.st("mpbid", [ks, os_], "K e. suc v")
    ne = c5.st("necomd", [c5.st("syl", [ke, p.st("elneq", [], "( K e. suc v -> K =/= suc v )")], "K =/= suc v")], "suc v =/= K")
    n2 = c5.st("eqnetrd", [e1, ne], "( 1o +o v ) =/= K")
    ixn = p.st("ifbothda", [p.st("!cong", [], "( v = %s -> ( v =/= K <-> %s =/= K ) )" % (IX, IX)), p.st("!cong", [], "( ( 1o +o v ) = %s -> ( ( 1o +o v ) =/= K <-> %s =/= K ) )" % (IX, IX)), n1, n2],
               "( %s -> %s =/= K )" % (c3.H, IX))
    ixw = c3.st("ifcld", [c3.get("v e. _om"), c3.st("syl2anc", [c3.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), c3.get("v e. _om"), p.st("nnacl", [], "( ( 1o e. _om /\\ v e. _om ) -> ( 1o +o v ) e. _om )")], "( 1o +o v ) e. _om")],
                  "%s e. _om" % IX)
    cv = c3.st("ifcld", [up(p, g("X e. LW"), "X e. LW", ch3), c3.st("ffvelcdmd", [up(p, rf, "R : _om --> LW", ch3), ixw], "( R ` %s ) e. LW" % IX)], "if ( %s = K , X , ( R ` %s ) ) e. LW" % (IX, IX))
    fv = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (RU, RU)), p.st("!cong", [], "( w = %s -> if ( w = K , X , ( R ` w ) ) = if ( %s = K , X , ( R ` %s ) ) )" % (IX, IX, IX)), ixw, cv],
               "( %s ` %s ) = if ( %s = K , X , ( R ` %s ) )" % (RU, IX, IX, IX))
    nf = c3.st("syl", [ixn, p.st("ifnefalse", [], "( %s =/= K -> if ( %s = K , X , ( R ` %s ) ) = ( R ` %s ) )" % (IX, IX, IX, IX))], "if ( %s = K , X , ( R ` %s ) ) = ( R ` %s )" % (IX, IX, IX))
    e3 = c3.st("eqtrd", [fv, nf], "( %s ` %s ) = ( R ` %s )" % (RU, IX, IX))
    cmp = p.st("mpteq2dva", [e3], "( %s -> %s = %s )" % (c.H, CMP(RU), CMP("R")))
    # kilift on both valuations
    hk = lambda r, rl: c.st("3jca", [g("A e. KEx"), c.st("jca", [c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), g("K e. _om")], "( 1o e. _om /\\ K e. _om )"),
                                      c.st("3jca", [g("S e. %s" % D1), rl, g("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3))],
                         "( A e. KEx /\\ ( 1o e. _om /\\ K e. _om ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) )" % (D1, r, D2, D3))
    kl = lambda r: p.st("kilift", [], "( ( A e. KEx /\\ ( 1o e. _om /\\ K e. _om ) /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s = %s )" % (D1, r, D2, D3, KI(LA, W("S", r, "T")), KI("A", W("S", CMP(r), "T"))))
    l1 = c.st("syl", [hk(RU, ru), kl(RU)], "%s = %s" % (KI(LA, W("S", RU, "T")), KI("A", W("S", CMP(RU), "T"))))
    l2 = c.st("syl", [hk("R", g("R e. %s" % D2)), kl("R")], "%s = %s" % (KI(LA, W("S", "R", "T")), KI("A", W("S", CMP("R"), "T"))))
    mid = c.st("syl", [cmp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CMP(RU), CMP("R"), KI("A", W("S", CMP(RU), "T")), KI("A", W("S", CMP("R"), "T"))))],
               "%s = %s" % (KI("A", W("S", CMP(RU), "T")), KI("A", W("S", CMP("R"), "T"))))
    c.st("eqtr4d", [c.st("eqtrd", [l1, mid], "%s = %s" % (KI(LA, W("S", RU, "T")), KI("A", W("S", CMP("R"), "T")))), l2], KIIND)
    p.done()


if __name__ == "__main__":
    gen_kiind()
    open("k23b.msrc", "w").write("\n".join(kh.L) + "\n")
