#!/usr/bin/env python3
"""Step 4d (k68, first part): ranks for KTo's onto direction (v1).
rankopel1, rankopel2: the components of an ordered pair have smaller rank.
ktuelrk: a value of a tuple ( R KTu N ) has smaller rank than the tuple.
Writes k68a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import up
del kh.L[:]


def gen_rankopel(name, comp, mid, mem, midex, word, opi):
    p = P(name, "The %s component of an ordered pair has smaller rank than the pair." % word,
          hyps=["%s.1 |- A e. _V" % name, "%s.2 |- B e. _V" % name])
    OP = "<. A , B >."
    r1 = p.st("rankel", [midex(p)], "( %s e. %s -> ( rank ` %s ) e. ( rank ` %s ) )" % (comp, mid, comp, mid))
    r2 = p.st("rankel", [p.st("opex", [], "%s e. _V" % OP)], "( %s e. %s -> ( rank ` %s ) e. ( rank ` %s ) )" % (mid, OP, mid, OP))
    a = p.st("ax-mp", [mem(p), r1], "( rank ` %s ) e. ( rank ` %s )" % (comp, mid))
    b = p.st("ax-mp", [p.st(opi, ["%s.1" % name, "%s.2" % name], "%s e. %s" % (mid, OP)), r2], "( rank ` %s ) e. ( rank ` %s )" % (mid, OP))
    p.st("mp2an", [a, b, p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % OP),
                                        p.st("ontr1", [], "( ( rank ` %s ) e. On -> ( ( ( rank ` %s ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. ( rank ` %s ) ) -> ( rank ` %s ) e. ( rank ` %s ) ) )" % (OP, comp, mid, mid, OP, comp, OP))],
                         "( ( ( rank ` %s ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. ( rank ` %s ) ) -> ( rank ` %s ) e. ( rank ` %s ) )" % (comp, mid, mid, OP, comp, OP))],
         "( rank ` %s ) e. ( rank ` %s )" % (comp, OP))
    p.done()


RK = lambda n: "( rank ` ( R ` K ) ) e. ( rank ` ( R KTu %s ) )" % n
PSI = lambda n: "( ( R e. _V /\\ K e. %s ) -> %s )" % (n, RK(n))


def gen_ktuelrk():
    p = P("ktuelrk", "A value of a tuple ( R KTu N ) has smaller rank than the tuple.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    base = p.st("adantl", [p.st("pm2.21i", [p.st("noel", [], "-. K e. (/)")], "( K e. (/) -> %s )" % RK("(/)"))], PSI("(/)"))
    cs = Ctx(p, (("j e. _om", PSI("j")), ("R e. _V", "K e. suc j")))
    g = cs.get
    jo, rV = g("j e. _om"), g("R e. _V")
    OPJ = "<. ( R ` j ) , ( R KTu j ) >."
    ts = cs.st("syl2anc", [rV, jo, p.st("ktusuc", [], "( ( R e. _V /\\ j e. _om ) -> ( R KTu suc j ) = %s )" % OPJ)], "( R KTu suc j ) = %s" % OPJ)
    rk = cs.st("fveq2d", [ts], "( rank ` ( R KTu suc j ) ) = ( rank ` %s )" % OPJ)
    fjV, tjV = p.st("fvex", [], "( R ` j ) e. _V"), p.st("ovex", [], "( R KTu j ) e. _V")
    o1 = p.st("rankopel1", [fjV, tjV], "( rank ` ( R ` j ) ) e. ( rank ` %s )" % OPJ)
    o2 = p.st("rankopel2", [fjV, tjV], "( rank ` ( R KTu j ) ) e. ( rank ` %s )" % OPJ)
    # K = j
    ce = Ctx(p, (cs.t, "K = j"))
    re_ = ce.st("eleqtrrd", [ce.st("eqeltrd", [ce.st("fveq2d", [ce.st("fveq2d", [ce.get("K = j")], "( R ` K ) = ( R ` j )")], "( rank ` ( R ` K ) ) = ( rank ` ( R ` j ) )"),
                                                ce.st("a1i", [o1], "( rank ` ( R ` j ) ) e. ( rank ` %s )" % OPJ)], "( rank ` ( R ` K ) ) e. ( rank ` %s )" % OPJ),
                                up(p, rk, "( rank ` ( R KTu suc j ) ) = ( rank ` %s )" % OPJ, [cs.H, ce.H])], RK("suc j"))
    # K e. j
    cl = Ctx(p, (cs.t, "K e. j"))
    ih = cl.st("mpd", [cl.st("jca", [up(p, rV, "R e. _V", [cs.H, cl.H]), cl.get("K e. j")], "( R e. _V /\\ K e. j )"), up(p, g(PSI("j")), PSI("j"), [cs.H, cl.H])], RK("j"))
    tr = cl.st("syl", [cl.st("jca", [ih, cl.st("a1i", [o2], "( rank ` ( R KTu j ) ) e. ( rank ` %s )" % OPJ)], "( %s /\\ ( rank ` ( R KTu j ) ) e. ( rank ` %s ) )" % (RK("j"), OPJ)),
                       p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % OPJ),
                                      p.st("ontr1", [], "( ( rank ` %s ) e. On -> ( ( %s /\\ ( rank ` ( R KTu j ) ) e. ( rank ` %s ) ) -> ( rank ` ( R ` K ) ) e. ( rank ` %s ) ) )" % (OPJ, RK("j"), OPJ, OPJ))],
                            "( ( %s /\\ ( rank ` ( R KTu j ) ) e. ( rank ` %s ) ) -> ( rank ` ( R ` K ) ) e. ( rank ` %s ) )" % (RK("j"), OPJ, OPJ))], "( rank ` ( R ` K ) ) e. ( rank ` %s )" % OPJ)
    rl = cl.st("eleqtrrd", [tr, up(p, rk, "( rank ` ( R KTu suc j ) ) = ( rank ` %s )" % OPJ, [cs.H, cl.H])], RK("suc j"))
    el = cs.st("syl", [g("K e. suc j"), p.st("elsuci", [], "( K e. suc j -> ( K e. j \\/ K = j ) )")], "( K e. j \\/ K = j )")
    r = cs.st("mpjaodan", [rl, re_, el], RK("suc j"))
    s1 = p.st("ex", [r], "( ( j e. _om /\\ %s ) -> ( ( R e. _V /\\ K e. suc j ) -> %s ) )" % (PSI("j"), RK("suc j")))
    s3 = p.st("ex", [s1], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    c = Ctx(p, (("R e. _V", "N e. _om"), "K e. N"))
    c.st("mpd", [c.st("jca", [c.get("R e. _V"), c.get("K e. N")], "( R e. _V /\\ K e. N )"), c.st("syl", [c.get("N e. _om"), fin], PSI("N"))], RK("N"))
    p.done()


if __name__ == "__main__":
    gen_rankopel("rankopel1", "A", "{ A }", lambda p: p.st("snid", ["rankopel1.1"], "A e. { A }"), lambda p: p.st("snex", [], "{ A } e. _V"), "first", "opi1")
    gen_rankopel("rankopel2", "B", "{ A , B }", lambda p: p.st("prid2", ["rankopel2.2"], "B e. { A , B }"), lambda p: p.st("prex", [], "{ A , B } e. _V"), "second", "opi2")
    gen_ktuelrk()
    open("k68a.msrc", "w").write("\n".join(kh.L) + "\n")
