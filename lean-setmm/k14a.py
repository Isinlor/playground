#!/usr/bin/env python3
"""Step 4a (k14, definitions): the context of the first ` k ` binders of an
expression ` ( e KTl k ) ` , the application spine ` ( e KSp m ) ` (the
function part after removing ` m ` arguments) and its arguments
` ( e KAg m ) ` (counted from the last), and the instantiated types
` ( <. A , G >. KTy k ) ` (the type ` A ` after instantiating its first
` k ` binders by ` ( G ` 0 ) ` , ... , ` ( G ` ( k - 1 ) ) ` , as the kernel
does when it infers the type of an application).  Writes k14a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import trep, eq_sub, rw
from k13c import opg, rewrite


class SeqOp:
    """( X NAME K ) = ( seqom ( ( i e. _om , g e. _V |-> STEP ) , INIT ) ` K )"""

    def __init__(self, name, desc, step, init, init_ex, step_ex):
        self.name, self.desc = name, desc
        self.step, self.init = step, init          # step(x, i, g), init(x): strings
        self.init_ex, self.step_ex = init_ex, step_ex  # (p, X) -> label; (p, X, K, prev) -> label

    def G(self, x, i="i", g="g"):
        return "( %s e. _om , %s e. _V |-> %s )" % (i, g, self.step(x, i, g))

    def SQ(self, x):
        return "seqom ( %s , %s )" % (self.G(x), self.init(x))

    def emit(self):
        n = self.name
        kh.L.extend(("""$c %s $.
$( Extend class notation with ` %s ` . $)
c%s $a class %s $.
${
  $d g i k x $.
  $( Define ` %s ` , %s $)
  df-%s $a |- %s = ( x e. _V , k e. _om |-> ( %s ` k ) ) $.
$}
""" % (n, n, n.lower(), n, n, self.desc, n.lower(), n, self.SQ("x"))).split("\n"))
        nl = n.lower()
        # value
        p = P("%sval" % nl, "The value of ` %s ` ." % n)
        m1 = p.st("!cong", [], "( x = X -> %s = %s )" % (self.G("x"), self.G("X")))
        m2 = p.st("!cong", [], "( x = X -> %s = %s )" % (self.init("x"), self.init("X")))
        m3 = p.st("jca", [m1, m2], "( x = X -> ( %s = %s /\\ %s = %s ) )" % (self.G("x"), self.G("X"), self.init("x"), self.init("X")))
        m4 = p.st("syl", [m3, p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (self.G("x"), self.G("X"), self.init("x"), self.init("X"), self.SQ("x"), self.SQ("X")))],
                  "( x = X -> %s = %s )" % (self.SQ("x"), self.SQ("X")))
        m5 = p.st("fveq1d", [m4], "( x = X -> ( %s ` k ) = ( %s ` k ) )" % (self.SQ("x"), self.SQ("X")))
        m6 = p.st("fveq2", [], "( k = K -> ( %s ` k ) = ( %s ` K ) )" % (self.SQ("X"), self.SQ("X")))
        df = p.st("df-%s" % nl, [], "%s = ( x e. _V , k e. _om |-> ( %s ` k ) )" % (n, self.SQ("x")))
        p.st("ovmpo", [m5, m6, df, p.st("fvex", [], "( %s ` K ) e. _V" % self.SQ("X"))], "( ( X e. _V /\\ K e. _om ) -> ( X %s K ) = ( %s ` K ) )" % (n, self.SQ("X")))
        p.done()
        # zero
        p = P("%s0" % nl, "The value of ` %s ` at zero." % n)
        a = p.st("mpan2", [p.st("peano1", [], "(/) e. _om"), p.st("%sval" % nl, [], "( ( X e. _V /\\ (/) e. _om ) -> ( X %s (/) ) = ( %s ` (/) ) )" % (n, self.SQ("X")))],
                 "( X e. _V -> ( X %s (/) ) = ( %s ` (/) ) )" % (n, self.SQ("X")))
        b = p.st("ax-mp", [self.init_ex(p, "X"), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (self.SQ("X"), self.SQ("X")))], "( %s e. _V -> ( %s ` (/) ) = %s )" % (self.init("X"), self.SQ("X"), self.init("X")))],
                 "( %s ` (/) ) = %s" % (self.SQ("X"), self.init("X")))
        p.st("eqtrdi", [a, b], "( X e. _V -> ( X %s (/) ) = %s )" % (n, self.init("X")))
        p.done()
        # successor
        p = P("%ssuc" % nl, "The value of ` %s ` at a successor." % n)
        c = Ctx(p, ("X e. _V", "K e. _om"))
        sX, sK = c.get("X e. _V"), c.get("K e. _om")
        sn = c.st("syl", [sK, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
        a = c.st("syl2anc", [sX, sn, p.st("%sval" % nl, [], "( ( X e. _V /\\ suc K e. _om ) -> ( X %s suc K ) = ( %s ` suc K ) )" % (n, self.SQ("X")))], "( X %s suc K ) = ( %s ` suc K )" % (n, self.SQ("X")))
        PREV = "( %s ` K )" % self.SQ("X")
        b = c.st("syl", [sK, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (self.SQ("X"), self.SQ("X")))], "( K e. _om -> ( %s ` suc K ) = ( K %s %s ) )" % (self.SQ("X"), self.G("X"), PREV))],
                 "( %s ` suc K ) = ( K %s %s )" % (self.SQ("X"), self.G("X"), PREV))
        Gab = self.G("X", "a", "b")
        cb = p.st("cbvmpov", [p.st("!cong", [], "( i = a -> %s = %s )" % (self.step("X", "i", "g"), self.step("X", "a", "g"))),
                              p.st("!cong", [], "( g = b -> %s = %s )" % (self.step("X", "a", "g"), self.step("X", "a", "b")))], "%s = %s" % (self.G("X"), Gab))
        o = p.st("ovmpo", [p.st("!cong", [], "( a = K -> %s = %s )" % (self.step("X", "a", "b"), self.step("X", "K", "b"))),
                           p.st("!cong", [], "( b = %s -> %s = %s )" % (PREV, self.step("X", "K", "b"), self.step("X", "K", PREV))), cb, self.step_ex(p, "X", "K", PREV)],
                 "( ( K e. _om /\\ %s e. _V ) -> ( K %s %s ) = %s )" % (PREV, self.G("X"), PREV, self.step("X", "K", PREV)))
        o2 = c.st("syl2anc", [sK, c.st("a1i", [p.st("fvex", [], "%s e. _V" % PREV)], "%s e. _V" % PREV), o], "( K %s %s ) = %s" % (self.G("X"), PREV, self.step("X", "K", PREV)))
        v = c.st("syl2anc", [sX, sK, p.st("%sval" % nl, [], "( ( X e. _V /\\ K e. _om ) -> ( X %s K ) = %s )" % (n, PREV))], "( X %s K ) = %s" % (n, PREV))
        t = c.st("eqtrd", [c.st("eqtrd", [a, b], "( X %s suc K ) = ( K %s %s )" % (n, self.G("X"), PREV)), o2], "( X %s suc K ) = %s" % (n, self.step("X", "K", PREV)))
        v2, v2t = eq_sub(p, c, c.st("eqcomd", [v], "%s = ( X %s K )" % (PREV, n)), PREV, "( X %s K )" % n, self.step("X", "K", PREV))
        c.st("eqtrd", [t, v2], "( X %s suc K ) = %s" % (n, v2t))
        p.done()


KTL = SeqOp("KTl", "the context of the first ` k ` binder domains of ` x ` (the last one outermost).",
            lambda x, i, g: "<. 1o , <. ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) ) , %s >. >." % (x, i, g),
            lambda x: "<. (/) , (/) >.",
            lambda p, X: p.st("opex", [], "<. (/) , (/) >. e. _V"),
            lambda p, X, K, prev: p.st("opex", [], "<. 1o , <. ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) ) , %s >. >. e. _V" % (X, K, prev)))
KTY = SeqOp("KTy", "for ` x = <. A , G >. ` , the type ` A ` after instantiating its first ` k ` binders by ` ( G ` 0 ) ` , ... , ` ( G ` ( k - 1 ) ) ` .",
            lambda x, i, g: "( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. ( ( 2nd ` %s ) ` %s ) , (/) >. )" % (g, x, i),
            lambda x: "( 1st ` %s )" % x,
            lambda p, X: p.st("fvex", [], "( 1st ` %s ) e. _V" % X),
            lambda p, X, K, prev: p.st("fvex", [], "( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. ( ( 2nd ` %s ) ` %s ) , (/) >. ) e. _V" % (prev, X, K)))

FN = "( z e. _V |-> ( 1st ` ( 2nd ` z ) ) )"
SPDEF = """$c KSp KAg $.
$( Extend class notation with application spines. $)
cksp $a class KSp $.
ckag $a class KAg $.
${
  $d e m z $.
  $( Define ` ( e KSp m ) ` , the function part of ` e ` after removing
     ` m ` arguments of an application spine. $)
  df-ksp $a |- KSp = ( e e. _V , m e. _om |-> ( rec ( %s , e ) ` m ) ) $.
  $( Define ` ( e KAg m ) ` , the argument of an application spine counted
     from the last ( ` m = 0 ` ). $)
  df-kag $a |- KAg = ( e e. _V , m e. _om |-> ( 2nd ` ( 2nd ` ( e KSp m ) ) ) ) $.
$}
""" % FN


def gen_spine():
    kh.L.extend(SPDEF.split("\n"))
    p = P("kspval", "The value of ` KSp ` .")
    REC = lambda e: "rec ( %s , %s )" % (FN, e)
    p.st("ovmpo", [p.st("!cong", [], "( e = E -> ( %s ` m ) = ( %s ` m ) )" % (REC("e"), REC("E"))), p.st("fveq2", [], "( m = M -> ( %s ` m ) = ( %s ` M ) )" % (REC("E"), REC("E"))),
                   p.st("df-ksp", [], "KSp = ( e e. _V , m e. _om |-> ( %s ` m ) )" % REC("e")), p.st("fvex", [], "( %s ` M ) e. _V" % REC("E"))],
         "( ( E e. _V /\\ M e. _om ) -> ( E KSp M ) = ( %s ` M ) )" % REC("E"))
    p.done()
    p = P("ksp0", "No argument removed.", hyps=["ksp0.1 |- E e. _V"])
    a = p.st("mp2an", ["ksp0.1", p.st("peano1", [], "(/) e. _om"), p.st("kspval", [], "( ( E e. _V /\\ (/) e. _om ) -> ( E KSp (/) ) = ( %s ` (/) ) )" % REC("E"))],
             "( E KSp (/) ) = ( %s ` (/) )" % REC("E"))
    p.st("eqtri", [a, p.st("rdg0", ["ksp0.1"], "( %s ` (/) ) = E" % REC("E"))], "( E KSp (/) ) = E")
    p.done()
    p = P("kspsuc", "Removing ` m + 1 ` arguments: the function part of the function part.", hyps=["kspsuc.1 |- E e. _V"])
    c = Ctx(p, "M e. _om")
    sn = p.st("peano2", [], "( M e. _om -> suc M e. _om )")
    a = p.st("sylancr", ["kspsuc.1", sn, p.st("kspval", [], "( ( E e. _V /\\ suc M e. _om ) -> ( E KSp suc M ) = ( %s ` suc M ) )" % REC("E"))], "( M e. _om -> ( E KSp suc M ) = ( %s ` suc M ) )" % REC("E"))
    b = p.st("rdgsucsh", ["kspsuc.1"], "( M e. _om -> ( %s ` suc M ) = ( rec ( %s , ( %s ` E ) ) ` M ) )" % (REC("E"), FN, FN))
    f = p.st("fvmpt", [p.st("!cong", [], "( z = E -> ( 1st ` ( 2nd ` z ) ) = ( 1st ` ( 2nd ` E ) ) )"), p.st("eqid", [], "%s = %s" % (FN, FN)), p.st("fvex", [], "( 1st ` ( 2nd ` E ) ) e. _V")],
             "( E e. _V -> ( %s ` E ) = ( 1st ` ( 2nd ` E ) ) )" % FN)
    f2 = p.st("ax-mp", ["kspsuc.1", f], "( %s ` E ) = ( 1st ` ( 2nd ` E ) )" % FN)
    rq = p.st("ax-mp", [f2, p.st("rdgeq2", [], "( ( %s ` E ) = ( 1st ` ( 2nd ` E ) ) -> rec ( %s , ( %s ` E ) ) = %s )" % (FN, FN, FN, REC("( 1st ` ( 2nd ` E ) )")))],
               "rec ( %s , ( %s ` E ) ) = %s" % (FN, FN, REC("( 1st ` ( 2nd ` E ) )")))
    rq2 = p.st("fveq1i", [rq], "( rec ( %s , ( %s ` E ) ) ` M ) = ( %s ` M )" % (FN, FN, REC("( 1st ` ( 2nd ` E ) )")))
    v = p.st("mpan", [p.st("fvex", [], "( 1st ` ( 2nd ` E ) ) e. _V"), p.st("kspval", [], "( ( ( 1st ` ( 2nd ` E ) ) e. _V /\\ M e. _om ) -> ( ( 1st ` ( 2nd ` E ) ) KSp M ) = ( %s ` M ) )" % REC("( 1st ` ( 2nd ` E ) )"))],
             "( M e. _om -> ( ( 1st ` ( 2nd ` E ) ) KSp M ) = ( %s ` M ) )" % REC("( 1st ` ( 2nd ` E ) )"))
    t = p.st("eqtrd", [a, b], "( M e. _om -> ( E KSp suc M ) = ( rec ( %s , ( %s ` E ) ) ` M ) )" % (FN, FN))
    t2 = p.st("eqtrdi", [t, rq2], "( M e. _om -> ( E KSp suc M ) = ( %s ` M ) )" % REC("( 1st ` ( 2nd ` E ) )"))
    p.st("eqtr4d", [t2, v], "( M e. _om -> ( E KSp suc M ) = ( ( 1st ` ( 2nd ` E ) ) KSp M ) )")
    p.done()
    p = P("kagval", "The value of ` KAg ` .")
    p.st("ovmpo", [p.st("!cong", [], "( e = E -> ( 2nd ` ( 2nd ` ( e KSp m ) ) ) = ( 2nd ` ( 2nd ` ( E KSp m ) ) ) )"),
                   p.st("!cong", [], "( m = M -> ( 2nd ` ( 2nd ` ( E KSp m ) ) ) = ( 2nd ` ( 2nd ` ( E KSp M ) ) ) )"),
                   p.st("df-kag", [], "KAg = ( e e. _V , m e. _om |-> ( 2nd ` ( 2nd ` ( e KSp m ) ) ) )"), p.st("fvex", [], "( 2nd ` ( 2nd ` ( E KSp M ) ) ) e. _V")],
         "( ( E e. _V /\\ M e. _om ) -> ( E KAg M ) = ( 2nd ` ( 2nd ` ( E KSp M ) ) ) )")
    p.done()


def gen_kty_spec():
    """kty0, ktysuc for X = <. A , G >."""
    X = "<. A , G >."
    p = P("kty0p", "The type with no binder instantiated.")
    c = Ctx(p, ("A e. _V", "G e. _V"))
    a = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % X), p.st("kty0", [], "( %s e. _V -> ( %s KTy (/) ) = ( 1st ` %s ) )" % (X, X, X))], "( %s KTy (/) ) = ( 1st ` %s )" % (X, X))], "( %s KTy (/) ) = ( 1st ` %s )" % (X, X))
    o = opg(p, c, 1, "A", "G", c.get("A e. _V"), c.get("G e. _V"), "_V", "_V")
    c.st("eqtrd", [a, o], "( %s KTy (/) ) = A" % X)
    p.done()
    p = P("ktysucp", "The type with ` k + 1 ` binders instantiated.")
    c = Ctx(p, (("A e. _V", "G e. _V"), "K e. _om"))
    ST = lambda g, x, i: "( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. ( ( 2nd ` %s ) ` %s ) , (/) >. )" % (g, x, i)
    a = c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % X)], "%s e. _V" % X), c.get("K e. _om"),
                         p.st("ktysuc", [], "( ( %s e. _V /\\ K e. _om ) -> ( %s KTy suc K ) = %s )" % (X, X, ST("( %s KTy K )" % X, X, "K")))],
             "( %s KTy suc K ) = %s" % (X, ST("( %s KTy K )" % X, X, "K")))
    o = opg(p, c, 2, "A", "G", c.get("A e. _V"), c.get("G e. _V"), "_V", "_V")
    b, bt = eq_sub(p, c, o, "( 2nd ` %s )" % X, "G", ST("( %s KTy K )" % X, X, "K"))
    c.st("eqtrd", [a, b], "( %s KTy suc K ) = %s" % (X, bt))
    p.done()


if __name__ == "__main__":
    KTL.emit()
    KTY.emit()
    gen_kty_spec()
    gen_spine()
    open("k14a.msrc", "w").write("\n".join(kh.L) + "\n")
