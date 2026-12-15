#!/usr/bin/env python3
"""Terms of the recursors of a mutual block ( df-kmrt ) as printed with the
block ` D ` and primed bound variables, for the generators of the
recursors' values in Step 4c (k41*); the mutual analogue of k27h.py.  The
pieces are composed here and checked against the template of k39tpl.py.
Compared with k27h: the constructor's telescope is lifted over the ` n `
motives and the earlier minor premises; an induction hypothesis applies the
motive of its field's target former ` KTg ` (offset ` KSb ` <. n , suc e >. `
from the last motive) at that former's index count; the minor premise's
result applies the motive of the constructor's owner."""
import k12tpl as T
import k39tpl as M
from k13b import trep
from k16a import BD, DM, LIFT, INSL, RC, RS

REN = [("d", "D"), ("i", "i'"), ("k", "k'"), ("y", "y'"), ("e", "e'"), ("w", "w'"), ("n", "n'"), ("q", "q1"), ("o", "p1")]
NAPV = {"n'": "q1", "m'": "m1"}


def tpr(node, **extra):
    s = node.pr()
    for a, b in REN:
        s = trep(s, a, b)
    for a, b in extra.items():
        s = trep(s, a, b)
    return s


B0 = "<. (/) , (/) >."
PIN = lambda x: "<. 5o , <. %s , %s >. >." % (x, B0)
BA = lambda h, s, c: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, c, s)
SB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
NPI = lambda x, v="n'": "|^| { %s e. _om | -. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o }" % (v, x, v)

TSs = "( 1st ` D )"
NF = "dom ( 1st ` D )"
Pp = "( 1st ` ( 1st ` ( 2nd ` D ) ) )"
LGs = "( 2nd ` ( 1st ` ( 2nd ` D ) ) )"
CSs = "( 2nd ` ( 2nd ` D ) )"
Mm = "dom %s" % CSs
Cs = lambda j: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (CSs, j)
Fs = lambda j: "( 1st ` ( 2nd ` ( 2nd ` ( %s ` %s ) ) ) )" % (CSs, j)
Ks = lambda j: "( 1st ` ( %s ` %s ) )" % (CSs, j)
Os = lambda j: "( 2nd ` ( 2nd ` ( 2nd ` ( %s ` %s ) ) ) )" % (CSs, j)
Ie = lambda e: "( 1st ` ( %s ` %s ) )" % (TSs, e)
Ae = lambda e: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (TSs, e)
Qe = lambda e: "( 2nd ` ( 2nd ` ( %s ` %s ) ) )" % (TSs, e)
USp = tpr(M.US)
Cp = lambda j: INSL(Cs(j), USp)
Lj = lambda j: LIFT(BD(Cp(j), Pp), "( %s +o %s )" % (NF, j), "(/)")
NS = "( _om \\ ran ( p1 e. %s |-> %s ) )" % (NF, Ie("p1"))
MOFF = lambda x: SB(NF, "suc %s" % x)


def KTG(n):
    return "( KTg ` <. D , %s >. )" % n


def NAME(B, qv="q1"):
    return "( 1st ` ( 2nd ` ( %s KSp |^| { %s e. _om | -. ( 1st ` ( %s KSp %s ) ) = 3o } ) ) )" % (B, qv, B, qv)


def DML(j, e):
    """the domain of field e of constructor j among the minor premise's binders"""
    return DM(Lj(j), e)


def NOREC(j, e):
    """field e of constructor j mentions no former of the block"""
    return "( ( KNm ` %s ) ` %s ) = 1o" % (DML(j, e), NS)


def BK(j, e, r):
    return LIFT(DML(j, e), "( %s +o %s )" % (SB(Fs(j), e), r), "(/)")


def NY(j, e, r, v="n'"):
    return NPI(BK(j, e, r), v)


def TG(j, e, r, v="n'", qv=None):
    """the target former of recursive field e (qv: the bound variable of the name's application count)"""
    return KTG(NAME(BD(BK(j, e, r), NY(j, e, r, v)), qv or NAPV[v]))


def CODIH(j, e, r, v="n'", qv=None):
    b, ny = BK(j, e, r), NY(j, e, r, v)
    tg = TG(j, e, r, v, qv)
    hd = "<. (/) , ( ( ( ( %s +o %s ) +o %s ) +o %s ) +o %s ) >." % (ny, r, Fs(j), j, MOFF(tg))
    fld = "<. (/) , ( ( %s +o %s ) +o %s ) >." % (ny, r, SB(Fs(j), "suc %s" % e))
    return "<. 3o , <. %s , %s >. >." % (RS(BD(b, ny), Qe(tg), hd), BA(fld, "(/)", ny))


def IH(j, e, r, v="n'", qv=None):
    """the induction hypothesis of recursive field e when r induction hypotheses precede it
    (v: the bound variable of its binder count; m' outside the chain's seqom, n' inside)"""
    return RC(BK(j, e, r), NY(j, e, r, v), CODIH(j, e, r, v, qv))


def IHm(j, e, r):
    return IH(j, e, r, "m'")


def STEPF(j, e, w, v="n'", qv=None):
    return "if ( %s , %s , <. suc ( 1st ` %s ) , %s >. )" % (
        NOREC(j, e), w, w, RC("( 2nd ` %s )" % w, "( 1st ` %s )" % w, PIN(IH(j, e, "( 1st ` %s )" % w, v, qv))))


def MPF(j, v="n'", e="e'", w="w'", qv=None):
    return "( %s e. _om , %s e. _V |-> %s )" % (e, w, STEPF(j, e, w, v, qv))


MPF2 = lambda j: MPF(j, "m'", "f'", "g'")


S0 = "<. (/) , %s >." % B0


IV = ("n'", "e'", "w'")


def SEQF(j, iv=IV):
    return "seqom ( %s , %s )" % (MPF(j, *iv), S0)


def SQF(j, n, iv=IV):
    return "( %s ` %s )" % (SEQF(j, iv), n)


RR = lambda j, n, iv=IV: "( 1st ` %s )" % SQF(j, n, iv)
CHF = lambda j, n, iv=IV: "( 2nd ` %s )" % SQF(j, n, iv)


def NRJ(j, iv=IV):
    return RR(j, Fs(j), iv)


def CHJ(j, iv=IV):
    return CHF(j, Fs(j), iv)


def RESJ(j, iv=IV):
    nr = NRJ(j, iv)
    hd = "<. (/) , ( ( ( %s +o %s ) +o %s ) +o %s ) >." % (Fs(j), j, nr, MOFF(Os(j)))
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(j), USp)
    maj = BA(BA(ICp, "( ( ( %s +o %s ) +o %s ) +o %s )" % (Fs(j), j, NF, nr), Pp), nr, Fs(j))
    return "<. 3o , <. %s , %s >. >." % (RS(LIFT(BD(Lj(j), Fs(j)), nr, "(/)"), Qe(Os(j)), hd), maj)


def MNRk(j, iv=IV):
    return RC(Lj(j), Fs(j), RC(CHJ(j, iv), NRJ(j, iv), RESJ(j, iv)))


_t = tpr(M.MNM(T.V("KK")))
assert trep(_t, "KK", "J") == MNRk("J"), "mnm"
