#!/usr/bin/env python3
"""Terms of the recursor with induction hypotheses ( df-krtr ) as printed
with the declaration ` D ` and primed bound variables, for the generators
of the recursor's value in Step 4b (k27*).  The pieces are composed here
and checked against the template of k23tpl.py."""
import k12tpl as T
import k23tpl as TR
from k13b import trep
from k16a import BD, DM, LIFT, INSL, RC, RS
from k16b import Pp, Qq, Mm, CSs, Cs, Fs, Ks, Cp, Lj, USp, Is

REN = [("d", "D"), ("i", "i'"), ("k", "k'"), ("y", "y'"), ("e", "e'"), ("w", "w'"), ("n", "n'")]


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
NS = "( _om \\ { %s } )" % Is


def DML(j, e):
    """the domain of field e of constructor j among the minor premise's binders"""
    return DM(Lj(j), e)


def NOREC(j, e):
    """field e of constructor j does not mention the type former"""
    return "( ( KNm ` %s ) ` %s ) = 1o" % (DML(j, e), NS)


def BK(j, e, r):
    return LIFT(DML(j, e), "( %s +o %s )" % (SB(Fs(j), e), r), "(/)")


def NY(j, e, r, v="n'"):
    return NPI(BK(j, e, r), v)


def CODIH(j, e, r, v="n'"):
    b, ny = BK(j, e, r), NY(j, e, r, v)
    hd = "<. (/) , ( ( ( %s +o %s ) +o %s ) +o %s ) >." % (ny, r, Fs(j), j)
    fld = "<. (/) , ( ( %s +o %s ) +o %s ) >." % (ny, r, SB(Fs(j), "suc %s" % e))
    return "<. 3o , <. %s , %s >. >." % (RS(BD(b, ny), Qq, hd), BA(fld, "(/)", ny))


def IH(j, e, r, v="n'"):
    """the induction hypothesis of recursive field e when r induction hypotheses precede it
    (v: the bound variable of its binder count; m' outside the chain's seqom, n' inside)"""
    return RC(BK(j, e, r), NY(j, e, r, v), CODIH(j, e, r, v))


def IHm(j, e, r):
    return IH(j, e, r, "m'")


def STEPF(j, e, w, v="n'"):
    return "if ( %s , %s , <. suc ( 1st ` %s ) , %s >. )" % (
        NOREC(j, e), w, w, RC("( 2nd ` %s )" % w, "( 1st ` %s )" % w, PIN(IH(j, e, "( 1st ` %s )" % w, v))))


def MPF(j, v="n'", e="e'", w="w'"):
    return "( %s e. _om , %s e. _V |-> %s )" % (e, w, STEPF(j, e, w, v))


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
    hd = "<. (/) , ( ( %s +o %s ) +o %s ) >." % (Fs(j), j, nr)
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(j), USp)
    maj = BA(BA(ICp, "suc ( ( %s +o %s ) +o %s )" % (Fs(j), j, nr), Pp), nr, Fs(j))
    return "<. 3o , <. %s , %s >. >." % (RS(LIFT(BD(Lj(j), Fs(j)), nr, "(/)"), Qq, hd), maj)


def MNRk(j, iv=IV):
    return RC(Lj(j), Fs(j), RC(CHJ(j, iv), NRJ(j, iv), RESJ(j, iv)))


_t = tpr(TR.MNR(T.V("KK")))
assert trep(_t, "KK", "J") == MNRk("J"), "mnr"
