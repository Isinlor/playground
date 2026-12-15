# Acc: formation, introduction, the recursor with a motive depending on the
# element and the accessibility proof, and its computation rule.  The
# relation is the parameter f (r is taken by the environment variable).
def J(kind, *args):
    return (kind, list(args))
SO = lambda n: "[[SORT %s]]" % n
T, F = True, False
MK = "( m e. _om /\\ k e. _om )"
PA = J("TY", "g", "a", SO("m"))
PF = J("TY", "g", "f", "[[RT a]]")
PX = J("TY", "g", "l", "a")
PC = J("TY", "g", "c", "[[AMOT a f k]]")
PH = J("TY", "g", "h", "[[AMIN a f c]]")
LAMR = "[[LAM a [[LAM [[APP [[APP [[WK1 f]] [[Q]]]] [[WK1 l]]]] [[AREC [[WK2 a]] [[WK2 f]] [[WK2 h]] [[V1]]]]]]]]"
EXTRA6 = [
    dict(name="accform", params=["g", "a", "f", "l", "m"], side=None,
         prem=[(PA, F), (PF, F), (PX, F)],
         concl=J("TY", "g", "[[ACC a f l]]", SO("(/)"))),
    dict(name="accintro", params=["g", "a", "f", "l", "h", "m"], side="m e. _om",
         prem=[(PA, T), (PF, T), (PX, T), (J("TY", "g", "h", "[[AHT a f l]]"), T)],
         concl=J("TY", "g", "[[AINTRO l h]]", "[[ACC a f l]]")),
    dict(name="accrec", params=["g", "a", "f", "c", "h", "l", "t", "m", "k"], side=MK,
         prem=[(PA, T), (PF, T), (PC, T), (PH, T), (PX, T), (J("TY", "g", "t", "[[ACC a f l]]"), T)],
         concl=J("TY", "g", "[[AREC a f h l]]", "[[APP [[APP c l]] t]]")),
    dict(name="acciota", params=["g", "a", "f", "c", "h", "l", "e", "m", "k"], side=MK,
         prem=[(PA, T), (PF, T), (PC, T), (PH, T), (PX, T), (J("TY", "g", "e", "[[AHT a f l]]"), T)],
         concl=J("EQ", "g", "[[AREC a f h l]]", "[[APP [[APP [[APP h l]] e]] %s]]" % LAMR,
                 "[[APP [[APP c l]] [[AINTRO l e]]]]")),
]
