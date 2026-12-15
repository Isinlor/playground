# False, PSigma, PSum, ULift: formation, introduction, recursors with
# dependent motives, computation rules.
def J(kind, *args):
    return (kind, list(args))

SO = lambda n: "[[SORT %s]]" % n
T, F = True, False
MN = "( m e. _om /\\ n e. _om )"
MNK = "( m e. _om /\\ ( n e. _om /\\ k e. _om ) )"
SG = "[[SIG a b]]"
SM = "[[SUM a b]]"
SIGH = "[[PI a [[PI [[APP [[WK1 b]] [[Q]]]] [[APP [[WK2 c]] [[SMK [[V1]] [[Q]]]]]]]]]]"
HL = "[[PI a [[APP [[WK1 c]] [[INL [[Q]]]]]]]]"
HR = "[[PI b [[APP [[WK1 c]] [[INR [[Q]]]]]]]]"
HU = "[[PI a [[APP [[WK1 c]] [[UP [[Q]]]]]]]]"
TA = lambda t: J("TY", "g", t, SO("m"))
TB = lambda: J("TY", "g", "b", "[[PI a [[SORT n]]]]")

EXTRA5 = [
    dict(name="empform", params=["g"], side=None, prem=[(J("CTX", "g"), F)],
         concl=J("TY", "g", "[[EMP]]", SO("(/)"))),
    dict(name="emprec", params=["g", "c", "t", "k"], side=None,
         prem=[(J("TY", "g", "c", "[[PI [[EMP]] [[SORT k]]]]"), F), (J("TY", "g", "t", "[[EMP]]"), T)],
         concl=J("TY", "g", "[[EREC c t]]", "[[APP c t]]")),
    dict(name="sigform", params=["g", "a", "b", "m", "n"], side=MN,
         prem=[(TA("a"), T), (TB(), T)], concl=J("TY", "g", SG, SO("[[LMAX m n]]"))),
    dict(name="sigmk", params=["g", "a", "b", "j", "e", "m", "n"], side=MN,
         prem=[(TA("a"), F), (TB(), F), (J("TY", "g", "j", "a"), T), (J("TY", "g", "e", "[[APP b j]]"), T)],
         concl=J("TY", "g", "[[SMK j e]]", SG)),
    dict(name="sigrec", params=["g", "a", "b", "c", "h", "t", "m", "n", "k"], side=MNK,
         prem=[(TA("a"), T), (TB(), T), (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % SG), F),
               (J("TY", "g", "h", SIGH), T), (J("TY", "g", "t", SG), T)],
         concl=J("TY", "g", "[[SREC h t]]", "[[APP c t]]")),
    dict(name="sigiota", params=["g", "a", "b", "c", "h", "j", "e", "m", "n", "k"], side=MNK,
         prem=[(TA("a"), T), (TB(), T), (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % SG), F),
               (J("TY", "g", "h", SIGH), T), (J("TY", "g", "j", "a"), T), (J("TY", "g", "e", "[[APP b j]]"), T)],
         concl=J("EQ", "g", "[[SREC h [[SMK j e]]]]", "[[APP [[APP h j]] e]]", "[[APP c [[SMK j e]]]]")),
    dict(name="sumform", params=["g", "a", "b", "m", "n"], side=MN,
         prem=[(TA("a"), T), (J("TY", "g", "b", SO("n")), T)], concl=J("TY", "g", SM, SO("[[LMAX m n]]"))),
    dict(name="suminl", params=["g", "a", "b", "j", "m", "n"], side=MN,
         prem=[(TA("a"), F), (J("TY", "g", "b", SO("n")), F), (J("TY", "g", "j", "a"), T)],
         concl=J("TY", "g", "[[INL j]]", SM)),
    dict(name="suminr", params=["g", "a", "b", "j", "m", "n"], side=MN,
         prem=[(TA("a"), F), (J("TY", "g", "b", SO("n")), F), (J("TY", "g", "j", "b"), T)],
         concl=J("TY", "g", "[[INR j]]", SM)),
    dict(name="sumrec", params=["g", "a", "b", "c", "h", "e", "t", "m", "n", "k"], side=MNK,
         prem=[(TA("a"), T), (J("TY", "g", "b", SO("n")), T), (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % SM), F),
               (J("TY", "g", "h", HL), T), (J("TY", "g", "e", HR), T), (J("TY", "g", "t", SM), T)],
         concl=J("TY", "g", "[[SCASE h e t]]", "[[APP c t]]")),
    dict(name="sumiotal", params=["g", "a", "b", "c", "h", "e", "j", "m", "n", "k"], side=MNK,
         prem=[(TA("a"), T), (J("TY", "g", "b", SO("n")), F), (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % SM), F),
               (J("TY", "g", "h", HL), T), (J("TY", "g", "e", HR), F), (J("TY", "g", "j", "a"), T)],
         concl=J("EQ", "g", "[[SCASE h e [[INL j]]]]", "[[APP h j]]", "[[APP c [[INL j]]]]")),
    dict(name="sumiotar", params=["g", "a", "b", "c", "h", "e", "j", "m", "n", "k"], side=MNK,
         prem=[(TA("a"), F), (J("TY", "g", "b", SO("n")), T), (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % SM), F),
               (J("TY", "g", "h", HL), F), (J("TY", "g", "e", HR), T), (J("TY", "g", "j", "b"), T)],
         concl=J("EQ", "g", "[[SCASE h e [[INR j]]]]", "[[APP e j]]", "[[APP c [[INR j]]]]")),
    dict(name="ulform", params=["g", "a", "m", "l"], side="( m e. _om /\\ l e. _om )",
         prem=[(TA("a"), T)], concl=J("TY", "g", "[[ULIFT a]]", SO("[[LMAX m l]]"))),
    dict(name="ulup", params=["g", "a", "j", "m"], side=None,
         prem=[(TA("a"), F), (J("TY", "g", "j", "a"), T)], concl=J("TY", "g", "[[UP j]]", "[[ULIFT a]]")),
    dict(name="ulrec", params=["g", "a", "c", "h", "t", "m", "k"], side="( m e. _om /\\ k e. _om )",
         prem=[(TA("a"), T), (J("TY", "g", "c", "[[PI [[ULIFT a]] [[SORT k]]]]"), F),
               (J("TY", "g", "h", HU), T), (J("TY", "g", "t", "[[ULIFT a]]"), T)],
         concl=J("TY", "g", "[[UREC h t]]", "[[APP c t]]")),
    dict(name="uliota", params=["g", "a", "c", "h", "j", "m", "k"], side="( m e. _om /\\ k e. _om )",
         prem=[(TA("a"), T), (J("TY", "g", "c", "[[PI [[ULIFT a]] [[SORT k]]]]"), F),
               (J("TY", "g", "h", HU), T), (J("TY", "g", "j", "a"), T)],
         concl=J("EQ", "g", "[[UREC h [[UP j]]]]", "[[APP h j]]", "[[APP c [[UP j]]]]")),
]
