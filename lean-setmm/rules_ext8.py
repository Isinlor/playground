# Dependent eliminators: Eq.rec with a motive depending on the endpoint and
# the proof (as the term cast m h), with its computation rule on Eq.refl,
# and Nonempty.rec with a motive depending on the proof.
def J(kind, *args):
    return (kind, list(args))
T, F = True, False
EMOT = "[[PI a [[PI [[EQ [[WK1 t]] [[Q]]]] [[SORT k]]]]]]"
MREFL = "[[APP [[APP c t]] [[RFL t]]]]"
EXTRA8 = [
    dict(name="eqdrec", params=["g", "a", "t", "c", "m", "u", "h", "n", "k"], side=None,
         prem=[(J("TY", "g", "a", "[[SORT n]]"), F), (J("TY", "g", "t", "a"), F), (J("TY", "g", "c", EMOT), F),
               (J("TY", "g", "m", MREFL), T), (J("TY", "g", "u", "a"), F), (J("TY", "g", "h", "[[EQ t u]]"), T)],
         concl=J("TY", "g", "[[CAST m h]]", "[[APP [[APP c u]] h]]")),
    dict(name="eqdiota", params=["g", "a", "t", "c", "m", "n", "k"], side=None,
         prem=[(J("TY", "g", "a", "[[SORT n]]"), F), (J("TY", "g", "t", "a"), F), (J("TY", "g", "c", EMOT), F),
               (J("TY", "g", "m", MREFL), T)],
         concl=J("EQ", "g", "[[CAST m [[RFL t]]]]", "m", MREFL)),
    dict(name="nedrec", params=["g", "a", "c", "f", "h", "n"], side="n e. _om",
         prem=[(J("TY", "g", "a", "[[SORT n]]"), T), (J("TY", "g", "c", "[[PI [[NE a]] [[SORT (/)]]]]"), T),
               (J("TY", "g", "f", "[[PI a [[APP [[WK1 c]] [[NEI [[Q]]]]]]]]"), T), (J("TY", "g", "h", "[[NE a]]"), T)],
         concl=J("TY", "g", "[[NEREC f h]]", "[[APP c h]]")),
]
