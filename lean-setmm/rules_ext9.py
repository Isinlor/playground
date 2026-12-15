# Iff: a structure in Prop with two Prop fields, so Lean allows its recursor
# to eliminate into any sort.  Formation, Iff.intro, Iff.rec with a motive
# depending on the proof, and the computation rule.
def J(kind, *args):
    return (kind, list(args))
T, F = True, False
S0 = "[[SORT (/)]]"
PA = J("TY", "g", "a", S0)
PB = J("TY", "g", "b", S0)
PC = J("TY", "g", "c", "[[PI [[IFF a b]] [[SORT k]]]]")
PH = J("TY", "g", "h", "[[IMIN a b c]]")
EXTRA9 = [
    dict(name="iffform", params=["g", "a", "b"], side=None,
         prem=[(PA, F), (PB, F)], concl=J("TY", "g", "[[IFF a b]]", S0)),
    dict(name="iffintro", params=["g", "a", "b", "m", "u"], side=None,
         prem=[(PA, T), (PB, T), (J("TY", "g", "m", "[[FUN a b]]"), T), (J("TY", "g", "u", "[[FUN b a]]"), T)],
         concl=J("TY", "g", "[[IFFI m u]]", "[[IFF a b]]")),
    dict(name="iffrec", params=["g", "a", "b", "c", "h", "t", "k"], side=None,
         prem=[(PA, T), (PB, T), (PC, F), (PH, T), (J("TY", "g", "t", "[[IFF a b]]"), T)],
         concl=J("TY", "g", "[[IFFREC h t]]", "[[APP c t]]")),
    dict(name="iffiota", params=["g", "a", "b", "c", "h", "m", "u", "k"], side=None,
         prem=[(PA, T), (PB, T), (PC, F), (PH, T), (J("TY", "g", "m", "[[FUN a b]]"), T),
               (J("TY", "g", "u", "[[FUN b a]]"), T)],
         concl=J("EQ", "g", "[[IFFREC h [[IFFI m u]]]]", "[[APP [[APP h m]] u]]", "[[APP c [[IFFI m u]]]]")),
]
