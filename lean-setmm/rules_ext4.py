# W-types: formation, constructor, recursor, computation.
def J(kind, *args):
    return (kind, list(args))

SO = lambda n: "[[SORT %s]]" % n
T, F = True, False
W = "[[WTY a b]]"

EXTRA4 = [
    dict(name="wform", params=["g", "a", "b", "m", "n"], side="( m e. _om /\\ n e. _om )",
         prem=[(J("TY", "g", "a", SO("m")), T), (J("TY", "g", "b", "[[PI a [[SORT n]]]]"), T)],
         concl=J("TY", "g", W, SO("[[LMAX m n]]"))),
    dict(name="wmk", params=["g", "a", "b", "j", "f", "m", "n"], side="( m e. _om /\\ n e. _om )",
         prem=[(J("TY", "g", "a", SO("m")), T), (J("TY", "g", "b", "[[PI a [[SORT n]]]]"), T),
               (J("TY", "g", "j", "a"), T),
               (J("TY", "g", "f", "[[PI [[APP b j]] [[WK1 %s]]]]" % W), T)],
         concl=J("TY", "g", "[[WMK j f]]", W)),
    dict(name="wrec", params=["g", "a", "b", "c", "h", "w", "m", "n", "k"],
         side="( m e. _om /\\ ( n e. _om /\\ k e. _om ) )",
         prem=[(J("TY", "g", "a", SO("m")), T), (J("TY", "g", "b", "[[PI a [[SORT n]]]]"), T),
               (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % W), T),
               (J("TY", "g", "h", "[[WRTY a b c]]"), T), (J("TY", "g", "w", W), T)],
         concl=J("TY", "g", "[[WREC %s h w]]" % W, "[[APP c w]]")),
    dict(name="wiota", params=["g", "a", "b", "c", "h", "j", "f", "m", "n", "k"],
         side="( m e. _om /\\ ( n e. _om /\\ k e. _om ) )",
         prem=[(J("TY", "g", "a", SO("m")), T), (J("TY", "g", "b", "[[PI a [[SORT n]]]]"), T),
               (J("TY", "g", "c", "[[PI %s [[SORT k]]]]" % W), T),
               (J("TY", "g", "h", "[[WRTY a b c]]"), T), (J("TY", "g", "j", "a"), T),
               (J("TY", "g", "f", "[[PI [[APP b j]] [[WK1 %s]]]]" % W), T)],
         concl=J("EQ", "g", "[[WREC %s h [[WMK j f]]]]" % W,
                 "[[APP [[APP [[APP h j]] f]] [[LAM [[APP b j]] [[WREC [[WK1 %s]] [[WK1 h]] [[APP [[WK1 f]] [[Q]]]]]]]]]]" % W,
                 "[[APP c [[WMK j f]]]]")),
]
