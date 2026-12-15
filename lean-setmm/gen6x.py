#!/usr/bin/env python3
"""Evaluation lemmas for the formers of the extension; writes l6x.msrc
(generated lemmas followed by l6xhand.msrc)."""
F = [
    # name, J, macro, slotX, slotY, lsx lemma, value (in r), hyps
    ("leveq", "0", "[[EQ T U]]", "T", "U", "lsxeq", "if ( ( ( LI ` T ) ` r ) = ( ( LI ` U ) ` r ) , 1o , (/) )", ["T", "U"]),
    ("levrfl", "1", "[[RFL T]]", "T", "(/)", "lsxrfl", "(/)", ["T"]),
    ("levnei", "2", "[[NEI T]]", "T", "(/)", "lsxnei", "(/)", ["T"]),
    ("levnerec", "3", "[[NEREC M H]]", "M", "H", "lsxnerec", "(/)", ["M", "H"]),
    ("levqind", "4", "[[QIND M H]]", "M", "H", "lsxqind", "(/)", ["M", "H"]),
    ("levcast", "5", "[[CAST M H]]", "M", "H", "lsxcast", "( ( LI ` M ) ` r )", ["M", "H"]),
    ("levne", "6", "[[NE A]]", "A", "(/)", "lsxne", "if ( ( ( LI ` A ) ` r ) = (/) , (/) , 1o )", ["A"]),
    ("levquot", "7", "[[QUOT A C]]", "A", "C", "lsxquot", "( ( ( LI ` A ) ` r ) LQt ( ( LI ` C ) ` r ) )", ["A", "C"]),
    ("levqmk0", "8", "[[QMK A C T]]", "A", "[[EXT C T]]", "lsxqmk", "( ( ( LI ` A ) ` r ) LQm ( ( LI ` [[EXT C T]] ) ` r ) )", ["A", "C", "T"]),
    ("levwty", "; 1 0", "[[WTY A B]]", "A", "B", "lsxwty", "( ( ( LI ` A ) ` r ) LWt ( ( LI ` B ) ` r ) )", ["A", "B"]),
    ("levwmk", "; 1 1", "[[WMK A B]]", "A", "B", "lsxwmk", "( ( ( LI ` A ) ` r ) LWm ( ( LI ` B ) ` r ) )", ["A", "B"]),
    ("levwrec0", "; 1 2", "[[WREC T M W]]", "T", "[[EXT M W]]", "lsxwrec", "( ( ( LI ` T ) ` r ) LWr ( ( LI ` [[EXT M W]] ) ` r ) )", ["T", "M", "W"]),
    ("levsig", "; 1 3", "[[SIG A B]]", "A", "B", "lsxsig", "LamL x e. ( ( LI ` A ) ` r ) ( ( ( LI ` B ) ` r ) \" { x } )", ["A", "B"]),
    ("levsmk", "; 1 4", "[[SMK A B]]", "A", "B", "lsxsmk", "<. ( ( LI ` A ) ` r ) , ( ( LI ` B ) ` r ) >.", ["A", "B"]),
    ("levsrec", "; 1 5", "[[SREC A B]]", "A", "B", "lsxsrec", "( ( ( ( LI ` A ) ` r ) \" { ( 1st ` ( ( LI ` B ) ` r ) ) } ) \" { ( 2nd ` ( ( LI ` B ) ` r ) ) } )", ["A", "B"]),
    ("levsum", "; 1 6", "[[SUM A B]]", "A", "B", "lsxsum", "( ( { (/) } X. ( ( LI ` A ) ` r ) ) u. ( { 1o } X. ( ( LI ` B ) ` r ) ) )", ["A", "B"]),
    ("levinl", "; 1 7", "[[INL A]]", "A", "(/)", "lsxinl", "<. (/) , ( ( LI ` A ) ` r ) >.", ["A"]),
    ("levinr", "; 1 8", "[[INR A]]", "A", "(/)", "lsxinr", "<. 1o , ( ( LI ` A ) ` r ) >.", ["A"]),
    ("levscase0", "; 1 9", "[[SCASE A E T]]", "A", "[[EXT E T]]", "lsxscase", "if ( ( 1st ` ( 2nd ` ( ( LI ` [[EXT E T]] ) ` r ) ) ) = (/) , ( ( ( LI ` A ) ` r ) \" { ( 2nd ` ( 2nd ` ( ( LI ` [[EXT E T]] ) ` r ) ) ) } ) , ( ( 1st ` ( ( LI ` [[EXT E T]] ) ` r ) ) \" { ( 2nd ` ( 2nd ` ( ( LI ` [[EXT E T]] ) ` r ) ) ) } ) )", ["A", "E", "T"]),
    ("levulift", "; 2 0", "[[ULIFT A]]", "A", "(/)", "lsxulift", "( ( LI ` A ) ` r )", ["A"]),
    ("levup", "; 2 1", "[[UP A]]", "A", "(/)", "lsxup", "( ( LI ` A ) ` r )", ["A"]),
    ("levurec", "; 2 2", "[[UREC A B]]", "A", "B", "lsxurec", "( ( ( LI ` A ) ` r ) \" { ( ( LI ` B ) ` r ) } )", ["A", "B"]),
    ("levemp", "; 2 3", "[[EMP]]", "(/)", "(/)", "lsxemp", "(/)", []),
    ("levemprec", "; 2 4", "[[EREC A B]]", "A", "B", "lsxerec", "(/)", ["A", "B"]),
    ("levacc0", "; 2 5", "[[ACC A B X]]", "A", "[[EXT B X]]", "lsxacc", "if ( ( 2nd ` ( ( LI ` [[EXT B X]] ) ` r ) ) e. ( ( ( LI ` A ) ` r ) LAc ( 1st ` ( ( LI ` [[EXT B X]] ) ` r ) ) ) , 1o , (/) )", ["A", "B", "X"]),
    ("levaintro", "; 2 6", "[[AINTRO A B]]", "A", "B", "lsxaintro", "(/)", ["A", "B"]),
    ("levarec0", "; 2 7", "[[AREC A B H X]]", "A", "[[EXT B [[EXT H X]]]]", "lsxarec", "( ( ( ( LI ` A ) ` r ) LAr <. ( 1st ` ( ( LI ` [[EXT B [[EXT H X]]]] ) ` r ) ) , ( 1st ` ( 2nd ` ( ( LI ` [[EXT B [[EXT H X]]]] ) ` r ) ) ) >. ) ` ( 2nd ` ( 2nd ` ( ( LI ` [[EXT B [[EXT H X]]]] ) ` r ) ) ) )", ["A", "B", "H", "X"]),
    ("leviff", "; 2 8", "[[IFF A B]]", "A", "B", "lsxiff", "if ( ( ( LI ` A ) ` r ) = ( ( LI ` B ) ` r ) , 1o , (/) )", ["A", "B"]),
    ("leviffi", "; 2 9", "[[IFFI A B]]", "A", "B", "lsxiffi", "(/)", ["A", "B"]),
    ("leviffrec", "; 3 0", "[[IFFREC A B]]", "A", "B", "lsxiffrec", "( ( ( ( LI ` A ) ` r ) \" { (/) } ) \" { (/) } )", ["A", "B"]),
    ("levqlift", "9", "[[QLIFT M H]]", "M", "H", "lsxqlift", "U_ y e. if ( ( ( LI ` H ) ` r ) = (/) , { (/) } , ( ( LI ` H ) ` r ) ) ( ( ( LI ` M ) ` r ) \" { y } )", ["M", "H"]),
]

def sub_r(s, R):
    return " ".join(R if t == "r" else t for t in s.split())

out = []
for name, J, mac, X, Y, lsx, val, hyps in F:
    L = ["@thm " + name, "@desc Value of a former of the extension at an environment."]
    hl = {}
    for k, h in enumerate(hyps):
        L.append("@hyp %s.%d |- %s e. _V" % (name, k + 1, h))
        hl[h] = "%s.%d" % (name, k + 1)
    if J.startswith(";"):
        d = J.split()[-1]
        T = J.split()[1]
        L += ["t0b %snn0 :: |- %s e. NN0" % (T, T), "t0c %snn0 :: |- %s e. NN0" % (d, d),
              "t0a deccl t0b t0c :: |- %s e. NN0" % J, "t0 elexi t0a :: |- %s e. _V" % J]
    else:
        cn = "ax-1cn" if J == "1" else "%scn" % J
        L += ["t0a %s :: |- %s e. CC" % (cn, J), "t0 elexi t0a :: |- %s e. _V" % J]
    def sx(slot, tag):
        if slot == "(/)":
            L.append("%s 0ex :: |- (/) e. _V" % tag)
            return tag
        if slot.startswith("[["):
            L.append("%s opex :: |- %s e. _V" % (tag, slot))
            return tag
        return hl[slot]
    hx = sx(X, "tx")
    hy = sx(Y, "ty")
    node = mac
    L += ["s1 lixt t0 %s %s :: |- ( LI ` %s ) = ( <. %s , ( LI ` %s ) >. LSx ( LI ` %s ) )" % (hx, hy, node, J, X, Y),
          "s2 fveq1i s1 :: |- ( ( LI ` %s ) ` r ) = ( ( <. %s , ( LI ` %s ) >. LSx ( LI ` %s ) ) ` r )" % (node, J, X, Y),
          "s3 fvex :: |- ( LI ` %s ) e. _V" % X,
          "s4 fvex :: |- ( LI ` %s ) e. _V" % Y,
          "s5 %s s3 s4 :: |- ( r e. LW -> ( ( <. %s , ( LI ` %s ) >. LSx ( LI ` %s ) ) ` r ) = %s )" % (lsx, J, X, Y, val),
          "s6 eqtrid s2 s5 :: |- ( r e. LW -> ( ( LI ` %s ) ` r ) = %s )" % (node, val),
          "s7 !cong :: |- ( r = R -> ( ( ( LI ` %s ) ` r ) = %s <-> ( ( LI ` %s ) ` R ) = %s ) )" % (node, val, node, sub_r(val, "R")),
          "s8 vtoclga s7 s6 :: |- ( R e. LW -> ( ( LI ` %s ) ` R ) = %s )" % (node, sub_r(val, "R")),
          "@end", ""]
    out.append("\n".join(L))
out.append("""@thm levqmk
@desc Value of the quotient map former at an environment.
@hyp levqmk.1 |- A e. _V
@hyp levqmk.2 |- C e. _V
@hyp levqmk.3 |- T e. _V
1 levqmk0 levqmk.1 levqmk.2 levqmk.3 :: |- ( R e. LW -> [[EV [[QMK A C T]] R]] = ( [[EV A R]] LQm [[EV [[EXT C T]] R]] ) )
2 levext levqmk.2 levqmk.3 :: |- ( R e. LW -> [[EV [[EXT C T]] R]] = <. [[EV C R]] , [[EV T R]] >. )
3 oveq2d 2 :: |- ( R e. LW -> ( [[EV A R]] LQm [[EV [[EXT C T]] R]] ) = ( [[EV A R]] LQm <. [[EV C R]] , [[EV T R]] >. ) )
4 eqtrd 1 3 :: |- ( R e. LW -> [[EV [[QMK A C T]] R]] = ( [[EV A R]] LQm <. [[EV C R]] , [[EV T R]] >. ) )
@end
""")
out.append("""@thm levwrec
@desc Value of the W-type recursor former at an environment.
@hyp levwrec.1 |- T e. _V
@hyp levwrec.2 |- M e. _V
@hyp levwrec.3 |- W e. _V
1 levwrec0 levwrec.1 levwrec.2 levwrec.3 :: |- ( R e. LW -> [[EV [[WREC T M W]] R]] = ( [[EV T R]] LWr [[EV [[EXT M W]] R]] ) )
2 levext levwrec.2 levwrec.3 :: |- ( R e. LW -> [[EV [[EXT M W]] R]] = <. [[EV M R]] , [[EV W R]] >. )
3 oveq2d 2 :: |- ( R e. LW -> ( [[EV T R]] LWr [[EV [[EXT M W]] R]] ) = ( [[EV T R]] LWr <. [[EV M R]] , [[EV W R]] >. ) )
4 eqtrd 1 3 :: |- ( R e. LW -> [[EV [[WREC T M W]] R]] = ( [[EV T R]] LWr <. [[EV M R]] , [[EV W R]] >. ) )
@end
""")
out.append(open("l6xhand.msrc").read())
open("l6x.msrc", "w").write("\n".join(out))
