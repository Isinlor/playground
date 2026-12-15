#!/usr/bin/env python3
"""Generate l5.src: Layer 2 infrastructure (rank recursion, LW, combinators,
the interpretation function LI and its clause theorems)."""

TAGS = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '; 1 0', 'CC']
A1 = "( h ` ( 1st ` ( 2nd ` x ) ) )"
A2 = "( h ` ( 2nd ` ( 2nd ` x ) ) )"
C = [
    "{ (/) }",
    "( %s LScons %s )" % (A1, A2),
    "LSid",
    "LSwk",
    "( %s LSext %s )" % (A1, A2),
    "LSq",
    "( %s LScomp %s )" % (A1, A2),
    "( LSsort ` ( 2nd ` x ) )",
    "( %s LSpi %s )" % (A1, A2),
    "( %s LSlam %s )" % (A1, A2),
    "( %s LSapp %s )" % (A1, A2),
    "( <. ( 1st ` ( 2nd ` x ) ) , ( h ` ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) ) >. LSx ( h ` ( 2nd ` ( 2nd ` ( 2nd ` x ) ) ) ) )",
]
R = [None] * 12
R[11] = C[11]
for j in range(10, -1, -1):
    R[j] = "if ( ( 1st ` x ) = %s , %s , %s )" % (TAGS[j], C[j], R[j + 1])
BIG = R[0]

def tagex(k):
    """steps proving |- K e. _V ; returns (lines, label)"""
    K = TAGS[k]
    if k == 11:
        return ["tx cnex :: |- CC e. _V"]
    if k == 10:
        return ["tx0 10re :: |- %s e. RR" % K, "tx elexi tx0 :: |- %s e. _V" % K]
    cn = "ax-1cn" if K == "1" else "%scn" % K
    return ["tx0 %s :: |- %s e. CC" % (cn, K), "tx elexi tx0 :: |- %s e. _V" % K]

def ne_steps(k, j):
    """|- K =/= J, label nej"""
    K, J = TAGS[k], TAGS[j]
    if k == 11:
        if j == 10:
            cn = ["ne%dr 10re :: |- %s e. RR" % (j, J), "ne%da recni ne%dr :: |- %s e. CC" % (j, j, J)]
        else:
            lab = "ax-1cn" if J == "1" else "%scn" % J
            cn = ["ne%da %s :: |- %s e. CC" % (j, lab, J)]
        return cn + [
            "ne%db elneq :: |- ( %s e. CC -> %s =/= CC )" % (j, J, J),
            "ne%dd ax-mp ne%da ne%db :: |- %s =/= CC" % (j, j, j, J),
            "ne%d necomi ne%dd :: |- CC =/= %s" % (j, j, J)]
    kre = "10re" if k == 10 else "%sre" % K
    jre = "%sre" % J
    if j == 0:
        lt = "10pos" if k == 10 else ("0lt1" if K == "1" else "%spos" % K)
    else:
        lt = "%slt10" % J if k == 10 else "%slt%s" % (J, K)
    return [
        "ne%da %s :: |- %s e. RR" % (j, jre, J),
        "ne%db %s :: |- %s e. RR" % (j, kre, K),
        "ne%dc %s :: |- %s < %s" % (j, lt, J, K),
        "ne%dd ltneii ne%da ne%dc :: |- %s =/= %s" % (j, j, j, J, K),
        "ne%d necomi ne%dd :: |- %s =/= %s" % (j, j, K, J),
    ]

H = "( LI |` Pred ( LRk , _V , x ) )"

def clause(name, k, kind, op=None, desc=""):
    """kind: 'bin' (args A B), 'una' (arg A), 'nul' (arg (/))"""
    K = TAGS[k]
    if kind == 'bin':
        N = "<. %s , <. A , B >. >." % K
    elif kind == 'una':
        N = "<. %s , A >." % K
    else:
        N = "<. %s , (/) >." % K
    L = ["@thm %s" % name, "@desc %s" % desc]
    if kind == 'bin':
        L += ["@hyp %s.1 |- A e. _V" % name, "@hyp %s.2 |- B e. _V" % name]
    elif kind == 'una':
        L += ["@hyp %s.1 |- A e. _V" % name]
    L += ["s1 lgval :: |- ( x LG h ) = %s" % BIG]
    L += tagex(k)
    if kind == 'bin':
        L += ["s3 lnd2 tx %s.1 %s.2 :: |- ( x = %s -> ( ( 1st ` x ) = %s /\\ ( 1st ` ( 2nd ` x ) ) = A /\\ ( 2nd ` ( 2nd ` x ) ) = B ) )" % (name, name, N, K),
              "s4 simp1d s3 :: |- ( x = %s -> ( 1st ` x ) = %s )" % (N, K)]
    elif kind == 'una':
        L += ["s3 lnd1 tx %s.1 :: |- ( x = %s -> ( ( 1st ` x ) = %s /\\ ( 2nd ` x ) = A ) )" % (name, N, K),
              "s4 simpld s3 :: |- ( x = %s -> ( 1st ` x ) = %s )" % (N, K)]
    else:
        L += ["s0 0ex :: |- (/) e. _V",
              "s3 lnd1 tx s0 :: |- ( x = %s -> ( ( 1st ` x ) = %s /\\ ( 2nd ` x ) = (/) ) )" % (N, K),
              "s4 simpld s3 :: |- ( x = %s -> ( 1st ` x ) = %s )" % (N, K)]
    # strips
    last = None
    for j in range(k):
        L += ne_steps(k, j)
        L += ["ls%d lstrip :: |- ( ( ( 1st ` x ) = %s /\\ %s =/= %s ) -> %s = %s )" % (j, K, K, TAGS[j], R[j], R[j + 1]),
              "st%d sylancl s4 ne%d ls%d :: |- ( x = %s -> %s = %s )" % (j, j, j, N, R[j], R[j + 1])]
        if last is None:
            last = "st%d" % j
        else:
            L += ["ch%d eqtrd %s st%d :: |- ( x = %s -> %s = %s )" % (j, last, j, N, R[0], R[j + 1])]
            last = "ch%d" % j
    if k < 11:
        L += ["it iftrue :: |- ( ( 1st ` x ) = %s -> %s = %s )" % (K, R[k], C[k]),
              "it2 syl s4 it :: |- ( x = %s -> %s = %s )" % (N, R[k], C[k])]
        if last is None:
            last = "it2"
        else:
            L += ["ch eqtrd %s it2 :: |- ( x = %s -> %s = %s )" % (last, N, R[0], C[k])]
            last = "ch"
    # rewrite clause
    if kind == 'bin':
        T = "( ( h ` A ) %s ( h ` B ) )" % op
        TH = "( ( %s ` A ) %s ( %s ` B ) )" % (H, op, H)
        TL = "( ( LI ` A ) %s ( LI ` B ) )" % op
        L += ["a1 simp2d s3 :: |- ( x = %s -> ( 1st ` ( 2nd ` x ) ) = A )" % N,
              "a2 simp3d s3 :: |- ( x = %s -> ( 2nd ` ( 2nd ` x ) ) = B )" % N,
              "f1 fveq2d a1 :: |- ( x = %s -> %s = ( h ` A ) )" % (N, A1),
              "f2 fveq2d a2 :: |- ( x = %s -> %s = ( h ` B ) )" % (N, A2),
              "o oveq12d f1 f2 :: |- ( x = %s -> %s = %s )" % (N, C[k], T),
              "w eqtrd %s o :: |- ( x = %s -> %s = %s )" % (last, N, R[0], T)]
        last = "w"
    elif kind == 'una':
        T = "( LSsort ` A )"
        TH = TL = T
        L += ["a1 simprd s3 :: |- ( x = %s -> ( 2nd ` x ) = A )" % N,
              "o fveq2d a1 :: |- ( x = %s -> %s = %s )" % (N, C[k], T),
              "w eqtrd %s o :: |- ( x = %s -> %s = %s )" % (last, N, R[0], T)]
        last = "w"
    else:
        T = TH = TL = C[k]
    L += ["w2 eqtrid s1 %s :: |- ( x = %s -> ( x LG h ) = %s )" % (last, N, T)]
    # h-elimination
    L += ["g1 oveq2 :: |- ( h = %s -> ( x LG h ) = ( x LG %s ) )" % (H, H),
          "g5 adantl w2 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG h ) = %s )" % (H, N, T),
          "g6 adantr g1 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG h ) = ( x LG %s ) )" % (H, N, H),
          "g8 eqtr3d g6 g5 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG %s ) = %s )" % (H, N, H, T)]
    gl = "g8"
    if kind == 'bin':
        L += ["g2 fveq1 :: |- ( h = %s -> ( h ` A ) = ( %s ` A ) )" % (H, H),
              "g3 fveq1 :: |- ( h = %s -> ( h ` B ) = ( %s ` B ) )" % (H, H),
              "g4 oveq12d g2 g3 :: |- ( h = %s -> %s = %s )" % (H, T, TH),
              "g7 adantr g4 :: |- ( ( h = %s /\\ x = %s ) -> %s = %s )" % (H, N, T, TH),
              "g9 eqtrd g8 g7 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG %s ) = %s )" % (H, N, H, TH)]
        gl = "g9"
    L += ["g10 ex %s :: |- ( h = %s -> ( x = %s -> ( x LG %s ) = %s ) )" % (gl, H, N, H, TH),
          "g11 lihex :: |- %s e. _V" % H,
          "g12 vtocle g11 g10 :: |- ( x = %s -> ( x LG %s ) = %s )" % (N, H, TH),
          "k1 lifrr :: |- ( LI ` x ) = ( x LG %s )" % H,
          "k2 eqtrid k1 g12 :: |- ( x = %s -> ( LI ` x ) = %s )" % (N, TH)]
    kl = "k2"
    if kind == 'bin':
        L += ["p1 lipred tx %s.1 %s.2 :: |- ( x = %s -> ( A e. Pred ( LRk , _V , x ) /\\ B e. Pred ( LRk , _V , x ) ) )" % (name, name, N),
              "p2 simpld p1 :: |- ( x = %s -> A e. Pred ( LRk , _V , x ) )" % N,
              "p3 simprd p1 :: |- ( x = %s -> B e. Pred ( LRk , _V , x ) )" % N,
              "p4 fvres :: |- ( A e. Pred ( LRk , _V , x ) -> ( %s ` A ) = ( LI ` A ) )" % H,
              "p5 syl p2 p4 :: |- ( x = %s -> ( %s ` A ) = ( LI ` A ) )" % (N, H),
              "p6 fvres :: |- ( B e. Pred ( LRk , _V , x ) -> ( %s ` B ) = ( LI ` B ) )" % H,
              "p7 syl p3 p6 :: |- ( x = %s -> ( %s ` B ) = ( LI ` B ) )" % (N, H),
              "p8 oveq12d p5 p7 :: |- ( x = %s -> %s = %s )" % (N, TH, TL),
              "p9 eqtrd k2 p8 :: |- ( x = %s -> ( LI ` x ) = %s )" % (N, TL)]
        kl = "p9"
    L += ["q1 fveq2 :: |- ( x = %s -> ( LI ` x ) = ( LI ` %s ) )" % (N, N),
          "q2 eqtr3d q1 %s :: |- ( x = %s -> ( LI ` %s ) = %s )" % (kl, N, N, TL),
          "q3 opex :: |- %s e. _V" % N,
          "q4 vtocle q3 q2 :: |- ( LI ` %s ) = %s" % (N, TL),
          "@end", ""]
    return "\n".join(L)


def clause_xt():
    """Clause for the extension node <. CC , <. J , <. A , B >. >. >."""
    name = "lixt"
    k = 11
    K = "CC"
    N = "<. CC , <. J , <. A , B >. >. >."
    L = ["@thm %s" % name, "@desc Interpretation of a node of the extension: Eq, Nonempty, Quot and their formers.",
         "@hyp lixt.1 |- J e. _V", "@hyp lixt.2 |- A e. _V", "@hyp lixt.3 |- B e. _V"]
    L += ["s1 lgval :: |- ( x LG h ) = %s" % BIG]
    L += tagex(k)
    L += ["s3 lnd3 tx lixt.1 lixt.2 lixt.3 :: |- ( x = %s -> ( ( 1st ` x ) = CC /\\ ( 1st ` ( 2nd ` x ) ) = J /\\ ( ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) = A /\\ ( 2nd ` ( 2nd ` ( 2nd ` x ) ) ) = B ) ) )" % N,
          "s4 simp1d s3 :: |- ( x = %s -> ( 1st ` x ) = CC )" % N]
    last = None
    for j in range(k):
        L += ne_steps(k, j)
        L += ["ls%d lstrip :: |- ( ( ( 1st ` x ) = %s /\\ %s =/= %s ) -> %s = %s )" % (j, K, K, TAGS[j], R[j], R[j + 1]),
              "st%d sylancl s4 ne%d ls%d :: |- ( x = %s -> %s = %s )" % (j, j, j, N, R[j], R[j + 1])]
        if last is None:
            last = "st%d" % j
        else:
            L += ["ch%d eqtrd %s st%d :: |- ( x = %s -> %s = %s )" % (j, last, j, N, R[0], R[j + 1])]
            last = "ch%d" % j
    T = "( <. J , ( h ` A ) >. LSx ( h ` B ) )"
    TH = "( <. J , ( %s ` A ) >. LSx ( %s ` B ) )" % (H, H)
    TL = "( <. J , ( LI ` A ) >. LSx ( LI ` B ) )"
    L += ["a0 simp2d s3 :: |- ( x = %s -> ( 1st ` ( 2nd ` x ) ) = J )" % N,
          "a12 simp3d s3 :: |- ( x = %s -> ( ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) = A /\\ ( 2nd ` ( 2nd ` ( 2nd ` x ) ) ) = B ) )" % N,
          "a1 simpld a12 :: |- ( x = %s -> ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) = A )" % N,
          "a2 simprd a12 :: |- ( x = %s -> ( 2nd ` ( 2nd ` ( 2nd ` x ) ) ) = B )" % N,
          "f1 fveq2d a1 :: |- ( x = %s -> ( h ` ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) ) = ( h ` A ) )" % N,
          "f2 fveq2d a2 :: |- ( x = %s -> ( h ` ( 2nd ` ( 2nd ` ( 2nd ` x ) ) ) ) = ( h ` B ) )" % N,
          "f0 opeq12d a0 f1 :: |- ( x = %s -> <. ( 1st ` ( 2nd ` x ) ) , ( h ` ( 1st ` ( 2nd ` ( 2nd ` x ) ) ) ) >. = <. J , ( h ` A ) >. )" % N,
          "o oveq1d? :: |- x = x"]
    L.pop()
    L += ["o oveq12d f0 f2 :: |- ( x = %s -> %s = %s )" % (N, C[11], T),
          "w eqtrd %s o :: |- ( x = %s -> %s = %s )" % (last, N, R[0], T)]
    L += ["w2 eqtrid s1 w :: |- ( x = %s -> ( x LG h ) = %s )" % (N, T)]
    L += ["g1 oveq2 :: |- ( h = %s -> ( x LG h ) = ( x LG %s ) )" % (H, H),
          "g5 adantl w2 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG h ) = %s )" % (H, N, T),
          "g6 adantr g1 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG h ) = ( x LG %s ) )" % (H, N, H),
          "g8 eqtr3d g6 g5 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG %s ) = %s )" % (H, N, H, T),
          "g4 !cong :: |- ( h = %s -> %s = %s )" % (H, T, TH),
          "g7 adantr g4 :: |- ( ( h = %s /\\ x = %s ) -> %s = %s )" % (H, N, T, TH),
          "g9 eqtrd g8 g7 :: |- ( ( h = %s /\\ x = %s ) -> ( x LG %s ) = %s )" % (H, N, H, TH),
          "g10 ex g9 :: |- ( h = %s -> ( x = %s -> ( x LG %s ) = %s ) )" % (H, N, H, TH),
          "g11 lihex :: |- %s e. _V" % H,
          "g12 vtocle g11 g10 :: |- ( x = %s -> ( x LG %s ) = %s )" % (N, H, TH),
          "k1 lifrr :: |- ( LI ` x ) = ( x LG %s )" % H,
          "k2 eqtrid k1 g12 :: |- ( x = %s -> ( LI ` x ) = %s )" % (N, TH),
          "p1 lipred3 tx lixt.1 lixt.2 lixt.3 :: |- ( x = %s -> ( A e. Pred ( LRk , _V , x ) /\\ B e. Pred ( LRk , _V , x ) ) )" % N,
          "p2 simpld p1 :: |- ( x = %s -> A e. Pred ( LRk , _V , x ) )" % N,
          "p3 simprd p1 :: |- ( x = %s -> B e. Pred ( LRk , _V , x ) )" % N,
          "p4 fvres :: |- ( A e. Pred ( LRk , _V , x ) -> ( %s ` A ) = ( LI ` A ) )" % H,
          "p5 syl p2 p4 :: |- ( x = %s -> ( %s ` A ) = ( LI ` A ) )" % (N, H),
          "p6 fvres :: |- ( B e. Pred ( LRk , _V , x ) -> ( %s ` B ) = ( LI ` B ) )" % H,
          "p7 syl p3 p6 :: |- ( x = %s -> ( %s ` B ) = ( LI ` B ) )" % (N, H),
          "p7a opeq2d p5 :: |- ( x = %s -> <. J , ( %s ` A ) >. = <. J , ( LI ` A ) >. )" % (N, H),
          "p8 oveq12d p7a p7 :: |- ( x = %s -> %s = %s )" % (N, TH, TL),
          "p9 eqtrd k2 p8 :: |- ( x = %s -> ( LI ` x ) = %s )" % (N, TL),
          "q1 fveq2 :: |- ( x = %s -> ( LI ` x ) = ( LI ` %s ) )" % (N, N),
          "q2 eqtr3d q1 p9 :: |- ( x = %s -> ( LI ` %s ) = %s )" % (N, N, TL),
          "q3 opex :: |- %s e. _V" % N,
          "q4 vtocle q3 q2 :: |- ( LI ` %s ) = %s" % (N, TL),
          "@end", ""]
    return "\n".join(L)


def main():
    hand = open("l5hand.src").read()
    ex = []
    for nm, df in (("lsidex","df-lsid"),("lswkex","df-lswk"),("lsqex","df-lsq")):
        cst = {"lsidex":"LSid","lswkex":"LSwk","lsqex":"LSq"}[nm]
        body = {"lsidex":"r","lswkex":"( 1st ` r )","lsqex":"( 2nd ` r )"}[nm]
        ex += ["@thm %s" % nm, "@desc The combinator is a set.",
               "1 %s :: |- %s = ( r e. LW |-> %s )" % (df, cst, body),
               "2 lwex :: |- LW e. _V",
               "3 mptex 2 :: |- ( r e. LW |-> %s ) e. _V" % body,
               "4 eqeltri 1 3 :: |- %s e. _V" % cst, "@end", ""]
    sx = {0:"snex",1:"ovex",2:"lsidex",3:"lswkex",4:"ovex",5:"lsqex",6:"ovex",7:"fvex",8:"ovex",9:"ovex",10:"ovex"}
    ex += ["@thm lgbigex", "@desc The recursion step yields a set.",
           "e11 ovex :: |- %s e. _V" % R[11]]
    for j in range(10, -1, -1):
        ex += ["c%d %s :: |- %s e. _V" % (j, sx[j], C[j]),
               "e%d ifex c%d e%d :: |- %s e. _V" % (j, j, j+1, R[j])]
    ex += ["@end", ""]
    import subprocess
    subprocess.run(["python3", "tool/expand2.py", "l5x.msrc", ".l5x.src"], check=True)
    l5x = open(".l5x.src").read()
    subprocess.run(["python3", "tool/expand2.py", "l5xb.msrc", ".l5xb.src"], check=True)
    out = [hand.replace("$BIG$", BIG).replace("$LGBIGEX$", "\n".join(ex)).replace("$L5X$", l5x)]
    out.append(open(".l5xb.src").read())
    out.append(clause("lieps", 0, 'nul', desc="Interpretation of the empty context."))
    out.append(clause("licons", 1, 'bin', "LScons", "Interpretation of context extension."))
    out.append(clause("liid", 2, 'nul', desc="Interpretation of the identity substitution."))
    out.append(clause("lip", 3, 'nul', desc="Interpretation of the weakening substitution."))
    out.append(clause("liext", 4, 'bin', "LSext", "Interpretation of substitution extension."))
    out.append(clause("liq", 5, 'nul', desc="Interpretation of the last variable."))
    out.append(clause("lisub", 6, 'bin', "LScomp", "Interpretation of substitution application and composition."))
    out.append(clause("lisort", 7, 'una', desc="Interpretation of a sort."))
    out.append(clause("lipi", 8, 'bin', "LSpi", "Interpretation of a dependent product."))
    out.append(clause("lilam", 9, 'bin', "LSlam", "Interpretation of a lambda."))
    out.append(clause("liapp", 10, 'bin', "LSapp", "Interpretation of an application."))
    out.append(clause_xt())
    open("l5.src", "w").write("\n".join(out))

main()
