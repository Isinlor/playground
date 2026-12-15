#!/usr/bin/env python3
"""Stage E3-E5, third part: the prelude environment KPrl (Eq, Iff, Nonempty
with recursors and computation rules, Lean4Lean's quot declarations,
propext, Quot.sound, Classical.choice), its model, and the environments
KEnvA reachable from its scoped sub-environments by definitions and opaque
declarations; their consistency.  Writes k9.msrc."""
import kh
from kh import P, IV, VS, D1, D2, D3, Z0, LV, OMM, Cj, ctx, cget, rsp_chain
from kpre import *
import k7spec as K7
import k8spec as K8
import k6b as K6
from k6b import (NM, INV, MODT, EV, EV1, EV2, GS, PG, elG, DOKf, EDEFf, EOPQf, zero_scp, ev_ex, ZE, FJ)
del kh.L[:]
L = kh.L
SPEC, TM, CHHYP = K7.SPEC, K7.TM, K7.CHHYP
CHOICE = K7.CHOICE
DQS = K8.DQS

# ------------------------------------------------------------------ the prelude environment
EC = ["<. %s , <. %s , %s >. >." % (NUM(k), NUM(SPEC[k]["nlev"]), enc(SPEC[k]["ty"])) for k in range(16)]
ED = ["<. %s , <. %s , <. %s , %s >. >. >." % (NUM(DQS[j]["nlev"]), enc(DQS[j]["L"]), enc(DQS[j]["R"]), enc(DQS[j]["Y"])) for j in range(4)]
A = ["(/)"]
for k in range(16):
    A.append("( %s u. { %s } )" % (A[-1], EC[k]))
B = ["(/)"]
for j in range(4):
    B.append("( %s u. { %s } )" % (B[-1], ED[j]))
DN = ["(/)"]
for k in range(16):
    DN.append("( %s u. { %s } )" % (DN[-1], NUM(k)))
PRL = "<. %s , %s >." % (A[16], B[4])


def names_of(e, acc):
    if e[0] == "c":
        if e[1] not in acc:
            acc.append(e[1])
    elif e[0] in ("a", "l", "P"):
        names_of(e[1], acc)
        names_of(e[2], acc)
    return acc


def hset(ns):
    s = "(/)"
    for n in sorted(ns):
        s = "( %s u. { %s } )" % (s, NUM(n))
    return s


# ------------------------------------------------------------------ generic lemmas
def gen_generic():
    T, NEWC = "T", "<. C , <. K , Y >. >."
    NEWD = "<. K , <. L , <. R , Y >. >. >."
    SEMC = "A. z e. %s A. g e. %s ( ( T ` C ) ` z ) e. %s" % (D1, D2, IV("Y", VS("z", "g", "T")))
    SEMD = "A. z e. %s A. g e. %s ( %s = %s /\\ %s e. %s )" % (D1, D2, IV("L", VS("z", "g", "T")), IV("R", VS("z", "g", "T")), IV("L", VS("z", "g", "T")), IV("Y", VS("z", "g", "T")))
    EAB = "<. A , B >."
    for (lab, sem, new1, comp) in (("kmodadd1p", SEMC, NEWC, 1), ("kmodadd2p", SEMD, NEWD, 2)):
        p = P(lab, "Adding an entry that holds in the model, for an environment given by its two components.", ["%s.1 |- A e. _V" % lab, "%s.2 |- B e. _V" % lab])
        if comp == 1:
            big = "<. ( ( 1st ` %s ) u. { %s } ) , ( 2nd ` %s ) >." % (EAB, new1, EAB)
            small = "<. ( A u. { %s } ) , B >." % new1
        else:
            big = "<. ( 1st ` %s ) , ( ( 2nd ` %s ) u. { %s } ) >." % (EAB, EAB, new1)
            small = "<. A , ( B u. { %s } ) >." % new1
        H = "( T KMod %s /\\ %s )" % (EAB, sem)
        a = p.st("kmodadd1" if comp == 1 else "kmodadd2", [], "( %s -> T KMod %s )" % (H, big))
        o1 = p.st("op1st", ["%s.1" % lab, "%s.2" % lab], "( 1st ` %s ) = A" % EAB)
        o2 = p.st("op2nd", ["%s.1" % lab, "%s.2" % lab], "( 2nd ` %s ) = B" % EAB)
        if comp == 1:
            u = p.st("uneq1i", [o1], "( ( 1st ` %s ) u. { %s } ) = ( A u. { %s } )" % (EAB, new1, new1))
            e = p.st("opeq12i", [u, o2], "%s = %s" % (big, small))
        else:
            u = p.st("uneq1i", [o2], "( ( 2nd ` %s ) u. { %s } ) = ( B u. { %s } )" % (EAB, new1, new1))
            e = p.st("opeq12i", [o1, u], "%s = %s" % (big, small))
        p.st("breqtrdi", [a, e], "( %s -> T KMod %s )" % (H, small))
        p.done()
    for (lab, new1, comp) in (("kscpadd1p", NEWC, 1), ("kscpadd2p", NEWD, 2)):
        p = P(lab, "Adding an entry in scope, for an environment given by its two components.", ["%s.1 |- A e. _V" % lab, "%s.2 |- B e. _V" % lab])
        if comp == 1:
            big = "<. ( ( 1st ` %s ) u. { %s } ) , ( 2nd ` %s ) >." % (EAB, new1, EAB)
            small = "<. ( A u. { %s } ) , B >." % new1
            H = "( %s e. KScp /\\ %s )" % (EAB, NM(EAB, "Y"))
            a = p.st("kscpadd1", [], "( %s -> %s e. KScp )" % (H, big))
        else:
            big = "<. ( 1st ` %s ) , ( ( 2nd ` %s ) u. { %s } ) >." % (EAB, EAB, new1)
            small = "<. A , ( B u. { %s } ) >." % new1
            H = "( %s e. KScp /\\ ( %s /\\ %s /\\ %s ) )" % (EAB, NM(EAB, "L"), NM(EAB, "R"), NM(EAB, "Y"))
            a = p.st("kscpadd2", [], "( %s -> %s e. KScp )" % (H, big))
        o1 = p.st("op1st", ["%s.1" % lab, "%s.2" % lab], "( 1st ` %s ) = A" % EAB)
        o2 = p.st("op2nd", ["%s.1" % lab, "%s.2" % lab], "( 2nd ` %s ) = B" % EAB)
        if comp == 1:
            u = p.st("uneq1i", [o1], "( ( 1st ` %s ) u. { %s } ) = ( A u. { %s } )" % (EAB, new1, new1))
            e = p.st("opeq12i", [u, o2], "%s = %s" % (big, small))
        else:
            u = p.st("uneq1i", [o2], "( ( 2nd ` %s ) u. { %s } ) = ( B u. { %s } )" % (EAB, new1, new1))
            e = p.st("opeq12i", [o1, u], "%s = %s" % (big, small))
        p.st("eqeltrrid", [e, a], "( %s -> %s e. KScp )" % (H, small))
        p.done()


def set_lab(p, s, cache):
    """|- s e. _V for the finite unions of singletons used here"""
    if s in cache:
        return cache[s]
    if s == "(/)":
        r = p.st("0ex", [], "(/) e. _V")
    else:
        tk = s.split()
        assert tk[0] == "(" and tk[-1] == ")"
        j = term_end(tk, 1)
        left = " ".join(tk[1:j])
        assert tk[j] == "u."
        right = " ".join(tk[j + 1:-1])
        a = set_lab(p, left, cache)
        b = p.st("snex", [], "%s e. _V" % right)
        r = p.st("unex", [a, b], "%s e. _V" % s)
    cache[s] = r
    return r


# ------------------------------------------------------------------ dom A_k = DN_k
def gen_dom():
    for k in range(1, 17):
        p = P("kpdom%d" % k, "The names declared by the first %d prelude constants." % k)
        n = NUM(k - 1)
        X = "<. %s , %s >." % (NUM(SPEC[k - 1]["nlev"]), enc(SPEC[k - 1]["ty"]))
        a = p.st("dmun", [], "dom %s = ( dom %s u. dom { %s } )" % (A[k], A[k - 1], EC[k - 1]))
        if k == 1:
            b = p.st("dm0", [], "dom (/) = (/)")
        else:
            b = p.st("kpdom%d" % (k - 1), [], "dom %s = %s" % (A[k - 1], DN[k - 1]))
        c0 = p.st("opex", [], "%s e. _V" % X)
        c = p.st("dmsnop", [c0], "dom { %s } = { %s }" % (EC[k - 1], n))
        d = p.st("uneq12i", [b, c], "( dom %s u. dom { %s } ) = %s" % (A[k - 1], EC[k - 1], DN[k]))
        p.st("eqtri", [a, d], "dom %s = %s" % (A[k], DN[k]))
        p.done()


def dn_mem(p, k, n):
    """|- N_n e. DN_k (n < k)"""
    a = p.st("elexi", [nn_lab(p, n)], "%s e. _V" % NUM(n)) if n > 0 else p.st("0ex", [], "(/) e. _V")
    b = p.st("snid", [a], "%s e. { %s }" % (NUM(n), NUM(n)))
    c = p.st("elun2", [], "( %s e. { %s } -> %s e. %s )" % (NUM(n), NUM(n), NUM(n), DN[n + 1]))
    cur = p.st("ax-mp", [b, c], "%s e. %s" % (NUM(n), DN[n + 1]))
    for m in range(n + 1, k):
        d = p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (NUM(n), DN[m], NUM(n), DN[m + 1]))
        cur = p.st("ax-mp", [cur, d], "%s e. %s" % (NUM(n), DN[m + 1]))
    return cur


def hmem(p, hs, n):
    """|- N_n e. hs where hs = hset(...) contains n"""
    # hs = ( ( (/) u. { a } ) u. { b } ) ...
    def parts(s):
        tk = s.split()
        j = term_end(tk, 1)
        return " ".join(tk[1:j]), " ".join(tk[j + 1:-1])
    left, right = parts(hs)
    if right == "{ %s }" % NUM(n):
        a = p.st("elexi", [nn_lab(p, n)], "%s e. _V" % NUM(n)) if n > 0 else p.st("0ex", [], "(/) e. _V")
        b = p.st("snid", [a], "%s e. %s" % (NUM(n), right))
        c = p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (NUM(n), right, NUM(n), hs))
        return p.st("ax-mp", [b, c], "%s e. %s" % (NUM(n), hs))
    l = hmem(p, left, n)
    c = p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (NUM(n), left, NUM(n), hs))
    return p.st("ax-mp", [l, c], "%s e. %s" % (NUM(n), hs))


def knm_lab(p, e, h, hpw, memo):
    """|- ( ( KNm ` enc(e) ) ` h ) = 1o"""
    E = enc(e)
    st = "( ( KNm ` %s ) ` %s ) = 1o" % (E, h)
    t = e[0]
    if t == "b":
        N = NUM(e[1])
        a = p.st("knmbv", [Ev(p, "S", TM, {}, None, []).isset(N)], "( %s e. ~P _om -> %s )" % (h, st))
        return p.st("ax-mp", [hpw, a], st)
    if t == "S":
        El = enc_l(e[1])
        a = p.st("knmsv", [p.st("opex", [], "%s e. _V" % El)], "( %s e. ~P _om -> %s )" % (h, st))
        return p.st("ax-mp", [hpw, a], st)
    if t == "c":
        N = NUM(e[1])
        U = enc_list(e[2])
        ev = Ev(p, "S", TM, {}, None, [])
        I = "if ( %s e. %s , 1o , (/) )" % (N, h)
        a = p.st("knmcv", [ev.isset(N), ev.isset(U)], "( %s e. ~P _om -> ( ( KNm ` %s ) ` %s ) = %s )" % (h, E, h, I))
        b = p.st("ax-mp", [hpw, a], "( ( KNm ` %s ) ` %s ) = %s" % (E, h, I))
        m = hmem(p, h, e[1])
        c = p.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (N, h, I))
        d = p.st("ax-mp", [m, c], "%s = 1o" % I)
        return p.st("eqtri", [b, d], st)
    la = knm_lab(p, e[1], h, hpw, memo)
    lb = knm_lab(p, e[2], h, hpw, memo)
    Ea, Eb = enc(e[1]), enc(e[2])
    cond = "( ( ( KNm ` %s ) ` %s ) = 1o /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (Ea, h, Eb, h)
    I = "if ( %s , 1o , (/) )" % cond
    rule = {"a": "knmav", "l": "knmlv", "P": "knmfv"}[t]
    a = p.st(rule, [p.st("opex", [], "%s e. _V" % Ea), p.st("opex", [], "%s e. _V" % Eb)], "( %s e. ~P _om -> ( ( KNm ` %s ) ` %s ) = %s )" % (h, E, h, I))
    b = p.st("ax-mp", [hpw, a], "( ( KNm ` %s ) ` %s ) = %s" % (E, h, I))
    c = p.st("pm3.2i", [la, lb], cond)
    d = p.st("iftrue", [], "( %s -> %s = 1o )" % (cond, I))
    f = p.st("ax-mp", [c, d], "%s = 1o" % I)
    return p.st("eqtri", [b, f], st)


def nm_lab(p, Eenv, k, e, sc):
    """|- NM(Eenv, enc(e)) where 1st Eenv = A_k (names DN_k), sc: set cache"""
    ns = names_of(e, [])
    h = hset(ns)
    # h e. ~P _om
    hss = None
    s = "(/)"
    cur = p.st("0ss", [], "(/) C_ _om")
    for n in sorted(ns):
        s2 = "( %s u. { %s } )" % (s, NUM(n))
        a = p.st("snssi", [], "( %s e. _om -> { %s } C_ _om )" % (NUM(n), NUM(n)))
        b = p.st("ax-mp", [nn_lab(p, n), a], "{ %s } C_ _om" % NUM(n))
        cur = p.st("unssi", [cur, b], "%s C_ _om" % s2)
        s = s2
    hx = set_lab(p, h, sc)
    hp = p.st("elpw", [hx], "( %s e. ~P _om <-> %s C_ _om )" % (h, h))
    hpw = p.st("mpbir", [cur, hp], "%s e. ~P _om" % h)
    # h C_ dom ( 1st ` Eenv )
    first = "( 1st ` %s )" % Eenv
    s = "(/)"
    cur = p.st("0ss", [], "(/) C_ %s" % DN[k])
    for n in sorted(ns):
        s2 = "( %s u. { %s } )" % (s, NUM(n))
        a = p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (NUM(n), DN[k], NUM(n), DN[k]))
        b = p.st("ax-mp", [dn_mem(p, k, n), a], "{ %s } C_ %s" % (NUM(n), DN[k]))
        cur = p.st("unssi", [cur, b], "%s C_ %s" % (s2, DN[k]))
        s = s2
    return h, hpw, cur


def nm_full(p, Eenv, Ak, Bj, k, e, sc):
    """|- NM(<. Ak , Bj >., enc(e))"""
    h, hpw, hsub = nm_lab(p, Eenv, k, e, sc)
    o1 = p.st("op1st", [set_lab(p, Ak, sc), set_lab(p, Bj, sc)], "( 1st ` %s ) = %s" % (Eenv, Ak))
    o2 = p.st("dmeqi", [o1], "dom ( 1st ` %s ) = dom %s" % (Eenv, Ak))
    o3 = p.st("kpdom%d" % k, [], "dom %s = %s" % (Ak, DN[k])) if k > 0 else p.st("dm0", [], "dom (/) = (/)")
    o4 = p.st("eqtri", [o2, o3], "dom ( 1st ` %s ) = %s" % (Eenv, DN[k]))
    o5 = p.st("sseqtrri", [hsub, o4], "%s C_ dom ( 1st ` %s )" % (h, Eenv))
    kn = knm_lab(p, e, h, hpw, {})
    E_ = enc(e)
    c = p.st("pm3.2i", [o5, kn], "( %s C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (h, Eenv, E_, h))
    r0 = p.st("!cong", [], "( h = %s -> ( ( h C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` h ) = 1o ) <-> ( %s C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` %s ) = 1o ) ) )" % (h, Eenv, E_, h, Eenv, E_, h))
    r = p.st("rspcev", [r0], "( ( %s e. ~P _om /\\ ( %s C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` %s ) = 1o ) ) -> %s )" % (h, h, Eenv, E_, h, NM(Eenv, E_)))
    return p.st("mp2an", [hpw, c, r], NM(Eenv, E_))


# ------------------------------------------------------------------ KPrl
def gen_defs():
    L.extend([
        "$( The prelude environment: Eq, Eq.refl, Eq.rec, Iff, Iff.intro, Iff.rec,",
        "   Nonempty, Nonempty.intro, Nonempty.rec, Quot, Quot.mk, Quot.lift, Quot.ind,",
        "   propext, Quot.sound, Classical.choice (names (/) to 15, in this order), and",
        "   the computation rules of Eq.rec, Iff.rec, Nonempty.rec and Quot.lift. $)",
        "$c KPrl $.",
        "$( Extend class notation with the prelude environment. $)",
        "ckprl $a class KPrl $.",
        "$( Define the prelude environment. $)",
        "df-kprl $a |- KPrl = %s $." % PRL,
        ""])


def gen_scp():
    p = P("kprlscp", "The prelude environment is scoped.")
    sc = {}
    cur = zero_scp(p)
    env = ZE
    for k in range(16):
        Ak, Ak1 = A[k], A[k + 1]
        Eenv = "<. %s , (/) >." % Ak
        if k == 0:
            assert Eenv == ZE
        nm = nm_full(p, Eenv, Ak, "(/)", k, SPEC[k]["ty"], sc)
        TY = enc(SPEC[k]["ty"])
        Enew = "<. %s , (/) >." % Ak1
        a = p.st("kscpadd1p", [set_lab(p, Ak, sc), set_lab(p, "(/)", sc)],
                 "( ( %s e. KScp /\\ %s ) -> %s e. KScp )" % (Eenv, NM(Eenv, TY), Enew))
        cur = p.st("mp2an", [cur, nm, a], "%s e. KScp" % Enew)
    for j in range(4):
        Eenv = "<. %s , %s >." % (A[16], B[j])
        d = DQS[j]
        nms = [nm_full(p, Eenv, A[16], B[j], 16, d[key], sc) for key in ("L", "R", "Y")]
        El, Er, Ey = enc(d["L"]), enc(d["R"]), enc(d["Y"])
        c = p.st("3pm3.2i", nms, "( %s /\\ %s /\\ %s )" % (NM(Eenv, El), NM(Eenv, Er), NM(Eenv, Ey)))
        Enew = "<. %s , %s >." % (A[16], B[j + 1])
        a = p.st("kscpadd2p", [set_lab(p, A[16], sc), set_lab(p, B[j], sc)],
                 "( ( %s e. KScp /\\ ( %s /\\ %s /\\ %s ) ) -> %s e. KScp )" % (Eenv, NM(Eenv, El), NM(Eenv, Er), NM(Eenv, Ey), Enew))
        cur = p.st("mp2an", [cur, c, a], "%s e. KScp" % Enew)
    df = p.st("df-kprl", [], "KPrl = %s" % PRL)
    p.st("eqeltri", [df, cur], "KPrl e. KScp")
    p.done()


def gen_mod():
    p = P("kpremod", "If G is a choice function on ` LW ` , then ( KPre ` G ) is a model of the prelude environment.", ["kpremod.1 |- G e. _V"])
    H = CHHYP
    sc = {}
    kc = p.st("kprecl", ["kpremod.1"], "%s e. %s" % (TM, D3))
    k0 = p.st("kmod0", [], "( %s e. %s -> %s KMod %s )" % (TM, D3, TM, ZE))
    k1 = p.st("ax-mp", [kc, k0], "%s KMod %s" % (TM, ZE))
    cur = p.st("a1i", [k1], "( %s -> %s KMod %s )" % (H, TM, ZE))
    HZ = "( %s /\\ ( z e. %s /\\ g e. %s ) )" % (H, D1, D2)
    for k in range(16):
        sp = SPEC[k]
        TY = enc(sp["ty"])
        N = NUM(k)
        Bz = K7.CONSTS[k]["body"](K7.LVALS("z", sp["nlev"]))
        VZ = VS("z", "g", TM)
        zz = p.st("simprl", [], "( %s -> z e. %s )" % (HZ, D1))
        gg = p.st("simprr", [], "( %s -> g e. %s )" % (HZ, D2))
        if k == CHOICE:
            ch = p.st("simpl", [], "( %s -> %s )" % (HZ, H))
            v1 = p.st("kpv%d" % k, ["kpremod.1"], "( ( %s /\\ z e. %s ) -> ( ( %s ` %s ) ` z ) = %s )" % (H, D1, TM, N, Bz))
            v2 = p.st("syl2anc", [ch, zz, v1], "( %s -> ( ( %s ` %s ) ` z ) = %s )" % (HZ, TM, N, Bz))
            t1 = p.st("kpt%d" % k, ["kpremod.1"], "( ( %s /\\ ( z e. %s /\\ g e. %s ) ) -> %s e. %s )" % (H, D1, D2, Bz, IV(TY, VZ)))
        else:
            v1 = p.st("kpv%d" % k, ["kpremod.1"], "( z e. %s -> ( ( %s ` %s ) ` z ) = %s )" % (D1, TM, N, Bz))
            v2 = p.st("syl", [zz, v1], "( %s -> ( ( %s ` %s ) ` z ) = %s )" % (HZ, TM, N, Bz))
            t0 = p.st("kpt%d" % k, ["kpremod.1"], "( ( z e. %s /\\ g e. %s ) -> %s e. %s )" % (D1, D2, Bz, IV(TY, VZ)))
            t1 = p.st("adantl", [t0], "( %s -> %s e. %s )" % (HZ, Bz, IV(TY, VZ)))
        e = p.st("eqeltrd", [v2, t1], "( %s -> ( ( %s ` %s ) ` z ) e. %s )" % (HZ, TM, N, IV(TY, VZ)))
        SEMC = "A. z e. %s A. g e. %s ( ( %s ` %s ) ` z ) e. %s" % (D1, D2, TM, N, IV(TY, VZ))
        r = p.st("ralrimivva", [e], "( %s -> %s )" % (H, SEMC))
        Eenv = "<. %s , (/) >." % A[k]
        Enew = "<. %s , (/) >." % A[k + 1]
        a = p.st("kmodadd1p", [set_lab(p, A[k], sc), set_lab(p, "(/)", sc)],
                 "( ( %s KMod %s /\\ %s ) -> %s KMod %s )" % (TM, Eenv, SEMC, TM, Enew))
        cur = p.st("syl2anc", [cur, r, a], "( %s -> %s KMod %s )" % (H, TM, Enew))
    for j in range(4):
        d = DQS[j]
        El, Er, Ey = enc(d["L"]), enc(d["R"]), enc(d["Y"])
        VZ = VS("z", "g", TM)
        BODY = "( %s = %s /\\ %s e. %s )" % (IV(El, VZ), IV(Er, VZ), IV(El, VZ), IV(Ey, VZ))
        t0 = p.st("kpd%d" % j, ["kpremod.1"], "( ( z e. %s /\\ g e. %s ) -> %s )" % (D1, D2, BODY))
        t1 = p.st("adantl", [t0], "( %s -> %s )" % (HZ, BODY))
        SEMD = "A. z e. %s A. g e. %s %s" % (D1, D2, BODY)
        r = p.st("ralrimivva", [t1], "( %s -> %s )" % (H, SEMD))
        Eenv = "<. %s , %s >." % (A[16], B[j])
        Enew = "<. %s , %s >." % (A[16], B[j + 1])
        a = p.st("kmodadd2p", [set_lab(p, A[16], sc), set_lab(p, B[j], sc)],
                 "( ( %s KMod %s /\\ %s ) -> %s KMod %s )" % (TM, Eenv, SEMD, TM, Enew))
        cur = p.st("syl2anc", [cur, r, a], "( %s -> %s KMod %s )" % (H, TM, Enew))
    df = p.st("df-kprl", [], "KPrl = %s" % PRL)
    p.st("breqtrrdi", [cur, df], "( %s -> %s KMod KPrl )" % (H, TM))
    p.done()


def gen_choice():
    p = P("kpchoice", "There is a choice function on ` LW ` (the axiom of choice).")
    a = p.st("axac3", [], "CHOICE")
    b = p.st("dfac3", [], "( CHOICE <-> A. x E. f A. z e. x ( z =/= (/) -> ( f ` z ) e. z ) )")
    c = p.st("mpbi", [a, b], "A. x E. f A. z e. x ( z =/= (/) -> ( f ` z ) e. z )")
    d0 = p.st("lwex", [], "LW e. _V")
    d1 = p.st("!cong", [], "( x = LW -> ( E. f A. z e. x ( z =/= (/) -> ( f ` z ) e. z ) <-> E. f A. z e. LW ( z =/= (/) -> ( f ` z ) e. z ) ) )")
    d = p.st("spcv", [d0, d1], "( A. x E. f A. z e. x ( z =/= (/) -> ( f ` z ) e. z ) -> E. f A. z e. LW ( z =/= (/) -> ( f ` z ) e. z ) )")
    e = p.st("ax-mp", [c, d], "E. f A. z e. LW ( z =/= (/) -> ( f ` z ) e. z )")
    f1 = p.st("!cong", [], "( z = o -> ( ( z =/= (/) -> ( f ` z ) e. z ) <-> ( o =/= (/) -> ( f ` o ) e. o ) ) )")
    f2 = p.st("cbvralvw", [f1], "( A. z e. LW ( z =/= (/) -> ( f ` z ) e. z ) <-> A. o e. LW ( o =/= (/) -> ( f ` o ) e. o ) )")
    f3 = p.st("exbii", [f2], "( E. f A. z e. LW ( z =/= (/) -> ( f ` z ) e. z ) <-> E. f A. o e. LW ( o =/= (/) -> ( f ` o ) e. o ) )")
    f4 = p.st("mpbi", [e, f3], "E. f A. o e. LW ( o =/= (/) -> ( f ` o ) e. o )")
    g1 = p.st("!cong", [], "( f = g -> ( A. o e. LW ( o =/= (/) -> ( f ` o ) e. o ) <-> A. o e. LW ( o =/= (/) -> ( g ` o ) e. o ) ) )")
    g2 = p.st("cbvexvw", [g1], "( E. f A. o e. LW ( o =/= (/) -> ( f ` o ) e. o ) <-> E. g A. o e. LW ( o =/= (/) -> ( g ` o ) e. o ) )")
    p.st("mpbi", [f4, g2], "E. g A. o e. LW ( o =/= (/) -> ( g ` o ) e. o )")
    p.done()
    p = P("kprlmod", "The prelude environment has a model.")
    CHg = CHHYP.replace("( G `", "( g `")
    a = p.st("kpchoice", [], "E. g %s" % CHg)
    vg = p.st("vex", [], "g e. _V")
    b = p.st("kpremod", [vg], "( %s -> ( KPre ` g ) KMod KPrl )" % CHg)
    c0 = p.st("fvex", [], "( KPre ` g ) e. _V")
    c1 = p.st("!cong", [], "( t = ( KPre ` g ) -> ( t KMod KPrl <-> ( KPre ` g ) KMod KPrl ) )")
    c = p.st("spcev", [c0, c1], "( ( KPre ` g ) KMod KPrl -> E. t t KMod KPrl )")
    d = p.st("syl", [b, c], "( %s -> E. t t KMod KPrl )" % CHg)
    e = p.st("exlimiv", [d], "( E. g %s -> E. t t KMod KPrl )" % CHg)
    p.st("ax-mp", [a, e], "E. t t KMod KPrl")
    p.done()


def kex_lab(p, e):
    return K7.kexgen(p, e)


def gen_ev():
    p = P("kprlev", "The prelude environment is built from names and expressions.")
    cur1 = p.st("0ss", [], "(/) C_ %s" % EV1)
    for k in range(16):
        n = nn_lab(p, k)
        nl = nn_lab(p, SPEC[k]["nlev"])
        te = p.st("kpex%d" % k, [], "%s e. KEx" % enc(SPEC[k]["ty"]))
        a = p.st("opelxpi", [], "( ( %s e. _om /\\ %s e. KEx ) -> <. %s , %s >. e. ( _om X. KEx ) )" % (NUM(SPEC[k]["nlev"]), enc(SPEC[k]["ty"]), NUM(SPEC[k]["nlev"]), enc(SPEC[k]["ty"])))
        b = p.st("mp2an", [nl, te, a], "<. %s , %s >. e. ( _om X. KEx )" % (NUM(SPEC[k]["nlev"]), enc(SPEC[k]["ty"])))
        c = p.st("opelxpi", [], "( ( %s e. _om /\\ <. %s , %s >. e. ( _om X. KEx ) ) -> %s e. %s )" % (NUM(k), NUM(SPEC[k]["nlev"]), enc(SPEC[k]["ty"]), EC[k], EV1))
        dd = p.st("mp2an", [n, b, c], "%s e. %s" % (EC[k], EV1))
        f = p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (EC[k], EV1, EC[k], EV1))
        g = p.st("ax-mp", [dd, f], "{ %s } C_ %s" % (EC[k], EV1))
        cur1 = p.st("unssi", [cur1, g], "%s C_ %s" % (A[k + 1], EV1))
    cur2 = p.st("0ss", [], "(/) C_ %s" % EV2)
    for j in range(4):
        d = DQS[j]
        El, Er, Ey = enc(d["L"]), enc(d["R"]), enc(d["Y"])
        ll, lr, ly = kex_lab(p, d["L"]), kex_lab(p, d["R"]), kex_lab(p, d["Y"])
        a = p.st("opelxpi", [], "( ( %s e. KEx /\\ %s e. KEx ) -> <. %s , %s >. e. ( KEx X. KEx ) )" % (Er, Ey, Er, Ey))
        b = p.st("mp2an", [lr, ly, a], "<. %s , %s >. e. ( KEx X. KEx )" % (Er, Ey))
        c = p.st("opelxpi", [], "( ( %s e. KEx /\\ <. %s , %s >. e. ( KEx X. KEx ) ) -> <. %s , <. %s , %s >. >. e. ( KEx X. ( KEx X. KEx ) ) )" % (El, Er, Ey, El, Er, Ey))
        c2 = p.st("mp2an", [ll, b, c], "<. %s , <. %s , %s >. >. e. ( KEx X. ( KEx X. KEx ) )" % (El, Er, Ey))
        nl = nn_lab(p, d["nlev"])
        e = p.st("opelxpi", [], "( ( %s e. _om /\\ <. %s , <. %s , %s >. >. e. ( KEx X. ( KEx X. KEx ) ) ) -> %s e. %s )" % (NUM(d["nlev"]), El, Er, Ey, ED[j], EV2))
        e2 = p.st("mp2an", [nl, c2, e], "%s e. %s" % (ED[j], EV2))
        f = p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (ED[j], EV2, ED[j], EV2))
        g = p.st("ax-mp", [e2, f], "{ %s } C_ %s" % (ED[j], EV2))
        cur2 = p.st("unssi", [cur2, g], "%s C_ %s" % (B[j + 1], EV2))
    sc = {}
    h1 = p.st("elpw", [set_lab(p, A[16], sc)], "( %s e. ~P %s <-> %s C_ %s )" % (A[16], EV1, A[16], EV1))
    h2 = p.st("mpbir", [cur1, h1], "%s e. ~P %s" % (A[16], EV1))
    h3 = p.st("elpw", [set_lab(p, B[4], sc)], "( %s e. ~P %s <-> %s C_ %s )" % (B[4], EV2, B[4], EV2))
    h4 = p.st("mpbir", [cur2, h3], "%s e. ~P %s" % (B[4], EV2))
    h5 = p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A[16], EV1, B[4], EV2, PRL, EV))
    h6 = p.st("mp2an", [h2, h4, h5], "%s e. %s" % (PRL, EV))
    df = p.st("df-kprl", [], "KPrl = %s" % PRL)
    p.st("eqeltri", [df, h6], "KPrl e. %s" % EV)
    p.done()


# ------------------------------------------------------------------ KEnvA
SUBP = "{ e e. %s | ( ( ( 1st ` e ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` e ) C_ ( 2nd ` KPrl ) ) /\\ e e. KScp ) }" % EV


def CLA(x):
    return "( %s C_ %s /\\ A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx ( %s -> ( %s e. %s /\\ %s e. %s ) ) )" % (
        SUBP, x, x, DOKf("w", "c", "a", "b"), EDEFf("w", "c", "k", "a", "b"), x, EOPQf("w", "c", "k", "a"), x)


FAMA = "{ x e. ~P %s | %s }" % (EV, CLA("x"))
STEPG = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DOKf("w", "c", "a", "b"), EDEFf("w", "c", "k", "a", "b"), GS, EOPQf("w", "c", "k", "a"), GS)
CLG = "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (GS, STEPG)


def gen_kenva():
    L.extend([
        "$( The environments with the axioms: those reachable by definitions and",
        "   opaque declarations from a scoped sub-environment of the prelude (any part",
        "   of it whose entries mention only constants it declares). $)",
        "$c KEnvA $.",
        "$( Extend class notation with the environments with the axioms. $)",
        "ckenva $a class KEnvA $.",
        "${",
        "  $d x w c k a b h i e $.",
        "  $( Define the environments with the axioms. $)",
        "  df-kenva $a |- KEnvA = |^| %s $." % FAMA,
        "$}",
        ""])
    p = P("kenvaind", "Every environment with the axioms is scoped and has a model.")
    evx = ev_ex(p)
    g1 = p.st("rabex", [evx], "%s e. _V" % GS)
    g2 = p.st("ssrab2", [], "%s C_ %s" % (GS, EV))
    g3 = p.st("elpw", [g1], "( %s e. ~P %s <-> %s C_ %s )" % (GS, EV, GS, EV))
    g4 = p.st("mpbir", [g2, g3], "%s e. ~P %s" % (GS, EV))
    # SUBP C_ GS
    Hd = "d0 e. %s" % SUBP
    PS = lambda e: "( ( ( 1st ` %s ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` %s ) C_ ( 2nd ` KPrl ) ) /\\ %s e. KScp )" % (e, e, e)
    s0 = p.st("!cong", [], "( e = d0 -> ( %s <-> %s ) )" % (PS("e"), PS("d0")))
    s1 = p.st("elrab", [s0], "( d0 e. %s <-> ( d0 e. %s /\\ %s ) )" % (SUBP, EV, PS("d0")))
    s2 = p.st("biimpi", [s1], "( %s -> ( d0 e. %s /\\ %s ) )" % (Hd, EV, PS("d0")))
    sev = p.st("simpld", [s2], "( %s -> d0 e. %s )" % (Hd, EV))
    s3 = p.st("simprd", [s2], "( %s -> %s )" % (Hd, PS("d0")))
    ssc = p.st("simprd", [s3], "( %s -> d0 e. KScp )" % Hd)
    s4 = p.st("simpld", [s3], "( %s -> ( ( 1st ` d0 ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` d0 ) C_ ( 2nd ` KPrl ) ) )" % Hd)
    sa = p.st("simpld", [s4], "( %s -> ( 1st ` d0 ) C_ ( 1st ` KPrl ) )" % Hd)
    sb = p.st("simprd", [s4], "( %s -> ( 2nd ` d0 ) C_ ( 2nd ` KPrl ) )" % Hd)
    vd = p.st("a1i", [p.st("vex", [], "d0 e. _V")], "( %s -> d0 e. _V )" % Hd)
    s5 = p.st("3jca", [vd, sa, sb], "( %s -> ( d0 e. _V /\\ ( 1st ` d0 ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` d0 ) C_ ( 2nd ` KPrl ) ) )" % Hd)
    s6 = p.st("kmodss", [], "( ( t KMod KPrl /\\ ( d0 e. _V /\\ ( 1st ` d0 ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` d0 ) C_ ( 2nd ` KPrl ) ) ) -> t KMod d0 )")
    s7 = p.st("expcom", [s6], "( ( d0 e. _V /\\ ( 1st ` d0 ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` d0 ) C_ ( 2nd ` KPrl ) ) -> ( t KMod KPrl -> t KMod d0 ) )")
    s8 = p.st("syl", [s5, s7], "( %s -> ( t KMod KPrl -> t KMod d0 ) )" % Hd)
    s9 = p.st("eximdv", [s8], "( %s -> ( E. t t KMod KPrl -> E. t t KMod d0 ) )" % Hd)
    s10 = p.st("a1i", [p.st("kprlmod", [], "E. t t KMod KPrl")], "( %s -> E. t t KMod KPrl )" % Hd)
    s11 = p.st("mpd", [s10, s9], "( %s -> E. t t KMod d0 )" % Hd)
    s12 = p.st("jca", [ssc, s11], "( %s -> %s )" % (Hd, PG("d0")))
    s13 = p.st("jca", [sev, s12], "( %s -> ( d0 e. %s /\\ %s ) )" % (Hd, EV, PG("d0")))
    s14 = elG(p, "d0")
    s15 = p.st("sylibr", [s13, s14], "( %s -> d0 e. %s )" % (Hd, GS))
    s16 = p.st("ssriv", [s15], "%s C_ %s" % (SUBP, GS))
    r13 = p.st("kenvcl", [], CLG)
    cl = p.st("pm3.2i", [s16, r13], CLA(GS))
    f1 = p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (GS, CLA("x"), CLA(GS)))
    f2 = p.st("elrab", [f1], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (GS, FAMA, GS, EV, CLA(GS)))
    f3 = p.st("mpbir2an", [g4, cl, f2], "%s e. %s" % (GS, FAMA))
    f4 = p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (GS, FAMA, FAMA, GS))
    f5 = p.st("ax-mp", [f3, f4], "|^| %s C_ %s" % (FAMA, GS))
    f6 = p.st("df-kenva", [], "KEnvA = |^| %s" % FAMA)
    f7 = p.st("eqsstri", [f6, f5], "KEnvA C_ %s" % GS)
    f8 = p.st("sseli", [f7], "( E e. KEnvA -> E e. %s )" % GS)
    f9 = elG(p, "E")
    f10 = p.st("simprbi", [f9], "( E e. %s -> %s )" % (GS, PG("E")))
    p.st("syl", [f8, f10], "( E e. KEnvA -> %s )" % PG("E"))
    p.done()
    p = P("kenvacons", "Consistency of Lean4Lean's judgment with the three axioms: in every environment built from (a scoped part of) the prelude with Eq, Iff, Nonempty, Quot, propext, Quot.sound and Classical.choice by definitions and opaque declarations, no term has type ` forall p : Prop , p ` in the empty context.")
    a1 = p.st("kenvaind", [], "( E e. KEnvA -> %s )" % PG("E"))
    a2 = p.st("simprd", [a1], "( E e. KEnvA -> E. t t KMod E )")
    a3 = p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    a4 = p.st("exlimiv", [a3], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a2, a4], "( E e. KEnvA -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()
    p = P("kenvapre", "The whole prelude environment is an environment with the axioms.")
    kx = p.st("kprlev", [], "KPrl e. %s" % EV)
    s1 = p.st("ssid", [], "( 1st ` KPrl ) C_ ( 1st ` KPrl )")
    s2 = p.st("ssid", [], "( 2nd ` KPrl ) C_ ( 2nd ` KPrl )")
    s3 = p.st("pm3.2i", [s1, s2], "( ( 1st ` KPrl ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` KPrl ) C_ ( 2nd ` KPrl ) )")
    s4 = p.st("kprlscp", [], "KPrl e. KScp")
    s5 = p.st("pm3.2i", [s3, s4], PS("KPrl"))
    s6a = p.st("!cong", [], "( e = KPrl -> ( %s <-> %s ) )" % (PS("e"), PS("KPrl")))
    s6 = p.st("elrab", [s6a], "( KPrl e. %s <-> ( KPrl e. %s /\\ %s ) )" % (SUBP, EV, PS("KPrl")))
    s7 = p.st("mpbir2an", [kx, s5, s6], "KPrl e. %s" % SUBP)
    c1 = p.st("simpl", [], "( %s -> %s C_ x )" % (CLA("x"), SUBP))
    c2 = p.st("a1i", [s7], "( %s -> KPrl e. %s )" % (CLA("x"), SUBP))
    c3 = p.st("sseldd", [c1, c2], "( %s -> KPrl e. x )" % CLA("x"))
    c4 = p.st("rgenw", [c3], "A. x e. ~P %s ( %s -> KPrl e. x )" % (EV, CLA("x")))
    df0 = p.st("df-kprl", [], "KPrl = %s" % PRL)
    kxv = p.st("elexi", [kx], "KPrl e. _V")
    c5 = p.st("elintrab", [kxv], "( KPrl e. |^| %s <-> A. x e. ~P %s ( %s -> KPrl e. x ) )" % (FAMA, EV, CLA("x")))
    c6 = p.st("mpbir", [c4, c5], "KPrl e. |^| %s" % FAMA)
    c7 = p.st("df-kenva", [], "KEnvA = |^| %s" % FAMA)
    p.st("eleqtrri", [c6, c7], "KPrl e. KEnvA")
    p.done()


if __name__ == "__main__":
    gen_generic()
    gen_dom()
    gen_defs()
    gen_scp()
    gen_mod()
    gen_choice()
    gen_ev()
    gen_kenva()
    open("k9.msrc", "w").write("\n".join(L) + "\n")
    print("ok", len(L))
