#!/usr/bin/env python3
"""Step 4d (k87, fourteenth part): the environment after a nested step is an
environment with closed entries.  krstcl: with no parameters, ` KRst `
keeps an expression closed at every depth when the templates are closed
( ` kclinsl ` , ` kclmono ` ).  kclext: an environment with closed entries,
extended by closed entries and rules, has closed entries.  kndcl: the
environment after a nested step has closed entries; kndev: it is an
environment.  Writes k87n.msrc."""
import kh
from kh import P
from kind import Ctx, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import tag_of, OMM, up
from k13c import ral_intro, rsp_at
from k44m import grp, conj_split
from k43b import GC, GCo
import k45d
import k52a
from k52a import QB, CLEq, rtr_kcm, rule_kc, zfs, ran_ss
import k22a as A
from k41h import NF, Mm, Ks, Ie, Ae
from k48a import RLj, RHj, RYj, KRTe
from k82a import ORC
from k82c import H_NS, H_85
from k86c import XN1, XN2, EXTN, LR
from k79y import TRp
from k87e import CJK
import k87l
from k87l import TRs, DQ, TM, NQ, IFv, from_if
from k87m import EFn, ECn, ERn, ELn, U2N, MDQ, sets, new_entries
del kh.L[:]

CLx = lambda x: CL(x, "(/)")
CLf = lambda e, n: "( ( KCl ` %s ) ` %s ) = 1o" % (e, n)
assert CLf("x", "(/)") == CLx("x")


def cl_eq(p, cc, eqlab, X, Y_, n):
    """from eqlab : ( cc.H -> X = Y_ ) : ( cc.H -> ( ( KCl ` X ) ` n ) = ( ( KCl ` Y_ ) ` n ) )"""
    return cc.st("fveq1d", [cc.st("fveq2d", [eqlab], "( KCl ` %s ) = ( KCl ` %s )" % (X, Y_))], "( ( KCl ` %s ) ` %s ) = ( ( KCl ` %s ) ` %s )" % (X, n, Y_, n))


# ------------------------------------------------------------------ krstcl
CLT = "A. o e. dom M %s" % CLf("( M ` o )", "(/)")
KAC = (("M e. %s" % DQ, TM), CLT)
PHC = lambda w: "A. x e. _om ( %s -> %s )" % (CLf(w, "x"), CLf(TRs(w), "x"))


def gen_krstcl():
    def case(p, c, w, hs):
        t = tag_of(w)
        R = TRs(w)
        nq = c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), c.get("M e. %s" % DQ)], NQ)
        B = lambda k: "( %s -> %s )" % (CLf(w, k), CLf(R, k))
        assert "k" not in c.H.split()

        def prove(c2):
            ch2 = [c.H, c2.H]
            c3 = Ctx(p, (c2.t, CLf(w, "k")))
            ch3 = ch2 + [c3.H]
            Lc = lambda lab, x: up(p, lab, x, ch3)
            hw = c3.get(CLf(w, "k"))
            k3 = up(p, c2.get("k e. _om"), "k e. _om", [c2.H, c3.H])
            if t in ("(/)", "1o"):
                e = c3.st("syl", [Lc(nq, NQ), p.st("krst%sp" % {"(/)": "b", "1o": "s"}[t], hs, "( %s -> %s = %s )" % (NQ, R, w))], "%s = %s" % (R, w))
                res = c3.st("eqtrd", [cl_eq(p, c3, e, R, w, "k"), hw], CLf(R, "k"))
            elif t == "2o":
                CND = "( c e. dom M /\\ (/) = (/) )"
                IL = "( ( KInsL ` ( M ` c ) ) ` u )"
                IFR = "if ( %s , %s , %s )" % (CND, IL, w)
                kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
                c4 = Ctx(p, (c3.t, "c e. dom M"))
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                cd = c4.get("c e. dom M")
                k4 = up(p, k3, "k e. _om", [c3.H, c4.H])
                cnd = c4.st("jca", [cd, c4.st("a1i", [p.st("eqid", [], "(/) = (/)")], "(/) = (/)")], CND)
                r4 = c4.st("eqtrd", [L4(kr, "%s = %s" % (R, IFR)), c4.st("iftrued", [cnd], "%s = %s" % (IFR, IL))], "%s = %s" % (R, IL))
                mc = rsp_at(p, c4, "o", "c", "dom M", lambda o: "( M ` %s ) e. KEx" % o, c4.get(TM), cd)
                mcl = rsp_at(p, c4, "o", "c", "dom M", lambda o: CLf("( M ` %s )" % o, "(/)"), c4.get(CLT), cd)
                uL = c4.st("syl", [c4.get("u e. %s" % OMM), p.st("sseli", [p.st("kulvmap", [], "%s C_ ( LW ^m _om )" % OMM)], "( u e. %s -> u e. ( LW ^m _om ) )" % OMM)], "u e. ( LW ^m _om )")
                kin = c4.st("syl3anc", [mc, uL, k4, p.st("kclinsl", [], "( ( ( M ` c ) e. KEx /\\ u e. ( LW ^m _om ) /\\ k e. _om ) -> ( ( KCl ` %s ) ` k ) = ( ( KCl ` ( M ` c ) ) ` k ) )" % IL)],
                            "( ( KCl ` %s ) ` k ) = ( ( KCl ` ( M ` c ) ) ` k )" % IL)
                JK = "( (/) e. _om /\\ k e. _om )"
                SK = "( (/) C_ k /\\ %s )" % CLf("( M ` c )", "(/)")
                mono = c4.st("syl3anc", [mc, c4.st("jca", [c4.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), k4], JK),
                                         c4.st("jca", [c4.st("a1i", [p.st("0ss", [], "(/) C_ k")], "(/) C_ k"), mcl], SK),
                                         p.st("kclmono", [], "( ( ( M ` c ) e. KEx /\\ %s /\\ %s ) -> %s )" % (JK, SK, CLf("( M ` c )", "k")))], CLf("( M ` c )", "k"))
                res4 = c4.st("eqtrd", [c4.st("eqtrd", [cl_eq(p, c4, r4, R, IL, "k"), kin], "( ( KCl ` %s ) ` k ) = ( ( KCl ` ( M ` c ) ) ` k )" % R), mono], CLf(R, "k"))
                c5 = Ctx(p, (c3.t, "-. c e. dom M"))
                ch5 = ch3 + [c5.H]
                nd = c5.get("-. c e. dom M")
                r5 = c5.st("eqtrd", [up(p, kr, "%s = %s" % (R, IFR), ch5), c5.st("iffalsed", [c5.st("intnanrd", [nd], "-. %s" % CND)], "%s = %s" % (IFR, w))], "%s = %s" % (R, w))
                res5 = c5.st("eqtrd", [cl_eq(p, c5, r5, R, w, "k"), up(p, hw, CLf(w, "k"), [c3.H, c5.H])], CLf(R, "k"))
                res = p.st("pm2.61dan", [res4, res5], "( %s -> %s )" % (c3.H, CLf(R, "k")))
            else:
                S3 = "<. %s , <. %s , %s >. >." % (t, TRs("a"), TRs("b"))
                if t in ("4o", "5o"):
                    kr = c.st("syl", [nq, p.st("krst%sp" % {"4o": "l", "5o": "f"}[t], hs, "( %s -> %s = %s )" % (NQ, R, S3))], "%s = %s" % (R, S3))
                else:
                    kr = k87l_app_eq(p, c, w, nq, hs)
                nv = {"3o": "kclav", "4o": "kcllv", "5o": "kclfv"}[t]
                k2 = "k" if t == "3o" else "suc k"
                CY = "( %s /\\ %s )" % (CLf("a", "k"), CLf("b", k2))
                CZ = "( %s /\\ %s )" % (CLf(TRs("a"), "k"), CLf(TRs("b"), k2))
                cvY = c3.st("syl", [k3, p.st(nv, hs, "( k e. _om -> ( ( KCl ` %s ) ` k ) = %s )" % (w, IFv(CY)))], "( ( KCl ` %s ) ` k ) = %s" % (w, IFv(CY)))
                cy = from_if(p, c3, c3.st("eqtr3d", [cvY, hw], "%s = 1o" % IFv(CY)), CY)
                k2O = k3 if t == "3o" else c3.st("syl", [k3, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
                ihf = lambda x_: lambda n: "( %s -> %s )" % (CLf(x_, n), CLf(TRs(x_), n))
                ia = c3.st("mpd", [c3.st("simpld", [cy], CLf("a", "k")), rsp_at(p, c3, "x", "k", "_om", ihf("a"), Lc(c.get(PHC("a")), PHC("a")), k3)], CLf(TRs("a"), "k"))
                ib = c3.st("mpd", [c3.st("simprd", [cy], CLf("b", k2)), rsp_at(p, c3, "x", k2, "_om", ihf("b"), Lc(c.get(PHC("b")), PHC("b")), k2O)], CLf(TRs("b"), k2))
                fa, fb = p.st("fvex", [], "%s e. _V" % TRs("a")), p.st("fvex", [], "%s e. _V" % TRs("b"))
                cvZ = c3.st("syl", [k3, p.st(nv, [fa, fb], "( k e. _om -> ( ( KCl ` %s ) ` k ) = %s )" % (S3, IFv(CZ)))], "( ( KCl ` %s ) ` k ) = %s" % (S3, IFv(CZ)))
                n3 = c3.st("eqtrd", [cvZ, c3.st("iftrued", [c3.st("jca", [ia, ib], CZ)], "%s = 1o" % IFv(CZ))], CLf(S3, "k"))
                res = c3.st("eqtrd", [cl_eq(p, c3, Lc(kr, "%s = %s" % (R, S3)), R, S3, "k"), n3], CLf(R, "k"))
            return p.st("ex", [res], "( %s -> %s )" % (c2.H, B("k")))
        return ral_intro(p, c, "x", "k", "_om", B, prove)
    p, r = k87l.cases("krstcl", "With no parameters, ` KRst ` keeps an expression closed at every depth when the templates are closed.", KAC, PHC, case)
    p.done()


def k87l_app_eq(p, c, w, nq, hs):
    """( c.H -> TRs ( w ) = <. 3o , <. TRs a , TRs b >. >. ) for an application w ( krstap ; the head is not a constant of dom M with all arguments )"""
    R = TRs(w)
    S3 = "<. 3o , <. %s , %s >. >." % (TRs("a"), TRs("b"))
    SPN = "( %s KSp (/) )" % w
    ALLi = "A. i e. (/) ( 1st ` ( %s KSp i ) ) = 3o" % w
    HD = "( 1st ` ( 2nd ` %s ) )" % SPN
    TL = "( 2nd ` ( 2nd ` %s ) )" % SPN
    FULL = "( %s /\\ ( 1st ` %s ) = 2o /\\ %s e. dom M )" % (ALLi, SPN, HD)
    ARG = lambda i: "( 2nd ` ( 2nd ` ( %s KSp %s ) ) )" % (S3, i)
    IL = "( ( KInsL ` ( M ` %s ) ) ` %s )" % (HD, TL)
    FM = "( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. %s , (/) >. ) )" % ARG("i")
    MI = "( seqom ( %s , %s ) ` (/) )" % (FM, IL)
    IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
    kr0 = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
    e1 = p.st("ksp0", [p.st("opex", [], "%s e. _V" % w)], "%s = %s" % (SPN, w))
    e2 = p.st("op1st", [k87l.texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 1st ` %s ) = 3o" % w)
    e3 = p.st("eqtri", [p.st("fveq2i", [e1], "( 1st ` %s ) = ( 1st ` %s )" % (SPN, w)), e2], "( 1st ` %s ) = 3o" % SPN)
    n2 = p.st("neii", [p.st("eqnetri", [e3, p.st("kutag32", [], "3o =/= 2o")], "( 1st ` %s ) =/= 2o" % SPN)], "-. ( 1st ` %s ) = 2o" % SPN)
    nf = c.st("intn3an2d", [c.st("a1i", [n2], "-. ( 1st ` %s ) = 2o" % SPN)], "-. %s" % FULL)
    return c.st("eqtrd", [kr0, c.st("iffalsed", [nf], "%s = %s" % (IFR, S3))], "%s = %s" % (R, S3))


# ------------------------------------------------------------------ kclext
X1 = "( ( 1st ` E ) u. X )"
Z1 = "( ( 2nd ` E ) u. Z )"
EXC = "<. %s , %s >." % (X1, Z1)
CX = "A. p0 e. _om A. q0 e. _om A. r0 e. KEx ( <. p0 , <. q0 , r0 >. >. e. X -> %s )" % CLx("r0")
CZ = "A. q0 e. _om A. d0 e. KEx A. g0 e. KEx A. r0 e. KEx ( <. q0 , <. d0 , <. g0 , r0 >. >. >. e. Z -> ( %s /\\ %s /\\ %s ) )" % (CLx("d0"), CLx("g0"), CLx("r0"))
KCLEXT_H = ((A.CLEp("E"), "X e. _V", "Z e. _V"), (CX, CZ))
KCLEXT_C = CLEq(EXC)


def rsp_chain(p, cc, lab, vs, vals, bodies, ins):
    cur = lab
    for (v, val, bd, il) in zip(vs, vals, bodies, ins):
        cur = rsp_at(p, cc, v, val, bd[0], bd[1], cur, il)
    return cur


def gen_kclext():
    p = P("kclext", "An environment with closed entries, extended by entries with closed types and rules with closed sides and types, has closed entries.")
    c = Ctx(p, KCLEXT_H)
    g = c.get
    q1, q2, q3, q4, q5 = QB
    for v in QB:
        assert v not in c.H.split(), v
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), g("X e. _V")], "%s e. _V" % X1)
    b1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), g("Z e. _V")], "%s e. _V" % Z1)
    o1 = c.st("syl2anc", [a1V, b1V, p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (X1, Z1, EXC, X1))], "( 1st ` %s ) = %s" % (EXC, X1))
    o2 = c.st("syl2anc", [a1V, b1V, p.st("op2ndg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (X1, Z1, EXC, Z1))], "( 2nd ` %s ) = %s" % (EXC, Z1))
    # the constant entries
    ENT = "<. %s , <. %s , %s >. >." % (q1, q2, q3)
    GL = CLx(q3)
    cq = Ctx(p, (c.t, ("%s e. _om" % q1, "%s e. _om" % q2, "%s e. KEx" % q3)))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXC)))
    chi = [c.H, cq.H, ci.H]
    ins = [ci.get("%s e. _om" % q1), ci.get("%s e. _om" % q2), ci.get("%s e. KEx" % q3)]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXC)), up(p, o1, "( 1st ` %s ) = %s" % (EXC, X1), chi)], "%s e. %s" % (ENT, X1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. X ) )" % (ENT, X1, ENT, ENT))], "( %s e. ( 1st ` E ) \\/ %s e. X )" % (ENT, ENT))
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    p1 = co.st("simpld", [up(p, g(A.CLEp("E")), A.CLEp("E"), cho)], A.CLE1("E", "a'", "b'", "u'"))
    insO = [up(p, x_, s_, [ci.H, co.H]) for x_, s_ in zip(ins, ["%s e. _om" % q1, "%s e. _om" % q2, "%s e. KEx" % q3])]
    r = rsp_chain(p, co, p1, ["a'", "b'", "u'"], [q1, q2, q3],
                  [("_om", lambda x: "A. b' e. _om A. u' e. KEx %s" % A.C1b("E", x, "b'", "u'")), ("_om", lambda x: "A. u' e. KEx %s" % A.C1b("E", q1, x, "u'")), ("KEx", lambda x: A.C1b("E", q1, q2, x))], insO)
    gO = co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), r], GL)
    cx = Ctx(p, (ci.t, "%s e. X" % ENT))
    chx = chi + [cx.H]
    insX = [up(p, x_, s_, [ci.H, cx.H]) for x_, s_ in zip(ins, ["%s e. _om" % q1, "%s e. _om" % q2, "%s e. KEx" % q3])]
    CXb = lambda a, b, r_: "( <. %s , <. %s , %s >. >. e. X -> %s )" % (a, b, r_, CLx(r_))
    r = rsp_chain(p, cx, up(p, g(CX), CX, chx), ["p0", "q0", "r0"], [q1, q2, q3],
                  [("_om", lambda x: "A. q0 e. _om A. r0 e. KEx %s" % CXb(x, "q0", "r0")), ("_om", lambda x: "A. r0 e. KEx %s" % CXb(q1, x, "r0")), ("KEx", lambda x: CXb(q1, q2, x))], insX)
    gX = cx.st("mpd", [cx.get("%s e. X" % ENT), r], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gX], "( %s -> ( %s e. X -> %s ) )" % (ci.H, ENT, GL)), un], GL)
    inv1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXC, GL))], "( %s -> %s )" % (c.H, A.CLE1(EXC, q1, q2, q3)))
    # the rules
    ENT2 = "<. %s , <. %s , <. %s , %s >. >. >." % (q2, q3, q4, q5)
    G2 = "( %s /\\ %s /\\ %s )" % (CLx(q3), CLx(q4), CLx(q5))
    cq3 = Ctx(p, (c.t, ("%s e. _om" % q2, "%s e. KEx" % q3, "%s e. KEx" % q4)))
    cq4 = Ctx(p, (cq3.t, "%s e. KEx" % q5))
    ci = Ctx(p, (cq4.t, "%s e. ( 2nd ` %s )" % (ENT2, EXC)))
    chi = [c.H, cq3.H, cq4.H, ci.H]
    S2 = ["%s e. _om" % q2, "%s e. KEx" % q3, "%s e. KEx" % q4, "%s e. KEx" % q5]
    ins = [ci.get(s_) for s_ in S2]
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXC)), up(p, o2, "( 2nd ` %s ) = %s" % (EXC, Z1), chi)], "%s e. %s" % (ENT2, Z1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. Z ) )" % (ENT2, Z1, ENT2, ENT2))], "( %s e. ( 2nd ` E ) \\/ %s e. Z )" % (ENT2, ENT2))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    p2 = co.st("simprd", [up(p, g(A.CLEp("E")), A.CLEp("E"), cho)], A.CLE2("E", "b'", "u'", "w'", "y'"))
    insO = [up(p, x_, s_, [ci.H, co.H]) for x_, s_ in zip(ins, S2)]
    r = rsp_chain(p, co, p2, ["b'", "u'", "w'", "y'"], [q2, q3, q4, q5],
                  [("_om", lambda x: "A. u' e. KEx A. w' e. KEx A. y' e. KEx %s" % A.C2b("E", x, "u'", "w'", "y'")), ("KEx", lambda x: "A. w' e. KEx A. y' e. KEx %s" % A.C2b("E", q2, x, "w'", "y'")),
                   ("KEx", lambda x: "A. y' e. KEx %s" % A.C2b("E", q2, q3, x, "y'")), ("KEx", lambda x: A.C2b("E", q2, q3, q4, x))], insO)
    gO = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), r], G2)
    cz = Ctx(p, (ci.t, "%s e. Z" % ENT2))
    chz = chi + [cz.H]
    insZ = [up(p, x_, s_, [ci.H, cz.H]) for x_, s_ in zip(ins, S2)]
    CZb = lambda q, a, b, r_: "( <. %s , <. %s , <. %s , %s >. >. >. e. Z -> ( %s /\\ %s /\\ %s ) )" % (q, a, b, r_, CLx(a), CLx(b), CLx(r_))
    r = rsp_chain(p, cz, up(p, g(CZ), CZ, chz), ["q0", "d0", "g0", "r0"], [q2, q3, q4, q5],
                  [("_om", lambda x: "A. d0 e. KEx A. g0 e. KEx A. r0 e. KEx %s" % CZb(x, "d0", "g0", "r0")), ("KEx", lambda x: "A. g0 e. KEx A. r0 e. KEx %s" % CZb(q2, x, "g0", "r0")),
                   ("KEx", lambda x: "A. r0 e. KEx %s" % CZb(q2, q3, x, "r0")), ("KEx", lambda x: CZb(q2, q3, q4, x))], insZ)
    gZ = cz.st("mpd", [cz.get("%s e. Z" % ENT2), r], G2)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, G2)), p.st("ex", [gZ], "( %s -> ( %s e. Z -> %s ) )" % (ci.H, ENT2, G2)), un], G2)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXC, G2)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq4.H, BODY2))], "( %s -> A. %s e. KEx %s )" % (cq3.H, q5, BODY2))
    inv2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, A.CLE2(EXC, q2, q3, q4, q5)))
    c.st("jca", [inv1, inv2], KCLEXT_C)
    p.done()


# ------------------------------------------------------------------ kndcl : closed entries after a nested step
CCL = "A. j1 e. %s %s" % (ORC, CLx('( C" ` j1 )'))
MCL = "A. k e. dom M' %s" % CLx("( M' ` k )")
KNDCL_L = []
for _x in list(k52a.CLRM_L) + [A.CLEp("E"), "N e. _V", H_NS, CCL, MDQ, H_85, MCL]:
    if _x not in KNDCL_L:
        KNDCL_L.append(_x)
KNDCL_H = grp(KNDCL_L)
KNDCL_C = CLEq(EXTN)
SBX = {"X": XN1, "Z": XN2}
assert tsub(EXC, SBX) == EXTN
SBM = {"M": "M'"}
KACm = tinst(KAC, SBM)
PHCm = lambda w: tsub(PHC(w), SBM)
KRSX = (("(/) e. _om", MDQ, tsub(TM, SBM)), "A e. KEx")


def gen_kndcl():
    p = P("kndcl", "The environment after a nested step has closed entries when the old environment has, from the closed types of the auxiliary block and of the original constructors and the closed templates.")
    c = Ctx(p, KNDCL_H)
    g = c.get
    used = set(c.H.split()) | set(KNDCL_C.split())
    for v_ in ("p0", "q0", "r0", "d0", "g0"):
        assert v_ not in used, v_
    FV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "w1", "g1", "h1") if v not in used]
    CV = FV[0]
    lift = lambda lab, x, ch: up(p, lab, x, ch)
    cbv = lambda lab, dom, f, a, b: c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (a, b, f(a), f(b)))], "( A. %s e. %s %s <-> A. %s e. %s %s )" % (a, dom, f(a), b, dom, f(b)))],
                                         "A. %s e. %s %s" % (b, dom, f(b)))
    KF = {}
    for k_, v_ in zip(leaves(KACm), [g(MDQ), cbv(g(H_85), "dom M'", lambda x: "( M' ` %s ) e. KEx" % x, "k", "o"), cbv(g(MCL), "dom M'", lambda x: CLx("( M' ` %s )" % x), "k", "o")]):
        KF[k_] = v_
    assert leaves(KACm)[1:] == [tsub(TM, SBM), "A. o e. dom M' %s" % CLx("( M' ` o )")]
    zf = zfs(p, c)

    def restored(c2, ch2, w, wK, wC):
        """( c2.H -> CL ( restored w ) ) from w e. KEx and CL ( w )"""
        f = {k_: lift(v_, k_, ch2) for k_, v_ in KF.items()}
        f["%s e. KEx" % w] = wK
        kr = kasm.apply(p, c2, "krstcl", (KACm, "%s e. KEx" % w), PHCm(w), f)
        B = lambda n: "( %s -> %s )" % (CLf(w, n), CLf(TRp(w), n))
        z = rsp_at(p, c2, "x", "(/)", "_om", B, kr, c2.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"))
        return c2.st("mpd", [wC, z], CLx(TRp(w)))
    HFb = lambda e: CLx(Ae(e))

    def phf(c2):
        fF = c2.st("sseldd", [c2.get(H_NS), c2.get("%s e. N" % CV)], "%s e. %s" % (CV, NF))
        return rsp_at(p, c2, "e", CV, NF, HFb, c2.get(k45d.CLAA), fF)
    hf = ral_intro(p, c, "e", CV, "N", HFb, phf)
    HCb = lambda j: CLx('( C" ` %s )' % j)
    hc = cbv(g(CCL), ORC, HCb, "j1", "j")
    HRb = lambda e: CLx(TRp(KRTe(e)))

    def phr(c2):
        ch2 = [c.H, c2.H]
        rt = rtr_kcm(p, c2, CV, c2.get("%s e. %s" % (CV, NF)), {k_: lift(v_, k_, ch2) for k_, v_ in zf.items()})
        X = KRTe(CV)
        return restored(c2, ch2, X, c2.st("simpld", [rt], "%s e. KEx" % X), c2.st("simprd", [rt], CLx(X)))
    hr = ral_intro(p, c, "e", CV, NF, HRb, phr)
    HLb = lambda j: "( %s /\\ %s /\\ %s )" % (CLx(TRp(RLj(j))), CLx(TRp(RHj(j))), CLx(TRp(RYj(j))))

    def phl(c2):
        ch2 = [c.H, c2.H]
        kcs = rule_kc(p, c2, ch2, zf, CV, c2.get("%s e. %s" % (CV, Mm)))
        out = []
        for (X, kc) in zip((RLj(CV), RHj(CV), RYj(CV)), kcs):
            out.append(restored(c2, ch2, X, c2.st("simpld", [kc], "%s e. KEx" % X), c2.st("simprd", [kc], CLx(X))))
        return c2.st("3jca", out, HLb(CV))
    hl = ral_intro(p, c, "j", CV, Mm, HLb, phl)
    GF3 = lambda a, b, r_: "( %s /\\ %s /\\ %s )" % (CLx(a), CLx(b), CLx(r_))
    (NXs, nx), (NZs, nz) = new_entries(p, c, CV, hf, HFb, hc, HCb, hr, HRb, hl, HLb, CLx, GF3)
    x1V, x2V = sets(p, c, c.get("N e. _V"))
    KH = tinst(KCLEXT_H, SBX)
    fk = {"%s e. _V" % XN1: x1V, "%s e. _V" % XN2: x2V, NXs: nx, NZs: nz}
    assert set(leaves(KH)) == set(fk) | {A.CLEp("E")}, [x[:100] for x in set(leaves(KH)) ^ (set(fk) | {A.CLEp("E")})]
    kasm.apply(p, c, "kclext", KH, KNDCL_C, fk)
    p.done()


# ------------------------------------------------------------------ kndev : the environment after a nested step is an environment
EV, EV1, EV2 = A.EV, A.EV1, A.EV2
KNDEV_L = []
for _x in list(k52a.CLRM_L) + ["E e. %s" % EV, "L e. _om", 'K" e. _om', "N e. _V", H_NS, CJK, MDQ, H_85]:
    if _x not in KNDEV_L:
        KNDEV_L.append(_x)
KNDEV_H = grp(KNDEV_L)
KNDEV_C = "%s e. %s" % (EXTN, EV)
A1N = "( ( 1st ` E ) u. %s )" % XN1
B1N = "( ( 2nd ` E ) u. %s )" % XN2
assert EXTN == "<. %s , %s >." % (A1N, B1N)


def gen_kndev():
    p = P("kndev", "The environment after a nested step is an environment: its new constants are natural numbers with level counts and type expressions, its new rules have expression sides and types.")
    c = Ctx(p, KNDEV_H)
    g = c.get
    used = set(c.H.split()) | set(KNDEV_C.split())
    FV = [v for v in ("k1", "v1", "p1", "q1", "y1", "z1", "x1", "w1", "g1", "h1") if v not in used]
    CV = FV[0]
    lift = lambda lab, x, ch: up(p, lab, x, ch)
    tmo = c.st("sylib", [g(H_85), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( M' ` k ) e. KEx <-> ( M' ` o ) e. KEx ) )")], "( %s <-> %s )" % (H_85, tsub(TM, SBM)))], tsub(TM, SBM))
    KX = {"(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), MDQ: g(MDQ), tsub(TM, SBM): tmo}
    zf = zfs(p, c)
    OK = "( _om X. KEx )"
    KK3 = "( KEx X. ( KEx X. KEx ) )"

    def rex(c2, ch2, w, wK):
        """( c2.H -> restored w e. KEx )"""
        f = {k_: lift(v_, k_, ch2) for k_, v_ in KX.items()}
        f["%s e. KEx" % w] = wK
        return kasm.apply(p, c2, "krstex", tinst(KRSX, {"A": w}), "%s e. KEx" % TRp(w), f)

    def pf(c2):
        eN = c2.get("%s e. N" % CV)
        fF = c2.st("sseldd", [c2.get(H_NS), eN], "%s e. %s" % (CV, NF))
        bd = rsp_at(p, c2, "e", CV, NF, k45d.BDF, c2.get(k45d.FORM), fF)
        aK = c2.st("simp1d", [bd], "%s e. KEx" % Ae(CV))
        io = rsp_at(p, c2, "e", CV, NF, lambda e: "%s e. _om" % Ie(e), c2.get(k45d.IXA), fF)
        return A.opel(p, c2, Ie(CV), io, "<. L , %s >." % Ae(CV), A.opel(p, c2, "L", c2.get("L e. _om"), Ae(CV), aK, "_om", "KEx"), "_om", OK)
    sF = ran_ss(p, c, "e", "N", EFn, EV1, pf, CV)
    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))

    def pc(c2):
        jO = c2.get("%s e. %s" % (CV, ORC))
        jM = c2.st("sseldd", [c2.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), jO], "%s e. %s" % (CV, Mm))
        gcj = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), jM)
        kw = c2.st("simp1d", [c2.st("simprd", [gcj], conj_split(GCo(CV))[1])], "%s e. _om" % Ks(CV))
        cK = rsp_at(p, c2, "j1", CV, ORC, lambda j: '( C" ` %s ) e. KEx' % j, c2.get(CJK), jO)
        return A.opel(p, c2, Ks(CV), kw, '<. L , ( C" ` %s ) >.' % CV, A.opel(p, c2, "L", c2.get("L e. _om"), '( C" ` %s )' % CV, cK, "_om", "KEx"), "_om", OK)
    sC = ran_ss(p, c, "j", ORC, ECn, EV1, pc, CV)

    def pr(c2):
        ch2 = [c.H, c2.H]
        el = c2.get("%s e. %s" % (CV, NF))
        rt = rtr_kcm(p, c2, CV, el, {k_: lift(v_, k_, ch2) for k_, v_ in zf.items()})
        X = KRTe(CV)
        tK = rex(c2, ch2, X, c2.st("simpld", [rt], "%s e. KEx" % X))
        ro = rsp_at(p, c2, "e", CV, NF, lambda e: "( R ` %s ) e. _om" % e, c2.get(k52a.RA), el)
        return A.opel(p, c2, "( R ` %s )" % CV, ro, "<. %s , %s >." % (LR, TRp(X)), A.opel(p, c2, LR, c2.get('K" e. _om'), TRp(X), tK, "_om", "KEx"), "_om", OK)
    sR = ran_ss(p, c, "e", NF, ERn, EV1, pr, CV)

    def pl(c2):
        ch2 = [c.H, c2.H]
        kcs = rule_kc(p, c2, ch2, zf, CV, c2.get("%s e. %s" % (CV, Mm)))
        ks = [rex(c2, ch2, X, c2.st("simpld", [kc], "%s e. KEx" % X)) for (X, kc) in zip((RLj(CV), RHj(CV), RYj(CV)), kcs)]
        L_, H_, Y_ = TRp(RLj(CV)), TRp(RHj(CV)), TRp(RYj(CV))
        hy = A.opel(p, c2, H_, ks[1], Y_, ks[2], "KEx", "KEx")
        lhy = A.opel(p, c2, L_, ks[0], "<. %s , %s >." % (H_, Y_), hy, "KEx", "( KEx X. KEx )")
        return A.opel(p, c2, LR, c2.get('K" e. _om'), "<. %s , <. %s , %s >. >." % (L_, H_, Y_), lhy, "_om", KK3)
    x2s = ran_ss(p, c, "j", Mm, ELn, EV2, pl, CV)
    eE = g("E e. %s" % EV)
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))], "( 1st ` E ) e. ~P %s" % EV1), p.st("elpwi", [], "( ( 1st ` E ) e. ~P %s -> ( 1st ` E ) C_ %s )" % (EV1, EV1))],
              "( 1st ` E ) C_ %s" % EV1)
    e2 = c.st("syl", [c.st("syl", [eE, p.st("xp2nd", [], "( E e. %s -> ( 2nd ` E ) e. ~P %s )" % (EV, EV2))], "( 2nd ` E ) e. ~P %s" % EV2), p.st("elpwi", [], "( ( 2nd ` E ) e. ~P %s -> ( 2nd ` E ) C_ %s )" % (EV2, EV2))],
              "( 2nd ` E ) C_ %s" % EV2)
    u2s = c.st("unssd", [sF, sC], "%s C_ %s" % (U2N, EV1))
    x1s = c.st("unssd", [u2s, sR], "%s C_ %s" % (XN1, EV1))
    a1s = c.st("unssd", [e1, x1s], "%s C_ %s" % (A1N, EV1))
    b1s = c.st("unssd", [e2, x2s], "%s C_ %s" % (B1N, EV2))
    x1V, x2V = sets(p, c, c.get("N e. _V"))
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1N)
    b1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1N)
    pa = c.st("mpbird", [a1s, c.st("syl", [a1V, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (A1N, A1N, EV1, A1N, EV1))], "( %s e. ~P %s <-> %s C_ %s )" % (A1N, EV1, A1N, EV1))], "%s e. ~P %s" % (A1N, EV1))
    pb = c.st("mpbird", [b1s, c.st("syl", [b1V, p.st("elpwg", [], "( %s e. _V -> ( %s e. ~P %s <-> %s C_ %s ) )" % (B1N, B1N, EV2, B1N, EV2))], "( %s e. ~P %s <-> %s C_ %s )" % (B1N, EV2, B1N, EV2))], "%s e. ~P %s" % (B1N, EV2))
    c.st("syl2anc", [pa, pb, p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A1N, EV1, B1N, EV2, EXTN, EV))], KNDEV_C)
    p.done()


if __name__ == "__main__":
    gen_krstcl()
    gen_kclext()
    gen_kndcl()
    gen_kndev()
    open("k87n.msrc", "w").write("\n".join(kh.L) + "\n")
