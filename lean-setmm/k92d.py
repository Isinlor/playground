#!/usr/bin/env python3
"""v2 (k92, fourth part): the branches of a Step 4b label whose recursive
fields have no binders.  kbrz: the image of a label ` X ` under the
branching ` KBr ` is ` ( ( KRp ` <. D , ( 1st ` X ) >. ) X. { (/) } ) ` when
every recursive field of ` X ` 's constructor has no binders ( ` kbrim ` ;
the iterated lambda over no binders of the constant ` 1o ` at the label's
shifted valuation is ` 1o ` , ` kcu0 ` ; ` df-laml ` , ` iunxpconst ` ).
Writes k92d.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from k13b import D1, D2, D3, CD, WD, KPS, up
from k13c import ral_intro, rsp_at
from k24a import KXT, Bo, UT, LB, VQ, BR, RP, NY, KSB, ONE
from k24b import KVQXT_H, LBX, Mm, fo, ut_d3, g3_at, G3, one_fd
from k24n import xtsh2
from k42d import dm_kex
del kh.L[:]

o1 = "( 1st ` X )"
n_ = fo(o1)
E1 = Bo("D", o1)
UTt = UT("D", "T")
XTq = KXT(E1, n_, "S", "Z", UTt)
VQX = VQ("D", "S", "T", "Z", "X")
RPX = RP("D", o1)
DMk = lambda k: "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) )" % (E1, k)
SHk = lambda k: "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (VQX, KSB(n_, k))
XXk = lambda k: "<. %s , <. S , <. %s , %s >. >. >." % (ONE, SHk(k), UTt)
KC0 = lambda k: "( ( KCu ` %s ) ` <. (/) , %s >. )" % (DMk(k), XXk(k))
KCk = lambda k: "( ( KCu ` %s ) ` <. %s , %s >. )" % (DMk(k), NY(DMk(k)), XXk(k))
V0 = "A. k e. %s %s = (/)" % (RPX, NY(DMk("k")))
KBRZ_H = (KVQXT_H, V0)
BRX = "( %s \" { X } )" % BR("D", "S", "T", "Z")
KBRZ_C = "%s = ( %s X. { (/) } )" % (BRX, RPX)


def gen_kbrz():
    p = P("kbrz", "The branches of a label of a declaration with recursive fields, when its constructor's recursive fields have no binders: each recursive position paired with ` (/) ` .")
    c = Ctx(p, KBRZ_H)
    g = c.get
    sS, sT, sD, sZ, xL, g3 = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g(G3)
    H3 = "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)
    h3 = c.st("3jca", [sS, sT, sD], H3)
    BIM = "LamL k e. %s %s" % (RPX, KCk("k"))
    bim = c.st("syl3anc", [h3, sZ, xL, p.st("kbrim", [], "( ( %s /\\ Z e. %s /\\ X e. %s ) -> %s = %s )" % (H3, D2, LB("D", "S", "T", "Z"), BRX, BIM))], "%s = %s" % (BRX, BIM))
    kl = c.st("syl3anc", [h3, sZ, xL, p.st("klbel", [], "( ( %s /\\ Z e. %s /\\ X e. %s ) -> ( %s e. %s /\\ ( 2nd ` X ) e. %s ) )" % (H3, D2, LB("D", "S", "T", "Z"), o1, Mm, LBX(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) e. %s )" % (o1, Mm, LBX(o1)))
    nO, eK, kp = g3_at(p, c, o1, c.st("simpld", [kl], "%s e. %s" % (o1, Mm)), g3)
    ut = ut_d3(p, c)
    vq = kasm.apply(p, c, "kvqxt", KVQXT_H, "( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQX, XTq, VQX, n_), {})
    vx = c.st("simpld", [vq], "%s e. %s" % (VQX, XTq))
    vD = c.st("simpld", [xtsh2(p, c, E1, eK, "Z", sZ, n_, nO, kp, UTt, ut, VQX, vx)], "%s e. %s" % (VQX, D2))
    vf = c.st("syl", [vD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (VQX, D2, VQX))], "%s : _om --> LW" % VQX)
    ordf = c.st("syl", [nO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (n_, n_))], "Ord %s" % n_)
    RPB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (n_, DMk("k"), "( 1st ` ( 1st ` D ) )")
    rpv = c.st("syl2anc", [sD, c.st("a1i", [p.st("fvex", [], "%s e. _V" % o1)], "%s e. _V" % o1),
                           p.st("krpval", [], "( ( D e. _V /\\ %s e. _V ) -> %s = %s )" % (o1, RPX, RPB))], "%s = %s" % (RPX, RPB))
    rps = c.st("sseqtrd", [c.st("a1i", [p.st("ssid", [], "%s C_ %s" % (RPX, RPX))], "%s C_ %s" % (RPX, RPX)), rpv], "%s C_ %s" % (RPX, RPB))
    rpn = c.st("sstrd", [rps, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (RPB, n_))], "%s C_ %s" % (RPB, n_))], "%s C_ %s" % (RPX, n_))
    one = one_fd(p, c)
    used = set(c.H.split()) | set(KBRZ_C.split())
    KV = [v for v in ("u1", "x1", "z1", "p1", "q1") if v not in used][0]

    def pk(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        kR = c2.get("%s e. %s" % (KV, RPX))
        kn = c2.st("sseldd", [L2(rpn, "%s C_ %s" % (RPX, n_)), kR], "%s e. %s" % (KV, n_))
        kO = c2.st("syl2anc", [kn, L2(nO, "%s e. _om" % n_), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, n_, n_, KV))], "%s e. _om" % KV)
        ny = rsp_at(p, c2, "k", KV, RPX, lambda k: "%s = (/)" % NY(DMk(k)), L2(g(V0), V0), kR)
        kss = c2.st("syl2anc", [L2(ordf, "Ord %s" % n_), kn, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (n_, KV, n_, KV, n_))], "%s C_ %s" % (KV, n_))
        kps0 = c2.st("sylc", [kss, L2(kp, KPS(E1, n_)), p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (KV, n_, KPS(E1, n_), KPS(E1, KV)))], KPS(E1, KV))
        ksc = c2.st("mpd", [kn, c2.st("syl", [L2(ordf, "Ord %s" % n_), p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (n_, KV, n_, KV, n_))],
                                      "( %s e. %s -> suc %s C_ %s )" % (KV, n_, KV, n_))], "suc %s C_ %s" % (KV, n_))
        kps1 = c2.st("sylc", [ksc, L2(kp, KPS(E1, n_)), p.st("ssralv", [], "( suc %s C_ %s -> ( %s -> %s ) )" % (KV, n_, KPS(E1, n_), KPS(E1, "suc %s" % KV)))], KPS(E1, "suc %s" % KV))
        dk = dm_kex(p, c2, E1, L2(eK, "%s e. KEx" % E1), KV, kO, kps0, kps1)
        sb = c2.st("simpld", [c2.st("syl2anc", [L2(nO, "%s e. _om" % n_), kn, p.st("ksbk", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (n_, KV, n_, KSB(n_, KV), KV, KSB(n_, KV), n_))],
                                      "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KSB(n_, KV), KV, KSB(n_, KV), n_))], "%s e. _om" % KSB(n_, KV))
        # the shifted valuation is a valuation
        c3 = Ctx(p, (c2.t, "v e. _om"))
        ad = c3.st("syl2anc", [up(p, sb, "%s e. _om" % KSB(n_, KV), [c2.H, c3.H]), c3.get("v e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ v e. _om ) -> ( %s +o v ) e. _om )" % (KSB(n_, KV), KSB(n_, KV)))],
                       "( %s +o v ) e. _om" % KSB(n_, KV))
        vl = c3.st("ffvelcdmd", [up(p, vf, "%s : _om --> LW" % VQX, [c.H, c2.H, c3.H]), ad], "( %s ` ( %s +o v ) ) e. LW" % (VQX, KSB(n_, KV)))
        fm = p.st("fmptd", [vl, p.st("eqid", [], "%s = %s" % (SHk(KV), SHk(KV)))], "( %s -> %s : _om --> LW )" % (c2.H, SHk(KV)))
        em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHk(KV), D2, SHk(KV)))],
                  "( %s e. %s <-> %s : _om --> LW )" % (SHk(KV), D2, SHk(KV)))
        shD = c2.st("mpbird", [fm, c2.st("a1i", [em], "( %s e. %s <-> %s : _om --> LW )" % (SHk(KV), D2, SHk(KV)))], "%s e. %s" % (SHk(KV), D2))
        # the iterated lambda over no binders reads the constant 1o
        x3 = c2.st("opelxpd", [shD, L2(ut, "%s e. %s" % (UTt, D3))], "<. %s , %s >. e. ( %s X. %s )" % (SHk(KV), UTt, D2, D3))
        x2 = c2.st("opelxpd", [L2(sS, "S e. %s" % D1), x3], "<. S , <. %s , %s >. >. e. %s" % (SHk(KV), UTt, WD))
        xin = c2.st("opelxpd", [L2(one, "%s e. ( LW ^m %s )" % (ONE, D2)), x2], "%s e. %s" % (XXk(KV), CD))
        RD = "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (XXk(KV), XXk(KV))
        k0 = c2.st("syl2anc", [xin, dk, p.st("kcu0", [], "( ( %s e. %s /\\ %s e. KEx ) -> %s = %s )" % (XXk(KV), CD, DMk(KV), KC0(KV), RD))], "%s = %s" % (KC0(KV), RD))
        SCM = "<. S , <. %s , %s >. >." % (SHk(KV), UTt)
        o1_ = p.st("mp2an", [kh.mptex(p, ONE), p.st("opex", [], "%s e. _V" % SCM), p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (ONE, SCM, XXk(KV), ONE))], "( 1st ` %s ) = %s" % (XXk(KV), ONE))
        o2_ = p.st("mp2an", [kh.mptex(p, ONE), p.st("opex", [], "%s e. _V" % SCM), p.st("op2ndg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (ONE, SCM, XXk(KV), SCM))], "( 2nd ` %s ) = %s" % (XXk(KV), SCM))
        PT = "<. %s , %s >." % (SHk(KV), UTt)
        o3_ = c2.st("syl2anc", [c2.st("elexd", [L2(sS, "S e. %s" % D1)], "S e. _V"), c2.st("a1i", [p.st("opex", [], "%s e. _V" % PT)], "%s e. _V" % PT),
                                p.st("op2ndg", [], "( ( S e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (PT, SCM, PT))], "( 2nd ` %s ) = %s" % (SCM, PT))
        o4_ = c2.st("syl2anc", [c2.st("a1i", [kh.mptex(p, SHk(KV))], "%s e. _V" % SHk(KV)), c2.st("elexd", [L2(ut, "%s e. %s" % (UTt, D3))], "%s e. _V" % UTt),
                                p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (SHk(KV), UTt, PT, SHk(KV)))], "( 1st ` %s ) = %s" % (PT, SHk(KV)))
        a1 = c2.st("fveq2d", [c2.st("fveq2d", [c2.st("a1i", [o2_], "( 2nd ` %s ) = %s" % (XXk(KV), SCM))], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` %s )" % (XXk(KV), SCM))],
                   "( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) = ( 1st ` ( 2nd ` %s ) )" % (XXk(KV), SCM))
        a2 = c2.st("eqtrd", [a1, c2.st("eqtrd", [c2.st("fveq2d", [o3_], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (SCM, PT)), o4_], "( 1st ` ( 2nd ` %s ) ) = %s" % (SCM, SHk(KV)))],
                   "( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) = %s" % (XXk(KV), SHk(KV)))
        rd = c2.st("fveq12d", [c2.st("a1i", [o1_], "( 1st ` %s ) = %s" % (XXk(KV), ONE)), a2], "%s = ( %s ` %s )" % (RD, ONE, SHk(KV)))
        on = c2.st("syl2anc", [shD, c2.st("a1i", [p.st("1oex", [], "1o e. _V")], "1o e. _V"),
                               p.st("fvmptg", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % SHk(KV)), p.st("eqid", [], "%s = %s" % (ONE, ONE))], "( ( %s e. %s /\\ 1o e. _V ) -> ( %s ` %s ) = 1o )" % (SHk(KV), D2, ONE, SHk(KV)))],
                   "( %s ` %s ) = 1o" % (ONE, SHk(KV)))
        k01 = c2.st("eqtrd", [c2.st("eqtrd", [k0, rd], "%s = ( %s ` %s )" % (KC0(KV), ONE, SHk(KV))), on], "%s = 1o" % KC0(KV))
        kk0 = c2.st("syl", [ny, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NY(DMk(KV)), KCk(KV), KC0(KV)))], "%s = %s" % (KCk(KV), KC0(KV)))
        return c2.st("eqtrd", [kk0, k01], "%s = 1o" % KCk(KV))
    al = ral_intro(p, c, "k", KV, RPX, lambda k: "%s = 1o" % KCk(k), pk)
    L1 = "LamL k e. %s 1o" % RPX
    le = c.st("syl", [al, p.st("lamleq", [], "( A. k e. %s %s = 1o -> %s = %s )" % (RPX, KCk("k"), BIM, L1))], "%s = %s" % (BIM, L1))
    IU = "U_ k e. %s ( { k } X. 1o )" % RPX
    dl = p.st("df-laml", [], "%s = %s" % (L1, IU))
    xc = p.st("iunxpconst", [], "%s = ( %s X. 1o )" % (IU, RPX))
    x1o = p.st("xpeq2i", [p.st("df1o2", [], "1o = { (/) }")], "( %s X. 1o ) = ( %s X. { (/) } )" % (RPX, RPX))
    lx = p.st("eqtri", [p.st("eqtri", [dl, xc], "%s = ( %s X. 1o )" % (L1, RPX)), x1o], "%s = ( %s X. { (/) } )" % (L1, RPX))
    c.st("eqtrd", [c.st("eqtrd", [bim, le], "%s = %s" % (BRX, L1)), c.st("a1i", [lx], "%s = ( %s X. { (/) } )" % (L1, RPX))], KBRZ_C)
    p.done()


if __name__ == "__main__":
    gen_kbrz()
    open("k92d.msrc", "w").write("\n".join(kh.L) + "\n")
