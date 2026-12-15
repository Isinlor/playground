#!/usr/bin/env python3
"""Step 4c, M5 (k44, third part): ` kmcbtree ` (k30c's ` kcbtree ` for a
mutual block): at a valuation ` z ` of the binders of constructor ` J ` , a
coherent tree of ` J ` 's owner built from the constructor's label with the
root index values of the constructor's result type at ` z ` , equal to the
constructor's value in the Type case; each child is a coherent tree of its
branch's target former.  The proof is k43g's ` kmvcbtyp ` with the tree
kept (k30c's transformation of k28p's ` kvcbtyp ` , with the children's
values and coherent trees at their target formers).  Writes k44c.msrc."""
import inspect
import kh
from kh import P
from k13b import trep
from kasm import tsub
import k43g

HOLD = {}
TGy = k43g.TGy
FIt, FIth = k43g.FIt, k43g.FIth


def kmcbtree_terms():
    """the statement of kmcbtree: hypotheses k43g.KVCB_H , conclusion A. q e. XTC TGT ( q )"""
    from k43g import LABz, SHv, BR, CO, CY, CHV, EVu, FCx, Z0J, Aa, NN, OJ, R0, KXT, PAR, Wy_, KCHCB_C, Gj, Bj, XTC, MCY, FI
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    COv = CO("D", "S", "T", SHv)
    Z0j = tsub(Z0J, {"A": Aa, "N": NN, "F": FI, "R": "z", "G": Gj, "B": Bj, "E": OJ})
    PW = PAR("D", Z0j)
    CYZ = CY("D", "S", "T", Z0j)
    E0 = "%s = (/)" % EVu
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)
    TRF = lambda f_: "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, f_)
    KCH2 = trep(KCHCB_C, FIt(TGy("y")), FIth(TGy("y")))
    CHB = lambda f_, y_: "( %s /\\ ( %s ` %s ) e. %s /\\ ( -. %s -> ( %s ` %s ) = %s ) )" % (tsub(KCH2, {"y": y_}), f_, y_, MCY("D", "S", "T", tsub(Wy_, {"y": y_}), TGy(y_)), E0, f_, y_, CH(y_))
    CHG = lambda f_: "A. y e. %s %s" % (BX, CHB(f_, "y"))
    PHf = lambda f_: "( %s e. %s /\\ ( -. %s -> ( %s ` z ) = %s ) /\\ %s )" % (TRF(f_), CYZ, E0, FCx, TRF(f_), CHG(f_))
    MBX = "( %s ^m %s )" % (COv, BX)
    TGE = "E. g e. %s %s" % (MBX, PHf("g"))
    TGX = "( %s e. %s /\\ %s = %s )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), PW, SHv)
    TGT = "( %s /\\ %s )" % (TGX, TGE)
    return dict(BX=BX, COv=COv, Z0j=Z0j, PW=PW, CYZ=CYZ, E0=E0, CH=CH, TRF=TRF, CHB=CHB, CHG=CHG, PHf=PHf, MBX=MBX, TGE=TGE, TGX=TGX, TGT=TGT, XTC=XTC)


def _src():
    src = inspect.getsource(k43g.gen_kmvcbtyp)
    src = src.replace("def gen_kmvcbtyp():", "def gen_kmcbtree():", 1)
    old = 'p = P("kmvcbtyp", "The value of a constructor of a mutual block with recursive fields lies in the value of its type.")'
    assert old in src
    src = src.replace(old, 'p = P("kmcbtree", "At a valuation of the binders of a constructor of a mutual block: a coherent tree of the constructor\'s owner with the '
                      'constructor\'s label and the root index values of the result type, which is the constructor\'s value in the Type case, its children coherent '
                      'trees of their target formers.")', 1)
    a = '        CYZ = CY("D", "S", "T", Z0j)\n'
    assert src.count(a) == 1
    src = src.replace(a, a + '''        TRF = lambda f_: "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, f_)
        KCH2 = trep(KCHCB_C, FIt(TGy("y")), FIth(TGy("y")))
        CHB = lambda f_, y_: "( %s /\\\\ ( %s ` %s ) e. %s /\\\\ ( -. %s -> ( %s ` %s ) = %s ) )" % (tsub(KCH2, {"y": y_}), f_, y_, MCY("D", "S", "T", tsub(Wy_, {"y": y_}), TGy(y_)), E0, f_, y_, CH(y_))
        CHG = lambda f_: "A. y e. %s %s" % (BX, CHB(f_, "y"))
        PHf = lambda f_: "( %s e. %s /\\\\ ( -. %s -> ( %s ` z ) = %s ) /\\\\ %s )" % (TRF(f_), CYZ, E0, FCx, TRF(f_), CHG(f_))
        HOLD["CHG"] = CHG
        MBX = "( %s ^m %s )" % (COv, BX)
        TGE = "E. g e. %s %s" % (MBX, PHf("g"))
        TGX = "( %s e. %s /\\\\ %s = %s )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), PW, SHv)
        TGT = "( %s /\\\\ %s )" % (TGX, TGE)
        HOLD["TGT"] = TGT
        RSC = lambda F_: p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s <-> %s ) )" % (F_, PHf("g"), PHf(F_)))], "( ( %s e. %s /\\\\ %s ) -> %s )" % (F_, MBX, PHf(F_), TGE))

        def fith_at(cc, y_):
            """( H -> FIt ( target of y_ ) = FIth ( target of y_ ) )"""
            e_ = TGy(y_)
            fe = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (FIt(e_)[len("( z e. %s |-> " % D2):-2], FIth(e_)[len("( h e. %s |-> " % D2):-2]))], "%s = %s" % (FIt(e_), FIth(e_)))
            return cc.st("a1i", [fe], "%s = %s" % (FIt(e_), FIth(e_)))
''', 1)
    b = '        gT = c4.st("eleqtrrd", [c4.st("eqeltrd", [fcT, trC], "( %s ` z ) e. %s" % (FCx, CYZ)), fiT], GOAL)\n'
    assert src.count(b) == 1
    src = src.replace(b, '''        fcm = c4.st("eqtr4d", [fcT, tre], "( %s ` z ) = %s" % (FCx, TRm))
        assert TRm == TRF(Fm)

        def pchg4(c9):
            ch9 = ch4 + [c9.H]
            yB = c9.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c9, ch9, "y", yB)
            CYW = MCY("D", "S", "T", Wb, TGy("y"))
            fw2 = c9.st("eqtrd", [fw, c9.st("iffalsed", [up(p, c4.get("-. %s" % E0), "-. %s" % E0, [c4.H, c9.H])], "%s = %s" % (IFZt(TGy("y"), Wb), CYW))], "( %s ` %s ) = %s" % (FIt(TGy("y")), Wb, CYW))
            inC = c9.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), CYW))
            FMY = "( %s ` y ) = %s" % (Fm, CH("y"))
            fy = c9.st("sylc", [up(p, fmy, "A. y e. %s %s" % (BX, FMY), [c4.H, c9.H]), yB, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, FMY, BX, FMY))], FMY)
            kcy0 = c9.st("sylc", [up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), [c2.H, c4.H, c9.H]), yB, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, KCHCB_C, BX, KCHCB_C))], KCHCB_C)
            kcy, _ = rw(p, c9, kcy0, KCHCB_C, fith_at(c9, "y"), FIt(TGy("y")), FIth(TGy("y")))
            return c9.st("3jca", [kcy, c9.st("eqeltrd", [fy, inC], "( %s ` y ) e. %s" % (Fm, CYW)), c9.st("a1d", [fy], "( -. %s -> %s )" % (E0, FMY))], CHB(Fm, "y"))
        chg4 = ral_intro(p, c4, "y", "y", BX, lambda y_: CHB(Fm, y_), pchg4)
        phm = c4.st("3jca", [km, c4.st("a1d", [fcm], "( -. %s -> ( %s ` z ) = %s )" % (E0, FCx, TRm)), chg4], PHf(Fm))
        gT = c4.st("syl2anc", [fmM, phm, RSC(Fm)], TGE)
''', 1)
    d = '        gP = c5.st("mpd", [exf, p.st("exlimdv", [p.st("ex", [gP1], "( %s -> ( %s -> %s ) )" % (c5.H, AC[len("E. f "):], GOAL))], "( %s -> ( %s -> %s ) )" % (c5.H, AC, GOAL))], GOAL)\n'
    assert src.count(d) == 1
    src = src.replace(d, '''        e10 = up(p, c5.get(E0), E0, [c5.H, c10.H])
        pf_ = c10.st("syl", [e10, p.st("pm2.24", [], "( %s -> ( -. %s -> ( %s ` z ) = %s ) )" % (E0, E0, FCx, TRF("f")))], "( -. %s -> ( %s ` z ) = %s )" % (E0, FCx, TRF("f")))

        def pchg10(c11):
            bB = c11.get("b e. %s" % BX)
            fy = rsp_at(p, c11, "y", "b", BX, lambda y_: "( f ` %s ) e. %s" % (y_, MCY("D", "S", "T", tsub(Wy_, {"y": y_}), TGy(y_))), up(p, fA, "A. y e. %s %s" % (BX, CYfy), [c10.H, c11.H]), bB)
            e11 = up(p, c5.get(E0), E0, [c5.H, c10.H, c11.H])
            pf2 = c11.st("syl", [e11, p.st("pm2.24", [], "( %s -> ( -. %s -> ( f ` b ) = %s ) )" % (E0, E0, CH("b")))], "( -. %s -> ( f ` b ) = %s )" % (E0, CH("b")))
            kcb0 = rsp_at(p, c11, "y", "b", BX, lambda y_: tsub(KCHCB_C, {"y": y_}), up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), [c2.H, c5.H, c10.H, c11.H]), bB)
            kcb, _ = rw(p, c11, kcb0, tsub(KCHCB_C, {"y": "b"}), fith_at(c11, "b"), FIt(TGy("b")), FIth(TGy("b")))
            return c11.st("3jca", [kcb, fy, pf2], CHB("f", "b"))
        chg10b = ral_intro(p, c10, "b", "b", BX, lambda b_: CHB("f", b_), pchg10)
        cbv10 = p.st("cbvralvw", [p.st("!cong", [], "( b = y -> ( %s <-> %s ) )" % (CHB("f", "b"), CHB("f", "y")))], "( A. b e. %s %s <-> %s )" % (BX, CHB("f", "b"), CHG("f")))
        chg10 = c10.st("sylib", [chg10b, cbv10], CHG("f"))
        phf = c10.st("3jca", [kf, pf_, chg10], PHf("f"))
        gP1 = c10.st("syl2anc", [fM, phf, RSC("f")], TGE)
        gP = c5.st("mpd", [exf, p.st("exlimdv", [p.st("ex", [gP1], "( %s -> ( %s -> %s ) )" % (c5.H, AC[len("E. f "):], TGE))], "( %s -> ( %s -> %s ) )" % (c5.H, AC, TGE))], TGE)
''', 1)
    e = '''        gg = p.st("pm2.61dan", [gP, gT], "( %s -> %s )" % (c2.H, GOAL))
        return c2.st("eleqtrrd", [gg, kib], "( %s ` z ) e. %s" % (FCx, KIg(Bj, "z", "U")))
    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), pz)
'''
    assert src.count(e) == 1
    i = src.index(e)
    src = src[:i] + '''        ge = p.st("pm2.61dan", [gP, gT], "( %s -> %s )" % (c2.H, TGE))
        return c2.st("jca", [c2.st("jca", [z0X, pe0], TGX), ge], TGT)
    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: trep(HOLD["TGT"], "z", q), pz)
    p.done()
'''
    x = '        gP1 = c10.st("eqeltrd", [fcP, gP0], GOAL)\n'
    assert src.count(x) == 1
    src = src.replace(x, "", 1)
    return src


def gen_kmcbtree():
    ns = dict(vars(k43g))
    ns.update(HOLD=HOLD, trep=trep, P=P)
    exec(_src(), ns)
    ns["gen_kmcbtree"]()
    t = kmcbtree_terms()
    assert t["TGT"] == HOLD["TGT"], "kmcbtree terms"


if __name__ == "__main__":
    gen_kmcbtree()
    open("k44c.msrc", "w").write("\n".join(kh.L) + "\n")
