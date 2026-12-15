#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), third part:
` kcbtree ` : at a valuation ` z ` of a constructor's binders, a coherent
tree built from the constructor's label with the root index values of the
constructor's result type at ` z ` , equal to the constructor's value in
the Type case.  The proof is k28p's ` kvcbtyp ` with the tree kept: the
explicit children in the Type case, children chosen by ` ac6sg ` among the
coherent trees the branches ask for in the Prop case.  Writes k30c.msrc."""
import inspect
import kh
from kh import P
from k13b import trep
import k28p

HOLD = {}


def kcbtree_terms():
    """the statement of kcbtree: hypotheses k28p.KVCB_H , conclusion A. q e. XTC TGT ( q )"""
    from k28p import LABz, SHv, BR, CO, CY, CHV, EVu, FCx, Z0J, Aa, NN, R0, KXT, PAR, Wy_, KCHCB_C, FI, FIh, Gj, Bj, XTC
    from kasm import tsub
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    COv = CO("D", "S", "T", SHv)
    Z0j = tsub(Z0J, {"A": Aa, "N": NN, "F": FI, "R": "z", "G": Gj, "B": Bj})
    PW = PAR("D", Z0j)
    CYZ = CY("D", "S", "T", Z0j)
    E0 = "%s = (/)" % EVu
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)
    TRF = lambda f_: "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, f_)
    CHB = lambda f_, y_: "( %s /\\ ( %s ` %s ) e. %s /\\ ( -. %s -> ( %s ` %s ) = %s ) )" % (tsub(trep(KCHCB_C, FI, FIh), {"y": y_}), f_, y_, CY("D", "S", "T", tsub(Wy_, {"y": y_})), E0, f_, y_, CH(y_))
    CHG = lambda f_: "A. y e. %s %s" % (BX, CHB(f_, "y"))
    PHf = lambda f_: "( %s e. %s /\\ ( -. %s -> ( %s ` z ) = %s ) /\\ %s )" % (TRF(f_), CYZ, E0, FCx, TRF(f_), CHG(f_))
    MBX = "( %s ^m %s )" % (COv, BX)
    TGE = "E. g e. %s %s" % (MBX, PHf("g"))
    SHvv = SHv
    TGX = "( %s e. %s /\\ %s = %s )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), PW, SHvv)
    TGT = "( %s /\\ %s )" % (TGX, TGE)
    return dict(BX=BX, COv=COv, Z0j=Z0j, PW=PW, CYZ=CYZ, E0=E0, CH=CH, TRF=TRF, CHB=CHB, CHG=CHG, PHf=PHf, MBX=MBX, TGE=TGE, TGX=TGX, TGT=TGT, XTC=XTC)


def _src():
    src = inspect.getsource(k28p.gen_kvcbtyp)
    src = src.replace("def gen_kvcbtyp():", "def gen_kcbtree():", 1)
    src = src.replace('p = P("kvcbtyp", "The value of a constructor of an inductive declaration with recursive fields lies in the value of its type.")',
                      'p = P("kcbtree", "At a valuation of the binders of a constructor of an inductive declaration with recursive fields: a coherent tree with the constructor\'s label and the root index values of the result type, which is the constructor\'s value when the type is not a proposition.")', 1)
    a = '        CYZ = CY("D", "S", "T", Z0j)\n'
    assert a in src
    src = src.replace(a, a + '''        TRF = lambda f_: "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, f_)
        KCH2 = trep(KCHCB_C, FI, FIh)
        CHB = lambda f_, y_: "( %s /\\\\ ( %s ` %s ) e. %s /\\\\ ( -. %s -> ( %s ` %s ) = %s ) )" % (tsub(KCH2, {"y": y_}), f_, y_, CY("D", "S", "T", tsub(Wy_, {"y": y_})), E0, f_, y_, CH(y_))
        CHG = lambda f_: "A. y e. %s %s" % (BX, CHB(f_, "y"))
        PHf = lambda f_: "( %s e. %s /\\\\ ( -. %s -> ( %s ` z ) = %s ) /\\\\ %s )" % (TRF(f_), CYZ, E0, FCx, TRF(f_), CHG(f_))
        HOLD["CHG"] = CHG
        MBX = "( %s ^m %s )" % (COv, BX)
        TGE = "E. g e. %s %s" % (MBX, PHf("g"))
        TGX = "( %s e. %s /\\\\ %s = %s )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), PW, SHv)
        TGT = "( %s /\\\\ %s )" % (TGX, TGE)
        HOLD["TGT"] = TGT
        HOLD["TGE"], HOLD["Z0j"], HOLD["PW"], HOLD["SHv"] = TGE, Z0j, PW, SHv
        RSC = lambda F_: p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s <-> %s ) )" % (F_, PHf("g"), PHf(F_)))], "( ( %s e. %s /\\\\ %s ) -> %s )" % (F_, MBX, PHf(F_), TGE))
''', 1)
    b = '        gT = c4.st("eleqtrrd", [c4.st("eqeltrd", [fcT, trC], "( %s ` z ) e. %s" % (FCx, CYZ)), fiT], GOAL)\n'
    assert b in src
    src = src.replace(b, '''        fcm = c4.st("eqtr4d", [fcT, tre], "( %s ` z ) = %s" % (FCx, TRm))
        assert TRm == TRF(Fm)
        def pchg4(c9):
            ch9 = ch4 + [c9.H]
            yB = c9.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c9, ch9, "y", yB)
            fw2 = c9.st("eqtrd", [fw, c9.st("iffalsed", [up(p, c4.get("-. %s" % E0), "-. %s" % E0, [c4.H, c9.H])], "%s = %s" % (IFZ(Wb), CY("D", "S", "T", Wb)))], "( %s ` %s ) = %s" % (FI, Wb, CY("D", "S", "T", Wb)))
            inC = c9.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), CY("D", "S", "T", Wb)))
            FMY = "( %s ` y ) = %s" % (Fm, CH("y"))
            fy = c9.st("sylc", [up(p, fmy, "A. y e. %s %s" % (BX, FMY), [c4.H, c9.H]), yB, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, FMY, BX, FMY))], FMY)
            kcy0 = c9.st("sylc", [up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), [c2.H, c4.H, c9.H]), yB, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, KCHCB_C, BX, KCHCB_C))], KCHCB_C)
            kcy, _ = rw(p, c9, kcy0, KCHCB_C, up(p, fihe, "%s = %s" % (FI, FIh), [c2.H, c4.H, c9.H]), FI, FIh)
            return c9.st("3jca", [kcy, c9.st("eqeltrd", [fy, inC], "( %s ` y ) e. %s" % (Fm, CY("D", "S", "T", Wb))), c9.st("a1d", [fy], "( -. %s -> %s )" % (E0, FMY))], CHB(Fm, "y"))
        chg4 = ral_intro(p, c4, "y", "y", BX, lambda y_: CHB(Fm, y_), pchg4)
        phm = c4.st("3jca", [km, c4.st("a1d", [fcm], "( -. %s -> ( %s ` z ) = %s )" % (E0, FCx, TRm)), chg4], PHf(Fm))
        gT = c4.st("syl2anc", [fmM, phm, RSC(Fm)], TGE)
''', 1)
    d = '        gP = c5.st("mpd", [exf, p.st("exlimdv", [p.st("ex", [gP1], "( %s -> ( %s -> %s ) )" % (c5.H, AC[len("E. f "):], GOAL))], "( %s -> ( %s -> %s ) )" % (c5.H, AC, GOAL))], GOAL)\n'
    assert d in src
    src = src.replace(d, '''        e10 = up(p, c5.get(E0), E0, [c5.H, c10.H])
        pf_ = c10.st("syl", [e10, p.st("pm2.24", [], "( %s -> ( -. %s -> ( %s ` z ) = %s ) )" % (E0, E0, FCx, TRF("f")))], "( -. %s -> ( %s ` z ) = %s )" % (E0, FCx, TRF("f")))
        def pchg10(c11):
            bB = c11.get("b e. %s" % BX)
            fy = rsp_at(p, c11, "y", "b", BX, lambda y_: "( f ` %s ) e. %s" % (y_, CY("D", "S", "T", tsub(Wy_, {"y": y_}))), up(p, fA, "A. y e. %s %s" % (BX, CYfy), [c10.H, c11.H]), bB)
            e11 = up(p, c5.get(E0), E0, [c5.H, c10.H, c11.H])
            pf2 = c11.st("syl", [e11, p.st("pm2.24", [], "( %s -> ( -. %s -> ( f ` b ) = %s ) )" % (E0, E0, CH("b")))], "( -. %s -> ( f ` b ) = %s )" % (E0, CH("b")))
            kcb0 = rsp_at(p, c11, "y", "b", BX, lambda y_: tsub(KCHCB_C, {"y": y_}), up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), [c2.H, c5.H, c10.H, c11.H]), bB)
            kcb, _ = rw(p, c11, kcb0, tsub(KCHCB_C, {"y": "b"}), up(p, fihe, "%s = %s" % (FI, FIh), [c2.H, c5.H, c10.H, c11.H]), FI, FIh)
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
    assert e in src
    i = src.index(e)
    src = src[:i] + '''        ge = p.st("pm2.61dan", [gP, gT], "( %s -> %s )" % (c2.H, TGE))
        return c2.st("jca", [c2.st("jca", [z0X, pe0], TGX), ge], TGT)
    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: trep(HOLD["TGT"], "z", q), pz)
    p.done()
'''
    # drop the unused typing branches' last steps that refer to GOAL
    for x in ('        gP1 = c10.st("eqeltrd", [fcP, gP0], GOAL)\n',):
        assert x in src
        src = src.replace(x, "", 1)
    return src


def gen_kcbtree():
    ns = dict(vars(k28p))
    ns.update(HOLD=HOLD, trep=trep, P=P)
    exec(_src(), ns)
    ns["gen_kcbtree"]()
    t = kcbtree_terms()
    assert t["TGT"] == HOLD["TGT"], "kcbtree terms"


if __name__ == "__main__":
    gen_kcbtree()
    open("k30c.msrc", "w").write("\n".join(kh.L) + "\n")
