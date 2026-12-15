#!/usr/bin/env python3
"""v3 copy of k96i (the formers' values ` AX ` applied to the parameters): ktytrwp, the type of rule ` J ` takes at the
restored constant values ` V ` and a valuation ` W ` the value it takes at
the auxiliary model ` U ` and a valuation ` W' ` whose motive of the owner
` O ( J ) ` is the converted motive ( k72c's ` MCV ` ) and whose major
premise's value is the converted one (the identity for an original owner,
` L' ` at the owner otherwise, with ` KTw ` undoing it).  With no indices
the type's body is the motive applied to the major premise ( ` kiat ` ,
` kirs ` , ` kaw0 ` , ` kibt ` ); at an auxiliary owner the converted motive
applied to the converted major premise is the motive at its conversion
( ` lamlbeta ` ).  Writes k106j.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
from k13b import up, rw
from k63a import D1, D2, D3
from k105b import MCV, AX
from k44t import YBr, MAJt, FMm, CODt
from k44b import QJ, OJ
from k16a import RS
del kh.L[:]

KTW = k92b.KTW

KIg = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
MV, MU = KIg(MAJt, "W", "V"), KIg(MAJt, "W'", "U")
LO = "( L' ` %s )" % OJ
JCVO = lambda y: "if ( %s e. N , %s , ( %s ` %s ) )" % (OJ, y, LO, y)
HMO = "( W' ` %s ) = %s" % (FMm, MCV(OJ, "( W ` %s )" % FMm))
HMJ = "%s = %s" % (MU, JCVO(MV))
HJO = "( -. %s e. N -> ( ( %s ` %s ) e. %s /\\ %s = %s ) )" % (OJ, LO, MV, AX("U", OJ), KTW("( %s ` %s )" % (LO, MV)), MV)
KTYTR_H = ((("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), ("W e. %s" % D2, "W' e. %s" % D2, "%s = (/)" % QJ), ("%s e. KEx" % CODt, "%s e. KEx" % MAJt, "%s e. _om" % FMm)),
           (HMO, HMJ, HJO))
KTYTR_C = "%s = %s" % (KIg(YBr, "W", "V"), KIg(YBr, "W'", "U"))


def gen_ktytrw():
    p = P("ktytrwp", "v3: the type of a rule takes at the restored constant values the value it takes at the auxiliary model and a valuation with the converted motive of the owner and "
          "the converted major premise.")
    c = Ctx(p, KTYTR_H)
    g = c.get
    sS, sU, sV, wD, w2D, q0 = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g("W e. %s" % D2), g("W' e. %s" % D2), g("%s = (/)" % QJ)
    cK, mK, fO = g("%s e. KEx" % CODt), g("%s e. KEx" % MAJt), g("%s e. _om" % FMm)
    MO = "<. (/) , %s >." % FMm
    RSt = RS(CODt, QJ, MO)
    assert YBr == "<. 3o , <. %s , %s >. >." % (RSt, MAJt)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    qO = c.st("eqeltrd", [q0, z0], "%s e. _om" % QJ)
    SPA0 = "A. o e. (/) ( 1st ` ( %s KSp o ) ) = 3o" % CODt
    SPAQ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (QJ, CODt)
    spa = c.st("mpbiri", [p.st("ral0", [], SPA0), c.st("syl", [q0, p.st("raleq", [], "( %s = (/) -> ( %s <-> %s ) )" % (QJ, SPAQ, SPA0))], "( %s <-> %s )" % (SPAQ, SPA0))], SPAQ)
    moK = c.st("syl", [fO, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FMm, MO))], "%s e. KEx" % MO)

    def val(Wv, wl, X, Xl):
        """( c.H -> KIg ( YBr , Wv , X ) = ( ( Wv ` FMm ) " { KIg ( MAJt , Wv , X ) } ) )"""
        V3 = "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, Wv, D2, X, D3)
        v3 = c.st("3jca", [sS, wl, Xl], V3)
        MW = KIg(MAJt, Wv, X)
        ka = c.st("syl", [v3, p.st("kiat", [p.st("fvex", [], "%s e. _V" % RSt), p.st("fvex", [], "%s e. _V" % MAJt)],
                                   "( %s -> %s = ( %s \" { %s } ) )" % (V3, KIg(YBr, Wv, X), KIg(RSt, Wv, X), MW))],
                  "%s = ( %s \" { %s } )" % (KIg(YBr, Wv, X), KIg(RSt, Wv, X), MW))
        IV = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODt, KIg("( %s KAg w )" % CODt, Wv, X))
        AWQ = "( KAw ` <. %s , <. %s , %s >. >. )" % (KIg(MO, Wv, X), QJ, IV)
        RSO = "( %s e. KEx /\\ %s = %s )" % (RSt, KIg(RSt, Wv, X), AWQ)
        kr = c.st("syl2anc", [c.st("jca", [v3, moK], "( %s /\\ %s e. KEx )" % (V3, MO)), c.st("3jca", [cK, qO, spa], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODt, QJ, SPAQ)),
                              p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (V3, MO, CODt, QJ, SPAQ, RSO))], RSO)
        kv = c.st("simprd", [kr], "%s = %s" % (KIg(RSt, Wv, X), AWQ))
        AW0 = "( KAw ` <. %s , <. (/) , %s >. >. )" % (KIg(MO, Wv, X), IV)
        e1 = c.st("fveq2d", [c.st("opeq2d", [c.st("opeq1d", [q0], "<. %s , %s >. = <. (/) , %s >." % (QJ, IV, IV))], "<. %s , <. %s , %s >. >. = <. %s , <. (/) , %s >. >." % (KIg(MO, Wv, X), QJ, IV, KIg(MO, Wv, X), IV))],
                  "%s = %s" % (AWQ, AW0))
        ivD = c.st("syl2anc", [v3, c.st("elexd", [cK], "%s e. _V" % CODt), p.st("kargsd2", [], "( ( %s /\\ %s e. _V ) -> %s e. %s )" % (V3, CODt, IV, D2))], "%s e. %s" % (IV, D2))
        e2 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIg(MO, Wv, X))], "%s e. _V" % KIg(MO, Wv, X)), ivD,
                              p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KIg(MO, Wv, X), IV, D2, AW0, KIg(MO, Wv, X)))], "%s = %s" % (AW0, KIg(MO, Wv, X)))
        WF = "( %s ` %s )" % (Wv, FMm)
        e3 = c.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FMm)], "( %s -> %s = %s )" % (V3, KIg(MO, Wv, X), WF))], "%s = %s" % (KIg(MO, Wv, X), WF))
        rv = c.st("eqtrd", [c.st("3eqtrd", [kv, e1, e2], "%s = %s" % (KIg(RSt, Wv, X), KIg(MO, Wv, X))), e3], "%s = %s" % (KIg(RSt, Wv, X), WF))
        return c.st("eqtrd", [ka, c.st("imaeq1d", [rv], "( %s \" { %s } ) = ( %s \" { %s } )" % (KIg(RSt, Wv, X), MW, WF, MW))], "%s = ( %s \" { %s } )" % (KIg(YBr, Wv, X), WF, MW))
    vV = val("W", wD, "V", sV)
    vU = val("W'", w2D, "U", sU)
    WF, W2F = "( W ` %s )" % FMm, "( W' ` %s )" % FMm
    IMV, IMU = "( %s \" { %s } )" % (WF, MV), "( %s \" { %s } )" % (W2F, MU)
    MC = MCV(OJ, WF)
    e1 = c.st("imaeq12d", [g(HMO), c.st("sneqd", [g(HMJ)], "{ %s } = { %s }" % (MU, JCVO(MV)))], "%s = ( %s \" { %s } )" % (IMU, MC, JCVO(MV)))
    # an original owner
    cN = Ctx(p, (c.t, "%s e. N" % OJ))
    oN = cN.get("%s e. N" % OJ)
    eN = cN.st("imaeq12d", [cN.st("iftrued", [oN], "%s = %s" % (MC, WF)), cN.st("sneqd", [cN.st("iftrued", [oN], "%s = %s" % (JCVO(MV), MV))], "{ %s } = { %s }" % (JCVO(MV), MV))],
               "( %s \" { %s } ) = %s" % (MC, JCVO(MV), IMV))
    # an auxiliary owner
    cA = Ctx(p, (c.t, "-. %s e. N" % OJ))
    nN = cA.get("-. %s e. N" % OJ)
    LM = MC[MC.index("LamL x' e. "):-2]
    LV = "( %s ` %s )" % (LO, MV)
    assert LM == "LamL x' e. %s ( %s \" { %s } )" % (AX("U", OJ), WF, KTW("x'")), LM[:300]
    hj = cA.st("mpd", [nN, up(p, g(HJO), HJO, [c.H, cA.H])], "( %s e. %s /\\ %s = %s )" % (LV, AX("U", OJ), KTW(LV), MV))
    lb = cA.st("syl", [cA.st("simpld", [hj], "%s e. %s" % (LV, AX("U", OJ))),
                       p.st("lamlbeta", [p.st("!cong", [], "( x' = %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (LV, WF, KTW("x'"), WF, KTW(LV)))],
                            "( %s e. %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (LV, AX("U", OJ), LM, LV, WF, KTW(LV)))], "( %s \" { %s } ) = ( %s \" { %s } )" % (LM, LV, WF, KTW(LV)))
    kt = cA.st("imaeq2d", [cA.st("sneqd", [cA.st("simprd", [hj], "%s = %s" % (KTW(LV), MV))], "{ %s } = { %s }" % (KTW(LV), MV))], "( %s \" { %s } ) = %s" % (WF, KTW(LV), IMV))
    e2 = cA.st("imaeq12d", [cA.st("iffalsed", [nN], "%s = %s" % (MC, LM)), cA.st("sneqd", [cA.st("iffalsed", [nN], "%s = %s" % (JCVO(MV), LV))], "{ %s } = { %s }" % (JCVO(MV), LV))],
               "( %s \" { %s } ) = ( %s \" { %s } )" % (MC, JCVO(MV), LM, LV))
    eA = cA.st("3eqtrd", [e2, lb, kt], "( %s \" { %s } ) = %s" % (MC, JCVO(MV), IMV))
    eO = p.st("pm2.61dan", [eN, eA], "( %s -> ( %s \" { %s } ) = %s )" % (c.H, MC, JCVO(MV), IMV))
    c.st("eqtr4d", [vV, c.st("eqtrd", [c.st("eqtrd", [vU, e1], "%s = ( %s \" { %s } )" % (KIg(YBr, "W'", "U"), MC, JCVO(MV))), eO], "%s = %s" % (KIg(YBr, "W'", "U"), IMV))], KTYTR_C)
    p.done()


if __name__ == "__main__":
    gen_ktytrw()
    open("k106j.msrc", "w").write("\n".join(kh.L) + "\n")
