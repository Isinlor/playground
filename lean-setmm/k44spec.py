#!/usr/bin/env python3
"""Step 4c, M5 (k44): the iota rules of a mutual block (k44a the values of
the rule terms ` KMry ` , ` KMrl ` , ` KMrh ` with the chains of the motives
and of the minor premises written with the maps ` MTF ` and ` MNRF ` , k44b the
shape of the rule telescope ` kmtel ` , k44c ` kmcbtree ` , k44d
` kmvrbtr ` , k44e ` kmvrbap ` , k44f ` kmiozc ` , k44g ` kmiozz ` , k44h
` kmvrbeq ` , k44i ` kmxrsuc ` and ` kmiorhs ` , k44j ` kmiotst ` , k44k
` kmhhg ` , k44l ` kmihrb ` , k44m ` kmihfag ` , k44n ` kmihbr ` , k44o
` kmioih ` , k44p ` kmiask ` and ` kmvrbfv ` , k44q ` kmzlw ` , k44r
` kmiocb ` and ` kmiomv ` , k44s ` kmiorc ` and ` kmiovr ` , k44t ` kmiozix ` ,
` kmiovl ` , ` kmiogp ` and ` kmiovt ` , k44u ` kmiovz ` , ` kmiovg ` and
` kmiov ` , k44v ` kmrtgrc ` and ` kmalle ` , k44w ` kmiotex ` and ` kmxrex ` ,
k44x ` kmtelg0 ` and ` kmiotr ` ).  Runs k44a.py - k44x.py, each writing
its own .msrc (expanded and built part by part: together they are too large
for one file in memory); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k44a", "k44b", "k44c", "k44d", "k44e", "k44f", "k44g", "k44h", "k44i", "k44j", "k44k", "k44l", "k44m", "k44n", "k44o", "k44p", "k44q", "k44r", "k44s", "k44t", "k44u", "k44v", "k44w", "k44x"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
