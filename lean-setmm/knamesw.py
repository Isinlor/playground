"""v2 copy of knames: the names of the nested step's final context (krmall0w's
names, k97h's ` M0 ` ) and the maps that instantiate the lemmas written in
other names: kontw's (the recorded blocks ` W ` , level lists ` V ` ,
arguments ` R ` , Step 4c's old names ` Y ` , the restored model ` V0 ` , the
minor premise map ` W1 ` ) and kpcf's per-constructor maps (first recursive
field ` A' ` , targets ` B' ` , recursive field count ` R' ` , which are
krmall0's ` A" ` , ` B" ` , ` G" ` ).  In kontw's names ` B ` is the Step 4b
containers' witness map, apart from krmall0's ` B ` : it becomes ` S" `
( ` WIT ` ; ` MAPKW ` , ` MAPK1W ` for the lemmas stated in kontw's names
only, k97l's ` ksemsaw ` having it renamed already).  kontw's map ` Q `
becomes its value ` QM ` (k98f's ` QDEF ` ), the map ` KTw ` at the lemma's
level list, so that the lemmas at different level lists ( ` S ` and its
blocks' ` SGN ` ) need no common map."""
from kasm import tinst
from k97h import M0
import k92b

QM = "( j' e. _V |-> %s )" % k92b.KTW("j'")
WIT = {"B": 'S"'}
MAPK0 = dict(M0, W='W"', V0="V", V='V"', R='R"', Y='Y"')
MAPK = dict(MAPK0, Q=tinst(QM, MAPK0))
MAPK1 = dict(MAPK, W1=M0["W"])
MAPKW, MAPK1W = dict(MAPK, **WIT), dict(MAPK1, **WIT)
MPCF = {"A'": 'A"', "B'": 'B"', "R'": 'G"'}
MIOT = {"Y": 'Y"'}
assert "Q" not in QM.split() and "B" not in QM.split() and "W1" not in QM.split()
