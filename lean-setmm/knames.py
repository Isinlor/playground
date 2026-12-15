"""The names of the nested step's final context (krmall0's names, k81c's
` M0 ` ) and the maps that instantiate the lemmas written in other names:
konto's (the recorded blocks ` W ` , level lists ` V ` , arguments ` R ` ,
Step 4c's old names ` Y ` , the restored model ` V0 ` , the minor premise map
` W1 ` ) and kpcf's per-constructor maps (first recursive field ` A' ` ,
targets ` B' ` , recursive field count ` R' ` , which are krmall0's ` A" ` ,
` B" ` , ` G" ` )."""
from kasm import tinst
from k81c import M0

MAPK = dict(M0, W='W"', V0="V", V='V"', R='R"', Y='Y"')
MAPK1 = dict(MAPK, W1=M0["W"])
MPCF = {"A'": 'A"', "B'": 'B"', "R'": 'G"'}
MIOT = {"Y": 'Y"'}
