#!/usr/bin/env python3
"""Step 4d (k60): toward nested blocks (DESIGN4d.md).  The elements of a
Step 4a former's value (P2, k60a: kstbj, kfsel, kfsin); the models of the
steps with their agreement facts and canonical values (k60b: kindexg,
kindexag, kmodsg, kindexrg, kindexarg, kmindexrg, kmindexarg, kdefagr); the
restoration ` KRst ` of nested occurrences with its recursion equations
(k61a); ` kex2 ` and ` krstid ` (the restoration leaves alone an expression
without mapped names, k61b); ` krstspn ` (spines below the parameter
count keep their shape), ` kex2l ` , ` kseqomex ` , ` krstex ` (expressions go
to expressions, k61c); ` KTo ` , the conversion of an auxiliary
former's trees into the recorded former's values (k62a), ` ktov ` and
` ktolw ` , ` ktoeq ` (k62b).  Runs the
parts in one process, each writing its own .msrc (expanded and built part
by part); with --parts prints the parts, with --only P1,P2,... runs only
those (build.sh runs the parts in chunks, each chunk's sources built and
added to lean.mm before the next chunk is generated)."""

import os
import runpy
import sys
import kh
PARTS = ["k60a", "k60b", "k61a", "k61b", "k61c", "k62a", "k62b", "k63a", "k63b", "k64a", "k64b", "k64c", "k65a", "k65b", "k65c", "k66a", "k66b", "k67a", "k67b", "k67c", "k68a", "k68b", "k68c", "k69a", "k69b", "k69c", "k69d", "k69e", "k70a", "k70b", "k70c", "k71a", "k71b", "k72a", "k72b", "k72c", "k73a", "k73b", "k74a", "k74b", "k75a", "k75b", "k75c", "k75d", "k76a", "k77a", "k77b", "k77c", "k77d", "k77e", "k78a", "k78b", "k78c", "k78d", "k78e", "k78f", "k78g", "k79a", "k79b", "k79c", "k79d", "k79e", "k79f", "k79g", "k79h", "k79i", "k79j", "k79k", "k79l", "k79m", "k79n", "k79o", "k79p", "k79q", "k79r", "k79s", "k79t", "k79u", "k79v", "k79w", "k79x", "k79y", "k80a", "k80b", "k80c", "k80d", "k80e", "k80f", "k80g", "k81a", "k81b", "k81c", "k82a", "k82b", "k82c", "k83a", "k83b", "k83c", "k83d", "k83e", "k84a", "k84b", "k84c", "k84d", "k84e", "k84f", "k84g", "k84h", "k85a", "k85b", "k85c", "k85d", "k85e", "k85f", "k85g", "k85h", "k86a", "k86b", "k86c", "k87a", "k87b", "k87c", "k87d", "k87e", "k87f", "k87g", "k87h", "k87i", "k87j", "k87k", "k87l", "k87m", "k87n", "k88a", "k88b", "k88c", "k88d", "k88e", "k88f", "k89a", "k89b", "k90a", "k91a", "k91b", "k91c", "k92a", "k92b", "k92c", "k92d", "k92e", "k92f", "k92g", "k92h", "k92i", "k92j", "k92k", "k92l", "k92m", "k92n", "k92o", "k93a", "k93b", "k93c", "k93d", "k93e", "k93f", "k93g", "k93h", "k93i", "k93j", "k93k", "k93l", "k94a", "k94b", "k95a", "k95b", "k95c", "k96a", "k96b", "k96c", "k96d", "k96e", "k96f", "k96g", "k96h", "k96i", "k96j", "k96k", "k96l", "k96m", "k96n", "k96o", "k96p", "k96q", "k96r", "k96s", "k96t", "k96u", "k96v", "k96w", "k96x", "k96y", "k96z", "k97a", "k97b", "k97c", "k97d", "k97e", "k97f", "k97g", "k97h", "k97i", "k97j", "k97k", "k97l", "k98a", "k98b", "k98c", "k98d", "k98e", "k98f", "k98g", "k98h", "k98i", "k98j", "k98k", "k99a", "k99b", "k99c", "k99d", "k99e", "k99f", "k99g", "k99h", "k99i", "k100a", "k100b", "k100c", "k100d", "k100e", "k100f", "k100g", "k100h", "k100i", "k100j", "k101a", "k101b", "k101c", "k102a", "k91d", "k91e", "k91f", "k101d", "k102b", "k102c", "k103a", "k103b", "k103c", "k103d", "k104a", "k104b", "k105a", "k105b", "k105c", "k105d", "k105e", "k105f", "k106a", "k106b", "k106c", "k106d", "k106e", "k106f", "k106g", "k106h", "k106i", "k106j", "k106k", "k106l", "k106m", "k106n", "k106o", "k106p", "k106q", "k106r", "k106s", "k106t", "k106u", "k106v", "k106w", "k106x", "k106y", "k106z", "k107a", "k107b", "k107c", "k107d", "k107e", "k107f", "k107g", "k107h", "k107i", "k107j", "k107k", "k107l", "k107m", "k107n", "k107o", "k107p", "k107q", "k107r"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    # in one process: the parts share imported modules (k87b, k87c, k87f, k87j compute for about 30 s on import)
    # (each part starts with an empty kh.L, as in a process of its own)
    here = os.path.dirname(os.path.abspath(__file__))
    run = PARTS
    if "--only" in sys.argv:
        run = sys.argv[sys.argv.index("--only") + 1].split(",")
        assert all(g in PARTS for g in run), [g for g in run if g not in PARTS]
    for g in run:
        sys.argv = [g + ".py"]
        del kh.L[:]
        runpy.run_path(os.path.join(here, g + ".py"), run_name="__main__")
