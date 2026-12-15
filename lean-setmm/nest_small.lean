-- Nested inductive types for gen4d.py (the kernel's elimination of nested
-- occurrences and the restoration of the recursors), exported with
-- lean4export 3.1.0 from Lean 4.36.0 as nest_small.ndjson (the names
-- outside ASCII, the binder names of the prelude's containers, written as
-- JSON escapes).  build.sh runs gen4d.py on it; the Metamath development
-- covers the first three (k89b, k101d, k102c), the others need v3.

-- through Option, without parameters (k89b)
inductive OT : Type
  | node : Option OT -> OT

-- through List, without parameters (k101d)
inductive LTr : Type
  | node : List LTr -> LTr

-- through Array, whose field List nests in turn (k102c, as Lean.Syntax)
inductive AT : Type
  | node : Array AT -> AT

-- with a parameter (v3)
inductive NTree (a : Type u) : Type u
  | node : a -> List (NTree a) -> NTree a

-- through a container with two parameters
inductive PT : Type
  | leaf : PT
  | node : Prod PT PT -> PT

-- a nested field before a non-nested one
inductive FT : Type
  | node : List FT -> Nat -> FT
