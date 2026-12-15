mutual
inductive Even : Nat -> Prop
  | zero : Even 0
  | succ (n : Nat) : Odd n -> Even (n+1)
inductive Odd : Nat -> Prop
  | succ (n : Nat) : Even n -> Odd (n+1)
end

mutual
inductive Tree (s : Type) : Type
  | node : s -> Forest s -> Tree s
inductive Forest (s : Type) : Type
  | nil : Forest s
  | cons : Tree s -> Forest s -> Forest s
end

mutual
inductive A : Type
  | base : A
  | ofB : B true -> A
inductive B : Bool -> Type
  | ofA : A -> B true
  | two : (Nat -> A) -> B false -> B false
end

universe u v

mutual
inductive P1 (s : Sort u) (t : Type v) : Nat -> Type (max u v)
  | mk : s -> P2 s t -> P1 s t 0
  | step (n : Nat) : (t -> P1 s t n) -> P3 s t n -> P1 s t (n+1)
inductive P2 (s : Sort u) (t : Type v) : Type (max u v)
  | leaf : t -> P2 s t
  | br : P1 s t 0 -> P2 s t -> P2 s t
inductive P3 (s : Sort u) (t : Type v) : Nat -> Type (max u v)
  | nil : P3 s t 0
  | cons (n : Nat) : P2 s t -> P3 s t n -> P3 s t (n+1)
end

mutual
inductive Q1 : Prop
  | a : Q1
  | b : Q2 -> Q1
inductive Q2 : Prop
  | c : Q1 -> Q2
end
