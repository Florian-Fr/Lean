module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
abbrev Tape := List Bool
structure Run where
  out : Tape
  time : ℕ
  deriving Repr


namespace Stack
/-- Finite control, finitely many binary stacks. The indices track the
number of live stacks. Sequential composition and going under the top
stack are static wiring, with no operation on data. -/
inductive Cmd : ℕ → ℕ → Type
  | skip {n} : Cmd n n
  | fresh {n} : Cmd n (n+1)
  | free {n} : Cmd (n+1) n
  | swap {n} : Cmd (n+2) (n+2)
  | push {n} (b : Bool) : Cmd (n+1) (n+1)
  | seq {n m k} (p : Cmd n m) (q : Cmd m k) : Cmd n k
  | framed {n} (p : Cmd 1 1) : Cmd (n+1) (n+1)
  | under {n m} (p : Cmd n m) : Cmd (n+1) (m+1)
  | read {n m} (empty no yes : Cmd (n+1) m) : Cmd (n+1) m
  | drain {n} (p : Cmd (n+1) (n+1)) : Cmd (n+1) (n+1)
  | ones {n} (p : Cmd (n+1) (n+1)) : Cmd (n+1) (n+1)
infixr:60 " >+> " => Cmd.seq

/-- An upper bound on the number of elementary operations. Releasing
a stack requires it to be empty. Swaps rename two stack ports. A read
pops a single bit if present. Both loops test one stack head per step. -/
inductive Runs : {n m : ℕ} → Cmd n m → List Tape → List Tape → ℕ → Prop
  | skip {n z} : Runs (Cmd.skip (n := n)) z z 0
  | fresh {n z} : Runs (Cmd.fresh (n := n)) z ([]::z) 1
  | free {n z} : Runs (Cmd.free (n := n)) ([]::z) z 1
  | swap {n u v z} : Runs (Cmd.swap (n := n)) (u::v::z) (v::u::z) 1
  | push {n u b z} : Runs (Cmd.push (n := n) b) (u::z) ((b::u)::z) 1
  | seq {n m k} {p : Cmd n m} {q : Cmd m k} {x y z a b} :
      Runs p x y a → Runs q y z b → Runs (p >+> q) x z (a+b)
  | under {n m} {p : Cmd n m} {u x y a} : Runs p x y a → Runs (.under p) (u::x) (u::y) a
  | empty {n m} {p q r : Cmd (n+1) m} {x y a} : Runs p ([]::x) y a → Runs (.read p q r) ([]::x) y (1+a)
  | no {n m} {p q r : Cmd (n+1) m} {u x y a} : Runs q (u::x) y a → Runs (.read p q r) ((false::u)::x) y (1+a)
  | yes {n m} {p q r : Cmd (n+1) m} {u x y a} : Runs r (u::x) y a → Runs (.read p q r) ((true::u)::x) y (1+a)
  | stop {n} {p : Cmd (n+1) (n+1)} {z} : Runs (.drain p) ([]::z) ([]::z) 1
  | more {n} {p : Cmd (n+1) (n+1)} {u x y z a b} :
      u ≠ [] → Runs p (u::x) y a → Runs (.drain p) y z b → Runs (.drain p) (u::x) z (1+a+b)
  | endEmpty {n} {p : Cmd (n+1) (n+1)} {z} : Runs (.ones p) ([]::z) ([]::z) 1
  | endFalse {n} {p : Cmd (n+1) (n+1)} {u z} : Runs (.ones p) ((false::u)::z) (u::z) 1
  | again {n} {p : Cmd (n+1) (n+1)} {u x y z a b} :
      Runs p (u::x) y a → Runs (.ones p) y z b → Runs (.ones p) ((true::u)::x) z (1+a+b)
  | framed {p : Cmd 1 1} {n x y z a} : Runs p [x] [y] a → Runs (Cmd.framed (n := n) p) (x::z) (y::z) a
  | pad {n m} {p : Cmd n m} {x y a b} : Runs p x y a → a ≤ b → Runs p x y b


end Stack

/-- A total subroutine on bit tapes, with actual code and a proof that
the code realizes its claimed answer and time. Framing is static wiring. -/
structure Proc where
  code : Stack.Cmd 1 1
  result : Tape → Run
  runs (x : Tape) : Stack.Runs code [x] [(result x).out] (result x).time
end TopologicalFLM.Algorithms.TapeMachine
