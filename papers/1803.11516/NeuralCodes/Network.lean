module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# The public graph of a three-literal formula

A variable has two possible signals. Two binary disjunctions evaluate a clause. One further
gate waits for every clause. Interior vertices are indexed separately for each gate.
-/

@[expose] public section

namespace NeuralCodes.SAT

/-- A three-literal formula. The sign of a literal is the value making it true. -/
abbrev Formula (m n : ℕ) := Fin n → Fin 3 → Fin m × Bool

variable {m n : ℕ}

/-- Truth of a formula under some assignment. -/
def Satisfiable (φ : Formula m n) : Prop :=
  ∃ x : Fin m → Bool, ∀ j, ∃ k, x (φ j k).1 = (φ j k).2

/-- The two gates of a clause are indexed by true (first) and false (second). -/
inductive Gate (m n : ℕ)
  | lit (i : Fin m) (b : Bool)
  | orGate (j : Fin n) (first : Bool)
  | finish
  deriving DecidableEq, Fintype

/-- The endpoints shared by the components, and private vertices of the disks. -/
inductive Vertex (m n : ℕ)
  | pole (b : Bool)
  | foot (i : Fin m) (b : Bool)
  | tip (i : Fin m) (b : Bool)
  | aux (i : Fin m) (b : Bool)
  | node (j : Fin n) (first : Bool)
  | last
  | inside (g : Gate m n) (k : ℕ)
  deriving DecidableEq

/-- Names for the edges of the public graph. -/
inductive Wire (m n : ℕ)
  | axis
  | leg (i : Fin m) (b : Bool)
  | base (i : Fin m)
  | sig (i : Fin m) (b : Bool)
  | path (i : Fin m) (b : Bool)
  | stem (i : Fin m) (b : Bool)
  | input (j : Fin n) (first b : Bool)
  | stop
  | tail
  deriving DecidableEq, Fintype

open Vertex

/-- The two endpoints of a wire. -/
def edge : Wire m n → Finset (Vertex m n)
  | .axis => {pole true, pole false}
  | .leg i b => {pole b, foot i b}
  | .base i => {foot i true, foot i false}
  | .sig i b => {pole b, tip i b}
  | .path i b => {pole b, aux i b}
  | .stem i b => {aux i b, tip i b}
  | .input j f b => {pole b, node j f}
  | .stop => {pole true, last}
  | .tail => {pole false, last}

end NeuralCodes.SAT
