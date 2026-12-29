module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith

/-! # Multigraphs and Elser numbers, arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

/-- A finite multigraph with labelled edges. Edges may be parallel or loops. -/
structure Graph (V E : Type) where
  /-- Vertex set. -/
  v : Finset V
  /-- Edge set. -/
  e : Finset E
  /-- First endpoint. -/
  l : E → V
  /-- Second endpoint. -/
  r : E → V
  /-- Both endpoints belong to the vertex set. -/
  ends : ∀ a ∈ e, l a ∈ v ∧ r a ∈ v

/-- A vertex predicate is constant along a family of edges. -/
def Graph.Flat (G : Graph V E) (D : Finset E) (P : V → Prop) :=
  ∀ a ∈ D, P (G.l a) ↔ P (G.r a)

/-- Two vertices cannot be separated without crossing an edge in D. -/
def Graph.Link (G : Graph V E) (D : Finset E) (x y : V) :=
  ∀ P, G.Flat D P → (P x ↔ P y)

/-- Vertices in W belong to the same component. -/
def Graph.Joined (G : Graph V E) (D : Finset E) (W : Finset V) :=
  ∀ x ∈ W, ∀ y ∈ W, G.Link D x y

/-- Connectivity for a nonempty graph. -/
def Graph.Conn (G : Graph V E) := G.Joined G.e G.v

/-- Absence of loops. -/
def Graph.Loopless (G : Graph V E) := ∀ a ∈ G.e, G.l a ≠ G.r a

/-- An edge set and vertex set forming a nucleus, Definition 2.1.
The ambient subset conditions are imposed by the summation ranges. -/
def Graph.Nucleus (G : Graph V E) (W : Finset V) (D : Finset E) :=
  W.Nonempty ∧ G.Joined D W ∧ (∀ a ∈ D, G.l a ∈ W ∧ G.r a ∈ W) ∧
    (∀ a ∈ G.e, G.l a ∈ W ∨ G.r a ∈ W)

/-- A connected component in the spanning subgraph with edges D. -/
def Graph.Component (G : Graph V E) (D : Finset E) (W : Finset V) :=
  W.Nonempty ∧ G.Joined D W ∧ G.Flat D (· ∈ W)

/-- Alternating sum over nuclei on exactly W. -/
def Graph.weight (G : Graph V E) (W : Finset V) : ℤ :=
  ∑ D ∈ G.e.powerset, if G.Nucleus W D then (-1:ℤ)^#D else 0

/-- The signed sum over nuclei containing all marks. -/
def Graph.beta (G : Graph V E) (U : Finset V) : ℤ :=
  (-1:ℤ)^(#G.v+1) * ∑ W ∈ G.v.powerset, if U ⊆ W then G.weight W else 0

/-- The Elser number, equation (1). -/
def Graph.els (G : Graph V E) (k : ℕ) : ℤ :=
  (-1:ℤ)^(#G.v+1) * ∑ W ∈ G.v.powerset, G.weight W * (#W : ℤ)^k

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem link_refl (G : Graph V E) (D : Finset E) (x : V) : G.Link D x x :=
  fun _ _ => Iff.rfl

theorem Graph.Link.symm (h : G.Link D x y) : G.Link D y x := fun P hp => (h P hp).symm

theorem Graph.Link.trans {z : V} (h : G.Link D x y) (h' : G.Link D y z) :
    G.Link D x z := fun P hp => (h P hp).trans (h' P hp)

theorem link_edge (G : Graph V E) (h : e ∈ D) : G.Link D (G.l e) (G.r e) :=
  fun _ hp => hp e h

theorem component_unique (hx : x ∈ A) (hy : x ∈ W)
    (ha : G.Component D A) (hw : G.Component D W) : A = W := by
  ext y
  exact ⟨fun h => (ha.2.1 _ hx _ h _ hw.2.2).mp hy,fun h => (hw.2.1 _ hy _ h _ ha.2.2).mp hx⟩

end TopComb.Elser
