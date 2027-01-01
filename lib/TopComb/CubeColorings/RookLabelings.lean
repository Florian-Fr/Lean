module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Antipodal colourings of the cube and rook labellings

The graph of the cube has the vertices `x : ι → Bool`, and two vertices are adjacent if they differ
in exactly one coordinate. The antipode of `x` is the vertex with all coordinates changed. A
colouring of the edges with two colours is antipodal if opposite edges have different colours.
Norine's conjecture says that for such a colouring some vertex is connected with its antipode by a
path with only one colour. This module contains the first step of the proof of H. Wu and N. Yang,
arXiv:2607.19276, Section 2: a colouring without such a path gives a *rook labelling* of a cube, a
map from the vertices to pairs `(a, b)` with `a ≠ b` that exchanges the entries at the antipode,
and for which adjacent vertices have the same first or the same second entry.

## Main definitions

* `TopComb.CubeColorings.cubeGraph`, `TopComb.CubeColorings.antipode`: the graph and its antipodal
  involution.
* `TopComb.CubeColorings.IsAntipodal`: antipodal colourings.
* `TopComb.CubeColorings.IsRookLabeling`: rook labellings, Definition 2.1 of arXiv:2607.19276.

## Main results

* `TopComb.CubeColorings.exists_isRookLabeling`: Lemma 2.2 of arXiv:2607.19276.
-/

@[expose] public section

namespace TopComb.CubeColorings

open SimpleGraph

variable {ι α : Type*}

/-- The graph of the cube: vertices that differ in exactly one coordinate are adjacent. -/
def cubeGraph (ι : Type*) : SimpleGraph (ι → Bool) where
  Adj x y := ∃! i, x i ≠ y i
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => h.exists.choose_spec rfl⟩

theorem cubeGraph_adj {x y : ι → Bool} : (cubeGraph ι).Adj x y ↔ ∃! i, x i ≠ y i := Iff.rfl

/-- The antipode of a vertex of the cube. -/
def antipode (x : ι → Bool) : ι → Bool := fun i => !x i

@[simp]
theorem antipode_apply (x : ι → Bool) (i : ι) : antipode x i = !x i := rfl

@[simp]
theorem antipode_antipode (x : ι → Bool) : antipode (antipode x) = x :=
  funext fun i => Bool.not_not (x i)

theorem adj_antipode {x y : ι → Bool} (h : (cubeGraph ι).Adj x y) :
    (cubeGraph ι).Adj (antipode x) (antipode y) := by
  simpa only [cubeGraph_adj, antipode_apply, ne_eq, Bool.not_inj_iff] using h

/-- A colouring of the edges of the cube with two colours is *antipodal* if opposite edges have
different colours. -/
def IsAntipodal (c : (cubeGraph ι).EdgeLabeling Bool) : Prop :=
  ∀ (x y : ι → Bool) (h : (cubeGraph ι).Adj x y),
    c.get (antipode x) (antipode y) (adj_antipode h) ≠ c.get x y h

/-- **Rook labellings** (Definition 2.1 of arXiv:2607.19276): the entries of a label are different,
the antipode has the label with the entries exchanged, and adjacent vertices have the same first or
the same second entry. -/
structure IsRookLabeling (q : (ι → Bool) → α × α) : Prop where
  /-- The entries of a label are different. -/
  fst_ne_snd : ∀ x, (q x).1 ≠ (q x).2
  /-- The antipode has the label with the entries exchanged. -/
  map_antipode : ∀ x, q (antipode x) = (q x).swap
  /-- Adjacent vertices have a common entry in the same place. -/
  eq_or_eq : ∀ x y, (cubeGraph ι).Adj x y → (q x).1 = (q y).1 ∨ (q x).2 = (q y).2

/-- The labelling by the red components of a vertex and of its antipode. -/
theorem isRookLabeling_connectedComponent {c : (cubeGraph ι).EdgeLabeling Bool}
    (hc : IsAntipodal c) (h : ∀ x, ¬ (c.labelGraph true).Reachable x (antipode x)) :
    IsRookLabeling fun x => ((c.labelGraph true).connectedComponentMk x,
      (c.labelGraph true).connectedComponentMk (antipode x)) where
  fst_ne_snd x hx := h x (ConnectedComponent.exact hx)
  map_antipode x := by simp
  eq_or_eq x y hxy := by
    by_cases h1 : c.get x y hxy = true
    · exact Or.inl (ConnectedComponent.sound (Adj.reachable
        ((EdgeLabeling.labelGraph_adj x y).2 ⟨hxy, h1⟩)))
    · refine Or.inr (ConnectedComponent.sound (Adj.reachable
        ((EdgeLabeling.labelGraph_adj _ _).2 ⟨adj_antipode hxy, ?_⟩)))
      exact (Bool.eq_not.2 (hc x y hxy)).trans (by simpa using h1)

theorem IsRookLabeling.map {β : Type*} {q : (ι → Bool) → α × α} (h : IsRookLabeling q) {f : α → β}
    (hf : Function.Injective f) : IsRookLabeling fun x => (f (q x).1, f (q x).2) where
  fst_ne_snd x hx := h.fst_ne_snd x (hf hx)
  map_antipode x := by simp [h.map_antipode x]
  eq_or_eq x y hxy := (h.eq_or_eq x y hxy).imp (congrArg f) (congrArg f)

/-- A rook labelling of a cube gives one of a cube with further coordinates, which does not depend
on them. -/
theorem IsRookLabeling.comp {κ : Type*} {q : (ι → Bool) → α × α} (h : IsRookLabeling q) {f : ι → κ}
    (hf : Function.Injective f) : IsRookLabeling fun x : κ → Bool => q (x ∘ f) where
  fst_ne_snd x := h.fst_ne_snd _
  map_antipode x := h.map_antipode _
  eq_or_eq x y hxy := by
    obtain ⟨i, hi, hu⟩ := hxy
    by_cases hr : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hr
      exact h.eq_or_eq _ _ ⟨j, hi, fun k hk => hf (hu _ hk)⟩
    · refine Or.inl (congrArg (fun z => (q z).1) (funext fun j => ?_))
      by_contra hj
      exact hr ⟨j, hu _ hj⟩

/-- **From colourings to rook labellings** (Lemma 2.2 of arXiv:2607.19276). Let `c` be an antipodal
colouring of the edges of the `n`-dimensional cube such that no vertex is connected with its
antipode by a path with only one colour, and let `r` be the number of the connected components of
the red spanning subgraph. For every `K ≥ max n r` the `K`-dimensional cube has a rook labelling
with entries in a set with `K` elements. -/
theorem exists_isRookLabeling {n K : ℕ} {c : (cubeGraph (Fin n)).EdgeLabeling Bool}
    (hc : IsAntipodal c)
    (h : ¬ ∃ (b : Bool) (x : Fin n → Bool), (c.labelGraph b).Reachable x (antipode x))
    (hK : max n (Nat.card (c.labelGraph true).ConnectedComponent) ≤ K) :
    ∃ q : (Fin K → Bool) → Fin K × Fin K, IsRookLabeling q := by
  have : Finite (c.labelGraph true).ConnectedComponent := Quot.finite _
  have hf := (Fin.castLE_injective ((le_max_right _ _).trans hK)).comp
    (_root_.Finite.equivFin (c.labelGraph true).ConnectedComponent).injective
  exact ⟨_, ((isRookLabeling_connectedComponent hc fun x hx => h ⟨true, x, hx⟩).map hf).comp
    (Fin.castLE_injective ((le_max_left _ _).trans hK))⟩

end TopComb.CubeColorings
