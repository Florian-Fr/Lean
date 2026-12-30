module

public import TopComb.KneserRamsey.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic

/-!
# Induced Kneser graphs and Pálvölgyi's problem

The lower bound of Theorem 14 of arXiv:2510.25734 uses a coloring of the vertices by a
hypergraph Ramsey example. Coloring the edges between the two classes blue ensures there
are no blue triangles. On a set of `3r` points any two vertices have a common neighbor.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.KneserRamsey

variable {n r s : ℕ}

/-- A monochromatic induced Kneser graph on the ground set `S`. -/
def InducedMono (r : ℕ) (c : Finset (Fin n) → Finset (Fin n) → Bool)
    (S : Finset (Fin n)) (i : Bool) : Prop :=
  ∀ x ⊆ S, x.card = r → ∀ y ⊆ S, y.card = r → Disjoint x y → c x y = i

/-- A blue triangle in the edge coloring of the Kneser graph. -/
def BlueTriangle (r : ℕ) (c : Finset (Fin n) → Finset (Fin n) → Bool) : Prop :=
  ∃ A : Fin 3 → Finset (Fin n), (∀ j, (A j).card = r) ∧
    ∀ j j', j ≠ j' → Disjoint (A j) (A j') ∧ c (A j) (A j') = false

/-- The property required of the ground set size in Problem 13 of arXiv:2510.25734. -/
def PalvolgyiForces (n r : ℕ) : Prop :=
  ∀ c : Finset (Fin n) → Finset (Fin n) → Bool, (∀ x y, c x y = c y x) →
    (∃ S, S.card = 3 * r ∧ InducedMono r c S true) ∨ BlueTriangle r c

/-- Every two-coloring of the `r`-subsets has a homogeneous set of size `s`. -/
def HyperForces (n r s : ℕ) : Prop :=
  ∀ p : Finset (Fin n) → Bool, ∃ S, S.card = s ∧
    ∃ i, ∀ x ⊆ S, x.card = r → p x = i

theorem exists_hyperForces (r s : ℕ) : ∃ n, HyperForces n r s := by
  obtain ⟨N, hN⟩ := ramsey_fin r Bool s
  refine ⟨N, fun p => ?_⟩
  obtain ⟨e, i, he⟩ := hN N le_rfl (fun g => p (univ.map g.toEmbedding))
  refine ⟨univ.map e.toEmbedding, by rw [card_map, card_fin], i, ?_⟩
  intro x hx hr
  obtain ⟨u, -, rfl⟩ := subset_map_iff.mp hx
  rw [card_map] at hr
  have h := he (u.orderEmbOfFin hr)
  change p (univ.map ((u.orderEmbOfFin hr).toEmbedding.trans e.toEmbedding)) = i at h
  rwa [← map_map, map_orderEmbOfFin_univ] at h

open scoped Classical

/-- The diagonal hypergraph Ramsey number, with uniformity `r` and target `s`. -/
def hyperRamsey (r s : ℕ) : ℕ := Nat.find (exists_hyperForces r s)

theorem le_hyperRamsey (r s : ℕ) : s ≤ hyperRamsey r s := by
  have h : HyperForces (hyperRamsey r s) r s := Nat.find_spec (exists_hyperForces r s)
  obtain ⟨S, hS, -⟩ := h (fun _ => false)
  simpa only [Fintype.card_fin, hS] using card_le_univ S

/-- For `3r` ground points, a common neighbor exists even for overlapping vertices. -/
theorem exists_common_neighbor {S x y : Finset (Fin n)} (hS : S.card = 3 * r)
    (hx : x ⊆ S) (hxr : x.card = r) (hy : y ⊆ S) (hyr : y.card = r) :
    ∃ z ⊆ S, z.card = r ∧ Disjoint x z ∧ Disjoint y z := by
  have hle : r ≤ (S \ (x ∪ y)).card := by
    rw [card_sdiff_of_subset (union_subset hx hy)]
    have := card_union_le x y
    omega
  obtain ⟨z, hz, hzr⟩ := exists_subset_card_eq hle
  have hd : Disjoint (x ∪ y) z := disjoint_of_subset_right hz disjoint_sdiff
  exact ⟨z, hz.trans sdiff_subset, hzr, disjoint_union_left.mp hd⟩

/-- In the coloring by equality of the vertex colors, a red induced `KG(3r,r)`
has a ground set homogeneous for the vertex coloring. -/
theorem hyperForces_of_palvolgyiForces (h : PalvolgyiForces n r) :
    HyperForces n r (3 * r) := by
  intro p
  let c (x y : Finset (Fin n)) := decide (p x = p y)
  have hc (x y) : c x y = c y x := by simp [c, eq_comm]
  rcases h c hc with ⟨S, hS, hred⟩ | ⟨A, -, hblue⟩
  · obtain ⟨x, hx, hxr⟩ := exists_subset_card_eq (s := S) (n := r) (by omega)
    refine ⟨S, hS, p x, fun y hy hyr => ?_⟩
    obtain ⟨z, hz, hzr, hxz, hyz⟩ := exists_common_neighbor hS hx hxr hy hyr
    have hx' := of_decide_eq_true (hred x hx hxr z hz hzr hxz)
    have hy' := of_decide_eq_true (hred y hy hyr z hz hzr hyz)
    exact hy'.trans hx'.symm
  · have h₀ := (hblue 0 1 (by decide)).2
    have h₁ := (hblue 0 2 (by decide)).2
    have h₂ := (hblue 1 2 (by decide)).2
    unfold c at h₀ h₁ h₂
    revert h₀ h₁ h₂
    cases p (A 0) <;> cases p (A 1) <;> cases p (A 2) <;> simp

/-- Theorem 14 of arXiv:2510.25734. Any forcing size in Pálvölgyi's problem is
at least the diagonal hypergraph Ramsey number. The existence of a forcing size is not claimed;
`exists_coloring_of_hyperRamsey_pred` is the statement on colorings. -/
theorem hyperRamsey_le_of_palvolgyiForces (h : PalvolgyiForces n r) :
    hyperRamsey r (3 * r) ≤ n :=
  Nat.find_min' (exists_hyperForces r (3 * r)) (hyperForces_of_palvolgyiForces h)

/-- The explicit nonforcing formulation of Theorem 14 of arXiv:2510.25734. -/
theorem exists_coloring_of_hyperRamsey_pred (hr : 1 < r) :
    let N := hyperRamsey r (3 * r) - 1
    ∃ c : Finset (Fin N) → Finset (Fin N) → Bool, (∀ x y, c x y = c y x) ∧
      (∀ S, S.card = 3 * r → ¬ InducedMono r c S true) ∧ ¬ BlueTriangle r c := by
  have h : ¬ PalvolgyiForces (hyperRamsey r (3 * r) - 1) r := by
    intro hf
    have := hyperRamsey_le_of_palvolgyiForces hf
    have := le_hyperRamsey r (3 * r)
    omega
  unfold PalvolgyiForces at h
  push Not at h
  exact h

end TopComb.KneserRamsey
