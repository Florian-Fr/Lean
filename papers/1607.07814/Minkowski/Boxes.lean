module

public import Minkowski.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-! # Every finite complex is a Minkowski complex of boxes

Proposition 2 of Frick and Sanyal. Each face indexes one coordinate. In the
coordinate belonging to a face `τ`, the box for a vertex of `τ` has length
one, whereas each remaining box reaches the target `|τ| + 1` by itself.
-/

namespace Minkowski

open Set
open scoped Pointwise

variable {α : Type*} [Finite α] {Δ : Set (Finset α)}

/-- Proposition 2, with explicit coordinate boxes having strictly positive
side lengths. The dimension is the number of faces, including the empty
face when present. The void complex is realized in dimension zero. -/
theorem exists_box_realization (hΔ : IsLowerSet Δ) :
    ∃ (width : α → Fin (Nat.card Δ) → ℝ) (μ : Fin (Nat.card Δ) → ℝ),
      (∀ i j, 0 < width i j) ∧ mcx (fun i => Icc 0 (width i)) μ = Δ := by
  classical
  let := Fintype.ofFinite α
  let e := Finite.equivFin Δ
  let face (j : Fin (Nat.card Δ)) : Finset α := (e.symm j).val
  let μ (j : Fin (Nat.card Δ)) : ℝ := (face j).card + 1
  let width (i : α) (j : Fin (Nat.card Δ)) : ℝ := if i ∈ face j then 1 else μ j
  have positive (i : α) (j : Fin (Nat.card Δ)) : 0 < width i j := by
    unfold width μ
    split <;> positivity
  refine ⟨width, μ, positive, ?_⟩
  ext σ
  change μ ∉ ∑ i ∈ σ, Icc 0 (width i) ↔ σ ∈ Δ
  constructor
  · intro outside
    by_contra nonface
    apply outside
    -- A nonface has a vertex outside each face. Assign that coordinate
    -- of the target wholly to one such vertex in the Minkowski sum.
    have missing (j : Fin (Nat.card Δ)) : ∃ i ∈ σ, i ∉ face j :=
      Finset.not_subset.mp fun h => nonface (hΔ h (e.symm j).property)
    choose vertex belongs absent using missing
    let piece (i : α) (j : Fin (Nat.card Δ)) : ℝ := if i = vertex j then μ j else 0
    apply (Set.mem_finsetSum σ (fun i => Icc 0 (width i)) μ).2
    refine ⟨piece, fun {i} _ => ⟨?_, ?_⟩, ?_⟩
    · intro j
      unfold piece μ
      split <;> positivity
    · intro j
      by_cases h : i = vertex j
      · subst i
        simp [piece, width, absent]
      · simpa only [piece, ite_eq_right h] using (positive i j).le
    · funext j
      rw [Finset.sum_apply]
      simp [piece, belongs j]
  · intro hσ inside
    obtain ⟨p, hp, sum_eq⟩ := (Set.mem_finsetSum σ (fun i => Icc 0 (width i)) μ).1 inside
    let j := e ⟨σ, hσ⟩
    have atFace : face j = σ := congrArg Subtype.val (e.symm_apply_apply ⟨σ, hσ⟩)
    have bound (i : α) (hi : i ∈ σ) : p i j ≤ 1 := by
      simpa [width, atFace, hi] using (hp hi).2 j
    have upper : (∑ i ∈ σ, p i j) ≤ (σ.card : ℝ) := by
      simpa using Finset.sum_le_sum bound
    have target := congrFun sum_eq j
    rw [Finset.sum_apply] at target
    change ∑ i ∈ σ, p i j = (face j).card + 1 at target
    rw [atFace] at target
    linarith

/-- Every finite lower set of faces has a compact convex realization. -/
theorem exists_realizableIn (hΔ : IsLowerSet Δ) : ∃ d, RealizableIn Δ d := by
  obtain ⟨width, μ, positive, realizes⟩ := exists_box_realization hΔ
  refine ⟨Nat.card Δ, fun i => Icc 0 (width i), μ, ?_, realizes⟩
  intro i
  refine ⟨?_, isCompact_Icc, le_rfl, fun j => (positive i j).le⟩
  change Convex ℝ (Icc (0 : Fin (Nat.card Δ) → ℝ) (width i))
  rw [← Set.pi_univ_Icc]
  exact convex_pi fun {_} _ => convex_Icc _ _

end Minkowski
