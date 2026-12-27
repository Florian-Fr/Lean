module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Topology.Dimension.GeneralPosition

/-!
# Chapter 1: Affine hulls, affine dependence and general position

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.1, pp. 1–3.

Flats are `AffineSubspace`s, the affine hull is Mathlib's `affineSpan`, and affine independence of a
family of points is `AffineIndependent`.
-/

public section

open Finset Module

namespace LecturesOnDiscreteGeometry

/-- **The affine hull** (p. 2). The affine hull of a set `X ⊆ ℝ^d` is the intersection of all affine
subspaces that contain `X`, and it consists of the affine combinations `∑ t_i a_i`, `∑ t_i = 1`, of
points `a_1, …, a_n ∈ X`. -/
theorem section_1_1_affine_hull {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    affineSpan ℝ X = sInf {F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) | X ⊆ F} ∧
      ∀ x, x ∈ affineSpan ℝ X ↔ ∃ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ),
        (∀ i, a i ∈ X) ∧ ∑ i, t i = 1 ∧ ∑ i, t i • a i = x := by
  refine ⟨AffineSubspace.affineSpan_eq_sInf ℝ _ X, fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨s, w, hw, hx⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ _ (p := fun i : X => i.1)).1
      (by simpa using h)
    rw [affineCombination_eq_linear_combination _ _ _ hw] at hx
    refine ⟨#s, fun i => (s.equivFin.symm i).1, fun i => w (s.equivFin.symm i).1,
      fun i => (s.equivFin.symm i).1.2, ?_, ?_⟩
    · rw [Equiv.sum_comp s.equivFin.symm (fun i : s => w i.1), sum_coe_sort s w, hw]
    · rw [Equiv.sum_comp s.equivFin.symm (fun i : s => w i.1 • (i.1 : EuclideanSpace ℝ (Fin d))),
        sum_coe_sort s fun i => w i • (i : EuclideanSpace ℝ (Fin d)), hx]
  · rintro ⟨n, a, t, ha, ht, rfl⟩
    rw [← affineCombination_eq_linear_combination _ _ _ ht]
    exact affineSpan_mono ℝ (Set.range_subset_iff.2 ha) (affineCombination_mem_affineSpan ht a)

/-- **Affine dependence** (p. 2). Points `a_0, …, a_n` of `ℝ^d` are affinely dependent if there are
real numbers `α_i`, not all of them zero, with `∑ α_i = 0` and `∑ α_i a_i = 0`. This holds if and
only if the vectors `a_1 - a_0, …, a_n - a_0` are linearly dependent. -/
theorem section_1_1_affine_dependence {d n : ℕ} (a : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (¬ AffineIndependent ℝ a ↔ ∃ α : Fin (n + 1) → ℝ, α ≠ 0 ∧ ∑ i, α i = 0 ∧
      ∑ i, α i • a i = 0) ∧
      (AffineIndependent ℝ a ↔ LinearIndependent ℝ fun i : Fin n => a i.succ - a 0) := by
  constructor
  · rw [affineIndependent_iff]
    constructor
    · intro h
      push Not at h
      obtain ⟨s, w, h1, h2, i, hi, h3⟩ := h
      refine ⟨fun j => if j ∈ s then w j else 0,
        fun h => h3 (by simpa [hi] using congrFun h i), ?_, ?_⟩
      · simpa [sum_ite_mem] using h1
      · simpa [ite_smul, sum_ite_mem] using h2
    · rintro ⟨α, h0, h1, h2⟩ h
      exact h0 (funext fun i => h univ α h1 h2 i (mem_univ i))
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ a 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
    simp [Function.comp_def, finSuccAboveEquiv_apply]

/-- **The number of affinely independent points** (p. 2). Affinely independent points of `ℝ^d` are
at most `d + 1`, and there are `d + 1` such points. -/
theorem page_2_affine_independent_card (d : ℕ) :
    (∀ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ a → n ≤ d + 1) ∧
      ∃ a : Fin (d + 1) → EuclideanSpace ℝ (Fin d), AffineIndependent ℝ a := by
  refine ⟨fun n a h => ?_, ?_⟩
  · have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range a))
    simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at h1 h2
    omega
  · obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (d + 1)) (k := ℝ)
      (P := EuclideanSpace ℝ (Fin d)) (by simp)
    exact ⟨b, b.ind⟩

/-- **General position** (p. 3). A family of points of `ℝ^d` is in general position if and only if
no `k ≤ d + 1` of the points, `k ≥ 1`, lie in a flat of dimension less than `k - 1`. -/
theorem page_3_general_position {d : ℕ} {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.InGeneralPosition p ↔ ∀ s : Finset ι, #s ≤ d + 1 →
      ∀ F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), (∀ i ∈ s, p i ∈ F) →
        #s ≤ finrank ℝ F.direction + 1 := by
  refine ⟨fun h s hs F hF => ?_, fun h s hs => ?_⟩
  · have h1 := (h s hs).card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    refine h1.trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) 1)
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.2 (Set.range_subset_iff.2 fun i => hF _ i.2))
  · obtain h0 | h0 := Nat.eq_zero_or_pos #s
    · have : IsEmpty s := by simpa using h0
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (n := k) (by simpa using hk)]
      have h1 := h s hs (affineSpan ℝ (Set.range fun i : s => p i)) fun i hi =>
        subset_affineSpan ℝ _ ⟨⟨i, hi⟩, rfl⟩
      rw [direction_affineSpan] at h1
      omega

end LecturesOnDiscreteGeometry
