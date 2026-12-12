module

public import TopComb.OddMaps.ProjCode
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Balanced finite sets from projective codes

The only existence argument is linear dependence of `n+1` vectors in a space of
dimension at most `n`. Equal points are merged by summing their weights.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): the balancing lemma behind
Theorem 1 and Corollary 4.4.
-/

noncomputable section

open scoped BigOperators

namespace TopComb.OddMaps

/-- Remove zero weights and merge repeated points in a finite probability vector.
The weighted sum of `F` is unchanged. -/
theorem exists_finset_weights {ι X V : Type*} [Fintype ι]
    [AddCommMonoid V] [Module ℝ V] (x : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (F : X → V) :
    ∃ (A : Finset X) (v : X → ℝ), A.Nonempty ∧ A.card ≤ Fintype.card ι ∧
      (∀ a ∈ A, ∃ i, x i = a ∧ 0 < w i) ∧ (∀ a ∈ A, 0 < v a) ∧
      (∑ a ∈ A, v a = 1) ∧ ∑ a ∈ A, v a • F a = ∑ i, w i • F (x i) := by
  classical
  let s : Finset ι := Finset.univ.filter fun i => w i ≠ 0
  let A := s.image x
  let v : X → ℝ := fun a => ∑ i ∈ s with x i = a, w i
  have hm : ∀ i ∈ s, x i ∈ A := fun i hi => Finset.mem_image_of_mem x hi
  have hsum : ∑ i ∈ s, w i = 1 := by
    calc
      _ = ∑ i, w i := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi
        simpa [s] using hi)
      _ = 1 := hs
  have hmass : ∑ a ∈ A, v a = 1 := by
    exact (Finset.sum_fiberwise_of_maps_to hm w).trans hsum
  have hmem : ∀ a ∈ A, ∃ i, x i = a ∧ 0 < w i := by
    intro a ha
    obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha
    exact ⟨i, hia, lt_of_le_of_ne (hw i) (Ne.symm (Finset.mem_filter.mp hi).2)⟩
  refine ⟨A, v, ?_, (Finset.card_image_le).trans (Finset.card_le_univ _), hmem, ?_, hmass, ?_⟩
  · by_contra h
    have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hmass
  · intro a ha
    obtain ⟨i, hia, hwi⟩ := hmem a ha
    exact Finset.sum_pos' (fun j _ => hw j)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hwi⟩, hia⟩, hwi⟩
  · calc
      ∑ a ∈ A, v a • F a = ∑ a ∈ A, ∑ i ∈ s with x i = a, w i • F (x i) := by
        apply Finset.sum_congr rfl
        intro a _
        change (∑ i ∈ s with x i = a, w i) • F a = _
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ s, w i • F (x i) := Finset.sum_fiberwise_of_maps_to hm _
      _ = ∑ i, w i • F (x i) := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi
        have hz : w i = 0 := by simpa [s] using hi
        simp [hz])

/-- Linear dependence gives a probability combination after independently choosing
one of each pair of opposite points. No continuity assumption is used. -/
theorem exists_signed_balance {X V : Type*} [Neg X]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {n : ℕ}
    (hV : Module.finrank ℝ V ≤ n) (x : Fin (n + 1) → X)
    (F : X → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (y : Fin (n + 1) → X) (w : Fin (n + 1) → ℝ),
      (∀ i, y i = x i ∨ y i = -x i) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ ∑ i, w i • F (y i) = 0 := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i => F (x i)) := by
    intro h
    have hc := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let t : ℝ := ∑ j, |g j|
  have ht : 0 < t := Finset.sum_pos' (fun j _ => abs_nonneg (g j))
    ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩
  let y : Fin (n + 1) → X := fun j => if 0 ≤ g j then x j else -x j
  let w : Fin (n + 1) → ℝ := fun j => |g j| / t
  have hy : ∀ j, |g j| • F (y j) = g j • F (x j) := by
    intro j
    by_cases hj : 0 ≤ g j
    · simp [y, hj, abs_of_nonneg hj]
    · simp [y, hj, hF, abs_of_neg (lt_of_not_ge hj)]
  refine ⟨y, w, fun j => ?_, fun j => div_nonneg (abs_nonneg _) ht.le, ?_, ?_⟩
  · dsimp [y]
    split_ifs <;> simp
  · change (∑ j, |g j| / t) = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt ht)
  · calc
      ∑ j, w j • F (y j) = t⁻¹ • ∑ j, |g j| • F (y j) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [w, div_eq_mul_inv, smul_smul, mul_comm]
      _ = t⁻¹ • ∑ j, g j • F (x j) := by simp_rw [hy]
      _ = 0 := by rw [hg, smul_zero]

open TopComb.Rips

/-- The indexed version of balance keeps zero coefficients, and is useful for
realizing the probability vector as consecutive interval lengths. -/
theorem exists_indexed_balanced_of_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hV : Module.finrank ℝ V ≤ n) (F : S d → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (y : Fin (n + 1) → S d) (w : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i j, θ (y i) (y j) ≤ Real.pi - α) ∧ ∑ i, w i • F (y i) = 0 := by
  obtain ⟨y, v, hy, hv, hs, hFv⟩ := exists_signed_balance hV x F hF
  have hdiam : ∀ i j, θ (y i) (y j) ≤ Real.pi - α := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [self]
      linarith [Real.pi_pos]
    · have h := hx i j hij
      have h₁ : α ≤ θ (x i) (x j) := h.trans (min_le_left _ _)
      have h₂ : α ≤ Real.pi - θ (x i) (x j) := by
        simpa only [neg_right] using h.trans (min_le_right _ _)
      rcases hy i with hi | hi <;> rcases hy j with hj | hj
      · rw [hi, hj]
        linarith
      · rw [hi, hj, neg_right]
        linarith
      · rw [hi, hj, neg_left]
        linarith
      · rw [hi, hj, neg_both]
        linarith
  exact ⟨y, v, hv, hs, hdiam, hFv⟩

/-- A projective code with `n+1` lines gives a small finite set on which an odd
map into a space of dimension at most `n` has a positive probability average of zero. This is
the core of Theorem 1 of arXiv:2106.14677. -/
theorem exists_balanced_of_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hV : Module.finrank ℝ V ≤ n) (F : S d → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - α) ∧ ∑ a ∈ A, w a • F a = 0 := by
  obtain ⟨y, v, hv, hs, hdiam, hFv⟩ := exists_indexed_balanced_of_code hα x hx hV F hF
  obtain ⟨A, w, hA, hc, hm, hw, hmass, hsum⟩ := exists_finset_weights y v hv hs F
  refine ⟨A, w, hA, by simpa only [Fintype.card_fin] using hc, hw, hmass, ?_, hsum.trans hFv⟩
  intro a ha b hb
  obtain ⟨i, hi, _⟩ := hm a ha
  obtain ⟨j, hj, _⟩ := hm b hb
  rw [← hi, ← hj]
  exact hdiam i j

/-- A set of diameter strictly smaller than `π` contains no antipodal pair. -/
theorem antipodal_free_of_diameter {d : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Finset (S d)} (hdiam : ∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - α) :
    ∀ a ∈ A, -a ∉ A := by
  intro a ha hneg
  have h := hdiam a ha (-a) hneg
  rw [neg_right, self] at h
  linarith

/-- Positive projective separation gives the balanced set without antipodal pairs. -/
theorem exists_balanced_of_code_antipodal_free {d n : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hV : Module.finrank ℝ V ≤ n) (F : S d → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - α) ∧
      (∑ a ∈ A, w a • F a = 0) ∧ ∀ a ∈ A, -a ∉ A := by
  obtain ⟨A, w, hA, hc, hw, hm, hd, hFv⟩ := exists_balanced_of_code hα x hx hV F hF
  exact ⟨A, w, hA, hc, hw, hm, hd, hFv, antipodal_free_of_diameter hα₀ hd⟩

/-- Balance at the attained optimal projective-code separation. -/
theorem exists_balanced {d n : ℕ} (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hV : Module.finrank ℝ V ≤ n) (F : S d → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n + 1)) ∧
      ∑ a ∈ A, w a • F a = 0 := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (show 2 ≤ n + 1 by omega)
  exact exists_balanced_of_code (projCode_le_pi_div_two d (by omega)) x hx hV F hF

/-- Indexed balance at the optimal separation, retaining zero weights. -/
theorem exists_indexed_balanced {d n : ℕ} (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hV : Module.finrank ℝ V ≤ n) (F : S d → V) (hF : ∀ y, F (-y) = -F y) :
    ∃ (y : Fin (n + 1) → S d) (w : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i j, θ (y i) (y j) ≤ Real.pi - projCode d (n + 1)) ∧
      ∑ i, w i • F (y i) = 0 := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (show 2 ≤ n + 1 by omega)
  exact exists_indexed_balanced_of_code (projCode_le_pi_div_two d (by omega)) x hx hV F hF

end TopComb.OddMaps
