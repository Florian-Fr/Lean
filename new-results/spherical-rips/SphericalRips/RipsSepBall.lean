import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex hulls of directions containing a ball (Mémoli–Wang, Lemma 5.2, linear part)

Mémoli and Wang (arXiv:2609.33009v2, proof of Lemma 5.2) show that at a vertex `y` of a stressed
configuration the convex hull `𝒦_y` of the tangent directions towards the stressed neighbours
contains a ball about `0`: zero is a convex combination of the directions, every convex
combination of at most `m` of them has norm at least `ρ`, and Carathéodory's theorem in the
supporting faces of `𝒦_y` then gives the ball of radius `ρ`. Only the consequence
(`eq:uniform-tangent-cover` of their proof) is used: for every unit tangent vector `v` some
direction `u` has `⟪u, v⟫ ≤ -ρ`.

This module proves that consequence without faces, supporting hyperplanes or Carathéodory's
theorem itself, by a support-reduction argument:

* `exists_supportReduce`: (Carathéodory-type reduction with a linear objective) a probability
  vector `q` with `∑ qᵢ gᵢ = 0` in a finite-dimensional space `F` can be replaced by one with the
  same property, support contained in that of `q`, at most `dim F + 1` nonzero entries, and no
  larger value of a given linear objective `∑ qᵢ fᵢ`.
* `exists_inner_le_neg_sqrt`: applied in `F = W`, a complement of `ℝ v` in the tangent space,
  with objective `⟪u, v⟫`, this moves the combination `0` along the ray `-ℝ₊ v` onto a
  combination with at most `dim W + 1` directions; the small-face bound then forces some
  direction in the support to have `⟪u, v⟫ ≤ -√R`.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace SphericalRips

section Reduction

variable {ι F : Type*} [Fintype ι] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Sums over `ι` of terms vanishing off a finset `s`, extended by zero from `s`. -/
theorem sum_extend_subtype {M : Type*} [AddCommMonoid M] [DecidableEq ι] (s : Finset ι)
    (δ : s → ℝ) (X : ℝ → ι → M) (hX : ∀ i, X 0 i = 0) :
    ∑ i, X (if h : i ∈ s then δ ⟨i, h⟩ else 0) i = ∑ i : s, X (δ i) i := by
  rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hi, hX]),
    ← sum_coe_sort s]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- **One reduction step.** If the support of the probability vector `q` (with `∑ qᵢ gᵢ = 0`)
has more than `dim F + 1` elements, there is another such probability vector with strictly
smaller support and no larger objective `∑ qᵢ fᵢ`. -/
theorem exists_supportReduce_step [DecidableEq ι] (g : ι → F) (f : ι → ℝ) (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hqg : ∑ i, q i • g i = 0)
    (hcard : finrank ℝ F + 1 < #(univ.filter fun i => q i ≠ 0)) :
    ∃ q' : ι → ℝ, (∀ i, 0 ≤ q' i) ∧ ∑ i, q' i = 1 ∧ ∑ i, q' i • g i = 0 ∧
      (univ.filter fun i => q' i ≠ 0) ⊂ (univ.filter fun i => q i ≠ 0) ∧
      ∑ i, q' i * f i ≤ ∑ i, q i * f i := by
  set s := univ.filter fun i => q i ≠ 0 with hs
  -- an affine dependence among the `gᵢ`, `i ∈ s`
  let b : s → ℝ × F := fun i => (1, g i)
  have hnli : ¬ LinearIndependent ℝ b := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_coe] at this
    omega
  obtain ⟨δ0, hδ0, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hfst : ∑ i : s, δ0 i = 0 := by
    have := congrArg Prod.fst hδ0
    simpa [b, Prod.fst_sum] using this
  have hsnd : ∑ i : s, δ0 i • g i = 0 := by
    have := congrArg Prod.snd hδ0
    simpa [b, Prod.snd_sum] using this
  let δ1 : ι → ℝ := fun i => if h : i ∈ s then δ0 ⟨i, h⟩ else 0
  have h1sum : ∑ i, δ1 i = 0 := by
    rw [← hfst]; exact sum_extend_subtype s δ0 (fun c _ => c) (fun _ => rfl)
  have h1g : ∑ i, δ1 i • g i = 0 := by
    rw [← hsnd]; exact sum_extend_subtype s δ0 (fun c i => c • g i) (fun _ => zero_smul _ _)
  have h1supp : ∀ i, δ1 i ≠ 0 → q i ≠ 0 := by
    intro i hi
    by_cases h : i ∈ s
    · exact (mem_filter.mp h).2
    · exact absurd (by simp [δ1, h]) hi
  have h1ne : δ1 i0 ≠ 0 := by
    simpa [δ1] using hi0
  -- orient it so that the objective does not increase
  obtain ⟨δ, hδsum, hδg, hδsupp, hδne, hδf⟩ : ∃ δ : ι → ℝ, ∑ i, δ i = 0 ∧
      ∑ i, δ i • g i = 0 ∧ (∀ i, δ i ≠ 0 → q i ≠ 0) ∧ δ i0 ≠ 0 ∧ ∑ i, δ i * f i ≤ 0 := by
    by_cases hf : ∑ i, δ1 i * f i ≤ 0
    · exact ⟨δ1, h1sum, h1g, h1supp, h1ne, hf⟩
    · refine ⟨fun i => -δ1 i, ?_, ?_, fun i hi => h1supp i (neg_ne_zero.mp hi),
        neg_ne_zero.mpr h1ne, ?_⟩
      · rw [sum_neg_distrib, h1sum, neg_zero]
      · simp only [neg_smul, sum_neg_distrib, h1g, neg_zero]
      · simp only [neg_mul, sum_neg_distrib]; linarith
  -- some coordinate of `δ` is negative
  set n := univ.filter fun i => δ i < 0 with hn
  have hnne : n.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
    have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ δ i := fun i _ => not_lt.mp (hne (mem_univ i))
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hδsum i0 (mem_univ _)
    exact hδne this
  obtain ⟨i1, hi1n, hi1min⟩ := exists_min_image n (fun i => q i / -δ i) hnne
  have hδi1 : δ i1 < 0 := (mem_filter.mp hi1n).2
  have hqi1 : 0 < q i1 := lt_of_le_of_ne (hq0 i1) (Ne.symm (hδsupp i1 hδi1.ne))
  set t := q i1 / -δ i1 with ht
  have htpos : 0 < t := div_pos hqi1 (by linarith)
  refine ⟨fun i => q i + t * δ i, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hi : δ i < 0
    · have := hi1min i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
    · have : 0 ≤ t * δ i := mul_nonneg htpos.le (not_lt.mp hi)
      linarith [hq0 i]
  · rw [sum_add_distrib, ← mul_sum, hδsum, hq1]; ring
  · simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum, hqg, hδg, smul_zero, add_zero]
  · have hsub : (univ.filter fun i => q i + t * δ i ≠ 0) ⊆ s := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, fun h0 => ?_⟩
      have hδ0' : δ i = 0 := by
        by_contra h; exact hδsupp i h h0
      exact (mem_filter.mp hi).2 (by rw [h0, hδ0']; ring)
    refine (ssubset_iff_of_subset hsub).mpr ⟨i1, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hqi1.ne'⟩
    · intro h
      apply (mem_filter.mp h).2
      rw [ht]; field_simp [hδi1.ne]; ring
  · simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    nlinarith [hδf]

/-- **Support reduction** (a Carathéodory reduction with a linear objective). A probability
vector `q` with `∑ qᵢ gᵢ = 0` in a finite-dimensional `F` can be replaced by a probability vector
`q'` with `∑ q'ᵢ gᵢ = 0`, support inside that of `q` of size at most `dim F + 1`, and
`∑ q'ᵢ fᵢ ≤ ∑ qᵢ fᵢ`. -/
theorem exists_supportReduce (g : ι → F) (f : ι → ℝ) (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hqg : ∑ i, q i • g i = 0) :
    ∃ q' : ι → ℝ, (∀ i, 0 ≤ q' i) ∧ ∑ i, q' i = 1 ∧ ∑ i, q' i • g i = 0 ∧
      (∀ i, q' i ≠ 0 → q i ≠ 0) ∧ #(univ.filter fun i => q' i ≠ 0) ≤ finrank ℝ F + 1 ∧
      ∑ i, q' i * f i ≤ ∑ i, q i * f i := by
  classical
  induction hN : #(univ.filter fun i => q i ≠ 0) using Nat.strong_induction_on generalizing q
    with
  | _ N ih =>
    by_cases hc : finrank ℝ F + 1 < N
    · obtain ⟨q', h0, h1, hg, hss, hf⟩ :=
        exists_supportReduce_step g f q hq0 hq1 hqg (hN ▸ hc)
      have hlt : #(univ.filter fun i => q' i ≠ 0) < N := hN ▸ card_lt_card hss
      obtain ⟨q'', h0', h1', hg', hsub', hc', hf'⟩ := ih _ hlt q' h0 h1 hg rfl
      refine ⟨q'', h0', h1', hg', fun i hi => ?_, hc', hf'.trans hf⟩
      have := hss.subset (mem_filter.mpr ⟨mem_univ _, hsub' i hi⟩)
      exact (mem_filter.mp this).2
    · exact ⟨q, hq0, hq1, hqg, fun _ h => h, by omega, le_rfl⟩

end Reduction

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The hull of the directions contains a ball** (Mémoli–Wang, proof of Lemma 5.2,
`eq:uniform-tangent-cover`). Let `p` be a probability vector with `∑ pᵢ uᵢ = 0`, let `v` be a unit
vector, and let `W` be a finite-dimensional subspace containing every `uᵢ - ⟪uᵢ, v⟫ v` with
`dim W + 1 ≤ k`. If every convex combination of at most `k` of the `uᵢ` with `pᵢ ≠ 0` has squared
norm at least `R ≥ 0`, then some `uᵢ` with `pᵢ ≠ 0` has `⟪uᵢ, v⟫ ≤ -√R`. -/
theorem exists_inner_le_neg_sqrt {ι : Type*} [Fintype ι] (u : ι → E) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hpu : ∑ i, p i • u i = 0)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] {v : E} (hv : ‖v‖ = 1)
    (hW : ∀ i, u i - ⟪u i, v⟫ • v ∈ W) {k : ℕ} (hk : finrank ℝ W + 1 ≤ k) {R : ℝ}
    (hsmall : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ i, q i ≠ 0 → p i ≠ 0) →
      #(univ.filter fun i => q i ≠ 0) ≤ k → R ≤ ‖∑ i, q i • u i‖ ^ 2) :
    ∃ i, p i ≠ 0 ∧ ⟪u i, v⟫ ≤ -√R := by
  classical
  let g : ι → W := fun i => ⟨u i - ⟪u i, v⟫ • v, hW i⟩
  let f : ι → ℝ := fun i => ⟪u i, v⟫
  have hlin : ∀ q : ι → ℝ, ((∑ i, q i • g i : W) : E) =
      ∑ i, q i • u i - (∑ i, q i * f i) • v := by
    intro q
    simp only [g, f, Submodule.coe_sum, Submodule.coe_smul, smul_sub, sum_sub_distrib,
      smul_smul, sum_smul]
  have hinner : ∀ q : ι → ℝ, ∑ i, q i * f i = ⟪∑ i, q i • u i, v⟫ := by
    intro q; simp only [f, sum_inner, real_inner_smul_left]
  have hpg : ∑ i, p i • g i = 0 := by
    apply Subtype.ext
    rw [hlin, hinner, hpu, inner_zero_left, zero_smul, sub_zero, Submodule.coe_zero]
  obtain ⟨q, hq0, hq1, hqg, hsub, hcard, hf⟩ := exists_supportReduce g f p hp0 hp1 hpg
  set T := ∑ i, q i * f i with hT
  have hT0 : T ≤ 0 := by
    have : ∑ i, p i * f i = 0 := by rw [hinner, hpu, inner_zero_left]
    linarith
  have hqu : ∑ i, q i • u i = T • v := by
    have := congrArg Subtype.val hqg
    rw [hlin, Submodule.coe_zero, sub_eq_zero] at this
    exact this
  have hR := hsmall q hq0 hq1 hsub (hcard.trans hk)
  rw [hqu, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs] at hR
  have hsq : √R ≤ -T := by
    rw [show -T = √(T ^ 2) by rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hT0]]
    exact Real.sqrt_le_sqrt hR
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i, q i * (-√R) < ∑ i, q i * f i := by
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra h; push Not at h; simp [h] at hq1
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · by_cases hqi : q i = 0
      · rw [hqi, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcon i (hsub i hqi)).le (hq0 i)
    · exact mul_lt_mul_of_pos_left (hcon j (hsub j hj)) (lt_of_le_of_ne (hq0 j) (Ne.symm hj))
  rw [← sum_mul, hq1, one_mul] at hlt
  linarith

end Ball

end SphericalRips
