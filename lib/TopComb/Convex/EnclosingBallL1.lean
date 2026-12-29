module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import TopComb.Convex.BallIntersection
public import TopComb.Riemannian.Jung.Euclidean

/-!
# Enclosing balls in `ℓ₁` and Hadamard matrices

V. L. Dol'nikov, *Jung constant in `l₁ⁿ`*, Math. Notes 42 (1987), 787–791, determines when the
general bound `n/(n+1)` for the ratio of circumradius and diameter is attained in `ℓ₁ⁿ`. This file
proves the theorems of the paper, which are also quoted in X. Li, *Upper bounds for Jung constants
of `ℓ₁ᵈ`* (arXiv:2610.14055), Section 1, and uses the contact points of a smallest enclosing ball
from Section 2 of that paper.

* If a Hadamard matrix of order `h` exists and `d ≥ h - 1`, then `ℓ₁ᵈ` contains `h` points with
  pairwise distances one that lie in no ball of radius less than `(h - 1)/h`
  (`TopComb.exists_points_of_isHadamard`).
* Every set with pairwise distances at most `D` in `ℓ₁ⁿ` lies in a ball of radius `ρ D` with a
  constant `ρ < n/(n+1)`, unless there is a Hadamard matrix of order `n + 1`
  (`TopComb.exists_isHadamard_iff_forall_le`).
* In even dimension `n = 2m` the bound improves to `(2m - 1)/(2m)`
  (`TopComb.exists_forall_dist_le_of_card_eq_two_mul`).

At the centre `c` of a smallest enclosing ball of finitely many points, of radius `R`, zero is a
convex combination `∑ₜ αₜ sₜ` of at most `n + 1` sign vectors with `⟨sₜ, yₜ - c⟩ = R` for one of the
given points `yₜ` (`TopComb.exists_signs_of_isCircumcenter`). If all distances are at most one,
then `R ≤ 1 - αₜ`. In each coordinate the weights of the positive signs have sum `1/2`; this gives
the third statement. If `R = n/(n+1)`, then all weights are `1/(n+1)` and the signs, together with a
column of ones, are a Hadamard matrix.
-/

@[expose] public section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb

/-- The sign `1` or `-1` that belongs to a Boolean value. -/
def realBoolSign (b : Bool) : ℝ := cond b 1 (-1)

theorem realBoolSign_mul_self (b : Bool) : realBoolSign b * realBoolSign b = 1 := by
  cases b <;> simp [realBoolSign]

theorem abs_realBoolSign (b : Bool) : |realBoolSign b| = 1 := by
  cases b <;> simp [realBoolSign]

variable {ι : Type*} [Fintype ι]

theorem sum_realBoolSign_mul_le_norm (s : ι → Bool) (x : PiLp 1 fun _ : ι ↦ ℝ) :
    ∑ k, realBoolSign (s k) * x k ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L1]
  refine sum_le_sum fun k _ ↦ (le_abs_self _).trans ?_
  rw [abs_mul, abs_realBoolSign, one_mul, Real.norm_eq_abs]

theorem exists_sum_realBoolSign_mul_eq_norm (x : PiLp 1 fun _ : ι ↦ ℝ) :
    ∃ s : ι → Bool, ∑ k, realBoolSign (s k) * x k = ‖x‖ := by
  refine ⟨fun k ↦ decide (0 ≤ x k), ?_⟩
  rw [PiLp.norm_eq_of_L1]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases le_or_gt 0 (x k) with h | h
  · simp [realBoolSign, h, abs_of_nonneg h]
  · simp [realBoolSign, not_le.2 h, abs_of_neg h]

/-- **Contact points of a smallest enclosing ball in `ℓ₁`.** Let `c` be a circumcentre of the points
`yᵢ`, with radius `R`. Then there are at most `n + 1` sign vectors `sₜ`, with positive weights `αₜ`
of sum one, such that `∑ₜ αₜ sₜ = 0` and `⟨sₜ, yₚ₍ₜ₎ - c⟩ = R` for one of the points. -/
theorem exists_signs_of_isCircumcenter {κ : Type*} [Finite κ]
    (y : κ → PiLp 1 fun _ : ι ↦ ℝ) {c : PiLp 1 fun _ : ι ↦ ℝ} {R : ℝ}
    (hc : ∀ i, ‖y i - c‖ ≤ R) (hmin : ∀ c', ∃ i, R ≤ ‖y i - c'‖) :
    ∃ (N : ℕ) (s : Fin N → ι → Bool) (α : Fin N → ℝ) (p : Fin N → κ),
      N ≤ Fintype.card ι + 1 ∧ (∀ t, 0 < α t) ∧ ∑ t, α t = 1 ∧
      (∀ k, ∑ t, α t * realBoolSign (s t k) = 0) ∧
      ∀ t, ∑ k, realBoolSign (s t k) * (y (p t) k - c k) = R := by
  classical
  let v (s : ι → Bool) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ realBoolSign (s k)
  set S : Set (EuclideanSpace ℝ ι) :=
    {z | ∃ s, z = v s ∧ ∃ i, ∑ k, realBoolSign (s k) * (y i k - c k) = R} with hS
  have hSfin : S.Finite := (Set.finite_range v).subset (by rintro _ ⟨s, rfl, -⟩; exact ⟨s, rfl⟩)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ convexHull ℝ S := by
    by_contra h0
    obtain ⟨w, hw⟩ := Jung.exists_forall_inner_pos_of_zero_notMem_convexHull hSfin.isCompact h0
    -- moving the centre in the direction `w` decreases all distances
    let w' : PiLp 1 fun _ : ι ↦ ℝ := WithLp.toLp 1 fun k ↦ w k
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ (i : κ) (s : ι → Bool),
        ∑ k, realBoolSign (s k) * (y i k - (c + t • w') k) < R := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro s
      have hle : ∑ k, realBoolSign (s k) * (y i k - c k) ≤ R :=
        (sum_realBoolSign_mul_le_norm s (y i - c)).trans (hc i)
      have hexp (t : ℝ) : ∑ k, realBoolSign (s k) * (y i k - (c + t • w') k) =
          ∑ k, realBoolSign (s k) * (y i k - c k) - t * ⟪w, v s⟫ := by
        simp only [PiLp.inner_apply, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        simp [w', v]
        ring
      rcases hle.eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hexp, h]
        have := mul_pos (Set.mem_Ioi.1 ht) (hw (v s) ⟨s, rfl, i, h⟩)
        linarith
      · refine nhdsWithin_le_nhds ?_
        have hcont : Continuous fun t : ℝ ↦
            ∑ k, realBoolSign (s k) * (y i k - c k) - t * ⟪w, v s⟫ := by fun_prop
        have := hcont.tendsto 0
        simp only [zero_mul, sub_zero] at this
        filter_upwards [this.eventually (gt_mem_nhds h)] with t ht
        rw [hexp]
        exact ht
    obtain ⟨t, ht⟩ := hev.exists
    obtain ⟨i, hi⟩ := hmin (c + t • w')
    obtain ⟨s, hs⟩ := exists_sum_realBoolSign_mul_eq_norm (y i - (c + t • w'))
    exact absurd (ht i s) (not_lt.2 (hi.trans_eq hs.symm))
  obtain ⟨τ, _, z, α, hzS, hai, hα, hα1, hαz⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hcard : Fintype.card τ ≤ Fintype.card ι + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [finrank_euclideanSpace] at h2
    omega
  choose s hs p hp using fun t ↦ (hzS (Set.mem_range_self t) : z t ∈ S)
  let e := (Fintype.equivFin τ).symm
  refine ⟨Fintype.card τ, s ∘ e, α ∘ e, p ∘ e, hcard, fun t ↦ hα _, ?_, fun k ↦ ?_, fun t ↦ hp _⟩
  · rw [← hα1]; exact e.sum_comp α
  · have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ x k) hαz
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h
    rw [← h]
    refine (e.sum_comp fun t ↦ α t * realBoolSign (s t k)).trans (sum_congr rfl fun t _ ↦ ?_)
    rw [hs t]

/-- Finitely many points of a proper metric space have a smallest enclosing ball. -/
theorem exists_forall_dist_le_and_forall_exists_le {X κ : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [Finite κ] [Nonempty κ] (y : κ → X) :
    ∃ (c : X) (R : ℝ), (∀ i, dist (y i) c ≤ R) ∧ ∀ c', ∃ i, R ≤ dist (y i) c' := by
  have hfin : (Set.range y).Finite := Set.finite_range y
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hfin.isBounded (Set.range_nonempty y)
  refine ⟨c, radiusAt (Set.range y) c, fun i ↦ dist_le_radiusAt hfin.isBounded ⟨i, rfl⟩ c,
    fun c' ↦ ?_⟩
  obtain ⟨-, ⟨i, rfl⟩, hi⟩ :=
    exists_dist_eq_radiusAt hfin.isCompact (Set.range_nonempty y) c'
  exact ⟨i, hi ▸ hc.radiusAt_le c'⟩

/-- In a normed space of dimension `n` it is enough to enclose any `n + 1` points in a ball: if
every family of `n + 1` points with pairwise distances at most one lies in a closed ball of radius
`ρ`, then every set with pairwise distances at most `D` lies in a closed ball of radius `ρ D`. -/
theorem exists_forall_dist_le_of_forall_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ : ℝ}
    (h : ∀ y : Fin (finrank ℝ E + 1) → E, (∀ i j, dist (y i) (y j) ≤ 1) →
      ∃ c, ∀ i, dist (y i) c ≤ ρ) {A : Set E} {D : ℝ} (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    ∃ c : E, ∀ x ∈ A, dist x c ≤ ρ * D := by
  classical
  have := FiniteDimensional.proper ℝ E
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  have hD : 0 ≤ D := dist_nonneg.trans (hA a ha a ha)
  rcases hD.eq_or_lt with rfl | hD
  · exact ⟨a, fun x hx ↦ by simpa using hA x hx a ha⟩
  obtain ⟨c, hc⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
    (F := fun x : A ↦ Metric.closedBall (x : E) (ρ * D))
    (fun i ↦ convex_closedBall _ _) (fun i ↦ isCompact_closedBall _ _) fun I hI ↦ by
      rcases I.eq_empty_or_nonempty with rfl | hne
      · simp
      have : Nonempty I := hne.to_subtype
      obtain ⟨f⟩ : Nonempty (I ↪ Fin (finrank ℝ E + 1)) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hI)
      have hg := Function.invFun_surjective f.injective
      set g : Fin (finrank ℝ E + 1) → I := Function.invFun f
      obtain ⟨c, hc⟩ := h (fun i ↦ D⁻¹ • (g i : A).1) fun i j ↦ by
        rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hD.le), inv_mul_le_iff₀ hD, mul_one]
        exact hA _ (g i : A).2 _ (g j : A).2
      refine ⟨D • c, Set.mem_iInter₂.2 fun x hx ↦ ?_⟩
      obtain ⟨i, hi⟩ := hg ⟨x, hx⟩
      have h1 := hc i
      rw [hi] at h1
      have h2 : dist ((x : A) : E) (D • c) = D * dist (D⁻¹ • ((x : A) : E)) c := by
        rw [← Real.norm_of_nonneg hD.le, ← dist_smul₀, smul_smul,
          Real.norm_of_nonneg hD.le, mul_inv_cancel₀ hD.ne', one_smul]
      rw [Metric.mem_closedBall, dist_comm, h2, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hD.le
  refine ⟨c, fun x hx ↦ ?_⟩
  have := Set.mem_iInter.1 hc ⟨x, hx⟩
  rwa [Metric.mem_closedBall, dist_comm] at this

section Contact

variable {κ : Type*} {y : κ → PiLp 1 fun _ : ι ↦ ℝ} {c : PiLp 1 fun _ : ι ↦ ℝ} {R : ℝ}
  {N : ℕ} {s : Fin N → ι → Bool} {α : Fin N → ℝ} {p : Fin N → κ}

/-- The radius of the smallest enclosing ball as a weighted mean over the contact points. -/
theorem sum_mul_sum_realBoolSign_eq (hα1 : ∑ t, α t = 1)
    (hbal : ∀ k, ∑ t, α t * realBoolSign (s t k) = 0)
    (hp : ∀ t, ∑ k, realBoolSign (s t k) * (y (p t) k - c k) = R) (z : PiLp 1 fun _ : ι ↦ ℝ) :
    ∑ t, α t * ∑ k, realBoolSign (s t k) * (y (p t) k - z k) = R := by
  have h1 (t : Fin N) : ∑ k, realBoolSign (s t k) * (y (p t) k - z k) =
      R + ∑ k, realBoolSign (s t k) * (c k - z k) := by
    rw [← hp t, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ t, α t * ∑ k, realBoolSign (s t k) * (c k - z k) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [← zero_mul (c k - z k), ← hbal k, sum_mul]
    exact sum_congr rfl fun t _ ↦ by ring
  simp_rw [h1, mul_add, sum_add_distrib, h2, ← sum_mul, hα1, one_mul, add_zero]

/-- If the points have pairwise distances at most one, the weight of a contact point is at most
`1 - R`. -/
theorem weight_le_one_sub (hy : ∀ i j, dist (y i) (y j) ≤ 1) (hα : ∀ t, 0 < α t)
    (hα1 : ∑ t, α t = 1) (hbal : ∀ k, ∑ t, α t * realBoolSign (s t k) = 0)
    (hp : ∀ t, ∑ k, realBoolSign (s t k) * (y (p t) k - c k) = R) (t : Fin N) : α t ≤ 1 - R := by
  classical
  have h := sum_mul_sum_realBoolSign_eq hα1 hbal hp (y (p t))
  rw [← add_sum_erase _ _ (mem_univ t)] at h hα1
  simp only [sub_self, mul_zero, sum_const_zero, zero_add] at h
  have h1 : R ≤ ∑ u ∈ univ.erase t, α u := by
    rw [← h]
    refine sum_le_sum fun u _ ↦ ?_
    have := (sum_realBoolSign_mul_le_norm (s u) (y (p u) - y (p t))).trans
      ((dist_eq_norm (y (p u)) (y (p t))).symm.le.trans (hy _ _))
    exact mul_le_of_le_one_right (hα u).le this
  linarith

omit [Fintype ι] in
/-- In every coordinate the weights of the contact points with a given sign have sum `1/2`. -/
theorem sum_filter_weight_eq (hα1 : ∑ t, α t = 1)
    (hbal : ∀ k, ∑ t, α t * realBoolSign (s t k) = 0) (k : ι) (b : Bool) :
    ∑ t with s t k = b, α t = 1 / 2 := by
  have h1 : ∑ t with s t k = true, α t + ∑ t with ¬ s t k = true, α t = 1 := by
    rw [sum_filter_add_sum_filter_not, hα1]
  have h2 : ∑ t with s t k = true, α t - ∑ t with ¬ s t k = true, α t = 0 := by
    rw [← hbal k, ← sum_filter_add_sum_filter_not univ (fun t ↦ s t k = true)
      (fun t ↦ α t * realBoolSign (s t k)), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun t ht ↦ ?_
    · rw [(mem_filter.1 ht).2]; simp [realBoolSign]
    · rw [Bool.eq_false_of_not_eq_true (mem_filter.1 ht).2]; simp [realBoolSign]
  cases b
  · simp only [Bool.not_eq_true] at h1 h2; linarith
  · linarith

end Contact

theorem finrank_piLp_one : finrank ℝ (PiLp 1 fun _ : ι ↦ ℝ) = Fintype.card ι :=
  finrank_eq_card_basis (PiLp.basisFun 1 ℝ ι)

/-- **Dol'nikov's theorem in even dimension.** For `m ≥ 1` a set in `ℓ₁²ᵐ` with pairwise distances
at most `D` lies in a closed ball of radius `(2m - 1)/(2m) · D` (V. L. Dol'nikov, *Jung constant in
`l₁ⁿ`* (1987)). -/
theorem exists_forall_dist_le_of_card_eq_two_mul {m : ℕ} (hm : 0 < m)
    (hι : Fintype.card ι = 2 * m) {A : Set (PiLp 1 fun _ : ι ↦ ℝ)} {D : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    ∃ c, ∀ x ∈ A, dist x c ≤ (2 * m - 1) / (2 * m) * D := by
  classical
  refine exists_forall_dist_le_of_forall_fin (fun y hy ↦ ?_) hA
  obtain ⟨c, R, hc, hmin⟩ := exists_forall_dist_le_and_forall_exists_le y
  refine ⟨c, fun i ↦ (hc i).trans ?_⟩
  by_contra! hR
  simp only [dist_eq_norm] at hc hmin
  obtain ⟨N, s, α, p, hN, hα, hα1, hbal, hp⟩ := exists_signs_of_isCircumcenter y hc hmin
  have hm0 : (0 : ℝ) < 2 * m := by positivity
  have hα2 (t : Fin N) : α t < 1 / (2 * m) := by
    have h1 := weight_le_one_sub hy hα hα1 hbal hp t
    have h2 : (2 * (m : ℝ) - 1) / (2 * m) = 1 - 1 / (2 * m) := by field_simp
    linarith
  obtain ⟨k⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hcount (b : Bool) : m + 1 ≤ #{t | s t k = b} := by
    have h1 := sum_filter_weight_eq hα1 hbal k b
    have hne : ({t | s t k = b} : Finset (Fin N)).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at h1
      norm_num at h1
    have h2 := sum_lt_sum_of_nonempty hne fun t _ ↦ hα2 t
    rw [h1, sum_const, nsmul_eq_mul, mul_one_div, lt_div_iff₀ hm0] at h2
    have h3 : (m : ℝ) < #{t | s t k = b} := by linarith
    exact_mod_cast h3
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun t ↦ s t k = true
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h1
  have := hcount true
  have := hcount false
  omega

/-- If `n + 1` points of `ℓ₁ⁿ` with pairwise distances at most one lie in no open ball of radius
`n/(n+1)`, there is a Hadamard matrix of order `n + 1`. -/
theorem exists_isHadamard_of_forall_exists_le {κ : Type*} [Finite κ] [Nonempty κ]
    (y : κ → PiLp 1 fun _ : ι ↦ ℝ) (hy : ∀ i j, dist (y i) (y j) ≤ 1)
    (h : ∀ c, ∃ i, (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≤ dist (y i) c) :
    ∃ H : Matrix (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) ℝ, H.IsHadamard := by
  classical
  obtain ⟨c, R, hc, hmin⟩ := exists_forall_dist_le_and_forall_exists_le y
  have hR : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≤ R := by
    obtain ⟨i, hi⟩ := h c
    exact hi.trans (hc i)
  simp only [dist_eq_norm] at hc hmin
  obtain ⟨N, s, α, p, hN, hα, hα1, hbal, hp⟩ := exists_signs_of_isCircumcenter y hc hmin
  have hw := weight_le_one_sub hy hα hα1 hbal hp
  generalize hn : Fintype.card ι = n at *
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hR' : 1 - R ≤ 1 / (n + 1) := by
    have : (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) := by field_simp; ring
    linarith
  -- there are `n + 1` contact points, and all weights are equal
  have hNeq : N = n + 1 := by
    refine hN.antisymm ?_
    have h1 : ∑ t, α t ≤ ∑ _t : Fin N, 1 / ((n : ℝ) + 1) :=
      sum_le_sum fun t _ ↦ (hw t).trans hR'
    rw [hα1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      one_le_div hn0] at h1
    exact_mod_cast h1
  subst hNeq
  have hαeq (t : Fin (n + 1)) : α t = 1 / (n + 1) := by
    refine (sum_eq_sum_iff_of_le fun t _ ↦ (hw t).trans hR').1 ?_ t (mem_univ t)
    rw [hα1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hReq : R = n / (n + 1) := by
    refine le_antisymm ?_ hR
    have h1 := hw 0
    rw [hαeq] at h1
    have : (n : ℝ) / (n + 1) = 1 - 1 / (n + 1) := by field_simp; ring
    linarith
  have hbal' (k : ι) : ∑ t, realBoolSign (s t k) = 0 := by
    have h1 := hbal k
    simp_rw [hαeq, ← mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  -- the contact points have pairwise distances one, attained by the signs
  set Y : Fin (n + 1) → PiLp 1 fun _ : ι ↦ ℝ := fun t ↦ y (p t)
  have hle (t j : Fin (n + 1)) :
      ∑ k, realBoolSign (s t k) * (Y t k - Y j k) ≤ if t = j then 0 else 1 := by
    split_ifs with htj
    · subst htj; simp
    · exact (sum_realBoolSign_mul_le_norm (s t) (Y t - Y j)).trans
        ((dist_eq_norm (Y t) (Y j)).symm.le.trans (hy _ _))
  have heq (t j : Fin (n + 1)) :
      ∑ k, realBoolSign (s t k) * (Y t k - Y j k) = if t = j then 0 else 1 := by
    refine (sum_eq_sum_iff_of_le fun t _ ↦ hle t j).1 ?_ t (mem_univ t)
    have h1 := sum_mul_sum_realBoolSign_eq hα1 hbal hp (Y j)
    simp_rw [hαeq, ← mul_sum] at h1
    rw [hReq, one_div_mul_eq_div, div_left_inj₀ hn0.ne'] at h1
    rw [h1]
    have h2 : ∑ i : Fin (n + 1), (if i = j then (0 : ℝ) else 1) =
        ∑ i : Fin (n + 1), (1 - if i = j then (1 : ℝ) else 0) :=
      sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [h2, sum_sub_distrib]
    simp
  have hsgn (t j : Fin (n + 1)) (k : ι) : 0 ≤ realBoolSign (s t k) * (Y t k - Y j k) := by
    by_cases htj : t = j
    · subst htj; simp
    have h1 : ∑ k, realBoolSign (s t k) * (Y t k - Y j k) = ∑ k, |Y t k - Y j k| := by
      refine le_antisymm (sum_le_sum fun k _ ↦ (le_abs_self _).trans ?_) ?_
      · rw [abs_mul, abs_realBoolSign, one_mul]
      · rw [heq, ite_eq_right htj]
        have := hy (p t) (p j)
        rwa [dist_eq_norm, PiLp.norm_eq_of_L1] at this
    have h2 := (sum_eq_sum_iff_of_le fun k _ ↦ (le_abs_self _).trans (by
      rw [abs_mul, abs_realBoolSign, one_mul])).1 h1 k (mem_univ k)
    rw [h2]
    exact abs_nonneg _
  -- in each coordinate the contact points take two values, according to the sign
  have hex (b : Bool) (k : ι) : ∃ t, s t k = b := by
    by_contra! hcon
    have := sum_filter_weight_eq hα1 hbal k b
    rw [filter_eq_empty_iff.2 fun t _ ↦ hcon t, sum_empty] at this
    norm_num at this
  choose tp htp using hex true
  choose tm htm using hex false
  let g (k : ι) : ℝ := (Y (tp k) k - Y (tm k) k) / 2
  have hYg (t : Fin (n + 1)) (k : ι) :
      Y t k = (Y (tp k) k + Y (tm k) k) / 2 + realBoolSign (s t k) * g k := by
    rcases hst : s t k with _ | _
    · have h1 := hsgn t (tm k) k
      have h2 := hsgn (tm k) t k
      rw [hst] at h1
      rw [htm] at h2
      simp only [realBoolSign, Bool.cond_false] at h1 h2 ⊢
      simp only [g]
      linarith
    · have h1 := hsgn t (tp k) k
      have h2 := hsgn (tp k) t k
      rw [hst] at h1
      rw [htp] at h2
      simp only [realBoolSign, Bool.cond_true] at h1 h2 ⊢
      simp only [g]
      linarith
  have hgram (t j : Fin (n + 1)) :
      ∑ k, g k * (1 - realBoolSign (s t k) * realBoolSign (s j k)) = if t = j then 0 else 1 := by
    rw [← heq t j]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hYg t k, hYg j k]
    linear_combination (-g k) * realBoolSign_mul_self (s t k)
  have hG : ∑ k, g k = n / (n + 1) := by
    have h1 : ∑ j, ∑ k, g k * (1 - realBoolSign (s 0 k) * realBoolSign (s j k)) = n := by
      simp_rw [hgram]
      have h2 : ∑ i : Fin (n + 1), (if 0 = i then (0 : ℝ) else 1) =
          ∑ i : Fin (n + 1), (1 - if 0 = i then (1 : ℝ) else 0) :=
        sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [h2, sum_sub_distrib]
      simp
    rw [sum_comm] at h1
    simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum, hbal', mul_zero, sub_zero] at h1
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    rw [eq_div_iff hn0.ne', h1]
  -- the signs and a column of ones
  let e : Fin (n + 1) ≃ Option ι := Fintype.equivOfCardEq (by simp [hn])
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun t u ↦
    (e u).elim 1 fun k ↦ realBoolSign (s t k)
  let d : Fin (n + 1) → ℝ := fun u ↦ (e u).elim (1 / ((n : ℝ) + 1)) g
  have hsq (t u : Fin (n + 1)) : H t u * H t u = 1 := by
    simp only [H]
    cases e u <;> simp [realBoolSign_mul_self]
  have hBH : H * Matrix.diagonal d * H.transpose = 1 := by
    ext t j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    have h1 : ∑ u, H t u * d u * H j u = ∑ x : Option ι,
        (x.elim 1 fun k ↦ realBoolSign (s t k)) * (x.elim (1 / ((n : ℝ) + 1)) g) *
          x.elim 1 fun k ↦ realBoolSign (s j k) :=
      e.sum_comp fun x : Option ι ↦ (x.elim 1 fun k ↦ realBoolSign (s t k)) *
        (x.elim (1 / ((n : ℝ) + 1)) g) * x.elim 1 fun k ↦ realBoolSign (s j k)
    rw [h1, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, mul_one]
    have h2 : ∑ k, realBoolSign (s t k) * g k * realBoolSign (s j k) =
        n / (n + 1) - if t = j then 0 else 1 := by
      rw [← hgram t j, ← hG, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [h2, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  have hHB : H.transpose * (H * Matrix.diagonal d) = 1 := mul_eq_one_comm.1 hBH
  have hd (u : Fin (n + 1)) : d u = 1 / (n + 1) := by
    have h1 := congrFun (congrFun hHB u) u
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, ← mul_assoc, hsq, one_mul, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq] at h1
    push_cast at h1
    rw [eq_div_iff hn0.ne', mul_comm, h1]
  have hdiag : H * Matrix.diagonal d = (1 / ((n : ℝ) + 1)) • H := by
    ext t u
    rw [Matrix.mul_diagonal, hd, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hfin {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : (1 / ((n : ℝ) + 1)) • M = 1) :
      M = (Fintype.card (Fin (n + 1)) : ℝ) • 1 := by
    rw [← hM, smul_smul, Fintype.card_fin]
    push_cast
    rw [mul_one_div, div_self hn0.ne', one_smul]
  refine ⟨H, fun t u ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    simp [hsq]
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    refine hfin ?_
    rw [← hBH, hdiag, Matrix.smul_mul]
  · rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    refine hfin ?_
    rw [← hHB, hdiag, Matrix.mul_smul]

/-- **Points in `ℓ₁` from a Hadamard matrix.** If there is a Hadamard matrix of order `n + 1`, then
every space `ℓ₁ᵈ` with `d ≥ n` contains `n + 1` points with pairwise distances one that lie in no
ball of radius less than `n/(n+1)` (V. L. Dol'nikov, *Jung constant in `l₁ⁿ`* (1987)). -/
theorem exists_points_of_isHadamard {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : H.IsHadamard) (hι : n ≤ Fintype.card ι) :
    ∃ v : Fin (n + 1) → PiLp 1 fun _ : ι ↦ ℝ, (∀ i j, i ≠ j → dist (v i) (v j) = 1) ∧
      ∀ c, ∃ i, (n : ℝ) / (n + 1) ≤ dist (v i) c := by
  classical
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hι)
  have hsq (t u : Fin (n + 1)) : H t u * H t u = 1 := by
    simpa using (Unitary.mem_iff.1 (hH.apply_mem t u)).1
  -- normalize the first column to `1`
  let K (t u : Fin (n + 1)) : ℝ := H t 0 * H t u
  have hKsq (t u : Fin (n + 1)) : K t u * K t u = 1 := by
    simp only [K]
    linear_combination (H t u * H t u) * hsq t 0 + hsq t u
  have hK0 (t : Fin (n + 1)) : K t 0 = 1 := hsq t 0
  have hK1 (t u : Fin (n + 1)) : K t u = 1 ∨ K t u = -1 := mul_self_eq_one_iff.1 (hKsq t u)
  have hrow {t j : Fin (n + 1)} (h : t ≠ j) : ∑ u, K t u * K j u = 0 := by
    have h1 := congrFun (congrFun hH.mul_conjTranspose t) j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero] at h1
    simp only [Matrix.conjTranspose_apply, star_trivial] at h1
    calc ∑ u, K t u * K j u = H t 0 * H j 0 * ∑ u, H t u * H j u := by
          rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by ring
      _ = 0 := by rw [h1, mul_zero]
  have hcol (k : Fin n) : ∑ t, K t k.succ = 0 := by
    have h1 := congrFun (congrFun hH.conjTranspose_mul 0) k.succ
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero k).symm,
      smul_zero] at h1
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h1
  let v (t : Fin (n + 1)) : PiLp 1 fun _ : ι ↦ ℝ :=
    WithLp.toLp 1 (Function.extend e (fun k ↦ K t k.succ / (n + 1)) 0)
  have hve (t : Fin (n + 1)) (k : Fin n) : v t (e k) = K t k.succ / (n + 1) :=
    e.injective.extend_apply (fun k ↦ K t k.succ / ((n : ℝ) + 1)) 0 k
  have hv0 (t : Fin (n + 1)) {i : ι} (hi : i ∉ Set.range e) : v t i = 0 :=
    Function.extend_apply' (fun k ↦ K t k.succ / ((n : ℝ) + 1)) (0 : ι → ℝ) i hi
  refine ⟨v, fun i j hij ↦ ?_, fun c ↦ ?_⟩
  · have hdiff (u : Fin (n + 1)) : |K i u - K j u| = 1 - K i u * K j u := by
      rcases hK1 i u with h | h <;> rcases hK1 j u with h' | h' <;> rw [h, h'] <;> norm_num
    rw [dist_eq_norm, PiLp.norm_eq_of_L1,
      ← Fintype.sum_of_injective e e.injective (fun k ↦ |K i k.succ - K j k.succ| / (n + 1))
        (fun k ↦ ‖(v i - v j) k‖) (fun k hk ↦ by simp [hv0 _ hk]) fun k ↦ by
          rw [PiLp.sub_apply, hve, hve, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hn0]]
    have h1 : ∑ u, |K i u - K j u| = n + 1 := by
      simp_rw [hdiff, sum_sub_distrib, hrow hij]
      simp
    rw [Fin.sum_univ_succ, hK0, hK0, sub_self, abs_zero, zero_add] at h1
    rw [← sum_div, h1, div_self hn0.ne']
  · have hle (t : Fin (n + 1)) :
        n / (n + 1) - ∑ k : Fin n, K t k.succ * c (e k) ≤ dist (v t) c := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L1]
      have h1 : ∑ k : Fin n, ‖(v t - c) (e k)‖ ≤ ∑ i, ‖(v t - c) i‖ := by
        rw [← sum_map univ e fun i ↦ ‖(v t - c) i‖]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _
      refine le_trans ?_ h1
      have h2 : (n : ℝ) / (n + 1) = ∑ _k : Fin n, 1 / ((n : ℝ) + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      rw [h2, ← sum_sub_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      rw [PiLp.sub_apply, hve, Real.norm_eq_abs]
      have h3 : 1 / ((n : ℝ) + 1) - K t k.succ * c (e k) =
          K t k.succ * (K t k.succ / (n + 1) - c (e k)) := by
        rw [mul_sub, ← mul_div_assoc, hKsq]
      rw [h3]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have : |K t k.succ| = 1 := by rcases hK1 t k.succ with h | h <;> simp [h]
      rw [this, one_mul]
    have hsum : ∑ _t : Fin (n + 1), (n : ℝ) / (n + 1) ≤ ∑ t, dist (v t) c := by
      refine le_trans (le_of_eq ?_) (sum_le_sum fun t _ ↦ hle t)
      rw [sum_sub_distrib, sum_comm]
      simp_rw [← sum_mul, hcol]
      simp
    obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty hsum
    exact ⟨i, hi⟩

/-- **Dol'nikov's theorem.** The constant `n/(n+1)` in the bound `R ≤ n/(n+1) · D` for the radius
`R` of an enclosing ball of a set with pairwise distances at most `D` is best possible in `ℓ₁ⁿ` if
and only if there is a Hadamard matrix of order `n + 1` (V. L. Dol'nikov, *Jung constant in `l₁ⁿ`*
(1987)). -/
theorem exists_isHadamard_iff_forall_le :
    (∃ H : Matrix (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) ℝ, H.IsHadamard) ↔
      ∀ ρ : ℝ, (∀ (A : Set (PiLp 1 fun _ : ι ↦ ℝ)) (D : ℝ),
        (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) → ∃ c, ∀ x ∈ A, dist x c ≤ ρ * D) →
          (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≤ ρ := by
  classical
  constructor
  · rintro ⟨H, hH⟩ ρ hρ
    obtain ⟨v, hv, hvc⟩ := exists_points_of_isHadamard (ι := ι) hH le_rfl
    obtain ⟨c, hc⟩ := hρ (Set.range v) 1 (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      by_cases h : i = j
      · subst h; simp
      · exact (hv i j h).le)
    obtain ⟨i, hi⟩ := hvc c
    simpa using hi.trans (hc _ ⟨i, rfl⟩)
  · intro h
    by_contra hH
    set r : ℝ := (Fintype.card ι : ℝ) / (Fintype.card ι + 1)
    let E := PiLp 1 fun _ : ι ↦ ℝ
    let κ := Fin (finrank ℝ E + 1)
    -- the families of `n + 1` points with pairwise distances at most one that contain `0`
    let S : Set (κ → E) := {y | y 0 = 0 ∧ ∀ i j, dist (y i) (y j) ≤ 1}
    have hS : IsCompact S := by
      refine (isCompact_univ_pi fun _ : κ ↦ isCompact_closedBall (0 : E) 1).of_isClosed_subset ?_
        fun y hy i _ ↦ by simpa [hy.1] using hy.2 i 0
      have h0 : S = {y | y 0 = 0} ∩ ⋂ i, ⋂ j, {y | dist (y i) (y j) ≤ 1} := by
        ext y; simp [S]
      rw [h0]
      exact (isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const)
    let U : {ρ : ℝ // ρ < r} → Set (κ → E) := fun ρ ↦ {y | ∃ c, ∀ i, dist (y i) c < ρ}
    have hU (ρ) : IsOpen (U ρ) := by
      simp only [U, Set.ofPred_exists, Set.ofPred_forall]
      exact isOpen_iUnion fun c ↦ isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
    have hne : Nonempty {ρ : ℝ // ρ < r} := ⟨⟨r - 1, by linarith⟩⟩
    have hcov : S ⊆ ⋃ ρ, U ρ := by
      intro y hy
      have h1 : ¬ ∀ c, ∃ i, r ≤ dist (y i) c := fun h1 ↦
        hH (exists_isHadamard_of_forall_exists_le y hy.2 h1)
      push Not at h1
      obtain ⟨c, hc⟩ := h1
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ dist (y i) c
      obtain ⟨ρ, h1, h2⟩ := exists_between (hc i₀)
      exact Set.mem_iUnion.2 ⟨⟨ρ, h2⟩, c, fun i ↦ (hi₀ i).trans_lt h1⟩
    have hdir : Directed (· ⊆ ·) U := fun a b ↦
      ⟨⟨max a b, max_lt a.2 b.2⟩, fun y ⟨c, hc⟩ ↦ ⟨c, fun i ↦ (hc i).trans_le (le_max_left _ _)⟩,
        fun y ⟨c, hc⟩ ↦ ⟨c, fun i ↦ (hc i).trans_le (le_max_right _ _)⟩⟩
    obtain ⟨⟨ρ, hρ⟩, hSρ⟩ := hS.elim_directed_cover U hU hcov hdir
    refine (h ρ fun A D hA ↦ exists_forall_dist_le_of_forall_fin (fun y hy ↦ ?_) hA).not_gt hρ
    obtain ⟨c, hc⟩ := hSρ (show (fun i ↦ y i - y 0) ∈ S from
      ⟨sub_self _, fun i j ↦ by simpa using hy i j⟩)
    refine ⟨c + y 0, fun i ↦ ?_⟩
    have := (hc i).le
    rwa [dist_eq_norm, sub_sub, add_comm (y 0), ← dist_eq_norm] at this

end TopComb
