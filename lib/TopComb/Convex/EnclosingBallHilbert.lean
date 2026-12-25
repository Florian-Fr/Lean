module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TopComb.Riemannian.Jung.Euclidean

/-!
# Enclosing balls in Hilbert space

A set of diameter `D` in a real Hilbert space lies in a closed ball of radius `D/√2`
(`TopComb.exists_forall_dist_le_div_sqrt_two`), and in an infinite-dimensional space no smaller
constant works for all sets (`TopComb.exists_orthonormal_enclosing_radius_ge`). This is the theorem
of N. A. Routledge, *A result in Hilbert space*, Quart. J. Math. Oxford Ser. (2) 3 (1952), 12–18, as
quoted in Section 2 of arXiv:2607.18447.

For a finite set the bound follows from Jung's theorem in the span of the set, since
`√(n / (2 (n + 1))) ≤ 1/√2`. In general the closed balls of radius `D/√2` around the points of the
set are compact in the weak topology, and any finitely many of them have a common point. An infinite
orthonormal set has pairwise distances `√2`, and every point has distance at least one from some of
its elements up to an arbitrarily small `ε`, because the inner products with a fixed vector tend to
zero.
-/

@[expose] public section

open Module
open scoped RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite set with pairwise distances at most `D` in a real inner product space lies in a closed
ball of radius `D/√2`. -/
theorem exists_forall_dist_le_div_sqrt_two_of_finite {A : Set E} (hA : A.Finite) {D : ℝ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : ∃ c, ∀ x ∈ A, dist x c ≤ D / √2 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD a ha a ha)
  let F := Submodule.span ℝ A
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ hA
  let B : Set F := (↑) ⁻¹' A
  have hB : B.Finite := hA.preimage Subtype.val_injective.injOn
  have hBne : B.Nonempty := ⟨⟨a, Submodule.subset_span ha⟩, ha⟩
  have hdiam : Metric.diam B ≤ D := Metric.diam_le_of_forall_dist_le hD0 fun x hx y hy ↦
    hD x hx y hy
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hB.isBounded hBne
  refine ⟨c, fun x hx ↦ ?_⟩
  have h1 : dist x (c : E) ≤ circumradius B := by
    rw [← hc]
    exact dist_le_radiusAt hB.isBounded (a := ⟨x, Submodule.subset_span hx⟩) hx c
  refine h1.trans ?_
  have h2 := Jung.euclidean_jung F hB.isCompact
  have h3 := circumradius_nonneg B
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ hD0
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  have h4 : Metric.diam B ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ Metric.diam_nonneg hdiam 2
  have hn : (0 : ℝ) < finrank ℝ F + 1 := by positivity
  have h5 : (finrank ℝ F + 1 : ℝ) * (circumradius B ^ 2 * 2) ≤ (finrank ℝ F + 1) * D ^ 2 := by
    nlinarith [sq_nonneg D, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (finrank ℝ F))]
  exact le_of_mul_le_mul_left h5 hn

/-- **Routledge's theorem.** A set with pairwise distances at most `D` in a real Hilbert space lies
in a closed ball of radius `D/√2` (N. A. Routledge, *A result in Hilbert space* (1952)). -/
theorem exists_forall_dist_le_div_sqrt_two [CompleteSpace E] {A : Set E} {D : ℝ}
    (hD : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : ∃ c, ∀ x ∈ A, dist x c ≤ D / √2 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  let K (x : A) : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℝ E x) (D / √2)
  have hK (x : A) (c : E) : StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E c) ∈ K x ↔
      dist (x : E) c ≤ D / √2 := by
    rw [dist_comm]
    simp only [K, Set.mem_preimage, Metric.mem_closedBall]
    exact (InnerProductSpace.toDual ℝ E).isometry.dist_eq c x ▸ Iff.rfl
  obtain ⟨f, -, hf⟩ := (WeakDual.isCompact_closedBall
      (InnerProductSpace.toDual ℝ E a) (D / √2)).inter_iInter_nonempty K
    (fun x ↦ WeakDual.isClosed_closedBall _ _) fun I ↦ by
      obtain ⟨c, hc⟩ := exists_forall_dist_le_div_sqrt_two_of_finite
        (A := Subtype.val '' (insert ⟨a, ha⟩ I : Set A))
        ((I.finite_toSet.insert _).image _) (D := D) (by
          rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
          exact hD x x.2 y y.2)
      refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E c), ?_, ?_⟩
      · exact (hK ⟨a, ha⟩ c).2 (hc _ ⟨_, Set.mem_insert _ _, rfl⟩)
      · exact Set.mem_iInter₂.2 fun x hx ↦
          (hK x c).2 (hc _ ⟨_, Set.mem_insert_of_mem _ hx, rfl⟩)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f), fun x hx ↦ ?_⟩
  rw [← hK ⟨x, hx⟩]
  simpa using Set.mem_iInter.1 hf ⟨x, hx⟩

/-- **The constant in Routledge's theorem is best possible.** Every infinite-dimensional real inner
product space contains a set `A` with pairwise distances at most one such that no ball of radius
less than `1/√2` contains `A`. -/
theorem exists_orthonormal_enclosing_radius_ge (hE : ¬ FiniteDimensional ℝ E) :
    ∃ A : Set E, (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) ∧
      ∀ (c : E) (r : ℝ), (∀ x ∈ A, dist x c ≤ r) → 1 / √2 ≤ r := by
  obtain ⟨w, -, hw⟩ := exists_maximal_orthonormal (𝕜 := ℝ) (E := E) (s := ∅) (by simp)
  obtain ⟨hwo, hwm⟩ := hw
  have hinf : w.Infinite := by
    intro hfin
    have : FiniteDimensional ℝ (Submodule.span ℝ w) := FiniteDimensional.span_of_finite ℝ hfin
    have h1 := (maximal_orthonormal_iff_orthogonalComplement_eq_bot hwo).1 fun u hu hu' ↦
      hwm u hu hu'
    rw [Submodule.orthogonal_eq_bot_iff] at h1
    refine hE (Module.finite_def.2 ?_)
    rw [← h1]
    exact Submodule.fg_span hfin
  have := hinf.to_subtype
  have hs : 0 < √(2 : ℝ) := by positivity
  have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨(fun e ↦ (√2)⁻¹ • e) '' w, ?_, fun c r hr ↦ ?_⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    by_cases h : e = e'
    · subst h; simp
    have h1 : ‖e - e'‖ ^ 2 = 2 := by
      have h2 : ⟪e, e'⟫ = 0 := hwo.2 (i := ⟨e, he⟩) (j := ⟨e', he'⟩) fun h' ↦
        h (congrArg Subtype.val h')
      rw [norm_sub_sq_real, h2, hwo.1 ⟨e, he⟩, hwo.1 ⟨e', he'⟩]
      norm_num
    have h3 : ‖e - e'‖ = √2 := by rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [dist_smul₀, dist_eq_norm, h3, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hs.ne']
  · have hr0 : 0 ≤ r := by
      obtain ⟨e, he⟩ := hinf.nonempty
      exact dist_nonneg.trans (hr _ ⟨e, he, rfl⟩)
    by_contra! hlt
    have hr2 : r ^ 2 < 1 / 2 := by
      have := pow_lt_pow_left₀ hlt hr0 two_ne_zero
      rwa [div_pow, hsq, one_pow] at this
    -- some `e ∈ w` has small inner product with `c`
    have hsum := (hwo.inner_products_summable c).tendsto_cofinite_zero
    have hδ : 0 < (1 / 2 - r ^ 2) / 2 := by linarith
    obtain ⟨e, he⟩ := (hsum.eventually (gt_mem_nhds (pow_pos hδ 2))).exists
    have he' : ⟪(e : E), c⟫ < (1 / 2 - r ^ 2) / 2 := by
      refine (le_abs_self _).trans_lt ?_
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le he
    have h1 := hr _ ⟨e, e.2, rfl⟩
    have h2 : dist ((√2)⁻¹ • (e : E)) c ^ 2 = 1 / 2 - 2 * ((√2)⁻¹ * ⟪(e : E), c⟫) + ‖c‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, hwo.1 e, inner_smul_left, mul_one,
        Real.norm_of_nonneg (by positivity), inv_pow, hsq]
      simp
    have h3 : dist ((√2)⁻¹ • (e : E)) c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    have h4 : (√(2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.one_le_sqrt]; norm_num)
    have h5 : (√2)⁻¹ * ⟪(e : E), c⟫ ≤ (√2)⁻¹ * ((1 / 2 - r ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left he'.le (by positivity)
    have h6 : (√2)⁻¹ * ((1 / 2 - r ^ 2) / 2) < (1 / 2 - r ^ 2) / 2 * 1 := by
      rw [mul_comm]
      refine mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ ?_) hδ
      rw [Real.lt_sqrt zero_le_one]; norm_num
    nlinarith [sq_nonneg ‖c‖]

end TopComb
