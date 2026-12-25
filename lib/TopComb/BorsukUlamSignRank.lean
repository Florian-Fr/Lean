module

public import TopComb.BorsukUlam
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Borsuk–Ulam theorem and sign rank with margin

For `γ ∈ ℝ` consider the partial function on pairs of points of the sphere `S^n ⊆ ℝ^{n+1}` that is
`+1` if `⟪x, y⟫ ≥ γ`, `-1` if `⟪x, y⟫ ≤ -γ`, and unspecified otherwise. A *realization* in an inner
product space `E` consists of vectors `u x, v y ∈ E` whose inner products `⟪u x, v y⟫` have the
specified signs. For `0 < γ`, the inclusion of the sphere is a realization in dimension `n + 1`.

`exists_finset_le_finrank_of_margin`: for every `γ < 1` there is a finite set `N` of points of the
sphere such that every realization over `N × N` has dimension at least `n + 1`. So a finite
partial sign matrix that is realized by unit vectors with margin `γ`, for a constant `γ`
arbitrarily close to `1`, can have arbitrarily large sign rank. This is the theorem of H. Hatami,
K. Hosseini and X. Meng, *A Borsuk-Ulam lower bound for sign-rank and its applications*, Proc.
55th ACM Symposium on Theory of Computing (2023), 463-471.

The proof: let `N` be a finite `δ`-net of the sphere with `2 δ² ≤ 1 - γ`, and suppose that `u, v`
is a realization in dimension at most `n`. The map `U x = ∑_{a ∈ N} max(0, δ - |x - a|) u a` is
continuous, so `U x = U (-x)` for some `x` (Borsuk–Ulam). Choose `b ∈ N` within `δ` of `x`. The
points `a ∈ N` that contribute to `U x` have inner product at least `γ` with `b`, and those that
contribute to `U (-x)` have inner product at most `-γ` with `b`. So `⟪U x, v b⟫ > 0` and
`⟪U (-x), v b⟫ ≤ 0`, a contradiction.
-/

@[expose] public section

open Metric Module TopComb.Examples
open scoped RealInnerProductSpace

namespace TopComb.BorsukUlam

variable {n : ℕ}

/-- Vectors `u x, v y` of `E` realize the inner products of absolute value at least `γ` between
points of the set `N` of the sphere: `⟪u x, v y⟫` is positive if `⟪x, y⟫ ≥ γ` and negative if
`⟪x, y⟫ ≤ -γ`. -/
def IsMarginRealization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Set (Sphere n)) (γ : ℝ) (u v : Sphere n → E) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, (γ ≤ ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ → 0 < ⟪u x, v y⟫) ∧
    (⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ ≤ -γ → ⟪u x, v y⟫ < 0)

theorem IsMarginRealization.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N N' : Set (Sphere n)} {γ : ℝ} {u v : Sphere n → E} (h : IsMarginRealization N' γ u v)
    (hN : N ⊆ N') : IsMarginRealization N γ u v :=
  fun x hx y hy => h x (hN hx) y (hN hy)

/-- Two unit vectors within `δ` of a common point have inner product at least `1 - 2 δ²`. -/
theorem le_inner_of_dist_lt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x a b : F}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {δ : ℝ} (hxa : dist x a < δ) (hxb : dist x b < δ) :
    1 - 2 * δ ^ 2 ≤ ⟪a, b⟫ := by
  have h1 : ‖a - b‖ ≤ 2 * δ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left a b x]
  have h2 := norm_sub_sq_real a b
  rw [ha, hb] at h2
  have h3 : ‖a - b‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- **Sign rank and margin** (Hatami, Hosseini and Meng). For every `γ < 1` there is a finite set
`N` of points of the sphere `S^n` such that vectors `u x, v y` (`x, y ∈ N`) of an inner product
space `E` with `⟪u x, v y⟫ > 0` whenever `⟪x, y⟫ ≥ γ` and `⟪u x, v y⟫ < 0` whenever `⟪x, y⟫ ≤ -γ`
exist only if `dim E ≥ n + 1`. -/
theorem exists_finset_le_finrank_of_margin (n : ℕ) {γ : ℝ} (hγ : γ < 1) :
    ∃ N : Finset (Sphere n), ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (u v : Sphere n → E), IsMarginRealization (N : Set (Sphere n)) γ u v →
        n + 1 ≤ finrank ℝ E := by
  obtain ⟨δ, hδ, hδγ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ^ 2 ≤ 1 - γ := by
    refine ⟨min 1 ((1 - γ) / 2), lt_min one_pos (by linarith), ?_⟩
    have h1 : min 1 ((1 - γ) / 2) ≤ 1 := min_le_left _ _
    have h2 : min 1 ((1 - γ) / 2) ≤ (1 - γ) / 2 := min_le_right _ _
    have h3 : 0 < min 1 ((1 - γ) / 2) := lt_min one_pos (by linarith)
    nlinarith
  obtain ⟨N, -, hN⟩ := (isCompact_univ (X := Sphere n)).elim_nhds_subcover (fun a => ball a δ)
    fun a _ => ball_mem_nhds a hδ
  refine ⟨N, fun E _ _ _ u v huv => ?_⟩
  by_contra hE
  let U : Sphere n → E := fun x => ∑ a ∈ N, max 0 (δ - dist x a) • u a
  have hU : Continuous U := by
    refine continuous_finsetSum _ fun a _ => Continuous.smul ?_ continuous_const
    exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  obtain ⟨x, hx⟩ := exists_antipodal_eq_finrank (n := n) (by omega) hU
  obtain ⟨b, hb, hxb⟩ : ∃ b ∈ N, dist x b < δ := by
    have := hN (Set.mem_univ x)
    simpa only [Set.mem_iUnion, mem_ball, exists_prop] using this
  have hnorm : ∀ a : Sphere n, ‖(a : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := fun a =>
    mem_sphere_zero_iff_norm.mp a.property
  have hinner : ∀ y : Sphere n, ⟪U y, v b⟫ = ∑ a ∈ N, max 0 (δ - dist y a) * ⟪u a, v b⟫ := by
    intro y
    simp only [U, sum_inner, real_inner_smul_left]
  have hpos : 0 < ⟪U x, v b⟫ := by
    rw [hinner]
    refine Finset.sum_pos' (fun a ha => ?_) ⟨b, hb, ?_⟩
    · rcases le_or_gt δ (dist x a) with h | h
      · rw [max_eq_left (by linarith), zero_mul]
      · refine mul_nonneg (le_max_left _ _) ((huv a ha b hb).1 ?_).le
        have := le_inner_of_dist_lt (hnorm a) (hnorm b) h hxb
        linarith
    · refine mul_pos (lt_max_of_lt_right (by linarith)) ((huv b hb b hb).1 ?_)
      rw [real_inner_self_eq_norm_sq, hnorm]
      linarith
  have hneg : ⟪U (-x), v b⟫ ≤ 0 := by
    rw [hinner]
    refine Finset.sum_nonpos fun a ha => ?_
    rcases le_or_gt δ (dist (-x) a) with h | h
    · rw [max_eq_left (by linarith), zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) ((huv a ha b hb).2 ?_).le
      have h1 : dist (x : EuclideanSpace ℝ (Fin (n + 1))) (-a) < δ := by
        rw [← dist_neg_neg, neg_neg]
        exact h
      have h2 := le_inner_of_dist_lt (by rw [norm_neg, hnorm]) (hnorm b) h1 hxb
      rw [inner_neg_left] at h2
      linarith
  rw [hx] at hpos
  exact absurd hpos hneg.not_gt

/-- **The sign rank of inner products on the sphere with margin.** For `0 < γ < 1` there is a
finite set `N` of points of `S^n` such that the inner products of absolute value at least `γ`
between points of `N` are realized in an inner product space `E` if and only if
`dim E ≥ n + 1`. -/
theorem exists_finset_isMarginRealization_iff (n : ℕ) {γ : ℝ} (h0 : 0 < γ) (hγ : γ < 1) :
    ∃ N : Finset (Sphere n), ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E],
        (∃ u v : Sphere n → E, IsMarginRealization (N : Set (Sphere n)) γ u v) ↔
          n + 1 ≤ finrank ℝ E := by
  obtain ⟨N, hN⟩ := exists_finset_le_finrank_of_margin n hγ
  refine ⟨N, fun E _ _ _ => ⟨fun ⟨u, v, h⟩ => hN E u v h, fun hE => ?_⟩⟩
  let b := stdOrthonormalBasis ℝ E
  have hb : Orthonormal ℝ fun i : Fin (n + 1) => b (Fin.castLE hE i) :=
    b.orthonormal.comp _ (Fin.castLE_injective hE)
  let u : Sphere n → E := fun x => ∑ i, (x : EuclideanSpace ℝ (Fin (n + 1))) i • b (Fin.castLE hE i)
  have hu : ∀ x y : Sphere n, ⟪u x, u y⟫ = ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ := by
    intro x y
    simp only [u]
    rw [hb.inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  exact ⟨u, u, fun x _ y _ => ⟨fun h => by rw [hu]; linarith, fun h => by rw [hu]; linarith⟩⟩

/-- **There is no sign-preserving arrangement in smaller dimension.** If the signs of the inner
products `⟪u x, v y⟫`, for vectors `u x, v y` of an inner product space `E` indexed by the points
of `S^n`, agree with those of `⟪x, y⟫` whenever `|⟪x, y⟫| ≥ γ`, for some `γ < 1`, then
`dim E ≥ n + 1`. No continuity of `u` and `v` is assumed. -/
theorem le_finrank_of_isMarginRealization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ} (hγ : γ < 1) {u v : Sphere n → E}
    (h : IsMarginRealization Set.univ γ u v) : n + 1 ≤ finrank ℝ E := by
  obtain ⟨N, hN⟩ := exists_finset_le_finrank_of_margin n hγ
  exact hN E u v (h.mono (Set.subset_univ _))

end TopComb.BorsukUlam
