module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Polytopes in the unit ball that contain a large ball

The convex hull of a finite set `V` contains the ball of radius `r` around the origin if and only if
its support function is at least `r` on the unit sphere. This gives three constructions of
polytopes with vertices on the unit sphere of an `n`-dimensional space:

* the hull of an `η`-dense subset of the sphere contains the ball of radius `1 - η² / 2`;
* the crosspolytope contains the ball of radius `1 / √n`;
* if the space is divided into `q` orthogonal blocks, and the hull of a finite set `V j` in block
  `j` contains the ball of radius `r` of this block, then the hull of the union of the sets `V j`
  contains the ball of radius `r / √q`.

## Main results

* `TopComb.closedBall_subset_convexHull_iff`: the criterion by the support function.
* `TopComb.closedBall_subset_convexHull_of_dense`: dense subsets of the sphere.
* `TopComb.closedBall_subset_convexHull_orthonormalBasis`: the crosspolytope.
* `TopComb.closedBall_subset_convexHull_iUnion`: the combination of blocks.
* `TopComb.exists_finset_blocks`: blocks of dimension at most `k` and dense sets in each of them,
  together `q 3^k` points, with a ball of radius `1 / (2 √q)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.3.
-/

public section

open Metric Module Set

open scoped RealInnerProductSpace NNReal

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The support function -/

/-- If for every vector `x ≠ 0` some point `v` of the finite set `V` satisfies `r ‖x‖ ≤ ⟪v, x⟫`,
then the convex hull of `V` contains the ball of radius `r` around the origin. -/
theorem closedBall_subset_convexHull [CompleteSpace E] [Nontrivial E] {V : Set E} (hV : V.Finite)
    {r : ℝ} (h : ∀ x ≠ 0, ∃ v ∈ V, r * ‖x‖ ≤ ⟪v, x⟫) : closedBall 0 r ⊆ convexHull ℝ V := by
  intro y hy
  by_contra hyV
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ V)
    (hV.isCompact_convexHull (𝕜 := ℝ)).isClosed hyV
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (z : E) : f z = ⟪z, w⟫ := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rcases eq_or_ne w 0 with h0 | h0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨v, hv, -⟩ := h x hx
    have h1 := hf v (subset_convexHull ℝ V hv)
    rw [hw, h0, inner_zero_right] at h1 hu
    exact absurd h1 (not_lt.2 hu.le)
  · obtain ⟨v, hv, hvw⟩ := h w h0
    have h1 := hf v (subset_convexHull ℝ V hv)
    rw [hw] at h1 hu
    have h2 : ⟪y, w⟫ ≤ r * ‖w‖ := (real_inner_le_norm y w).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hy) (norm_nonneg w))
    linarith

/-- **The support function.** The convex hull of a finite set `V` contains the ball of radius
`r ≥ 0` around the origin if and only if for every vector `x` some point `v` of `V` satisfies
`r ‖x‖ ≤ ⟪v, x⟫`. -/
theorem closedBall_subset_convexHull_iff [CompleteSpace E] {V : Set E} (hV : V.Finite) {r : ℝ}
    (hr : 0 ≤ r) : closedBall 0 r ⊆ convexHull ℝ V ↔ ∀ x, ∃ v ∈ V, r * ‖x‖ ≤ ⟪v, x⟫ := by
  constructor
  · intro h x
    have hy : (r * ‖x‖⁻¹) • x ∈ convexHull ℝ V := by
      refine h (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hr, mul_assoc]
      exact mul_le_of_le_one_right hr (inv_mul_le_one)
    by_contra! hcon
    have h1 : convexHull ℝ V ⊆ {v | ⟪v, x⟫ < r * ‖x‖} := by
      refine convexHull_min hcon ?_
      have h1 := convex_halfSpace_lt (innerₛₗ ℝ x).isLinear (r * ‖x‖)
      simp only [innerₛₗ_apply_apply, real_inner_comm] at h1 ⊢
      exact h1
    have h2 := h1 hy
    rw [mem_ofPred_eq, inner_smul_left, real_inner_self_eq_norm_sq] at h2
    refine h2.ne ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := norm_pos_iff.2 hx
      simp only [map_mul, conj_trivial]
      field_simp
  · intro h
    rcases subsingleton_or_nontrivial E with hE | hE
    · obtain ⟨v, hv, -⟩ := h 0
      exact fun y _ ↦ subset_convexHull ℝ V (Subsingleton.elim v y ▸ hv)
    · exact closedBall_subset_convexHull hV fun x _ ↦ h x

/-! ### Dense subsets of the sphere -/

/-- If two unit vectors have distance at most `η`, their inner product is at least `1 - η² / 2`. -/
theorem one_sub_le_inner_of_dist_le {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {η : ℝ}
    (h : dist x y ≤ η) : 1 - η ^ 2 / 2 ≤ ⟪x, y⟫ := by
  rw [dist_eq_norm] at h
  have h1 := norm_sub_sq_real x y
  have h2 : ‖x - y‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hx, hy] at h1
  linarith

/-- Some point `v` of an `η`-dense subset of the sphere satisfies `(1 - η² / 2) ‖x‖ ≤ ⟪v, x⟫`. -/
theorem exists_mem_le_inner_of_dense {D : Set E} (hD : D ⊆ sphere 0 1) {η : ℝ}
    (hη : ∀ x ∈ sphere (0 : E) 1, ∃ y ∈ D, dist x y ≤ η) {x : E} (hx : x ≠ 0) :
    ∃ v ∈ D, (1 - η ^ 2 / 2) * ‖x‖ ≤ ⟪v, x⟫ := by
  have hx' := norm_pos_iff.2 hx
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  obtain ⟨v, hv, h⟩ := hη (‖x‖⁻¹ • x) (mem_sphere_zero_iff_norm.2 h1)
  refine ⟨v, hv, ?_⟩
  have h2 := one_sub_le_inner_of_dist_le h1 (mem_sphere_zero_iff_norm.1 (hD hv)) h
  rw [inner_smul_left, conj_trivial, real_inner_comm, inv_mul_eq_div, le_div_iff₀ hx'] at h2
  exact h2

/-- **The hull of a dense subset of the sphere.** If every point of the unit sphere is at distance
at most `η` from a finite subset `D` of the sphere, then the convex hull of `D` contains the ball of
radius `1 - η² / 2` around the origin. -/
theorem closedBall_subset_convexHull_of_dense [CompleteSpace E] [Nontrivial E] {D : Set E}
    (hDf : D.Finite) (hD : D ⊆ sphere 0 1) {η : ℝ}
    (hη : ∀ x ∈ sphere (0 : E) 1, ∃ y ∈ D, dist x y ≤ η) :
    closedBall 0 (1 - η ^ 2 / 2) ⊆ convexHull ℝ D :=
  closedBall_subset_convexHull hDf fun _ hx ↦ exists_mem_le_inner_of_dense hD hη hx

/-! ### Blocks -/

/-- Let `p j x`, for `j` in a finite set `J`, be nonnegative numbers with `‖x‖² ≤ ∑ (p j x)²`, for
example the norms of the projections of `x` to orthogonal blocks. If for every `j` with `p j x > 0`
some point `v` of `V j` satisfies `r p j x ≤ ⟪v, x⟫`, then some point `v` of some `V j`
satisfies `(r / √|J|) ‖x‖ ≤ ⟪v, x⟫`. -/
theorem exists_mem_le_inner_of_blocks {J : Type*} [Fintype J] {V : J → Set E} {p : J → E → ℝ}
    (hp0 : ∀ j x, 0 ≤ p j x) (hp : ∀ x, ‖x‖ ^ 2 ≤ ∑ j, p j x ^ 2) {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ j x, 0 < p j x → ∃ v ∈ V j, r * p j x ≤ ⟪v, x⟫) {x : E} (hx : x ≠ 0) :
    ∃ v ∈ ⋃ j, V j, r / √(Fintype.card J) * ‖x‖ ≤ ⟪v, x⟫ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hJ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp x
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
    nlinarith
  have hJ0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ p j x) Finset.univ_nonempty
  have h1 : ‖x‖ ^ 2 ≤ Fintype.card J * p j x ^ 2 := by
    refine (hp x).trans ((Finset.sum_le_sum fun i hi ↦
      pow_le_pow_left₀ (hp0 i x) (hj i hi) 2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ‖x‖ ≤ √(Fintype.card J) * p j x := by
    refine (abs_le_of_sq_le_sq' ?_ (by have := hp0 j x; positivity)).2
    rwa [mul_pow, Real.sq_sqrt hJ0.le]
  have h3 : 0 < p j x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (Fintype.card J : ℝ)) h
    linarith
  obtain ⟨v, hv, h⟩ := hV j x h3
  refine ⟨v, mem_iUnion.2 ⟨j, hv⟩, le_trans ?_ h⟩
  have hs := Real.sqrt_pos.2 hJ0
  calc r / √(Fintype.card J) * ‖x‖ ≤ r / √(Fintype.card J) * (√(Fintype.card J) * p j x) := by
        gcongr
    _ = r * p j x := by field_simp

/-- **The combination of blocks.** In the situation of `exists_mem_le_inner_of_blocks` the convex
hull of the union of the finite sets `V j` contains the ball of radius `r / √|J|`. -/
theorem closedBall_subset_convexHull_iUnion [CompleteSpace E] [Nontrivial E] {J : Type*} [Fintype J]
    {V : J → Set E} (hVf : ∀ j, (V j).Finite) {p : J → E → ℝ} (hp0 : ∀ j x, 0 ≤ p j x)
    (hp : ∀ x, ‖x‖ ^ 2 ≤ ∑ j, p j x ^ 2) {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ j x, 0 < p j x → ∃ v ∈ V j, r * p j x ≤ ⟪v, x⟫) :
    closedBall 0 (r / √(Fintype.card J)) ⊆ convexHull ℝ (⋃ j, V j) :=
  closedBall_subset_convexHull (finite_iUnion hVf) fun _ hx ↦
    exists_mem_le_inner_of_blocks hp0 hp hr hV hx

/-! ### The crosspolytope -/

/-- For every vector `x ≠ 0` there is a vector `v`, equal to `b i` or `-b i` for a member `b i` of
the orthonormal basis `b` of an `n`-dimensional space, with `‖x‖ / √n ≤ ⟪v, x⟫`. -/
theorem exists_orthonormalBasis_le_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {x : E} (hx : x ≠ 0) :
    ∃ v ∈ range b ∪ range fun i ↦ -b i, 1 / √(Fintype.card ι) * ‖x‖ ≤ ⟪v, x⟫ := by
  obtain ⟨v, hv, h⟩ := exists_mem_le_inner_of_blocks (V := fun i ↦ {b i, -b i})
    (p := fun i x ↦ |⟪b i, x⟫|) (fun _ _ ↦ abs_nonneg _) (r := 1) (fun x ↦ by
      simp_rw [← b.sum_sq_norm_inner_right x, Real.norm_eq_abs]; rfl) zero_le_one (fun i x _ ↦ by
      rcases abs_cases ⟪b i, x⟫ with h | h
      · exact ⟨b i, by simp, by linarith⟩
      · exact ⟨-b i, by simp, by rw [inner_neg_left]; linarith⟩) hx
  obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hv
  · exact ⟨_, Or.inl ⟨i, rfl⟩, h⟩
  · exact ⟨_, Or.inr ⟨i, rfl⟩, h⟩

/-- **The ball in the crosspolytope.** The convex hull of the vectors `b i` and `-b i` of an
orthonormal basis of an `n`-dimensional space, `n ≥ 1`, contains the ball of radius `1 / √n`. -/
theorem closedBall_subset_convexHull_orthonormalBasis {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ E) :
    closedBall 0 (1 / √(Fintype.card ι)) ⊆ convexHull ℝ (range b ∪ range fun i ↦ -b i) := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have : Nontrivial E := ⟨_, _, b.orthonormal.ne_zero (Classical.arbitrary ι)⟩
  exact closedBall_subset_convexHull ((finite_range _).union (finite_range _)) fun _ hx ↦
    exists_orthonormalBasis_le_inner b hx

/-- **The vectors of an orthonormal basis and their negatives** are dense in the unit sphere: for
every unit vector `x` one of them is at distance at most `√(2 - 2 / √n)` from `x`. -/
theorem exists_orthonormalBasis_dist_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {x : E} (hx : ‖x‖ = 1) :
    ∃ v ∈ range b ∪ range fun i ↦ -b i, dist x v ≤ √(2 - 2 / √(Fintype.card ι)) := by
  obtain ⟨v, hv, h⟩ := exists_orthonormalBasis_le_inner b
    (norm_pos_iff.1 (by rw [hx]; exact one_pos))
  refine ⟨v, hv, Real.le_sqrt_of_sq_le ?_⟩
  have hv1 : ‖v‖ = 1 := by
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  rw [dist_eq_norm, norm_sub_sq_real, hx, hv1, real_inner_comm]
  rw [hx] at h
  have : 2 / √(Fintype.card ι : ℝ) = 2 * (1 / √(Fintype.card ι) * 1) := by ring
  rw [this]
  linarith

/-! ### Dense sets in blocks -/

/-- Every subspace `W` of dimension at most `k` has a set of at most `3^k` unit vectors such that
for every `x` with nonzero projection `y` to `W` one of them satisfies `‖y‖ / 2 ≤ ⟪v, x⟫`. -/
theorem exists_finset_le_inner_starProjection [FiniteDimensional ℝ E] (W : Submodule ℝ E) {k : ℕ}
    (hW : finrank ℝ W ≤ k) :
    ∃ V : Finset E, (V : Set E) ⊆ sphere 0 1 ∧ V.card ≤ 3 ^ k ∧
      ∀ x, 0 < ‖W.starProjection x‖ → ∃ v ∈ V, 1 / 2 * ‖W.starProjection x‖ ≤ ⟪v, x⟫ := by
  classical
  obtain ⟨D, hD, hcov, hcard⟩ := TauCeti.exists_finset_isCover_sphere (E := W) (η := 1) one_ne_zero
  refine ⟨D.image (↑), ?_, ?_, fun x hx ↦ ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have := hD (Finset.mem_coe.2 hw)
    simpa using this
  · refine Finset.card_image_le.trans ?_
    have h : (D.card : ℝ) ≤ 3 ^ finrank ℝ W := by
      norm_num at hcard
      exact hcard
    exact (by exact_mod_cast h : D.card ≤ 3 ^ finrank ℝ W).trans
      (Nat.pow_le_pow_right (by norm_num) hW)
  · set y : W := W.orthogonalProjectionOnto x
    have hy : W.starProjection x = y := rfl
    have hy0 : y ≠ 0 := by
      intro h
      rw [hy, h] at hx
      simp at hx
    obtain ⟨v, hv, h⟩ := exists_mem_le_inner_of_dense hD (η := 1) (fun z hz ↦ by
      obtain ⟨w, hw, h⟩ := hcov hz
      refine ⟨w, hw, ?_⟩
      have h' : edist z w ≤ (1 : ℝ≥0) := h
      rw [edist_nndist] at h'
      exact_mod_cast h') hy0
    refine ⟨v, Finset.mem_image_of_mem _ hv, ?_⟩
    have h1 : ⟪(v : E), x⟫ = ⟪v, y⟫ := by
      rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [h1, hy]
    norm_num at h ⊢
    linarith

/-- **Blocks of dimension at most `k`.** Let the members of an orthonormal basis be divided into
`q ≥ 1` classes of size at most `k`. Then there is a set of at most `q 3^k` unit vectors
whose convex hull contains the ball of radius `1 / (2 √q)`. -/
theorem exists_finset_blocks [Nontrivial E] {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis ι ℝ E) (c : ι → J) {k : ℕ}
    (hc : ∀ j, (Finset.univ.filter fun i ↦ c i = j).card ≤ k) :
    ∃ V : Finset E, (V : Set E) ⊆ sphere 0 1 ∧ V.card ≤ Fintype.card J * 3 ^ k ∧
      closedBall 0 (1 / (2 * √(Fintype.card J))) ⊆ convexHull ℝ (V : Set E) := by
  classical
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  let W (j : J) : Submodule ℝ E := Submodule.span ℝ (range fun i : {i // c i = j} ↦ b i)
  have hW (j : J) : finrank ℝ (W j) ≤ k := by
    refine (finrank_range_le_card fun i : {i // c i = j} ↦ b i).trans ?_
    rw [Fintype.card_subtype]
    exact hc j
  choose V hV hcard hVx using fun j ↦ exists_finset_le_inner_starProjection (W j) (hW j)
  refine ⟨Finset.univ.biUnion V, ?_, ?_, ?_⟩
  · simpa using hV
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ ↦ hcard j).trans ?_)
    simp
  · have h := closedBall_subset_convexHull_iUnion (V := fun j ↦ (V j : Set E))
      (p := fun j x ↦ ‖(W j).starProjection x‖) (fun j ↦ (V j).finite_toSet)
      (fun _ _ ↦ norm_nonneg _) (fun x ↦ ?_) (r := 1 / 2) (by norm_num) hVx
    · rw [div_div] at h
      simpa using h
    · rw [← b.sum_sq_norm_inner_right x, ← Finset.sum_fiberwise Finset.univ c]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := b.orthonormal.sum_inner_products_le (s := Finset.univ.filter fun i ↦ c i = j)
        ((W j).starProjection x)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)) h1
      have hi' : b i ∈ W j := Submodule.subset_span ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, rfl⟩
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hi']

end TopComb
