module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.Convex.VertexFacetProduct
public import PaperLib.Geometry.Convex.Zonotope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import TopComb.Convex.InscribedEllipsoids
import TopComb.Polytopes.AffineIsomorphism

/-!
# Almost spherical polytopes have many facets

A `k`-dimensional polytope between two concentric balls with the ratio `t` of the radii has at least
`exp (k / (2 t²))` facets. The same holds for a polytope between two homothetic ellipsoids, since
the number of facets does not change under affine isomorphisms. For symmetric polytopes John's lemma
gives such ellipsoids with `t = √n`, and the inequality of Figiel, Lindenstrauss and Milman then
bounds the product of the logarithms of the numbers of vertices and of facets.

## Main results

* `TopComb.polytopeFacets_image`: facets of affine images.
* `TopComb.finrank_div_le_log_ncard_polytopeFacets`: almost ellipsoidal polytopes have many facets.
* `TopComb.finrank_le_log_vertices_mul_log_facets`: symmetric polytopes have many vertices or many
  facets.

## References

* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* J. Matoušek, *Lectures on Discrete Geometry*, Lemma 14.4.2 and Theorem 14.5.1
-/

public section

open Module Set Metric
open scoped RealInnerProductSpace

namespace TopComb

/-! ### Affine images -/

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem isExposed_image_iff {f : E → F} (hf : ∃ g : E ≃ᵃ[ℝ] F, ⇑g = f) {P B : Set E}
    (hB : B ⊆ P) : IsExposed ℝ (f '' P) (f '' B) ↔ IsExposed ℝ P B := by
  obtain ⟨g, rfl⟩ := hf
  exact Polytopes.isFace_image_iff_of_injOn (f := (g : E →ᵃ[ℝ] F)) g.injective.injOn hB

/-- The facets of the image of a set under an affine isomorphism are the images of the facets. -/
theorem polytopeFacets_image (f : E ≃ᵃ[ℝ] F) (P : Set E) :
    polytopeFacets (f '' P) = image f '' polytopeFacets P := by
  have hf := f.injective
  have key {B : Set F} (hB : IsExposed ℝ (f '' P) B) : ∃ A, IsExposed ℝ P A ∧ f '' A = B := by
    obtain ⟨A, hA, rfl⟩ := subset_image_iff.1 hB.subset
    exact ⟨A, (isExposed_image_iff ⟨f, rfl⟩ hA).1 hB, rfl⟩
  ext B
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨A, hA, rfl⟩ := key h1
    refine ⟨A, ⟨hA, h2.of_image, fun h ↦ h3 (by rw [h]), fun C hC hCP hAC ↦ ?_⟩, rfl⟩
    exact hf.image_injective (h4 _ ((isExposed_image_iff ⟨f, rfl⟩ hC.subset).2 hC)
      (fun h ↦ hCP (hf.image_injective h)) (image_mono hAC))
  · rintro ⟨A, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨(isExposed_image_iff ⟨f, rfl⟩ h1.subset).2 h1, h2.image f,
      fun h ↦ h3 (hf.image_injective h), fun C hC hCP hAC ↦ ?_⟩
    obtain ⟨D, hD, rfl⟩ := key hC
    rw [h4 D hD (fun h ↦ hCP (by rw [h])) ((image_subset_image_iff hf).1 hAC)]

/-- Affine isomorphisms preserve the number of facets. -/
theorem ncard_polytopeFacets_image (f : E ≃ᵃ[ℝ] F) (P : Set E) :
    (polytopeFacets (f '' P)).ncard = (polytopeFacets P).ncard := by
  rw [polytopeFacets_image, ncard_image_of_injective _ f.injective.image_injective]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Affine isomorphisms take polytopes to polytopes. -/
theorem isPolytope_image {P : Set E} (hP : Convex.IsPolytope P) (f : E ≃ᵃ[ℝ] F) :
    Convex.IsPolytope (f '' P) :=
  (Polytopes.affinelyIsomorphic_image (f := (f : E →ᵃ[ℝ] F)) f.injective.injOn).isPolytope hP

end Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Polar bodies of finite sets -/

/-- If the intersection of the half-spaces `⟪y, x⟫ ≤ 1` for `y` in a finite set `F ≠ ∅` lies in the
ball of radius `R`, then the convex hull of `F` contains the ball of radius `1 / R`. -/
theorem closedBall_subset_convexHull_of_polar_subset {F : Finset E} (hF : F.Nonempty) {R : ℝ}
    (hR : 0 < R) (h : {x : E | ∀ y ∈ F, ⟪y, x⟫ ≤ 1} ⊆ closedBall 0 R) :
    closedBall 0 R⁻¹ ⊆ convexHull ℝ (F : Set E) := by
  intro b hb
  by_contra hbF
  obtain ⟨f, u, hu, hub⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (F : Set E))
    (F.finite_toSet.isClosed_convexHull ℝ) hbF
  set z := (InnerProductSpace.toDual ℝ E).symm f
  have hz (x : E) : f x = ⟪z, x⟫ := by simp [z]
  have hF1 (y : E) (hy : y ∈ F) : ⟪y, z⟫ < u := by
    rw [real_inner_comm, ← hz]
    exact hu y (subset_convexHull ℝ _ hy)
  rcases le_or_gt u 0 with h0 | h0
  · obtain ⟨y, hy⟩ := hF
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h1 ↦ by
      have h2 := hF1 y hy
      rw [h1, inner_zero_right] at h2
      exact h2.not_ge h0
    have h1 : ((R + 1) / ‖z‖) • z ∈ closedBall (0 : E) R := h fun y hy ↦ by
      rw [real_inner_smul_right]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ((hF1 y hy).le.trans h0)).trans
        zero_le_one
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hz0.ne'] at h1
    linarith
  · have h1 : u⁻¹ • z ∈ closedBall (0 : E) R := h fun y hy ↦ by
      rw [real_inner_smul_right, inv_mul_le_iff₀ h0, mul_one]
      exact (hF1 y hy).le
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le,
      inv_mul_le_iff₀ h0] at h1
    rw [mem_closedBall_zero_iff] at hb
    rw [hz] at hub
    have h2 : ⟪z, b⟫ ≤ u * R * R⁻¹ := (real_inner_le_norm z b).trans (by gcongr)
    rw [mul_inv_cancel_right₀ hR.ne'] at h2
    exact h2.not_gt hub

/-! ### Almost spherical polytopes -/

/-- The convex hull of a finite set between the balls of radius `r` and `R` around the origin in a
`k`-dimensional space is the convex hull of at least `exp (k (r / R)² / 2)` points. -/
theorem finrank_mul_sq_le_log_card {F : Finset E} {r R : ℝ} (hr : 0 < r)
    (hrF : closedBall 0 r ⊆ convexHull ℝ (F : Set E)) (hFR : (F : Set E) ⊆ closedBall 0 R) :
    (finrank ℝ E : ℝ) * (r / R) ^ 2 / 2 ≤ Real.log F.card := by
  classical
  let b := (stdOrthonormalBasis ℝ E).repr
  have h1 : (F.image b : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))) = b '' F := by simp
  have h2 := card_mul_sq_le_log_card (V := F.image b) (r := r) (R := R) hr ?_ ?_
  · rwa [Fintype.card_fin, Finset.card_image_of_injective _ b.injective] at h2
  · rw [h1]
    have h3 := (b : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).image_convexHull (F : Set E)
    refine Subset.trans ?_ h3.subset
    intro x hx
    refine ⟨b.symm x, hrF ?_, b.apply_symm_apply x⟩
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  · rw [h1]
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    exact hFR hx

/-- The bound for the number of facets of a polytope between the unit ball and the ball of radius
`t` around the origin. -/
private theorem le_log_ncard_of_closedBall [Nontrivial E] {P : Set E} (hP : Convex.IsPolytope P)
    {t : ℝ} (ht : 0 < t) (h1 : closedBall 0 1 ⊆ P) (h2 : P ⊆ closedBall 0 t) :
    (finrank ℝ E : ℝ) / (2 * t ^ 2) ≤ Real.log (polytopeFacets P).ncard := by
  obtain ⟨V, rfl⟩ := hP
  obtain ⟨hfin, hcard⟩ := extremePoints_polar_ncard_le one_pos h1
  have hpol := convexHull_eq_of_extremePoints_polar one_pos h1
  set A := {y : E | ∀ v ∈ V, ⟪y, v⟫ ≤ 1}.extremePoints ℝ
  let F : Finset E := hfin.toFinset
  have hF (y : E) : y ∈ F ↔ y ∈ A := hfin.mem_toFinset
  have hpol' : {x : E | ∀ y ∈ F, ⟪y, x⟫ ≤ 1} ⊆ closedBall 0 t := by
    refine Subset.trans (fun x hx ↦ ?_) h2
    rw [hpol]
    exact fun y hy ↦ hx y ((hF y).2 hy)
  have hFne : F.Nonempty := by
    by_contra hF0
    rw [Finset.not_nonempty_iff_eq_empty] at hF0
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ E t
    have h3 := hpol' (show v ∈ {x : E | ∀ y ∈ F, ⟪y, x⟫ ≤ 1} by simp [hF0])
    exact (mem_closedBall_zero_iff.1 h3).not_gt hv
  have hF1 : (F : Set E) ⊆ closedBall 0 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h3 : ‖y‖⁻¹ • y ∈ convexHull ℝ (V : Set E) := h1 (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy1.ne'])
    rw [hpol] at h3
    have h4 := h3 y ((hF y).1 hy)
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hy1.ne'] at h4
  have h3 := finrank_mul_sq_le_log_card (inv_pos.2 ht)
    (closedBall_subset_convexHull_of_polar_subset hFne ht hpol') hF1
  have h4 : (finrank ℝ E : ℝ) * (t⁻¹ / 1) ^ 2 / 2 = finrank ℝ E / (2 * t ^ 2) := by
    field_simp
  rw [h4] at h3
  refine h3.trans (Real.log_le_log (by exact_mod_cast hFne.card_pos) ?_)
  rw [← ncard_eq_toFinset_card _ hfin]
  exact_mod_cast hcard

/-- **Almost ellipsoidal polytopes have many facets.** A `t`-almost ellipsoidal polytope of
dimension `k ≥ 1` in a space of dimension `k` has at least `exp (k / (2 t²))` facets. In particular,
this holds for `t`-almost spherical polytopes. See J. Matoušek, *Lectures on Discrete Geometry*,
Lemma 14.4.2. -/
theorem finrank_div_le_log_ncard_polytopeFacets [Nontrivial E] {P : Set E}
    (hP : Convex.IsPolytope P) {t : ℝ} (ht : 0 < t) (h : IsAlmostEllipsoidal t P) :
    (finrank ℝ E : ℝ) / (2 * t ^ 2) ≤ Real.log (polytopeFacets P).ncard := by
  obtain ⟨c, T, h1, h2⟩ := h
  rw [image_homothety_affineEllipsoid] at h2
  let f : E ≃ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ c).symm.trans T.symm.toLinearEquiv.toAffineEquiv
  have hf (x : E) : f x = T.symm (x - c) := rfl
  rw [← ncard_polytopeFacets_image f]
  refine le_log_ncard_of_closedBall (isPolytope_image hP f) ht ?_ ?_
  · intro x hx
    refine ⟨c + T x, h1 (mem_affineEllipsoid.2 ⟨x, mem_closedBall_zero_iff.1 hx, rfl⟩), ?_⟩
    simp [hf]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_affineEllipsoid.1 (h2 hx)
    rw [hf, mem_closedBall_zero_iff, add_sub_cancel_left]
    change ‖T.symm (t • T y)‖ ≤ t
    rw [map_smul, T.symm_apply_apply, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hy

/-! ### Symmetric polytopes -/

omit [FiniteDimensional ℝ E] in
/-- The extreme points of a symmetric convex body are symmetric about the origin. -/
theorem IsSymmetricBody.neg_mem_extremePoints {K : Set E} (hK : IsSymmetricBody K) {x : E}
    (hx : x ∈ K.extremePoints ℝ) : -x ∈ K.extremePoints ℝ := by
  have h1 := image_extremePoints (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) K
  have h2 : (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' K = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hK.neg_mem z hz
    · exact fun hy ↦ ⟨-y, hK.neg_mem y hy, neg_neg y⟩
  rw [h2] at h1
  rw [← h1]
  exact mem_image_of_mem _ hx

omit [FiniteDimensional ℝ E] in
/-- In a space of positive dimension `0` is not an extreme point of a symmetric convex body. -/
theorem IsSymmetricBody.zero_notMem_extremePoints [Nontrivial E] {K : Set E}
    (hK : IsSymmetricBody K) : (0 : E) ∉ K.extremePoints ℝ := by
  intro hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨y, hy, hyv⟩ := hK.exists_mem_smul_eq v
  have hy0 : y ≠ 0 := fun h ↦ hv (by rw [← hyv, h, smul_zero])
  exact hy0 (hx.2 hy (hK.neg_mem y hy) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    module⟩)

omit [FiniteDimensional ℝ E] in
/-- A symmetric convex body in a space of positive dimension has at least two extreme points. -/
theorem IsSymmetricBody.two_le_ncard_extremePoints [Nontrivial E] {K : Set E}
    (hK : IsSymmetricBody K) (hfin : (K.extremePoints ℝ).Finite) :
    2 ≤ (K.extremePoints ℝ).ncard := by
  obtain ⟨x, hx⟩ := hK.isCompact.extremePoints_nonempty ⟨0, hK.zero_mem⟩
  have hneg := hK.neg_mem_extremePoints hx
  have hx0 : x ≠ 0 := fun h ↦ hK.zero_notMem_extremePoints (h ▸ hx)
  have hne : x ≠ -x := fun h ↦ hx0 (by
    have h1 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel x
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero)
  rw [← ncard_pair hne]
  exact ncard_le_ncard (insert_subset hx (singleton_subset_iff.2 hneg)) hfin

/-- A symmetric polytope in a space of positive dimension has at least two facets. -/
theorem two_le_ncard_polytopeFacets [Nontrivial E] {P : Set E} (hP : Convex.IsPolytope P)
    (hK : IsSymmetricBody P) : 2 ≤ (polytopeFacets P).ncard := by
  obtain ⟨V, rfl⟩ := hP
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 hK.mem_nhds
  obtain ⟨hfin, hcard⟩ := extremePoints_polar_ncard_le hr h1
  have h2 : {y : E | ∀ v ∈ V, ⟪y, v⟫ ≤ 1} =
      InnerProductSpace.oneSidedPolar (convexHull ℝ (V : Set E)) := by
    ext y
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.mem_oneSidedPolar]
    simp [real_inner_comm]
  rw [h2] at hfin hcard
  exact (hK.oneSidedPolar.two_le_ncard_extremePoints hfin).trans hcard

/-- **Symmetric polytopes have many vertices or many facets.** For a polytope `P = -P` with interior
points in a space of dimension `n` the product of the logarithms of the numbers of vertices and of
facets is at least `n / 16`. See J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.5.1. -/
theorem finrank_le_log_vertices_mul_log_facets {P : Set E} (hP : Convex.IsPolytope P)
    (hK : IsSymmetricBody P) : (finrank ℝ E : ℝ) ≤
      16 * Real.log (P.extremePoints ℝ).ncard * Real.log (polytopeFacets P).ncard := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [finrank_zero_of_subsingleton, Nat.cast_zero]
    have h1 := Real.log_natCast_nonneg (P.extremePoints ℝ).ncard
    have h2 := Real.log_natCast_nonneg (polytopeFacets P).ncard
    positivity
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_closedBall_subset_image hK.convex hK.isCompact
    hK.neg_mem hK.interior_nonempty
  let b := (stdOrthonormalBasis ℝ E).repr
  let f : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := A.toLinearEquiv.trans b.toLinearEquiv
  have hf (x : E) : f x = b (A x) := rfl
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  obtain ⟨V, hV⟩ := isPolytope_image hP f.toAffineEquiv
  have h3 := sq_card_le_log_vertices_mul_log_facets hV.symm one_pos (R := √(finrank ℝ E)) ?_ ?_
  · have h4 : f.toAffineEquiv '' P = f '' P := rfl
    rw [ncard_polytopeFacets_image, h4, ← image_extremePoints,
      ncard_image_of_injective _ f.injective, div_one, Real.sq_sqrt hn.le, Fintype.card_fin] at h3
    have hfin : (P.extremePoints ℝ).Finite := by
      obtain ⟨W, rfl⟩ := hP
      exact W.finite_toSet.subset extremePoints_convexHull_subset
    have key {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.log (2 * m) ∧ Real.log (2 * m) ≤ 2 * Real.log m := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      refine ⟨Real.log_nonneg (by linarith), ?_⟩
      rw [Real.log_mul two_ne_zero (by linarith), two_mul]
      linarith [Real.log_le_log two_pos hm2]
    obtain ⟨-, h5⟩ := key (hK.two_le_ncard_extremePoints hfin)
    obtain ⟨h6, h7⟩ := key (two_le_ncard_polytopeFacets hP hK)
    have h8 := Real.log_natCast_nonneg (P.extremePoints ℝ).ncard
    refine le_of_mul_le_mul_left ?_ hn
    calc (finrank ℝ E : ℝ) * finrank ℝ E = (finrank ℝ E : ℝ) ^ 2 := (sq _).symm
      _ ≤ _ := h3
      _ ≤ 4 * finrank ℝ E * (2 * Real.log (P.extremePoints ℝ).ncard) *
          (2 * Real.log (polytopeFacets P).ncard) := by gcongr
      _ = _ := by ring
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := h1 (show b.symm x ∈ closedBall (0 : E) 1 by
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff])
    exact ⟨y, hy, by
      change b (A y) = x
      rw [hyx, b.apply_symm_apply]⟩
  · rintro _ ⟨x, hx, rfl⟩
    change b (A x) ∈ _
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    exact h2 (mem_image_of_mem A hx)

end TopComb
