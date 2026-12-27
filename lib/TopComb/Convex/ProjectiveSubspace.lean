module

public import TopComb.Convex.ProjectiveMap
public import TopComb.Convex.ConicCaratheodory
public import TauCeti.Analysis.Convex.Homogenization
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Affine subspaces under projective maps

The affine hull of a set `S` of a real vector space `E` corresponds to the linear hull of `S × {1}`
in `E × ℝ` (`TopComb.mem_span_prod_one_iff`), and a projective map corresponds to a linear map of
these linear hulls (`TopComb.span_image_projectiveMap`). Hence:

* `TopComb.finrank_vectorSpan_image_projectiveMap`: the dimension of the affine hull of a set is not
  changed by a projective map that is induced by an injective linear map.
* `TopComb.projectiveSubspace T A`: the affine hull of the image of an affine subspace `A`. If `A`
  meets the domain of the projective transformation `T`, the image of `A` is the part of this
  subspace in the domain of the inverse (`TopComb.image_projectiveMap_inter`), and it has the same
  dimension as `A` (`TopComb.finrank_direction_projectiveSubspace`).
* `TopComb.projectiveSubspace_parallel`: **two lines that meet in a point of the boundary hyperplane
  of the domain are mapped to parallel lines**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.6.
-/

@[expose] public section

open Set Module

namespace TopComb

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The vectors in the linear hull of `S × {1}`, for a point `p` of `S`. -/
theorem mem_span_prod_one_iff {S : Set E} {p : E} (hp : p ∈ S) {w : E × ℝ} :
    w ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S) ↔
      w.1 - w.2 • p ∈ vectorSpan ℝ S := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      simpa using vsub_mem_vectorSpan ℝ hx hp
    | zero => simp
    | add u v _ _ hu hv =>
      have h : (u + v).1 - (u + v).2 • p = (u.1 - u.2 • p) + (v.1 - v.2 • p) := by
        simp only [Prod.fst_add, Prod.snd_add]
        module
      rw [h]
      exact add_mem hu hv
    | smul c u _ hu =>
      have h : (c • u).1 - (c • u).2 • p = c • (u.1 - u.2 • p) := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        module
      rw [h]
      exact Submodule.smul_mem _ c hu
  · intro hw
    have h0 : ∀ v ∈ vectorSpan ℝ S, ((v, 0) : E × ℝ) ∈
        Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hv
        have h : ((x -ᵥ y, 0) : E × ℝ) = (x, 1) - (y, 1) := by simp
        dsimp only
        rw [h]
        exact sub_mem (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨y, hy, rfl⟩)
      | zero => exact zero_mem _
      | add u v _ _ hu hv =>
        have h : ((u + v, 0) : E × ℝ) = (u, 0) + (v, 0) := by simp
        rw [h]
        exact add_mem hu hv
      | smul c u _ hu =>
        have h : ((c • u, 0) : E × ℝ) = c • (u, 0) := by simp
        rw [h]
        exact Submodule.smul_mem _ c hu
    have h : w = (w.1 - w.2 • p, 0) + w.2 • (p, 1) := by ext <;> simp
    rw [h]
    exact add_mem (h0 _ hw) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩))

/-- A point `x` lies in the affine hull of `S` if and only if `(x, 1)` lies in the linear hull of
`S × {1}`. -/
theorem prod_one_mem_span_iff {S : Set E} {x : E} :
    (x, (1 : ℝ)) ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S) ↔ x ∈ affineSpan ℝ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [AffineSubspace.notMem_bot]
  · rw [mem_span_prod_one_iff hp, one_smul, ← direction_affineSpan, ← vsub_eq_sub,
      AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hp)]

/-- A vector `v` is a direction of the affine hull of a nonempty set `S` if and only if `(v, 0)`
lies in the linear hull of `S × {1}`. -/
theorem prod_zero_mem_span_iff {S : Set E} (hS : S.Nonempty) {v : E} :
    (v, (0 : ℝ)) ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S) ↔ v ∈ vectorSpan ℝ S := by
  obtain ⟨p, hp⟩ := hS
  rw [mem_span_prod_one_iff hp, zero_smul, sub_zero]

variable {T : E × ℝ →ₗ[ℝ] F × ℝ} {S : Set E}

/-- The linear hull of `S × {1}` is mapped by `T` to that of the image of `S` under the projective
map. -/
theorem span_image_projectiveMap (hS : ∀ x ∈ S, projectiveDenom T x ≠ 0) :
    Submodule.span ℝ ((fun y : F => (y, (1 : ℝ))) '' (projectiveMap T '' S)) =
      (Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S)).map T := by
  rw [Submodule.map_span, image_image, image_image]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h : (projectiveMap T x, (1 : ℝ)) = (projectiveDenom T x)⁻¹ • T (x, 1) := by
      rw [map_prod_one (hS x hx), inv_smul_smul₀ (hS x hx)]
    dsimp only
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [map_prod_one (hS x hx)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- **Projective maps preserve dimensions**: if `T` is injective on the linear hull of `S × {1}`,
the affine hulls of `S` and of its image have the same dimension. -/
theorem finrank_vectorSpan_image_projectiveMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hS : ∀ x ∈ S, projectiveDenom T x ≠ 0)
    (hT : Disjoint (Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' S)) T.ker) :
    finrank ℝ (vectorSpan ℝ (projectiveMap T '' S)) = finrank ℝ (vectorSpan ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty, vectorSpan_empty, vectorSpan_empty, finrank_bot, finrank_bot]
  have h1 := finrank_span_prod_one hne
  have h2 := finrank_span_prod_one (hne.image (projectiveMap T))
  rw [span_image_projectiveMap hS, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (LinearMap.injective_domRestrict_iff.2 hT)] at h2
  omega

/-- A projective map that is injective on a convex set in its domain comes from a linear map that is
injective on the linear hull of `P × {1}`. -/
theorem disjoint_span_ker_of_injOn {P : Set E} (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) :
    Disjoint (Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' P)) T.ker := by
  -- every vector of the linear hull is a difference of two vectors of the cone over `P × {1}`
  have key : ∀ w ∈ Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' P),
      ∃ u ∈ PointedCone.hull ℝ ((fun x : E => (x, (1 : ℝ))) '' P),
        ∃ v ∈ PointedCone.hull ℝ ((fun x : E => (x, (1 : ℝ))) '' P), w = u - v := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact ⟨w, PointedCone.subset_hull hw, 0, zero_mem _, (sub_zero w).symm⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, (sub_zero 0).symm⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      obtain ⟨u', hu', v', hv', rfl⟩ := hw'
      exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', sub_add_sub_comm u v u' v'⟩
    | smul c w _ hw =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      rcases le_total 0 c with hc | hc
      · exact ⟨c • u, PointedCone.smul_mem _ hc hu, c • v, PointedCone.smul_mem _ hc hv,
          smul_sub c u v⟩
      · exact ⟨-c • v, PointedCone.smul_mem _ (neg_nonneg.2 hc) hv, -c • u,
          PointedCone.smul_mem _ (neg_nonneg.2 hc) hu, by module⟩
  have hpos : ∀ s : ℝ, 0 < s → ∀ p ∈ P, T (s • p, s) =
      (s * projectiveDenom T p) • (projectiveMap T p, (1 : ℝ)) := fun s hs p hp => by
    have h : (s • p, s) = s • (p, (1 : ℝ)) := by simp
    rw [h, map_smul, map_prod_one (ne_of_gt (hT hp)), smul_smul]
  have hne : ∀ s : ℝ, 0 < s → ∀ p ∈ P, T (s • p, s) ≠ 0 := fun s hs p hp h => by
    rw [hpos s hs p hp] at h
    have h1 := congrArg Prod.snd h
    simp only [Prod.smul_snd, smul_eq_mul, mul_one, Prod.snd_zero] at h1
    exact (mul_pos hs (hT hp)).ne' h1
  rw [Submodule.disjoint_def]
  intro w hw hw0
  obtain ⟨u, hu, v, hv, rfl⟩ := key w hw
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hw0
  rcases (hP.mem_hull_heightOne_iff).1 hu with rfl | ⟨s, hs, p, hp, rfl⟩ <;>
    rcases (hP.mem_hull_heightOne_iff).1 hv with rfl | ⟨t, ht, q, hq, rfl⟩
  · exact sub_zero 0
  · rw [map_zero] at hw0
    exact (hne t ht q hq hw0.symm).elim
  · rw [map_zero] at hw0
    exact (hne s hs p hp hw0).elim
  · rw [hpos s hs p hp, hpos t ht q hq] at hw0
    have h2 := congrArg Prod.snd hw0
    have h1 := congrArg Prod.fst hw0
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one] at h1 h2
    rw [h2] at h1
    obtain rfl := hinj hp hq (smul_right_injective F (mul_pos ht (hT hq)).ne' h1)
    obtain rfl := mul_right_cancel₀ (ne_of_gt (hT hp)) h2
    exact sub_self _

/-! ### Affine subspaces -/

/-- The affine hull of the image of the part of an affine subspace in the domain of a projective
map. -/
noncomputable def projectiveSubspace (T : E × ℝ →ₗ[ℝ] F × ℝ) (A : AffineSubspace ℝ E) :
    AffineSubspace ℝ F :=
  affineSpan ℝ (projectiveMap T '' (A ∩ projectiveDomain T))

theorem projectiveDenom_ne_zero_of_mem_inter (A : AffineSubspace ℝ E) :
    ∀ x ∈ (A ∩ projectiveDomain T : Set E), projectiveDenom T x ≠ 0 :=
  fun _ hx => ne_of_gt hx.2

/-- An affine subspace that meets the domain is the affine hull of its part in the domain. -/
theorem affineSpan_inter_projectiveDomain {A : AffineSubspace ℝ E}
    (hA : (A ∩ projectiveDomain T : Set E).Nonempty) :
    affineSpan ℝ (A ∩ projectiveDomain T : Set E) = A := by
  refine le_antisymm (affineSpan_le.2 inter_subset_left) fun q hq => ?_
  obtain ⟨p, hpA, hp⟩ := hA
  have hp0 : 0 < projectiveDenom T p := hp
  set d := projectiveDenom T p
  set M := |projectiveDenom T q| + 1
  have hM : 0 < M := by positivity
  have ht : 0 < d / (d + M) := by positivity
  have hr : AffineMap.lineMap p q (d / (d + M)) ∈ (A ∩ projectiveDomain T : Set E) := by
    refine ⟨AffineMap.lineMap_mem _ hpA hq, ?_⟩
    rw [mem_projectiveDomain, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
    have h1 : 0 < projectiveDenom T q + M := by
      have := neg_abs_le (projectiveDenom T q)
      simp only [M]
      linarith
    have h2 : d / (d + M) * (projectiveDenom T q - d) + d =
        d * (projectiveDenom T q + M) / (d + M) := by
      field_simp
      ring
    rw [h2]
    positivity
  have h : AffineMap.lineMap p (AffineMap.lineMap p q (d / (d + M))) (d / (d + M))⁻¹ = q := by
    rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht.ne', AffineMap.lineMap_apply_one]
  rw [← h]
  exact AffineMap.lineMap_mem _ (mem_affineSpan ℝ ⟨hpA, hp⟩) (mem_affineSpan ℝ hr)

variable {A A' : AffineSubspace ℝ E}

theorem projectiveSubspace_nonempty (hA : (A ∩ projectiveDomain T : Set E).Nonempty) :
    (projectiveSubspace T A : Set F).Nonempty :=
  (hA.image _).mono (subset_affineSpan ℝ _)

theorem projectiveMap_mem_projectiveSubspace {x : E} (hx : x ∈ A) (hx' : x ∈ projectiveDomain T) :
    projectiveMap T x ∈ projectiveSubspace T A :=
  mem_affineSpan ℝ ⟨x, ⟨hx, hx'⟩, rfl⟩

/-- **A projective transformation preserves the dimensions of the affine subspaces** that meet its
domain. -/
theorem finrank_direction_projectiveSubspace [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hT : Function.Injective T) (hA : (A ∩ projectiveDomain T : Set E).Nonempty) :
    finrank ℝ (projectiveSubspace T A).direction = finrank ℝ A.direction := by
  rw [projectiveSubspace, direction_affineSpan, finrank_vectorSpan_image_projectiveMap
    (projectiveDenom_ne_zero_of_mem_inter A)
    (by rw [LinearMap.ker_eq_bot.2 hT]; exact disjoint_bot_right),
    ← direction_affineSpan, affineSpan_inter_projectiveDomain hA]

/-- **The image of an affine subspace under a projective transformation** is the part of an affine
subspace in the domain of the inverse transformation. -/
theorem image_projectiveMap_inter (T : (E × ℝ) ≃ₗ[ℝ] (F × ℝ)) (A : AffineSubspace ℝ E) :
    projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) '' (A ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ)) =
      (projectiveSubspace (T : E × ℝ →ₗ[ℝ] F × ℝ) A : Set F) ∩
        projectiveDomain (T.symm : F × ℝ →ₗ[ℝ] E × ℝ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨projectiveMap_mem_projectiveSubspace hx.1 hx.2, (bijOn_projectiveMap T).mapsTo hx.2⟩
  · rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, rfl⟩ := (bijOn_projectiveMap T).surjOn hy'
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    have h1 : (projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) x, (1 : ℝ)) ∈ _ := prod_one_mem_span_iff.2 hy
    rw [span_image_projectiveMap (projectiveDenom_ne_zero_of_mem_inter A)] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have h3 : (x, (1 : ℝ)) = projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x • w := by
      apply T.injective
      rw [map_smul]
      exact (map_prod_one (ne_of_gt hx)).trans (congrArg _ h2.symm)
    have h4 : x ∈ affineSpan ℝ (A ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ) : Set E) :=
      prod_one_mem_span_iff.1 (h3 ▸ Submodule.smul_mem _ _ hw)
    exact affineSpan_le.2 inter_subset_left h4

/-- Different affine subspaces that meet the domain have different images. -/
theorem projectiveSubspace_injOn (T : (E × ℝ) ≃ₗ[ℝ] (F × ℝ)) :
    InjOn (projectiveSubspace (T : E × ℝ →ₗ[ℝ] F × ℝ))
      {A | (A ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ) : Set E).Nonempty} := by
  intro A hA A' hA' h
  have h1 := image_projectiveMap_inter T A
  rw [h, ← image_projectiveMap_inter T A'] at h1
  have h2 := (injOn_projectiveMap T.injective).image_eq_image_iff inter_subset_right
    inter_subset_right |>.1 h1
  rw [← affineSpan_inter_projectiveDomain hA, h2, affineSpan_inter_projectiveDomain hA']

/-- A point `p` of `A` at which the denominator vanishes gives a direction of the image of `A`. -/
theorem map_fst_mem_direction_projectiveSubspace
    (hA : (A ∩ projectiveDomain T : Set E).Nonempty) {p : E} (hp : p ∈ A)
    (hp0 : projectiveDenom T p = 0) : (T (p, 1)).1 ∈ (projectiveSubspace T A).direction := by
  rw [projectiveSubspace, direction_affineSpan, ← prod_zero_mem_span_iff (hA.image _),
    span_image_projectiveMap (projectiveDenom_ne_zero_of_mem_inter A)]
  refine ⟨(p, 1), prod_one_mem_span_iff.2 ?_, Prod.ext rfl hp0⟩
  rwa [affineSpan_inter_projectiveDomain hA]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The image of a line through a point `p` at which the denominator vanishes has the direction of
the first component of `T (p, 1)`. -/
theorem direction_projectiveSubspace_of_line (hT : Function.Injective T)
    (hA : (A ∩ projectiveDomain T : Set E).Nonempty) (hA1 : finrank ℝ A.direction = 1) {p : E}
    (hp : p ∈ A) (hp0 : projectiveDenom T p = 0) :
    (projectiveSubspace T A).direction = ℝ ∙ (T (p, 1)).1 := by
  have hne : (T (p, 1)).1 ≠ 0 := by
    intro h
    have h1 : T (p, 1) = 0 := Prod.ext h hp0
    simpa using congrArg Prod.snd (hT (h1.trans (map_zero T).symm))
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2
      (map_fst_mem_direction_projectiveSubspace hA hp hp0)) ?_
  rw [finrank_span_singleton hne, finrank_direction_projectiveSubspace hT hA, hA1]

/-- **Lines that meet on the boundary hyperplane of the domain become parallel** (G. M. Ziegler,
*Lectures on Polytopes*, Section 2.6). Let `A` and `A'` be lines that meet the domain, and let `p`
be a common point at which the denominator vanishes. Then the images of the lines are parallel. -/
theorem projectiveSubspace_parallel (hT : Function.Injective T)
    (hA : (A ∩ projectiveDomain T : Set E).Nonempty)
    (hA' : (A' ∩ projectiveDomain T : Set E).Nonempty) (hA1 : finrank ℝ A.direction = 1)
    (hA1' : finrank ℝ A'.direction = 1) {p : E} (hp : p ∈ A) (hp' : p ∈ A')
    (hp0 : projectiveDenom T p = 0) :
    (projectiveSubspace T A).Parallel (projectiveSubspace T A') := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · rw [direction_projectiveSubspace_of_line hT hA hA1 hp hp0,
      direction_projectiveSubspace_of_line hT hA' hA1' hp' hp0]
  · have h1 := (AffineSubspace.nonempty_iff_ne_bot _).1 (projectiveSubspace_nonempty hA)
    have h2 := (AffineSubspace.nonempty_iff_ne_bot _).1 (projectiveSubspace_nonempty hA')
    exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

end TopComb
