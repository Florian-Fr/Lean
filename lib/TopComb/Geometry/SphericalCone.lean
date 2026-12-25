module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Cones in spheres

For a point `x₀` of the unit sphere `Sⁿ` and a subset `B` with `-x₀ ∉ B`, the **spherical cone**
over `B` with vertex `x₀` is the union of the segments from `x₀` to the points of `B` in the chart
given by the stereographic projection `Sⁿ ∖ {-x₀} ≅ ℝⁿ`; see A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (1996), p. 94.

* `TopComb.sphericalCone x₀ B`: the cone, which contains `x₀` also for `B = ∅`;
* `TopComb.isCompact_sphericalCone`, `TopComb.subset_sphericalCone`;
* `TopComb.stronglyLocallyContractibleSpace_iUnion_convex`: a finite union of closed convex sets
  in a normed space is locally contractible, in the strong sense that every point has a
  neighbourhood basis of contractible sets;
* `TopComb.exists_isCompact_starConvex_nhds`: every neighbourhood of a compact star-shaped set
  `⋃ b ∈ B, [0, b]` contains a compact locally contractible star-shaped neighbourhood;
* `TopComb.exists_contractible_nhds_sphericalCone`: every neighbourhood of a cone over a compact set
  contains a compact, contractible, locally contractible neighbourhood of the cone.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace TopComb

/-! ### Finite unions of convex sets -/

section Convex

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A finite union of closed convex sets is locally contractible: every point has a neighbourhood
basis of contractible sets. Near `x` the union is star-shaped at `x`. -/
theorem stronglyLocallyContractibleSpace_iUnion_convex {ι : Type*} [Finite ι] {C : ι → Set W}
    (hc : ∀ i, IsClosed (C i)) (hC : ∀ i, Convex ℝ (C i)) :
    StronglyLocallyContractibleSpace ↥(⋃ i, C i) := by
  -- the sets `C i` which do not contain `x` are avoided by a ball around `x`
  have h1 (x : W) : ∃ ε > 0, ∀ i, (ball x ε ∩ C i).Nonempty → x ∈ C i := by
    have h2 : IsClosed (⋃ i : {i // x ∉ C i}, C i) := isClosed_iUnion_of_finite fun i => hc i
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h2.isOpen_compl x
      (by simp only [mem_compl_iff, mem_iUnion, not_exists]; exact fun i => i.2)
    refine ⟨ε, hε, fun i ⟨y, hy, hyC⟩ => ?_⟩
    by_contra hx
    exact hb hy (mem_iUnion.2 ⟨⟨i, hx⟩, hyC⟩)
  choose ε hε hball using h1
  refine .of_bases (ι := ℝ) (p := fun x r => 0 < r ∧ r < ε x)
    (s := fun x r => Subtype.val ⁻¹' ball (x : W) r) (fun x => ?_) fun x r hr => ?_
  · rw [nhds_subtype_eq_comap]
    refine (nhds_basis_ball.restrict (q := fun r => r < ε x) fun r hr =>
      ⟨min r (ε x / 2), lt_min hr (half_pos (hε x)), ?_,
        ball_subset_ball (min_le_left _ _)⟩).comap _
    exact (min_le_right _ _).trans_lt (half_lt_self (hε x))
  · have hstar : StarConvex ℝ (x : W) (ball (x : W) r ∩ ⋃ i, C i) := by
      rw [starConvex_iff_segment_subset]
      rintro y ⟨hy, hyC⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyC
      have hx := hball x i ⟨y, ball_subset_ball hr.2.le hy, hi⟩
      exact subset_inter ((convex_ball _ _).segment_subset (mem_ball_self hr.1) hy)
        (((hC i).segment_subset hx hi).trans (subset_iUnion C i))
    have := hstar.contractibleSpace ⟨x, mem_ball_self hr.1, x.2⟩
    let e : ↥(Subtype.val ⁻¹' ball (x : W) r : Set ↥(⋃ i, C i)) ≃ₜ
        ↥(ball (x : W) r ∩ ⋃ i, C i) :=
      { toFun := fun y => ⟨y.1.1, y.2, y.1.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace

/-- The union of the segments from `0` to the points of `B`, together with `0`. -/
def starHull (B : Set W) : Set W := (fun p : ℝ × W => p.1 • p.2) '' (Icc 0 1 ×ˢ insert 0 B)

theorem mem_starHull_iff {B : Set W} {z : W} :
    z ∈ starHull B ↔ z = 0 ∨ ∃ b ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, z = t • b := by
  constructor
  · rintro ⟨⟨t, b⟩, ⟨ht, rfl | hb⟩, rfl⟩
    · exact Or.inl (smul_zero t)
    · exact Or.inr ⟨b, hb, t, ht, rfl⟩
  · rintro (rfl | ⟨b, hb, t, ht, rfl⟩)
    · exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_insert _ _⟩, smul_zero _⟩
    · exact ⟨(t, b), ⟨ht, mem_insert_of_mem _ hb⟩, rfl⟩

theorem isCompact_starHull {B : Set W} (hB : IsCompact B) : IsCompact (starHull B) :=
  (isCompact_Icc.prod (hB.insert 0)).image (by fun_prop)

theorem subset_starHull (B : Set W) : B ⊆ starHull B := fun b hb =>
  mem_starHull_iff.2 (Or.inr ⟨b, hb, 1, ⟨zero_le_one, le_rfl⟩, (one_smul ℝ b).symm⟩)

/-- Every neighbourhood `U` of the union of the segments from `0` to the points of a compact set `B`
contains a compact, locally contractible neighbourhood of this union which is star-shaped at `0`. -/
theorem exists_isCompact_starConvex_nhds [FiniteDimensional ℝ W] {B U : Set W} (hB : IsCompact B)
    (hU : IsOpen U) (h : starHull B ⊆ U) :
    ∃ K, IsCompact K ∧ StarConvex ℝ 0 K ∧ StronglyLocallyContractibleSpace K ∧
      starHull B ⊆ interior K ∧ K ⊆ U := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_starHull hB).exists_cthickening_subset_open hU h
  -- finitely many centres
  obtain ⟨t, htB, ht⟩ := (hB.insert 0).elim_finite_subcover_image (b := insert 0 B)
    (c := fun c => ball c δ) (fun c _ => isOpen_ball) fun b hb => mem_iUnion₂.2 ⟨b, hb,
      mem_ball_self hδ⟩
  obtain ⟨htf, htc⟩ := ht
  have := htf.to_subtype
  let C : t → Set W := fun c => cthickening δ (segment ℝ 0 (c : W))
  have hconv : ∀ c, Convex ℝ (C c) := fun c => (convex_segment _ _).cthickening δ
  have h0 : ∀ c, (0 : W) ∈ C c := fun c =>
    self_subset_cthickening _ (left_mem_segment ℝ 0 (c : W))
  have hseg : ∀ c : t, segment ℝ 0 (c : W) ⊆ starHull B := fun c => by
    rw [segment_eq_image]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, c), ⟨hs, htB c.2⟩, by simp⟩
  refine ⟨⋃ c, C c, isCompact_iUnion fun c => ?_, ?_,
    stronglyLocallyContractibleSpace_iUnion_convex (fun c => isClosed_cthickening) hconv, ?_,
    iUnion_subset fun c => (cthickening_subset_of_subset δ (hseg c)).trans hδU⟩
  · exact (((isCompact_starHull hB).of_isClosed_subset (by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed) (hseg c))).cthickening
  · exact starConvex_iUnion fun c => (hconv c).starConvex (h0 c)
  · have ho : IsOpen (⋃ c : t, thickening δ (segment ℝ 0 (c : W))) :=
      isOpen_iUnion fun c => isOpen_thickening
    refine Subset.trans ?_ (interior_maximal
      (iUnion_mono fun c => thickening_subset_cthickening δ _) ho)
    rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩
    obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.1 (htc hb)
    refine mem_iUnion.2 ⟨⟨c, hc⟩, mem_thickening_iff.2 ⟨s • c, ?_, ?_⟩⟩
    · rw [segment_eq_image]
      exact ⟨s, hs, by simp⟩
    · rw [dist_smul₀, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt hbc

end Convex

/-! ### Cones in spheres -/

section Sphere

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The stereographic projection of `Sⁿ ∖ {-x₀}`, which maps `x₀` to `0`. -/
abbrev stereoAt (x₀ : sphere (0 : V) 1) :
    OpenPartialHomeomorph (sphere (0 : V) 1) (ℝ ∙ ((-x₀ : sphere (0 : V) 1) : V))ᗮ :=
  stereographic (norm_eq_of_mem_sphere (-x₀))

theorem isOpenEmbedding_stereoAt_symm (x₀ : sphere (0 : V) 1) :
    IsOpenEmbedding (stereoAt x₀).symm := isOpenEmbedding_stereographic_symm _

theorem stereoAt_symm_zero (x₀ : sphere (0 : V) 1) : (stereoAt x₀).symm 0 = x₀ := by
  rw [← stereographic_neg_apply x₀]
  exact (stereoAt x₀).left_inv (ne_neg_of_mem_unit_sphere ℝ x₀)

/-- The **spherical cone** over `B` with vertex `x₀`: the union of the segments from `x₀` to the
points of `B` in the chart given by the stereographic projection `φ` of `Sⁿ ∖ {-x₀}`, together with
`x₀`. It is used for sets `B` which do not contain `-x₀`. -/
def sphericalCone (x₀ : sphere (0 : V) 1) (B : Set (sphere (0 : V) 1)) : Set (sphere (0 : V) 1) :=
  insert x₀ ((stereoAt x₀).symm '' {z | ∃ x ∈ B, ∃ t ∈ Icc (0 : ℝ) 1,
    z = (1 - t) • stereoAt x₀ x + t • stereoAt x₀ x₀})

theorem sphericalCone_empty (x₀ : sphere (0 : V) 1) : sphericalCone x₀ ∅ = {x₀} := by
  simp [sphericalCone]

/-- For nonempty `B` the vertex lies on the segments. -/
theorem sphericalCone_of_nonempty (x₀ : sphere (0 : V) 1) {B : Set (sphere (0 : V) 1)}
    (hB : B.Nonempty) : sphericalCone x₀ B = (stereoAt x₀).symm '' {z | ∃ x ∈ B,
      ∃ t ∈ Icc (0 : ℝ) 1, z = (1 - t) • stereoAt x₀ x + t • stereoAt x₀ x₀} := by
  refine insert_eq_of_mem ⟨stereoAt x₀ x₀, ⟨_, hB.some_mem, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · rw [sub_self, zero_smul, one_smul, zero_add]
  · exact (stereoAt x₀).left_inv (ne_neg_of_mem_unit_sphere ℝ x₀)

theorem sphericalCone_eq_image_starHull (x₀ : sphere (0 : V) 1) (B : Set (sphere (0 : V) 1)) :
    sphericalCone x₀ B = (stereoAt x₀).symm '' starHull (stereoAt x₀ '' B) := by
  ext y
  constructor
  · rintro (rfl | ⟨z, ⟨x, hx, t, ht, rfl⟩, rfl⟩)
    · exact ⟨0, mem_starHull_iff.2 (Or.inl rfl), stereoAt_symm_zero y⟩
    · refine ⟨_, mem_starHull_iff.2 (Or.inr ⟨_, mem_image_of_mem _ hx, 1 - t,
        ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_⟩), rfl⟩
      rw [stereographic_neg_apply, smul_zero, add_zero]
  · rintro ⟨z, hz, rfl⟩
    rcases mem_starHull_iff.1 hz with rfl | ⟨_, ⟨x, hx, rfl⟩, t, ht, rfl⟩
    · exact Or.inl (stereoAt_symm_zero x₀)
    · refine Or.inr ⟨_, ⟨x, hx, 1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_⟩, rfl⟩
      rw [stereographic_neg_apply, smul_zero, add_zero, sub_sub_cancel]

theorem vertex_mem_sphericalCone (x₀ : sphere (0 : V) 1) (B : Set (sphere (0 : V) 1)) :
    x₀ ∈ sphericalCone x₀ B := mem_insert _ _

theorem stereoAt_symm_image_image {x₀ : sphere (0 : V) 1} {B : Set (sphere (0 : V) 1)}
    (h : -x₀ ∉ B) : (stereoAt x₀).symm '' (stereoAt x₀ '' B) = B := by
  rw [image_image]
  refine (image_congr fun x hx => ?_).trans (image_id B)
  exact (stereoAt x₀).left_inv fun hx' : x = _ => h (by rwa [hx'] at hx)

theorem subset_sphericalCone {x₀ : sphere (0 : V) 1} {B : Set (sphere (0 : V) 1)} (h : -x₀ ∉ B) :
    B ⊆ sphericalCone x₀ B := by
  rw [sphericalCone_eq_image_starHull]
  exact (stereoAt_symm_image_image h).symm.subset.trans (image_mono (subset_starHull _))

theorem isCompact_stereoAt_image {x₀ : sphere (0 : V) 1} {B : Set (sphere (0 : V) 1)}
    (hB : IsCompact B) (h : -x₀ ∉ B) : IsCompact (stereoAt x₀ '' B) :=
  hB.image_of_continuousOn ((stereoAt x₀).continuousOn.mono fun x hx hx' =>
    h (by rwa [show x = -x₀ from hx'] at hx))

theorem isCompact_sphericalCone {x₀ : sphere (0 : V) 1} {B : Set (sphere (0 : V) 1)}
    (hB : IsCompact B) (h : -x₀ ∉ B) : IsCompact (sphericalCone x₀ B) := by
  rw [sphericalCone_eq_image_starHull]
  exact (isCompact_starHull (isCompact_stereoAt_image hB h)).image
    (isOpenEmbedding_stereoAt_symm x₀).continuous

/-- **Neighbourhoods of cones.** Let `B` be a compact subset of the sphere with `-x₀ ∉ B`. Every
open set which contains the cone over `B` with vertex `x₀` contains a compact, contractible and
locally contractible neighbourhood `K` of this cone. Local contractibility holds in the strong
sense: every point of `K` has a neighbourhood basis of contractible sets. -/
theorem exists_contractible_nhds_sphericalCone [FiniteDimensional ℝ V] {x₀ : sphere (0 : V) 1}
    {B U : Set (sphere (0 : V) 1)} (hB : IsCompact B) (h : -x₀ ∉ B) (hU : IsOpen U)
    (hBU : sphericalCone x₀ B ⊆ U) :
    ∃ K, IsCompact K ∧ ContractibleSpace K ∧ StronglyLocallyContractibleSpace K ∧
      sphericalCone x₀ B ⊆ interior K ∧ K ⊆ U := by
  have he := isOpenEmbedding_stereoAt_symm x₀
  rw [sphericalCone_eq_image_starHull] at hBU ⊢
  obtain ⟨K, hK, hstar, hloc, hint, hKU⟩ := exists_isCompact_starConvex_nhds
    (isCompact_stereoAt_image hB h) (hU.preimage he.continuous) (image_subset_iff.1 hBU)
  let e : K ≃ₜ (stereoAt x₀).symm '' K := he.isEmbedding.homeomorphImage K
  have hne : K.Nonempty := ⟨0, interior_subset (hint (mem_starHull_iff.2 (Or.inl rfl)))⟩
  have := hstar.contractibleSpace hne
  exact ⟨(stereoAt x₀).symm '' K, hK.image he.continuous, e.symm.contractibleSpace,
    e.symm.isOpenEmbedding.stronglyLocallyContractibleSpace,
    (image_mono hint).trans (he.isOpenMap.image_interior_subset K), image_subset_iff.2 hKU⟩

end Sphere

end TopComb
