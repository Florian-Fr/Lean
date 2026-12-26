module

public import TopComb.LengthSpaces.LocalIsometries
public import TopComb.MetricCoverings.ArcwiseIsometries

/-!
# Local isometries of extended metric spaces

A map `f : X → Y` is a **local isometry at `x`** (`IsLocalIsometryAt`) if it maps a neighbourhood of
`x` isometrically onto an open subset of `Y`, and a **local isometry** (`IsLocalIsometry`) if this
holds at every point. Distances may be infinite; the neighbourhood and its image have the distances
of `X` and `Y`. For finite distances this is `LengthSpaces.IsMetricLocalIsometry`
(`isMetricLocalIsometry_iff`).

* `isLocalIsometryAt_iff_exists_eball`: equivalently, `f` maps a ball of radius `r` at `x`
  isometrically onto the ball of radius `r` at `f x`.
* `IsLocalIsometry.isLocalHomeomorph`
* `IsLocalIsometry.isArcwiseIsometry`: local isometries preserve the length of curves.
* `IsLocalIsometry.lipschitzWith`: local isometries of length spaces do not increase distances.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.4.1.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures TopComb.LengthSpaces
open scoped ENNReal NNReal Topology

namespace TopComb.MetricCoverings

section Defs

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
  {f : X → Y} {g : Y → Z} {x : X}

/-- A map `f` is a **local isometry at `x`** if `x` has a neighbourhood that `f` maps isometrically
onto an open set (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 3.4.1). -/
def IsLocalIsometryAt (f : X → Y) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, IsOpen (f '' U) ∧ ∀ a ∈ U, ∀ b ∈ U, edist (f a) (f b) = edist a b

/-- A map is a **local isometry** if it is a local isometry at every point. -/
def IsLocalIsometry (f : X → Y) : Prop := ∀ x, IsLocalIsometryAt f x

/-- If `f` maps `eball x r` isometrically onto `eball (f x) r`, then it does so for all smaller
radii. -/
theorem image_eball_eq_of_le {r s : ℝ≥0∞} (hrs : r ≤ s)
    (h : ∀ a ∈ eball x s, ∀ b ∈ eball x s, edist (f a) (f b) = edist a b)
    (hs : eball (f x) s ⊆ f '' eball x s) : f '' eball x r = eball (f x) r := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_eball, h a (eball_subset_eball hrs ha) x
      (mem_eball_self ((pos_of_mem_eball ha).trans_le hrs))]
    exact ha
  · intro hy
    obtain ⟨a, ha, rfl⟩ := hs (eball_subset_eball hrs hy)
    rw [mem_eball, h a ha x (mem_eball_self (pos_of_mem_eball ha))] at hy
    exact ⟨a, hy, rfl⟩

/-- A map is a local isometry at `x` if and only if it maps some ball at `x` isometrically onto the
ball of the same radius at `f x`. -/
theorem isLocalIsometryAt_iff_exists_eball : IsLocalIsometryAt f x ↔
    ∃ r > 0, (∀ a ∈ eball x r, ∀ b ∈ eball x r, edist (f a) (f b) = edist a b) ∧
      f '' eball x r = eball (f x) r := by
  constructor
  · rintro ⟨U, hU, ho, h⟩
    have hx : x ∈ U := mem_of_mem_nhds hU
    obtain ⟨r, hr, hrU⟩ := EMetric.mem_nhds_iff.1 hU
    obtain ⟨s, hs, hsU⟩ := EMetric.mem_nhds_iff.1 (ho.mem_nhds (mem_image_of_mem f hx))
    refine ⟨min r s, lt_min hr hs, fun a ha b hb =>
      h a (hrU (eball_subset_eball (min_le_left _ _) ha)) b
        (hrU (eball_subset_eball (min_le_left _ _) hb)), ?_⟩
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [mem_eball, h a (hrU (eball_subset_eball (min_le_left _ _) ha)) x hx]
    · intro hy
      obtain ⟨a, ha, rfl⟩ := hsU (eball_subset_eball (min_le_right _ _) hy)
      rw [mem_eball, h a ha x hx] at hy
      exact ⟨a, hy, rfl⟩
  · rintro ⟨r, hr, h, him⟩
    exact ⟨eball x r, eball_mem_nhds x hr, him ▸ isOpen_eball, h⟩

/-- At a point where `f` is a local isometry, all sufficiently small balls are mapped isometrically
onto balls. -/
theorem IsLocalIsometryAt.exists_forall_le (h : IsLocalIsometryAt f x) :
    ∃ r > 0, (∀ a ∈ eball x r, ∀ b ∈ eball x r, edist (f a) (f b) = edist a b) ∧
      ∀ s ≤ r, f '' eball x s = eball (f x) s := by
  obtain ⟨r, hr, h, him⟩ := isLocalIsometryAt_iff_exists_eball.1 h
  exact ⟨r, hr, h, fun s hs => image_eball_eq_of_le hs h him.ge⟩

theorem _root_.IsometryEquiv.isLocalIsometry (e : X ≃ᵢ Y) : IsLocalIsometry e := fun _ =>
  ⟨univ, univ_mem, by rw [image_univ, e.surjective.range_eq]; exact isOpen_univ,
    fun a _ b _ => e.edist_eq a b⟩

/-- The inclusion of an open subset, with the distances of the space, is a local isometry. -/
theorem isLocalIsometry_subtypeVal {A : Set X} (hA : IsOpen A) :
    IsLocalIsometry ((↑) : A → X) := fun _ =>
  ⟨univ, univ_mem, by rwa [image_univ, Subtype.range_val], fun _ _ _ _ => rfl⟩

theorem IsLocalIsometryAt.comp (hg : IsLocalIsometryAt g (f x)) (hf : IsLocalIsometryAt f x) :
    IsLocalIsometryAt (g ∘ f) x := by
  obtain ⟨r, hr, h1, h2⟩ := hf.exists_forall_le
  obtain ⟨s, hs, h3, h4⟩ := hg.exists_forall_le
  have hf' {a : X} (ha : a ∈ eball x (min r s)) : f a ∈ eball (f x) s :=
    eball_subset_eball (min_le_right _ _) ((h2 _ (min_le_left _ _)).le (mem_image_of_mem f ha))
  refine isLocalIsometryAt_iff_exists_eball.2 ⟨min r s, lt_min hr hs, fun a ha b hb => ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, h3 _ (hf' ha) _ (hf' hb),
      h1 a (eball_subset_eball (min_le_left _ _) ha) b (eball_subset_eball (min_le_left _ _) hb)]
  · rw [image_comp, h2 _ (min_le_left _ _), h4 _ (min_le_right _ _), Function.comp_apply]

theorem IsLocalIsometry.comp (hg : IsLocalIsometry g) (hf : IsLocalIsometry f) :
    IsLocalIsometry (g ∘ f) := fun x => (hg (f x)).comp (hf x)

/-- If `f` and `g ∘ f` are local isometries, then `g` is a local isometry at the points of the image
of `f`. -/
theorem IsLocalIsometryAt.of_comp (hgf : IsLocalIsometryAt (g ∘ f) x)
    (hf : IsLocalIsometryAt f x) : IsLocalIsometryAt g (f x) := by
  obtain ⟨r, hr, h1, h2⟩ := hf.exists_forall_le
  obtain ⟨s, hs, h3, h4⟩ := hgf.exists_forall_le
  have h5 := h2 _ (min_le_left r s)
  refine isLocalIsometryAt_iff_exists_eball.2 ⟨min r s, lt_min hr hs, ?_, ?_⟩
  · rw [← h5]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [h1 a (eball_subset_eball (min_le_left _ _) ha) b (eball_subset_eball (min_le_left _ _) hb)]
    exact h3 a (eball_subset_eball (min_le_right _ _) ha) b
      (eball_subset_eball (min_le_right _ _) hb)
  · rw [← h5, ← image_comp, h4 _ (min_le_right _ _), Function.comp_apply]

/-- If `f` and `g ∘ f` are local isometries and `f` is surjective, then `g` is a local isometry. -/
theorem IsLocalIsometry.of_comp (hgf : IsLocalIsometry (g ∘ f)) (hf : IsLocalIsometry f)
    (hs : Function.Surjective f) : IsLocalIsometry g := fun y => by
  obtain ⟨x, rfl⟩ := hs y
  exact (hgf x).of_comp (hf x)

namespace IsLocalIsometry

variable (hf : IsLocalIsometry f)
include hf

/-- **Local isometries preserve the length of curves.** -/
theorem isArcwiseIsometry : IsArcwiseIsometry f := isArcwiseIsometry_of_locally fun x => by
  obtain ⟨U, hU, -, h⟩ := hf x
  refine ⟨U, hU, fun γ a b _ hγU => ?_⟩
  refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
  exact h _ (hγU (p.2.2.2 _)) _ (hγU (p.2.2.2 _))

/-- **Local isometries of length spaces do not increase distances** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.4.2). -/
theorem lipschitzWith [IsLengthSpace X] : LipschitzWith 1 f := hf.isArcwiseIsometry.lipschitzWith

theorem edist_le [IsLengthSpace X] (x y : X) : edist (f x) (f y) ≤ edist x y := by
  simpa using hf.lipschitzWith x y

end IsLocalIsometry

end Defs

section Separated

variable {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y}

/-- A local isometry is a local homeomorphism. -/
theorem IsLocalIsometry.isLocalHomeomorph (hf : IsLocalIsometry f) : IsLocalHomeomorph f := by
  refine .mk f fun x => ?_
  obtain ⟨r, hr, h, him⟩ := isLocalIsometryAt_iff_exists_eball.1 (hf x)
  have hinj : InjOn f (eball x r) := fun a ha b hb hab => by
    rw [← edist_eq_zero, ← h a ha b hb, hab, edist_self]
  have : Nonempty X := ⟨x⟩
  refine ⟨{
    toPartialEquiv := (hinj.bijOn_image).toPartialEquiv
    open_source := isOpen_eball
    open_target := by
      change IsOpen (f '' eball x r)
      exact him ▸ isOpen_eball
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, mem_eball_self hr, fun _ _ => rfl⟩
  · exact (LipschitzOnWith.continuousOn (K := 1) fun a ha b hb => by
      rw [ENNReal.coe_one, one_mul]
      exact (h a ha b hb).le)
  · refine LipschitzOnWith.continuousOn (K := 1) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hl {c : X} (hc : c ∈ eball x r) : Function.invFunOn f (eball x r) (f c) = c :=
      hinj.leftInvOn_invFunOn hc
    rw [ENNReal.coe_one, one_mul, h a ha b hb]
    exact (congrArg₂ edist (hl ha) (hl hb)).le

theorem IsLocalIsometry.continuous (hf : IsLocalIsometry f) : Continuous f :=
  hf.isLocalHomeomorph.continuous

/-- A local homeomorphism that preserves distances near each point is a local isometry. -/
theorem _root_.IsLocalHomeomorph.isLocalIsometry (hf : IsLocalHomeomorph f)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, edist (f a) (f b) = edist a b) : IsLocalIsometry f :=
  fun x => by
  obtain ⟨U, hU, h⟩ := h x
  refine ⟨interior U, interior_mem_nhds.2 hU, hf.isOpenMap _ isOpen_interior, fun a ha b hb =>
    h a (interior_subset ha) b (interior_subset hb)⟩

end Separated

/-- For finite distances, local isometries in the sense of this file are the maps with
`LengthSpaces.IsMetricLocalIsometry`. -/
theorem isMetricLocalIsometry_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    IsMetricLocalIsometry f ↔ IsLocalIsometry f := by
  constructor
  · intro h x
    obtain ⟨r, hr, h, him⟩ := h x
    have hx := Metric.mem_ball_self (x := x) hr
    refine ⟨ball x r, ball_mem_nhds x hr, ?_, fun a ha b hb => ?_⟩
    · convert Metric.isOpen_ball (x := f x) (ε := r)
      refine subset_antisymm ?_ him
      rintro _ ⟨a, ha, rfl⟩
      rwa [Metric.mem_ball, h a ha x hx]
    · rw [edist_dist, edist_dist, h a ha b hb]
  · intro h x
    obtain ⟨r, hr, h, him⟩ := (h x).exists_forall_le
    obtain ⟨ρ, hρ, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
    have hsub : ball x ρ ⊆ eball x r := by
      rw [← Metric.eball_coe]
      exact eball_subset_eball hρr.le
    refine ⟨ρ, by exact_mod_cast hρ, fun a ha b hb => ?_, fun y hy => ?_⟩
    · rw [dist_edist, dist_edist, h a (hsub ha) b (hsub hb)]
    · have h1 := him ρ hρr.le
      rw [Metric.eball_coe, Metric.eball_coe] at h1
      exact h1.ge hy

end TopComb.MetricCoverings
