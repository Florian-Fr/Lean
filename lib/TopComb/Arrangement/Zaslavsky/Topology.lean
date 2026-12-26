module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Affine.AsymptoticCone
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Sign
public import TopComb.Arrangement.Zaslavsky.Faces

/-!
# The regions of a real arrangement are the components of the complement

Let `f i : V →ᵃ[ℝ] ℝ` be a finite family of affine forms on a finite-dimensional real normed space,
and let `M` be the set of the points at which no form vanishes. This module identifies the
combinatorial regions, given by sign vectors, with the connected components of `M`, and the
relatively bounded regions of an essential arrangement with the bounded components.

## Main results

* `AffineArrangement.convex_faceSet`, `AffineArrangement.isOpen_faceSet`: faces are convex, and
  regions are open.
* `AffineArrangement.image_connectedComponent_eq_faceSet`: the component of `x` in `M` is the region
  of `x`.
* `AffineArrangement.natCard_connectedComponents_complement`: **Zaslavsky's theorem**: `M` has
  `|χ(-1)|` components.
* `AffineArrangement.isBounded_faceSet_iff`: the relatively bounded regions of an essential
  arrangement are the bounded ones.
* `AffineArrangement.ncard_isBounded_connectedComponents`: **Zaslavsky's theorem**: `|χ(1)|` of the
  components of the complement of an essential arrangement are bounded.

For linear forms the components are also described in `TopComb.Arrangement.Regions`.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
-/

@[expose] public section

open Module Polynomial Set

namespace TopComb.AffineArrangement

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → V →ᵃ[ℝ] ℝ}
  {σ : ι → SignType}

/-- **The complement of the hyperplanes** of an affine arrangement. -/
def complement {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : ι → V →ᵃ[K] K) :
    Set V := {x | ∀ i, f i x ≠ 0}

theorem mem_complement {x : V} : x ∈ complement f ↔ ∀ i, f i x ≠ 0 := Iff.rfl

theorem complement_eq_compl_iUnion :
    complement f = (⋃ i, (hyperplane (f i) : Set V))ᶜ := by
  ext x
  simp [complement]

/-- The set of the points with given signs is convex. -/
theorem convex_faceSet (f : ι → V →ᵃ[ℝ] ℝ) (σ : ι → SignType) : Convex ℝ (faceSet f σ) := by
  rintro x rfl y hy a b ha hb hab
  funext i
  have h := sign_add_mul_sub (congrFun hy i).symm hb (by linarith : b ≤ 1)
  rw [signVector, signVector]
  rw [← h, ← linear_sub, ← map_add_smul]
  congr 2
  rw [eq_sub_of_add_eq hab]
  module

theorem isOpen_faceSet [Finite ι] [FiniteDimensional ℝ V] (hσ : ∀ i, σ i ≠ 0) :
    IsOpen (faceSet f σ) := by
  have h : faceSet f σ = ⋂ i, f i ⁻¹' {t | SignType.sign t = σ i} := by
    ext x
    simp [faceSet, signVector, funext_iff]
  rw [h]
  refine isOpen_iInter_of_finite fun i => IsOpen.preimage (f i).continuous_of_finiteDimensional ?_
  rcases SignType.trichotomy (σ i) with h | h | h
  · simpa only [h, sign_eq_neg_one_iff] using! isOpen_Iio (a := (0 : ℝ))
  · exact absurd h (hσ i)
  · simpa only [h, sign_eq_one_iff] using! isOpen_Ioi (a := (0 : ℝ))

theorem faceSet_subset_complement (hσ : ∀ i, σ i ≠ 0) : faceSet f σ ⊆ complement f := by
  rintro x rfl i h
  exact hσ i (sign_eq_zero_iff.2 h)

variable [Finite ι] [FiniteDimensional ℝ V]

omit [Finite ι] in
/-- The signs of the forms are locally constant on the complement. -/
theorem continuous_signVector_complement :
    Continuous fun x : complement f => signVector f x := by
  refine continuous_pi fun i => continuous_iff_continuousAt.2 fun x => ?_
  exact ContinuousAt.comp (g := SignType.sign) (f := fun y : complement f => f i y)
    (continuousAt_sign_of_ne_zero (x.2 i))
    ((f i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt

omit [Finite ι] in
/-- **The component of a point in the complement is its region.** -/
theorem image_connectedComponent_eq_faceSet (x : complement f) :
    Subtype.val '' connectedComponent x = faceSet f (signVector f x) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (isPreconnected_connectedComponent.image _
      continuous_signVector_complement.continuousOn).subsingleton
        (mem_image_of_mem _ hy) (mem_image_of_mem _ mem_connectedComponent)
  · have hsub : faceSet f (signVector f x) ⊆ complement f :=
      faceSet_subset_complement fun i h => x.2 i (sign_eq_zero_iff.1 h)
    have hpre : IsPreconnected (Subtype.val ⁻¹' faceSet f (signVector f x) :
        Set (complement f)) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact (convex_faceSet f _).isPreconnected
    exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponent (x := x) rfl hy, rfl⟩

/-- The region of a component of the complement. -/
noncomputable def regionOfComponent :
    ConnectedComponents (complement f) → regions f :=
  Quotient.lift (fun x : complement f => ⟨signVector f x, x, x.2, rfl⟩) fun x y h =>
    Subtype.ext (by
      have h1 : y.1 ∈ faceSet f (signVector f x) := by
        rw [← image_connectedComponent_eq_faceSet x]
        exact ⟨y, (h : connectedComponent x = connectedComponent y) ▸ mem_connectedComponent, rfl⟩
      exact Eq.symm h1)

omit [Finite ι] in
@[simp] theorem regionOfComponent_mk (x : complement f) :
    (regionOfComponent (ConnectedComponents.mk x)).1 = signVector f x := rfl

omit [Finite ι] in
/-- **The components of the complement correspond to the regions.** -/
theorem bijective_regionOfComponent :
    Function.Bijective (regionOfComponent (f := f)) := by
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [ConnectedComponents.coe_eq_coe']
    have h1 : x.1 ∈ faceSet f (signVector f y) := congrArg Subtype.val h
    rw [← image_connectedComponent_eq_faceSet y] at h1
    obtain ⟨z, hz, hzx⟩ := h1
    exact Subtype.ext hzx ▸ hz
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩

/-- The components of the complement of an affine arrangement are finite in number. -/
theorem finite_connectedComponents_complement : Finite (ConnectedComponents (complement f)) := by
  have := Fintype.ofFinite ι
  exact Finite.of_injective _ (bijective_regionOfComponent (f := f)).1

omit [Finite ι] in
theorem natCard_connectedComponents_eq_ncard_regions :
    Nat.card (ConnectedComponents (complement f)) = (regions f).ncard :=
  Nat.card_congr (Equiv.ofBijective _ bijective_regionOfComponent)

omit [Finite ι] in
/-- **Zaslavsky's theorem** (T. Zaslavsky, *Facing up to arrangements*, 1975): the complement of a
finite arrangement of affine hyperplanes in a finite-dimensional real vector space has `|χ(-1)|`
connected components, where `χ` is the characteristic polynomial. -/
theorem natCard_connectedComponents_complement [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ) :
    Nat.card (ConnectedComponents (complement f)) = ((charPoly f).eval (-1)).natAbs := by
  rw [natCard_connectedComponents_eq_ncard_regions, ncard_regions_eq_natAbs]

/-- **A region of an essential arrangement is bounded if and only if it is relatively bounded.** -/
theorem isBounded_faceSet_iff (hf : lineality f = ⊥) (hσ : σ ∈ regions f) :
    Bornology.IsBounded (faceSet f σ) ↔ σ ∈ boundedRegions f := by
  obtain ⟨x, hx, rfl⟩ := id hσ
  have hx' : x ∈ faceSet f (signVector f x) := rfl
  constructor
  · refine fun hb => ⟨hσ, fun v hv => ?_⟩
    have h1 : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ faceSet f (signVector f x) := fun t ht => by
      funext i
      rw [signVector, map_add_smul]
      refine sign_add_of_mul_nonneg (hx i) ?_
      rw [mul_left_comm]
      exact mul_nonneg ht (hv i)
    by_contra! h2
    obtain ⟨i, hi⟩ := h2
    have hv0 : v ≠ 0 := fun h => hi (by rw [h, map_zero])
    obtain ⟨C, hC⟩ := hb.subset_closedBall x
    have h3 := hC (h1 ((|C| + 1) / ‖v‖) (by positivity))
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0)] at h3
    linarith [le_abs_self C]
  · rintro ⟨-, h⟩
    rw [isBounded_iff_asymptoticCone_subset_singleton]
    intro v hv
    have h1 : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ faceSet f (signVector f x) := fun t ht => by
      have := (convex_faceSet f (signVector f x)).smul_vadd_mem_of_mem_nhds_of_mem_asymptoticCone
        (p := x) ht ((isOpen_faceSet fun i h => hx i (sign_eq_zero_iff.1 h)).mem_nhds hx') hv
      rwa [vadd_eq_add, add_comm] at this
    rw [mem_singleton_iff, ← Submodule.mem_bot ℝ, ← hf, mem_lineality]
    refine h v fun i => ?_
    by_contra! h2
    have h3 : signVector f (x + ((|f i x| + 1) / |(f i).linear v|) • v) i = signVector f x i :=
      congrFun (h1 _ (by positivity)) i
    have h5 : (f i).linear v ≠ 0 := fun h => by simp [h] at h2
    have h6 := abs_pos.2 h5
    rw [signVector, signVector, map_add_smul] at h3
    rcases lt_or_gt_of_ne (hx i) with h4 | h4
    · rw [sign_neg h4] at h2
      have h7 : 0 < (f i).linear v := by simpa using h2
      rw [abs_of_pos h7, abs_of_neg h4, div_mul_cancel₀ _ h5, sign_neg h4, sign_pos (by linarith)]
        at h3
      exact absurd h3 (by decide)
    · rw [sign_pos h4] at h2
      have h7 : (f i).linear v < 0 := by simpa using h2
      rw [abs_of_neg h7, abs_of_pos h4, div_neg, neg_mul, div_mul_cancel₀ _ h5, sign_pos h4,
        sign_neg (by linarith)] at h3
      exact absurd h3 (by decide)

/-- **Zaslavsky's theorem on bounded regions** (T. Zaslavsky, *Facing up to arrangements*, 1975): of
the connected components of the complement of a finite essential arrangement of affine hyperplanes
in a finite-dimensional real vector space, `|χ(1)|` are bounded, where `χ` is the characteristic
polynomial. -/
theorem ncard_isBounded_connectedComponents [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ)
    (hf : lineality f = ⊥) :
    {c : ConnectedComponents (complement f) | Bornology.IsBounded
      (Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}))}.ncard = ((charPoly f).eval 1).natAbs := by
  rw [← ncard_boundedRegions_eq_natAbs, ← Set.InjOn.ncard_image
    (Subtype.val_injective.comp (bijective_regionOfComponent (f := f)).1).injOn]
  congr 1
  ext σ
  have key : ∀ x : complement f, Bornology.IsBounded
      (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})) ↔
        signVector f x ∈ boundedRegions f := fun x => by
    rw [connectedComponents_preimage_singleton, image_connectedComponent_eq_faceSet,
      isBounded_faceSet_iff hf (show signVector f x.1 ∈ regions f from ⟨x, x.2, rfl⟩)]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (key x).1 hc
  · intro h
    obtain ⟨x, hx, rfl⟩ := id h.1
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩, (key _).2 h, rfl⟩

end TopComb.AffineArrangement
