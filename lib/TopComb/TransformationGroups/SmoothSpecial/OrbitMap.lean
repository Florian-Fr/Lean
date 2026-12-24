module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.ConstMulAction
public import TopComb.Smooth.WhitneyTheorem

/-!
# Orbit maps onto manifolds with boundary

Let a group `G` act on a manifold `M`. The orbit space `M/G` has the functional structure induced
from that of `M`: a function on an open subset of `M/G` is smooth if its composite with the orbit
map is smooth. A map `φ : M → X` onto a manifold `X`, possibly with boundary, that factors through
`M/G` such that `φ* : M/G → X` is a diffeomorphism of functional structures (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, Section VI.6, p. 327) is a
**smooth orbit map**. The definition does not refer to a manifold structure on `M/G`.

* `TopComb.IsOrbitMap`: maps that induce a homeomorphism of `M/G`;
* `TopComb.IsSmoothOrbitMap`: the notion;
* `TopComb.IsSmoothOrbitMap.contMDiffOn_iff_comp`: smoothness of maps from open subsets of `X` into
  a finite-dimensional space is tested on `M`;
* `TopComb.IsSmoothOrbitMap.contMDiff`: `φ` is a smooth map;
* `TopComb.SmoothParam`: a parametrization of an open subset of `X` by a subset `S` of a normed
  space, such as `S = ℝ₊ × ℝᵐ`, smooth in both directions.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

variable (G) in
/-- **Orbit maps.** The map `φ : M → X` factors through the orbit space, and the induced map
`M/G → X` is a homeomorphism. -/
structure IsOrbitMap (φ : M → X) : Prop where
  /-- The map is an open quotient map. -/
  isOpenQuotientMap : IsOpenQuotientMap φ
  /-- The fibres are the orbits. -/
  eq_iff : ∀ x y, φ x = φ y ↔ orbitRel G M x y

namespace IsOrbitMap

variable {φ : M → X}

omit [ChartedSpace HM M] [ChartedSpace HX X] in
theorem continuous (h : IsOrbitMap G φ) : Continuous φ :=
  h.isOpenQuotientMap.continuous

omit [ChartedSpace HM M] [ChartedSpace HX X] in
theorem surjective (h : IsOrbitMap G φ) : Surjective φ :=
  h.isOpenQuotientMap.surjective

omit [ChartedSpace HM M] [ChartedSpace HX X] in
/-- The map is constant on orbits. -/
theorem map_smul (h : IsOrbitMap G φ) (g : G) (x : M) : φ (g • x) = φ x :=
  (h.eq_iff _ _).2 ⟨g, rfl⟩

omit [ChartedSpace HM M] [ChartedSpace HX X] in
/-- Two points with the same image are on the same orbit. -/
theorem exists_smul_eq (h : IsOrbitMap G φ) {x y : M} (hxy : φ x = φ y) : ∃ g : G, g • y = x :=
  (h.eq_iff _ _).1 hxy

end IsOrbitMap

omit [ChartedSpace HM M] in
/-- The projection onto the orbit space is an orbit map. -/
theorem isOrbitMap_quotientMk [ContinuousConstSMul G M] :
    IsOrbitMap G (Quotient.mk (orbitRel G M)) :=
  ⟨isOpenQuotientMap_quotientMk, fun _ _ ↦ Quotient.eq⟩

variable (G IM IX) in
/-- **Smooth orbit maps** (Bredon, *Introduction to Compact Transformation Groups*, Section VI.6,
p. 327). The map `φ : M → X` factors through the orbit space `M/G`, and the induced map
`φ* : M/G → X` is a diffeomorphism for the functional structure of `M/G` induced from `M`: `φ*` is a
homeomorphism, and a function `f` on an open set `U ⊆ X` is smooth if and only if `f ∘ φ` is smooth
on `φ⁻¹(U)`. -/
structure IsSmoothOrbitMap (φ : M → X) : Prop extends IsOrbitMap G φ where
  /-- Smooth functions on `X` are the invariant smooth functions on `M`. -/
  smooth_iff : ∀ U : Set X, IsOpen U → ∀ f : X → ℝ,
    ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ f U ↔ ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (f ∘ φ) (φ ⁻¹' U)

/-- Smoothness of a map into a finite-dimensional space is smoothness of the linear functionals. -/
theorem contMDiffOn_iff_forall_dual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : X → F} {U : Set X} :
    ContMDiffOn IX 𝓘(ℝ, F) ∞ f U ↔ ∀ l : F →L[ℝ] ℝ, ContMDiffOn IX 𝓘(ℝ, ℝ) ∞ (l ∘ f) U := by
  refine ⟨fun h l ↦ l.contDiff.contMDiff.comp_contMDiffOn h, fun h ↦ ?_⟩
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have h1 : ContMDiffOn IX 𝓘(ℝ, Fin (Module.finrank ℝ F) → ℝ) ∞ (e ∘ f) U :=
    contMDiffOn_pi_module_iff.2 fun i ↦
      h ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ F) ↦ ℝ) i).comp
        (e : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ)))
  have h2 := e.symm.contDiff.contMDiff.comp_contMDiffOn h1
  refine h2.congr fun x _ ↦ ?_
  simp

namespace IsSmoothOrbitMap

variable {φ : M → X}

/-- **Smoothness on the orbit space.** A map from an open subset of `X` into a finite-dimensional
space is smooth if and only if its composite with `φ` is smooth. -/
theorem contMDiffOn_iff_comp (h : IsSmoothOrbitMap G IM IX φ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : X → F} {U : Set X} (hU : IsOpen U) :
    ContMDiffOn IX 𝓘(ℝ, F) ∞ f U ↔ ContMDiffOn IM 𝓘(ℝ, F) ∞ (f ∘ φ) (φ ⁻¹' U) := by
  rw [contMDiffOn_iff_forall_dual, contMDiffOn_iff_forall_dual]
  exact forall_congr' fun l ↦ h.smooth_iff U hU (l ∘ f)

/-- **A smooth orbit map is a smooth map.** -/
theorem contMDiff [IsManifold IX ∞ X] [FiniteDimensional ℝ EX]
    (h : IsSmoothOrbitMap G IM IX φ) : ContMDiff IM IX ∞ φ := by
  intro p
  have hU : IsOpen (extChartAt IX (φ p)).source := isOpen_extChartAt_source (φ p)
  have h1 : ContMDiffOn IM 𝓘(ℝ, EX) ∞ (extChartAt IX (φ p) ∘ φ)
      (φ ⁻¹' (extChartAt IX (φ p)).source) := by
    refine (h.contMDiffOn_iff_comp hU).1 ?_
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have h2 := (contMDiffOn_extChartAt_symm (I := IX) (n := ∞) (φ p)).comp h1 fun q hq ↦
    (extChartAt IX (φ p)).map_source hq
  refine (h2.congr fun q hq ↦ ?_).contMDiffAt ((hU.preimage h.continuous).mem_nhds
    (mem_extChartAt_source (φ p)))
  exact ((extChartAt IX (φ p)).left_inv hq).symm

end IsSmoothOrbitMap

/-! ### Parametrizations -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (IX X) in
/-- **Smooth parametrizations.** A map `χ : S → X` of a subset `S` of a normed space onto an open
subset of the manifold `X`, possibly with boundary, that is smooth and has a smooth inverse. For
`S = ℝ₊ × ℝᵐ` this is a chart of `X` at a boundary point, read backwards; for `S = ℝᵐ⁺¹` at an
interior point. The values of `χ` off `S` and of the inverse off `χ(S)` play no role. -/
structure SmoothParam (S : Set F) where
  /-- The parametrization. -/
  toFun : F → X
  /-- The inverse, on the image. -/
  invFun : X → F
  isOpen_image : IsOpen (toFun '' S)
  left_inv : ∀ q ∈ S, invFun (toFun q) = q
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, F) IX ∞ toFun S
  contMDiffOn_invFun : ContMDiffOn IX 𝓘(ℝ, F) ∞ invFun (toFun '' S)

namespace SmoothParam

variable {S : Set F} (χ : SmoothParam IX X S)

theorem injOn : InjOn χ.toFun S := fun q hq q' hq' h ↦ by
  rw [← χ.left_inv q hq, h, χ.left_inv q' hq']

theorem right_inv {x : X} (hx : x ∈ χ.toFun '' S) : χ.toFun (χ.invFun x) = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [χ.left_inv q hq]

theorem invFun_mem {x : X} (hx : x ∈ χ.toFun '' S) : χ.invFun x ∈ S := by
  obtain ⟨q, hq, rfl⟩ := hx
  rwa [χ.left_inv q hq]

/-- The image of a relatively open part of `S` is open. -/
theorem isOpen_image_inter {O : Set F} (hO : IsOpen O) : IsOpen (χ.toFun '' (S ∩ O)) := by
  have h : χ.toFun '' (S ∩ O) = χ.toFun '' S ∩ χ.invFun ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, by rw [mem_preimage, χ.left_inv q hq.1]; exact hq.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      rw [mem_preimage, χ.left_inv q hq] at hx
      exact ⟨q, ⟨hq, hx⟩, rfl⟩
  rw [h]
  exact χ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage χ.isOpen_image hO

/-- **Change of parameters.** A diffeomorphism `f` of a set `S'` onto a relatively open subset
`S ∩ O` of `S`. -/
def comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S' : Set F'} {O : Set F}
    (hO : IsOpen O) (f : F' → F) (f' : F → F') (hf : ContDiffOn ℝ ∞ f S')
    (hf' : ContDiffOn ℝ ∞ f' (S ∩ O)) (himg : f '' S' = S ∩ O) (hinv : ∀ q ∈ S', f' (f q) = q) :
    SmoothParam IX X S' where
  toFun := χ.toFun ∘ f
  invFun := f' ∘ χ.invFun
  isOpen_image := by
    rw [image_comp, himg]
    exact χ.isOpen_image_inter hO
  left_inv q hq := by
    have h : f q ∈ S ∩ O := himg ▸ mem_image_of_mem f hq
    rw [comp_apply, comp_apply, χ.left_inv _ h.1, hinv q hq]
  contMDiffOn_toFun := χ.contMDiffOn_toFun.comp hf.contMDiffOn fun q hq ↦
    (himg ▸ mem_image_of_mem f hq : f q ∈ S ∩ O).1
  contMDiffOn_invFun := by
    rw [image_comp, himg]
    refine hf'.contMDiffOn.comp (χ.contMDiffOn_invFun.mono (image_mono inter_subset_left)) ?_
    rintro _ ⟨q, hq, rfl⟩
    rwa [mem_preimage, χ.left_inv q hq.1]

end SmoothParam

end TopComb
