module

public import TopComb.Cech.DoubleCoverLinear
public import TopComb.Cech.FixedSetHomologous
public import TopComb.Cech.OrientationIntegral

/-!
# The action of a homeomorphism on the top group

For a homeomorphism `σ` of a space `Y` that is locally Euclidean of dimension `d`,
`Cech.ActsBy d a σ` says that `σ*` is multiplication by `a` on `Ȟᵈ(Y⁺, ∞; ℤ)`. For a compact
connected orientable `Y` this group is `Ȟᵈ(Y; ℤ) ≅ ℤ`; `σ` preserves orientation if `a = 1` and
reverses orientation if `a = -1`.

* `Cech.ActsBy.of_isOpenEmbedding`: `a` is determined by the restriction of `σ` to a nonempty open
  set that `σ` maps onto itself.
* `Cech.ActsBy.of_homotopic`: for compact `Y`, `a` depends only on the homotopy class of `σ`.
* `Cech.ActsBy.unique`: `a` is determined by `σ`.
* `Cech.isOrientable_of_isOpenEmbedding`: if `W` is an orientable open subset of a compact connected
  space `Y`, locally Euclidean of dimension `m + 1`, and `Ȟᵐ(Y - W; ℤ) = 0`, then `Y` is orientable.
  In the exact sequence of `(Y, Y - W)` the map `Ȟᵐ⁺¹(Y, Y - W) → Ȟᵐ⁺¹(Y)` is injective.
-/

@[expose] public section

noncomputable section

open Set Filter Topology OnePoint CategoryTheory

namespace TopComb.Cech

universe u

section ActsBy

variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}

/-- **The integer `a` can be computed on an open set**: let `i : A → Y` be an open embedding of a
nonempty space in a connected space `Y`, locally Euclidean of dimension `d`, and let `σ` be a
homeomorphism of `Y` that restricts to `σA` on `A`. If `σA` acts by `a`, then so does `σ`. -/
theorem ActsBy.of_isOpenEmbedding [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y) (σ : Y ≃ₜ Y) {A : Type u} [TopologicalSpace A] [Nonempty A]
    {i : A → Y} (hi : IsOpenEmbedding i) (σA : A ≃ₜ A) (hσA : ∀ a, i (σA a) = σ (i a)) {a : ℤ}
    (h : ActsBy d a σA) : ActsBy d a σ := by
  have := hY.locallyCompactSpace
  have := hi.locallyCompactSpace
  have := hi.isEmbedding.t2Space
  have hcY := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hi)
  have hAY : ({∞} : Set (OnePoint Y)) ⊆ openCollapse ((↑) ∘ i : A → OnePoint Y) ⁻¹' {∞} := by
    rintro _ rfl
    refine openCollapse_of_notMem ?_
    rintro ⟨a, ha⟩
    exact OnePoint.coe_ne_infty _ ha
  have hpre : openCollapse ((↑) ∘ i : A → OnePoint Y) ⁻¹' onePointCompl (univ : Set A) =
      onePointCompl (range i) := by
    rw [preimage_openCollapse_onePointCompl hi.injective, image_univ]
  intro x
  obtain ⟨z, rfl⟩ : ∃ z, (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d hcY
      (punit_equivariant _) hAY).hom z = x := by
    obtain ⟨w, rfl⟩ := surjective_toInftyMap_of_isOpen (Smith.fieldCoeff.{0, u} ℤ) hY
      hi.isOpen_range (range_nonempty i) x
    obtain ⟨v, rfl⟩ := (bijective_cohomologyMap_openCollapse (Smith.fieldCoeff.{0, u} ℤ) d
      hi univ hpre).2 w
    refine ⟨(toInftyMap _ d univ).hom v, ?_⟩
    rw [toInftyMap, cohomologyMap_restrictMap_apply _ d hcY _ hAY
      (hAY.trans (preimage_mono (singleton_infty_subset_onePointCompl _))), toInftyMap,
      restrictMap_cohomologyMap_apply _ d]
  have hYc : ∀ b, σA.onePointCongr (openCollapse ((↑) ∘ i : A → OnePoint Y) b) =
      openCollapse ((↑) ∘ i : A → OnePoint Y) (σ.onePointCongr b) := fun b =>
    (openCollapse_comp_eq (OnePoint.coe_injective.comp hi.injective)
      (OnePoint.coe_injective.comp hi.injective) σ.onePointCongr.injective σA
      (fun a => congrArg _ (hσA a)) b).symm
  rw [cohomologyMap_cohomologyMap_apply _ d σ.onePointCongr.continuous hcY
    (hcY.comp σ.onePointCongr.continuous) (fun _ => rfl) _ _
    ((singleton_infty_subset_preimage_onePointCongr σ).trans (preimage_mono hAY)) z,
    ← cohomologyMap_cohomologyMap_apply _ d hcY σA.onePointCongr.continuous
    (hcY.comp σ.onePointCongr.continuous) hYc hAY
    (singleton_infty_subset_preimage_onePointCongr σA) _ z, h, map_zsmul]

/-- **Homotopic homeomorphisms of a compact space act by the same integer.** -/
theorem ActsBy.of_homotopic [CompactSpace Y] [T2Space Y] {σ τ : Y ≃ₜ Y}
    (F : (σ : C(Y, Y)).Homotopy τ) {a : ℤ} (h : ActsBy d a τ) : ActsBy d a σ := by
  intro x
  have hb := bijective_cohomologyMap_coe_onePoint (X := Y) (Smith.fieldCoeff.{0, u} ℤ) d
  have key : ∀ ρ : Y ≃ₜ Y, (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d
      OnePoint.continuous_coe (punit_equivariant _)
      (empty_subset _ : (∅ : Set Y) ⊆ (↑) ⁻¹' ({∞} : Set (OnePoint Y)))).hom
        ((cohomologyMap .rel _ d ρ.onePointCongr.continuous (punit_equivariant _)
          (singleton_infty_subset_preimage_onePointCongr ρ)).hom x) =
      (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d ρ.continuous (punit_equivariant _)
        (empty_subset (ρ ⁻¹' ∅))).hom ((cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d
          OnePoint.continuous_coe (punit_equivariant _)
          (empty_subset _ : (∅ : Set Y) ⊆ (↑) ⁻¹' ({∞} : Set (OnePoint Y)))).hom x) := fun ρ => by
    rw [cohomologyMap_cohomologyMap_apply _ d OnePoint.continuous_coe
      ρ.onePointCongr.continuous (OnePoint.continuous_coe.comp ρ.continuous) (fun _ => rfl) _ _
      (empty_subset _), cohomologyMap_cohomologyMap_apply _ d ρ.continuous
      OnePoint.continuous_coe (OnePoint.continuous_coe.comp ρ.continuous) (fun _ => rfl) _ _
      (empty_subset _)]
  have hF := cohomologyMap_eq_of_homotopy .rel (Smith.fieldCoeff.{0, u} ℤ) d F (A := ∅) (B := ∅)
    (fun _ _ hx => hx) (empty_subset _) (empty_subset _)
  rw [← h x]
  refine hb.1 ?_
  rw [key, key]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hF) _

/-- **The integer is determined by the homeomorphism.** -/
theorem ActsBy.unique [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y] [Nonempty Y]
    (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y) {a b : ℤ} {σ : Y ≃ₜ Y}
    (ha : ActsBy d a σ) (hb : ActsBy d b σ) : a = b := by
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hY
  have h2 := congrArg L ((ha (L.symm 1)).symm.trans (hb (L.symm 1)))
  rw [map_zsmul, map_zsmul, L.apply_symm_apply] at h2
  simpa using h2

end ActsBy

/-- **Orientability from an open subset**: let `Y` be a compact connected Hausdorff, second
countable space, locally Euclidean of dimension `m + 1`, and `W` a nonempty open subset such that
`W` is orientable and `Ȟᵐ(Y - W; ℤ) = 0`. Then `Y` is orientable. -/
theorem isOrientable_of_isOpenEmbedding {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y] {m : ℕ}
    (hY : IsLocallyEuclidean (m + 1) Y) {A : Type u} [TopologicalSpace A] [Nonempty A]
    {i : A → Y} (hi : IsOpenEmbedding i) (hA : IsLocallyEuclidean (m + 1) A)
    (hAo : IsOrientable ℤ (m + 1) A)
    (hS : Subsingleton (cohomology PUnit.{1} ↥((range i)ᶜ) ∅ (Smith.fieldCoeff.{0, u} ℤ) m)) :
    IsOrientable ℤ (m + 1) Y := by
  set 𝔽 := Smith.fieldCoeff.{0, u} ℤ
  have := hY.locallyCompactSpace
  have := hi.locallyCompactSpace
  have := hi.isEmbedding.t2Space
  have := hi.isEmbedding.secondCountableTopology
  obtain ⟨D, hD, -⟩ := hA (Classical.arbitrary A)
  have hcY := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp hi)
  have hpre : ∀ S : Set A, openCollapse ((↑) ∘ i : A → OnePoint Y) ⁻¹' onePointCompl S =
      onePointCompl (i '' S) := preimage_openCollapse_onePointCompl hi.injective
  have hDi : i '' D ⊆ range i := image_subset_range i D
  -- The extension from the cell `i(D)` to `i(A)` is injective.
  have h1 : Function.Injective (extendMap 𝔽 (m + 1) hDi).hom := by
    have hbD := bijective_cohomologyMap_openCollapse 𝔽 (m + 1) hi D (hpre D)
    have hbA := bijective_cohomologyMap_openCollapse 𝔽 (m + 1) hi univ
      ((hpre univ).trans (by rw [image_univ]))
    have hDu : Function.Injective (extendMap 𝔽 (m + 1) (subset_univ D)).hom := fun x y hxy =>
      hAo.injective_toInftyMap hA hD (by
        rw [← toInftyMap_extendMap_apply 𝔽 (m + 1) (subset_univ D), hxy,
          toInftyMap_extendMap_apply])
    intro x y hxy
    obtain ⟨x, rfl⟩ := hbD.2 x
    obtain ⟨y, rfl⟩ := hbD.2 y
    refine congrArg _ (hDu (hbA.1 ?_))
    have hsub : onePointCompl (range i) ⊆
        openCollapse ((↑) ∘ i : A → OnePoint Y) ⁻¹' onePointCompl D :=
      (onePointCompl_mono hDi).trans (hpre D).ge
    rw [extendMap, restrictMap_cohomologyMap_apply 𝔽 _ hcY _ _ hsub,
      restrictMap_cohomologyMap_apply 𝔽 _ hcY _ _ hsub] at hxy
    rw [extendMap, cohomologyMap_restrictMap_apply 𝔽 _ hcY _ _ hsub,
      cohomologyMap_restrictMap_apply 𝔽 _ hcY _ _ hsub]
    exact hxy
  -- The extension from `i(A)` to `Y` is injective, by the exact sequence of a closed pair.
  have h2 : Function.Injective (toInftyMap 𝔽 (m + 1) (range i)).hom := by
    have hb := bijective_cohomologyMap_coe_onePointCompl 𝔽 (m + 1) hi.isOpen_range
    have hr : Function.Injective (restrictMap 𝔽 (m + 1) (empty_subset (range i)ᶜ)).hom := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨w, rfl⟩ := (exact_closedPair₃ (range i)ᶜ 𝔽 m hi.isOpen_range.isClosed_compl x).1 hx
      rw [Subsingleton.elim w 0, map_zero]
    intro x y hxy
    refine hb.1 (hr ?_)
    have h := congrArg (cohomologyMap .rel 𝔽 (m + 1) OnePoint.continuous_coe
      (punit_equivariant _) (empty_subset _ :
        (∅ : Set Y) ⊆ (↑) ⁻¹' ({∞} : Set (OnePoint Y)))).hom hxy
    rw [toInftyMap, cohomologyMap_restrictMap_apply 𝔽 _ OnePoint.continuous_coe _ _
      (empty_subset _), cohomologyMap_restrictMap_apply 𝔽 _ OnePoint.continuous_coe _ _
      (empty_subset _)] at h
    rw [restrictMap_cohomologyMap_apply 𝔽 _ OnePoint.continuous_coe _ _ (empty_subset _),
      restrictMap_cohomologyMap_apply 𝔽 _ OnePoint.continuous_coe _ _ (empty_subset _)]
    exact h
  refine isOrientable_of_injective_toInftyMap hY (hD.image_of_isOpenEmbedding hi) fun x y hxy =>
    h1 (h2 ?_)
  rw [toInftyMap_extendMap_apply, toInftyMap_extendMap_apply]
  exact hxy

end TopComb.Cech
