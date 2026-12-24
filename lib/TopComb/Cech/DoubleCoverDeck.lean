module

public import TopComb.Cech.DoubleCoverOrientation
public import TopComb.Cech.OrientationCovering
public import TopComb.Cech.OrientationReflection
public import TopComb.Cech.OrientationProduct
public import TopComb.Cech.ProductFiberPairs

@[expose] public section

/-!
# Homeomorphisms that act trivially on the top group

For a homeomorphism `σ` of a connected orientable space `Y` that is locally Euclidean of dimension
`d`, the map `σ*` of `Ȟᵈ(Y⁺, ∞; ℤ) ≅ ℤ` is `1` or `-1`. We write `Cech.ActsTrivially d σ` if it is
the identity ("`σ` preserves the orientation").

* `Cech.ActsTrivially.trans`, `Cech.actsTrivially_trans_self`: composites, and squares, act
  trivially.
* `Cech.ActsTrivially.of_isOpen`: if `σ` maps a nonempty open set `A` of a connected `Y` onto itself
  and acts trivially on `Ȟᵈ(A⁺, ∞)`, then `σ` acts trivially on `Ȟᵈ(Y⁺, ∞)`.
* `Cech.isOrientable_of_deck`: let `π : Y → Z` be a surjective local homeomorphism whose fibres are
  permuted transitively by deck transformations that act trivially. If `Y` is orientable, then so
  is `Z`.
-/

noncomputable section

open Set Filter Topology OnePoint CategoryTheory

namespace TopComb.Cech

universe u

/-- **A homeomorphism `σ` of `Y` acts trivially** on `Ȟᵈ(Y⁺, ∞; ℤ)`. -/
def ActsTrivially {Y : Type u} [TopologicalSpace Y] (d : ℕ) (σ : Y ≃ₜ Y) : Prop :=
  ∀ x : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{0, u} ℤ) d,
    (cohomologyMap .rel _ d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom x = x

/-- An endomorphism of an infinite cyclic group with a left inverse is an involution. -/
theorem apply_apply_of_leftInverse {N : Type*} [AddCommGroup N] [Module ℤ N] (L : N ≃ₗ[ℤ] ℤ)
    (f f' : N →ₗ[ℤ] N) (hf : ∀ y, f' (f y) = y) (y : N) : f (f y) = y := by
  let c : (N →ₗ[ℤ] N) → ℤ →+ ℤ := fun h =>
    (L.toAddEquiv.toAddMonoidHom.comp h.toAddMonoidHom).comp L.symm.toAddEquiv.toAddMonoidHom
  have hc : ∀ h a, c h a = L (h (L.symm a)) := fun h a => rfl
  have hmul : ∀ h a, c h a = a * c h 1 := fun h a => by
    rw [AddMonoidHom.apply_int, smul_eq_mul]
  have h1 : c f 1 * c f' 1 = 1 := by
    rw [← hmul, hc, hc, L.symm_apply_apply, hf, L.apply_symm_apply]
  have h2 : c f (c f (L y)) = L y := by
    rw [hmul f (c f (L y)), hmul f (L y)]
    obtain h | h := Int.eq_one_or_neg_one_of_mul_eq_one h1 <;> rw [h] <;> ring
  rw [hc, hc, L.symm_apply_apply, L.symm_apply_apply] at h2
  exact L.injective h2

section Composites

variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}

/-- The map of a composite. -/
theorem cohomologyMap_onePointCongr_trans (σ τ : Y ≃ₜ Y)
    (x : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{0, u} ℤ) d) :
    (cohomologyMap .rel _ d (σ.trans τ).onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr (σ.trans τ))).hom x =
    (cohomologyMap .rel _ d σ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ)).hom
      ((cohomologyMap .rel _ d τ.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr τ)).hom x) := by
  refine (cohomologyMap_cohomologyMap_apply _ d σ.onePointCongr.continuous
    τ.onePointCongr.continuous (σ.trans τ).onePointCongr.continuous (fun z => ?_) _ _ _ x).symm
  induction z using OnePoint.rec <;> rfl

theorem actsTrivially_refl (d : ℕ) : ActsTrivially d (Homeomorph.refl Y) := fun y => by
  have h : ⇑(Homeomorph.refl Y).onePointCongr = id := by
    funext z
    induction z using OnePoint.rec <;> rfl
  rw [cohomologyMap_congr_pair _ h _ continuous_id _ (preimage_id (s := {∞})).ge, cohomologyMap_id]
  rfl

theorem ActsTrivially.trans {σ τ : Y ≃ₜ Y} (hσ : ActsTrivially d σ) (hτ : ActsTrivially d τ) :
    ActsTrivially d (σ.trans τ) := fun x => by
  rw [cohomologyMap_onePointCongr_trans, hτ, hσ]

/-- If a composite and its second factor act trivially, then so does the first factor. -/
theorem ActsTrivially.of_trans {σ τ : Y ≃ₜ Y} (h : ActsTrivially d (σ.trans τ))
    (hτ : ActsTrivially d τ) : ActsTrivially d σ := fun x => by
  have := h x
  rwa [cohomologyMap_onePointCongr_trans, hτ] at this

/-- **Squares act trivially** on a connected orientable space, whose top group is `ℤ`. -/
theorem actsTrivially_trans_self [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y) (σ : Y ≃ₜ Y) :
    ActsTrivially d (σ.trans σ) := by
  intro x
  rw [cohomologyMap_onePointCongr_trans]
  obtain hYe | hYn := isEmpty_or_nonempty Y
  · have huniv : ({∞} : Set (OnePoint Y)) = univ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp
      | coe y => exact isEmptyElim y
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) huniv .rel
      (Smith.fieldCoeff.{0, u} ℤ) d
    exact Subsingleton.elim _ _
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hY
  set f := (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d σ.onePointCongr.continuous
    (punit_equivariant _) (singleton_infty_subset_preimage_onePointCongr σ)).hom
  have hinv : ∀ y, (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d
      σ.symm.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr σ.symm)).hom (f y) = y := fun y => by
    simp only [f]
    rw [← cohomologyMap_onePointCongr_trans]
    rw [σ.symm_trans_self]
    exact actsTrivially_refl d y
  set f' := (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d σ.symm.onePointCongr.continuous
    (punit_equivariant _) (singleton_infty_subset_preimage_onePointCongr σ.symm)).hom
  exact apply_apply_of_leftInverse L f _ hinv x

/-- **Exchanging two open sets is not trivial**: a homeomorphism of a nonempty connected orientable
space that exchanges two disjoint nonempty open sets and fixes every point outside them does not
act trivially. -/
theorem not_actsTrivially [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y) (σ : Y ≃ₜ Y) {P N : Set Y}
    (hP : IsOpen P) (hN : IsOpen N) (hPN : Disjoint P N) (hPne : P.Nonempty) (hNne : N.Nonempty)
    (hσP : ∀ y, σ y ∈ P → y ∈ N) (hσN : ∀ y, σ y ∈ N → y ∈ P)
    (hfix : ∀ y, y ∉ P → y ∉ N → σ y = y) : ¬ActsTrivially d σ := by
  intro h
  obtain ⟨y₀, -⟩ := id hPne
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hY
  have h1 := cohomologyMap_onePointCongr_eq_neg (Smith.fieldCoeff.{0, u} ℤ) hY σ hP hN hPN hPne
    hNne hσP hσN hfix (L.symm 1)
  rw [h] at h1
  have h2 := congrArg L h1
  rw [map_neg, L.apply_symm_apply] at h2
  omega

/-- **Restriction to an invariant open set**: if a homeomorphism `σ` of a connected Hausdorff,
second countable, locally Euclidean space `Y` maps a nonempty open set `A` onto itself, and acts
trivially on the top group of `A`, then it acts trivially on the top group of `Y`. -/
theorem ActsTrivially.of_isOpen [T2Space Y] [SecondCountableTopology Y] [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y) (σ : Y ≃ₜ Y) {A : Set Y} (hA : IsOpen A) (hne : A.Nonempty)
    (σA : A ≃ₜ A) (hσA : ∀ a, (σA a : Y) = σ a) (h : ActsTrivially d σA) : ActsTrivially d σ := by
  have := hY.locallyCompactSpace
  have := hA.locallyCompactSpace
  have hcY := continuous_openCollapse (OnePoint.isOpenEmbedding_coe.comp
    hA.isOpenEmbedding_subtypeVal)
  have hAY : ({∞} : Set (OnePoint Y)) ⊆ openCollapse ((↑) ∘ (Subtype.val : A → Y)) ⁻¹' {∞} := by
    rintro _ rfl
    refine openCollapse_of_notMem ?_
    rintro ⟨a, ha⟩
    exact OnePoint.coe_ne_infty _ ha
  intro x
  obtain ⟨z, rfl⟩ : ∃ z, (cohomologyMap .rel (Smith.fieldCoeff.{0, u} ℤ) d hcY
      (punit_equivariant _) hAY).hom z = x := by
    obtain ⟨w, rfl⟩ := surjective_toInftyMap_of_isOpen (Smith.fieldCoeff.{0, u} ℤ) hY hA hne x
    obtain ⟨v, rfl⟩ := (bijective_cohomologyMap_openCollapse (Smith.fieldCoeff.{0, u} ℤ) d
      hA.isOpenEmbedding_subtypeVal univ (preimage_openCollapse_val A)).2 w
    refine ⟨(toInftyMap _ d univ).hom v, ?_⟩
    rw [toInftyMap, cohomologyMap_restrictMap_apply _ d hcY _ hAY
      (hAY.trans (preimage_mono (singleton_infty_subset_onePointCompl _))), toInftyMap,
      restrictMap_cohomologyMap_apply _ d]
  have hYc : ∀ b, σA.onePointCongr (openCollapse ((↑) ∘ (Subtype.val : A → Y)) b) =
      openCollapse ((↑) ∘ (Subtype.val : A → Y)) (σ.onePointCongr b) := fun b =>
    (openCollapse_comp_eq (OnePoint.coe_injective.comp Subtype.val_injective)
      (OnePoint.coe_injective.comp Subtype.val_injective) σ.onePointCongr.injective σA
      (fun a => congrArg _ (hσA a)) b).symm
  rw [cohomologyMap_cohomologyMap_apply _ d σ.onePointCongr.continuous hcY
    (hcY.comp σ.onePointCongr.continuous) (fun _ => rfl) _ _
    ((singleton_infty_subset_preimage_onePointCongr σ).trans (preimage_mono hAY)) z,
    ← cohomologyMap_cohomologyMap_apply _ d hcY σA.onePointCongr.continuous
    (hcY.comp σ.onePointCongr.continuous) hYc hAY
    (singleton_infty_subset_preimage_onePointCongr σA) _ z, h]

end Composites

section Deck

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
  [LocallyCompactSpace Z] [LocallyCompactSpace Y] {d : ℕ} {π : Y → Z}

/-- `z` is the class of `V = π(C)` that corresponds to the class `Ω` of `Ȟᵈ(Y⁺, ∞)`. -/
def IsLiftGen (Ω : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{0, u} ℤ) d) {C : Set Y}
    (hC : IsOpen C) (hπC : IsOpenEmbedding (C.domRestrict π)) {V : Set Z} (hCV : π '' C = V)
    (z : intCompact d V) : Prop :=
  (toInftyMap _ d C).hom (pullbackEquiv _ d hC hπC hCV z) = Ω

variable {Ω : cohomology PUnit.{1} (OnePoint Y) {∞} (Smith.fieldCoeff.{0, u} ℤ) d}

/-- The classes of nested sets correspond under the extension. -/
theorem IsLiftGen.extendMap_eq {C D : Set Y} {hC : IsOpen C} {hD : IsOpen D}
    {hπC : IsOpenEmbedding (C.domRestrict π)} {hπD : IsOpenEmbedding (D.domRestrict π)}
    {V W : Set Z} {hCV : π '' C = V} {hDW : π '' D = W} {z : intCompact d V} {w : intCompact d W}
    (hz : IsLiftGen Ω hC hπC hCV z) (hw : IsLiftGen Ω hD hπD hDW w) (hDC : D ⊆ C) (hWV : W ⊆ V)
    (hinj : Function.Injective (toInftyMap (Smith.fieldCoeff.{0, u} ℤ) d C).hom) :
    (extendMap _ d hWV).hom w = z := by
  apply (pullbackEquiv _ d hC hπC hCV).injective
  apply hinj
  refine Eq.trans ?_ hz.symm
  rw [← extendMap_pullbackEquiv _ d hD hC hDC hπD hπC hDW hCV hWV, toInftyMap_extendMap_apply]
  exact hw

/-- Deck transformations that act trivially respect the correspondence. -/
theorem IsLiftGen.image {σ : Y ≃ₜ Y} (hσπ : ∀ y, π (σ y) = π y) (hσ : ActsTrivially d σ)
    {C : Set Y} {hC : IsOpen C} {hπC : IsOpenEmbedding (C.domRestrict π)}
    (hπσC : IsOpenEmbedding ((σ '' C).domRestrict π)) {V : Set Z} {hCV : π '' C = V}
    (hσCV : π '' (σ '' C) = V) {z : intCompact d V} (hz : IsLiftGen Ω hC hπC hCV z) :
    IsLiftGen Ω (σ.isOpenMap C hC) hπσC hσCV z := by
  have hAC : ({∞} : Set (OnePoint Y)) ⊆ σ.onePointCongr ⁻¹' onePointCompl (σ '' C) :=
    (singleton_infty_subset_preimage_onePointCongr σ).trans
      (preimage_mono (singleton_infty_subset_onePointCompl _))
  refine Eq.trans ?_ hz
  rw [← hσ ((toInftyMap _ d (σ '' C)).hom _), toInftyMap,
    cohomologyMap_restrictMap_apply _ d _ _ _ hAC, toInftyMap,
    ← restrictMap_cohomologyMap_apply _ d _ (singleton_infty_subset_onePointCompl C)
      (preimage_onePointCongr_onePointCompl_image σ C).ge hAC,
    cohomologyMap_pullbackEquiv_image _ d σ hσπ hC hπC hπσC hCV hσCV]

omit [LocallyCompactSpace Y] in
/-- **Quotients by orientation-preserving deck transformations**: let `Y` be a connected Hausdorff,
second countable, orientable space that is locally Euclidean of dimension `d`, and `π : Y → Z` a
surjective local homeomorphism such that any two points of a fibre are exchanged by a deck
transformation that acts trivially on `Ȟᵈ(Y⁺, ∞; ℤ)`. Then `Z` is orientable. -/
theorem isOrientable_of_deck [SecondCountableTopology Y] [PreconnectedSpace Y]
    (hY : IsLocallyEuclidean d Y) (hYo : IsOrientable ℤ d Y)
    (hπ : ∀ y, ∃ D : Set Y, IsOpen D ∧ y ∈ D ∧ IsOpenEmbedding (D.domRestrict π))
    (hsurj : Function.Surjective π)
    (hdeck : ∀ y y', π y = π y' → ∃ σ : Y ≃ₜ Y, (∀ w, π (σ w) = π w) ∧ σ y = y' ∧
      ActsTrivially d σ) : IsOrientable ℤ d Z := by
  have := hY.locallyCompactSpace
  obtain hYe | hYn := isEmpty_or_nonempty Y
  · refine ⟨fun U hU => 0, ⟨fun U hU => ?_, fun U U' hU hU' h => map_zero _⟩⟩
    obtain ⟨z, -⟩ := hU.nonempty
    obtain ⟨y, -⟩ := hsurj z
    exact hYe.elim y
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hY
  let Ω := L.symm 1
  have hP : ∀ (y : Y) (O : Set Y), IsOpen O → y ∈ O →
      ∃ C, IsOpenCell d C ∧ IsOpenEmbedding (C.domRestrict π) ∧ y ∈ C ∧ C ⊆ O := by
    intro y O hO hy
    obtain ⟨D, hD, hyD, hπD⟩ := hπ y
    obtain ⟨C, hC, hyC, hCDO⟩ := hY.exists_isOpenCell_subset_inter hD hO ⟨hyD, hy⟩
    exact ⟨C, hC, isOpenEmbedding_restrict_of_subset hC.isOpen
      (hCDO.trans inter_subset_left) hπD, hyC, hCDO.trans inter_subset_right⟩
  have hex : ∀ {C : Set Y} (hC : IsOpenCell d C) (hπC : IsOpenEmbedding (C.domRestrict π)),
      ∃ z : intCompact d (π '' C), IsGen z ∧ IsLiftGen Ω hC.isOpen hπC rfl z := by
    intro C hC hπC
    let e := (pullbackEquiv (Smith.fieldCoeff.{0, u} ℤ) d hC.isOpen hπC rfl).trans
      (LinearEquiv.ofBijective _ (hYo.bijective_toInftyMap hY hC))
    exact ⟨e.symm Ω, (isGen_symm_one L).map e.symm, e.apply_symm_apply Ω⟩
  have hZ : IsLocallyEuclidean d Z := fun z => by
    obtain ⟨y, rfl⟩ := hsurj z
    obtain ⟨C, hC, hπC, hyC, -⟩ := hP y univ isOpen_univ (mem_univ _)
    exact ⟨π '' C, hC.image_of_isOpenEmbedding_restrict hπC, mem_image_of_mem _ hyC⟩
  choose s hs using hsurj
  choose C hC hπC hsC _ using fun z => hP (s z) univ isOpen_univ (mem_univ _)
  choose g hg hgΩ using fun z => hex (hC z) (hπC z)
  refine isOrientable_of_isSheetSection hZ (U := fun z => π '' C z)
    (fun z => (hC z).image_of_isOpenEmbedding_restrict (hπC z))
    (fun z => ⟨s z, hsC z, hs z⟩) hg (m := 0) fun x _ => ?_
  have h0 : ∀ y ∈ π '' C x, relSign ((hC x).image_of_isOpenEmbedding_restrict (hπC x))
      ((hC y).image_of_isOpenEmbedding_restrict (hπC y)) (g x) (g y) y = 0 := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨σ, hσπ, hσc, hσ⟩ := hdeck c (s (π c)) (hs _).symm
    obtain ⟨D, hD, hπD, hcD, hDC⟩ := hP c (C x ∩ σ ⁻¹' C (π c))
      ((hC x).isOpen.inter ((hC _).isOpen.preimage σ.continuous))
      ⟨hc, by rw [mem_preimage, hσc]; exact hsC _⟩
    have hσDC : σ '' D ⊆ C (π c) := image_subset_iff.2 (hDC.trans inter_subset_right)
    have hπσD : IsOpenEmbedding ((σ '' D).domRestrict π) :=
      isOpenEmbedding_restrict_of_subset (σ.isOpenMap D hD.isOpen) hσDC (hπC _)
    have hσD : π '' (σ '' D) = π '' D := by
      rw [image_image]
      simp only [hσπ]
    obtain ⟨w, hw, hwΩ⟩ := hex hD hπD
    have h1 := (hgΩ x).extendMap_eq hwΩ (hDC.trans inter_subset_left)
      (image_mono (hDC.trans inter_subset_left)) (hYo.injective_toInftyMap hY (hC x))
    have hsub : π '' D ⊆ π '' C (π c) := hσD ▸ image_mono hσDC
    have h2 := (hgΩ (π c)).extendMap_eq (hwΩ.image hσπ hσ hπσD hσD) hσDC hsub
      (hYo.injective_toInftyMap hY (hC _))
    have hπDc := hD.image_of_isOpenEmbedding_restrict hπD
    rw [relSign_eq hZ hπDc (image_mono (hDC.trans inter_subset_left)) hsub
      (mem_image_of_mem _ hcD), (LinearEquiv.symm_apply_eq _).2 h1.symm,
      (LinearEquiv.symm_apply_eq _).2 h2.symm, genSign_self]
  have hx : x ∈ π '' C x := ⟨s x, hsC x, hs x⟩
  filter_upwards [((hC x).image_of_isOpenEmbedding_restrict (hπC x)).isOpen.mem_nhds hx] with y hy
  rw [h0 y hy, h0 x hx]
  rfl

end Deck

end TopComb.Cech
