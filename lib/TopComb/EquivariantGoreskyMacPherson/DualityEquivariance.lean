module

public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.EquivariantGoreskyMacPherson.PairMaps
public import TopComb.Index.OrientationCalculus

/-!
# Linear automorphisms and duality

Let `V` be a real vector space of dimension `n`, `U ⊆ V` an open subset and `p + q = n`. For an
orientation `o` of `V`, the duality map
`openDuality o : Ȟᵖ(V⁺, V⁺ ∖ U; F) → H_q(U; F)` is bijective
(`TopComb.EquivariantGM.bijective_openDuality`). It is compatible with inclusions
(`TopComb.EquivariantGM.openDuality_restrict`), and with linear automorphisms `g` of `V` up to the
sign of the determinant: for `g(U) = U'` one has
`openDuality o x = sign(det g) • g_* (openDuality o (g^* x))`
(`TopComb.EquivariantGM.openDuality_linear`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti
open scoped OnePoint

namespace TopComb.EquivariantGM

open Cech AlexanderDuality

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Compact

variable {Y Z Z' : TopCat.{0}} [CompactSpace Z] [T2Space Z] [CompactSpace Z'] [T2Space Z']
  (F : ModuleCat.{0} ℤ) (q : ℕ) {j : Y ⟶ Z} (φ : Z ⟶ Z') {j' : Y ⟶ Z'} (hφ : j ≫ φ = j')
  (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') {C : Set Z} {C' : Set Z'}
  (hC : (range j)ᶜ = C) (hC' : (range j')ᶜ = C')

include hφ in
/-- The comparison of relative Čech cohomology with the cohomology with compact supports is
compatible with maps of the compact space: for `φ : (Z, C) → (Z', C')` with `φ ∘ j = j'`. -/
theorem toCompactSupport_pairPull (h : MapsTo φ C C') (x : cohomology PUnit.{1} Z' C' F q) :
    toCompactSupport F q hj' hC' x = toCompactSupport F q hj hC (pairPull F q φ.hom h x) := by
  subst hφ
  obtain ⟨N, ⟨hNc, hN⟩, z, rfl⟩ := (tautSystem_id C').exists_restrictMap_eq F q x
  have hCN := subset_of_mem_nhdsSet hN
  have hK := mapsTo_complNbhd hj' hC' hN
  set K := complNbhd hj' hC' hN
  have hN₁ : MapsTo φ (φ ⁻¹' N) N := fun _ h => h
  have hCN' : C ⊆ φ ⁻¹' N := fun _ hc => hCN (h hc)
  have e₁ : pairPull F q φ.hom h (restrictMap F q hCN z) =
      restrictMap F q hCN' (pairPull F q φ.hom hN₁ z) := by
    have h₁ : MapsTo φ C N := fun _ hc => hCN (h hc)
    refine (congrArg _ (restrictMap_eq_pairPull hCN z)).trans (Eq.trans ?_
      (restrictMap_eq_pairPull hCN' _).symm)
    exact (pairPull_pairPull (k := φ.hom) (fun _ => rfl) _ _ h₁ z).trans
      (pairPull_pairPull (k := φ.hom) (fun _ => rfl) _ _ h₁ z).symm
  refine (toCompactSupport_restrictMap F q hj' hC' hCN K hK z).trans (Eq.trans ?_
    (congrArg (toCompactSupport F q hj hC) e₁).symm)
  refine Eq.trans ?_ (toCompactSupport_restrictMap F q hj hC hCN' K hK _).symm
  refine (compactLeg_apply F q (j ≫ φ) N K hK z).trans (Eq.trans ?_
    (compactLeg_apply F q j (φ ⁻¹' N) K hK _).symm)
  have e₂ : pullbackPair F q (j ≫ φ) N z = pullbackPair F q j (φ ⁻¹' N) (pairPull F q φ.hom hN₁ z)
    := (pairPull_pairPull (f := j.hom) (g := φ.hom) (k := (j ≫ φ).hom) (A := j ⁻¹' (φ ⁻¹' N))
      (B := φ ⁻¹' N) (C := N) (fun _ => rfl) (fun _ h => h) (fun _ h => h) (fun _ h => h) z).symm
  exact congrArg (fun y => TopCat.compactSupportCohomologyι q K
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 Y) hK) q
      (cechPair F q Y (j ⁻¹' (φ ⁻¹' N)) y))) e₂

end Compact

section Linear

/-- The complement of an open subset of `V` in the one-point compactification. -/
def outside {V : Type} (U : Set V) : Set (OnePoint V) :=
  (range fun v : U => ((v : V) : OnePoint V))ᶜ

theorem outside_anti {V : Type} {U U' : Set V} (h : U ⊆ U') : outside U' ⊆ outside U := by
  rintro z hz ⟨v, rfl⟩
  exact hz ⟨⟨v, h v.2⟩, rfl⟩

@[simp]
theorem coe_mem_outside {V : Type} {U : Set V} {v : V} : (v : OnePoint V) ∈ outside U ↔ v ∉ U := by
  refine ⟨fun h hv => h ⟨⟨v, hv⟩, rfl⟩, ?_⟩
  rintro h ⟨w, hw⟩
  exact h (OnePoint.coe_injective hw ▸ w.2)

@[simp]
theorem infty_mem_outside {V : Type} {U : Set V} : ∞ ∈ outside U := by
  rintro ⟨w, hw⟩
  exact OnePoint.coe_ne_infty _ hw

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation V V n) (hn : finrank ℝ V = n) (F : ModuleCat.{0} ℤ) (p q : ℕ)

/-- The embedding of an open subset of `V` in the one-point compactification. -/
def openInclusion (U : Opens V) : TopCat.of U ⟶ TopCat.of (OnePoint V) :=
  TopCat.ofHom ⟨fun v => ((v : V) : OnePoint V), by fun_prop⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem isOpenEmbedding_openInclusion (U : Opens V) : IsOpenEmbedding (openInclusion U) :=
  OnePoint.isOpenEmbedding_coe.comp U.isOpenEmbedding'

/-- **The duality map of an open subset** `U` of an oriented vector space `V` of dimension
`n = p + q`: the map `Ȟᵖ(V⁺, V⁺ ∖ U; F) → H_q(U; F)`. -/
def openDuality (h : p + q = n) (U : Opens V) :
    cohomology PUnit.{1} (OnePoint V) (outside (U : Set V)) F p ⟶
      singularHomology F q (TopCat.of U) :=
  duality (o.comap U.isOpenEmbedding') hn F (isOpenEmbedding_openInclusion U) rfl p q h

theorem bijective_openDuality (h : p + q = n) (U : Opens V) :
    Function.Bijective (openDuality o hn F p q h U) :=
  bijective_duality _ _ _ _ _ _ _ _

variable {p q}

omit [FiniteDimensional ℝ V] in
theorem isOpenEmbedding_restrictLinear (g : V ≃L[ℝ] V) {U U' : Opens V}
    (hU : ∀ v, v ∈ U ↔ g v ∈ U') :
    IsOpenEmbedding fun v : U => (⟨g v, (hU v).1 v.2⟩ : U') := by
  refine IsOpenEmbedding.of_comp _ U'.isOpenEmbedding' ?_
  exact g.toHomeomorph.isOpenEmbedding.comp U.isOpenEmbedding'

/-- The restriction of a linear automorphism `g` to open subsets `U`, `U' = g(U)`. -/
def restrictLinear (g : V ≃L[ℝ] V) {U U' : Opens V} (hU : ∀ v, v ∈ U ↔ g v ∈ U') : C(U, U') :=
  ⟨fun v => ⟨g v, (hU v).1 v.2⟩, (isOpenEmbedding_restrictLinear g hU).continuous⟩

/-- The extension of a linear automorphism to the one-point compactification. -/
def onePointLinear (g : V ≃L[ℝ] V) : C(OnePoint V, OnePoint V) :=
  ⟨g.toHomeomorph.onePointCongr, g.toHomeomorph.onePointCongr.continuous⟩

omit [FiniteDimensional ℝ V] in
theorem mapsTo_onePointLinear (g : V ≃L[ℝ] V) {U U' : Opens V} (hU : ∀ v, v ∈ U ↔ g v ∈ U') :
    MapsTo (onePointLinear g) (outside (U : Set V)) (outside (U' : Set V)) := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact infty_mem_outside
  | coe v => exact coe_mem_outside.2 fun h => coe_mem_outside.1 hz ((hU v).2 h)

theorem comap_restrictLinear (g : V ≃L[ℝ] V) {U U' : Opens V} (hU : ∀ v, v ∈ U ↔ g v ∈ U') :
    (o.comap U'.isOpenEmbedding').comap (isOpenEmbedding_restrictLinear g hU) =
      (o.comap g.toHomeomorph.isOpenEmbedding).comap U.isOpenEmbedding' := by
  rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
  rfl

/-- **Duality and linear automorphisms**: for a linear automorphism `g` of `V` with `g(U) = U'` the
duality maps satisfy `D_{U'}(x) = sign(det g) • g_* (D_U (g^* x))`. -/
theorem openDuality_linear (h : p + q = n) (g : V ≃L[ℝ] V) {U U' : Opens V}
    (hU : ∀ v, v ∈ U ↔ g v ∈ U')
    (x : cohomology PUnit.{1} (OnePoint V) (outside (U' : Set V)) F p) :
    openDuality o hn F p q h U' x = (SignType.sign (g : V →L[ℝ] V).det : ℤ) •
      singularHomologyMap F q (TopCat.ofHom (restrictLinear g hU))
        (openDuality o hn F p q h U
          (pairPull F p (onePointLinear g) (mapsTo_onePointLinear g hU) x)) := by
  have hi := isOpenEmbedding_restrictLinear g hU
  let i : C(U, U') := restrictLinear g hU
  let φ : TopCat.of (OnePoint V) ⟶ TopCat.of (OnePoint V) := TopCat.ofHom (onePointLinear g)
  have hφ : openInclusion U ≫ φ = TopCat.ofHom i ≫ openInclusion U' := rfl
  have hij : IsOpenEmbedding (TopCat.ofHom i ≫ openInclusion U') :=
    (isOpenEmbedding_openInclusion U').comp hi
  have hsurj : range (TopCat.ofHom i ≫ openInclusion U') = range (openInclusion U') := by
    refine (range_comp_subset_range i (openInclusion U')).antisymm ?_
    rintro _ ⟨v, rfl⟩
    have hv : g.symm v ∈ U := (hU _).2 (by simp)
    refine ⟨⟨g.symm v, hv⟩, ?_⟩
    change ((g (g.symm v) : V) : OnePoint V) = ((v : V) : OnePoint V)
    rw [g.apply_symm_apply]
  have hD : (range (TopCat.ofHom i ≫ openInclusion U'))ᶜ = outside (U' : Set V) := by
    rw [hsurj]
    rfl
  have h₁ := apply_apply_of_comp_eq (duality_naturality (o.comap U'.isOpenEmbedding') hn F
    (isOpenEmbedding_openInclusion U') rfl p q (i := i) hi hij hD subset_rfl h) x
  have h₂ : restrictMap F p (subset_refl (outside (U' : Set V))) x = x :=
    (restrictMap_eq_pairPull subset_rfl x).trans (pairPull_id (fun _ => rfl) _ x)
  refine ((congrArg (openDuality o hn F p q h U') h₂).symm.trans h₁).trans ?_
  -- the duality map for the embedding `g|U` of `U`
  have h₃ : ∀ o' : HomologicalOrientation U V n,
      duality o' hn F hij hD p q h x = duality o' hn F (isOpenEmbedding_openInclusion U) rfl p q h
        (pairPull F p (onePointLinear g) (mapsTo_onePointLinear g hU) x) := fun o' =>
    (apply_eq_of_eq_comp rfl x).symm.trans ((congrArg (o'.dualityMap hn F p q h)
      (toCompactSupport_pairPull F p φ hφ (isOpenEmbedding_openInclusion U) hij rfl hD
        (mapsTo_onePointLinear g hU) x)).trans (apply_eq_of_eq_comp rfl _))
  rw [h₃]
  have hdet : (g : V →L[ℝ] V).det ≠ 0 := by
    change LinearMap.det (g.toLinearEquiv : V →ₗ[ℝ] V) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  change singularHomologyMap F q (TopCat.ofHom i) (duality ((o.comap U'.isOpenEmbedding').comap
    (isOpenEmbedding_restrictLinear g hU)) hn F _ _ p q h _) = _
  rw [comap_restrictLinear o g hU]
  rcases hdet.lt_or_gt with hneg | hpos
  · rw [OrientationCalculus.comap_continuousLinearEquiv_of_det_neg o hn g hneg, sign_neg hneg,
      HomologicalOrientation.comap_neg]
    have h₄ : duality (-(o.comap U.isOpenEmbedding')) hn F (isOpenEmbedding_openInclusion U) rfl p q
        h = -openDuality o hn F p q h U := by
      rw [duality, HomologicalOrientation.dualityMap_neg, Preadditive.comp_neg]
      rfl
    rw [h₄]
    refine (map_neg (singularHomologyMap F q (TopCat.ofHom i)).hom _).trans ?_
    exact (by simp : ∀ y : singularHomology F q (TopCat.of U'), -y = ((-1 : SignType) : ℤ) • y) _
  · rw [OrientationCalculus.comap_continuousLinearEquiv_of_det_pos o hn g hpos, sign_pos hpos]
    exact (by simp : ∀ y : singularHomology F q (TopCat.of U'), y = ((1 : SignType) : ℤ) • y) _

/-- The inclusion of an open subset in a larger one. -/
def openIncl {U U' : Opens V} (hU : U ≤ U') : C(U, U') :=
  ⟨fun v => ⟨v, hU v.2⟩, by fun_prop⟩

/-- The duality maps are compatible with inclusions of open subsets. -/
theorem openDuality_restrict (h : p + q = n) {U U' : Opens V} (hU : U ≤ U')
    (x : cohomology PUnit.{1} (OnePoint V) (outside (U : Set V)) F p) :
    openDuality o hn F p q h U'
        (pairPull F p (ContinuousMap.id _) (A := outside (U' : Set V)) (outside_anti hU) x) =
      singularHomologyMap F q (TopCat.ofHom (openIncl hU))
        (openDuality o hn F p q h U x) := by
  have hi : IsOpenEmbedding (openIncl hU) :=
    IsOpenEmbedding.of_comp _ U'.isOpenEmbedding' U.isOpenEmbedding'
  have h₁ := apply_apply_of_comp_eq (duality_naturality (o.comap U'.isOpenEmbedding') hn F
    (isOpenEmbedding_openInclusion U') rfl p q (i := openIncl hU) hi
    (isOpenEmbedding_openInclusion U) (D := outside (U : Set V)) rfl (outside_anti hU) h) x
  have h₂ : (o.comap U'.isOpenEmbedding').comap hi = o.comap U.isOpenEmbedding' := by
    rw [HomologicalOrientation.comap_comap]
    rfl
  rw [h₂] at h₁
  exact (congrArg _ (restrictMap_eq_pairPull _ x).symm).trans h₁

end Linear

end TopComb.EquivariantGM
