module

public import TopComb.Cech.InfiniteSphere
public import TopComb.Cohomology.AlexanderDuality.Spheres
public import TopComb.TransformationGroups.KnotSpaceCircle
public import TopComb.TransformationGroups.KnotSpaceCollar
public import TauCeti.Geometry.Manifold.Topology

/-!
# Codimension two submanifolds of the boundary of a contractible manifold

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B` and `A ⊆ B` a closed subset
that is an oriented `k`-manifold, possibly wild. For `k ≥ 1`, by Alexander duality
`H¹(B - A; ℤ)` is the group of locally constant functions `A → ℤ`, a map `γ : B - A → S¹` having
at `a ∈ A` the value of `γ` on the meridian of `A` at `a`. This is the computation of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 284.

* `TopComb.BoundaryCollar.subsingleton_cohomology_boundary`: `Ȟ^p(B; ℤ) = 0` for `0 < p < k + 2`.
* `TopComb.BoundaryCollar.pathConnectedSpace_compl`: `B - A` is path connected.
* `TopComb.BoundaryCollar.homotopic_iff_meridian`: maps `B - A → S¹` are homotopic exactly when
  they have the same values on the meridians.
* `TopComb.BoundaryCollar.exists_meridian_values`: every locally constant function `A → ℤ`
  occurs.

A manifold with boundary is given by a collar `c : BoundaryCollar B X`, the boundary `B` and the
complement of `c.bottom(B)` in `X` being manifolds.
-/

@[expose] public section

noncomputable section

open Set Function Topology TauCeti CategoryTheory Module

namespace TopComb

open Cech AlexanderDuality

/-! ### Functions on the zeroth homology group -/

section Zeroth

variable {Y : Type} [TopologicalSpace Y]

/-- **The homomorphism `H₀(Y; ℤ) → ℤ`** with the value `w(y)` on the class of `y`, for a function
`w` that is constant along paths. -/
def zerothHom (w : Y → ℤ) (hw : ∀ ⦃x y : Y⦄, Path x y → w x = w y) :
    singularHomology intModule 0 (TopCat.of Y) →+ ℤ :=
  (singularHomology₀Desc (X := TopCat.of Y) intModule (Y := intModule)
    (fun y => ModuleCat.ofHom (w y • LinearMap.id)) fun _ _ γ => by rw [hw γ]).hom.toAddMonoidHom

theorem zerothHom_pointClass (w : Y → ℤ) (hw : ∀ ⦃x y : Y⦄, Path x y → w x = w y) (y : Y) :
    zerothHom w hw (pointClass y) = w y :=
  (ConcreteCategory.congr_hom (singularHomology₀Section_singularHomology₀Desc
    (X := TopCat.of Y) intModule (Y := intModule)
    (fun y => ModuleCat.ofHom (w y • LinearMap.id)) (fun _ _ γ => by rw [hw γ]) y) (1 : ℤ)).trans
      (mul_one (w y))

/-- Homomorphisms on `H₀(Y; ℤ)` agreeing on the classes of points are equal. -/
theorem zeroth_addHom_ext {f g : singularHomology intModule 0 (TopCat.of Y) →+ ℤ}
    (h : ∀ y : Y, f (pointClass y) = g (pointClass y)) : f = g := by
  let l (f : singularHomology intModule 0 (TopCat.of Y) →+ ℤ) :
      singularHomology intModule 0 (TopCat.of Y) →ₗ[ℤ] intModule :=
    { f with map_smul' := fun m z =>
        (congrArg f (int_smul_eq_zsmul _ m z)).trans (map_zsmul f m z) }
  have h₁ : (ModuleCat.ofHom (l f) : singularHomology intModule 0 (TopCat.of Y) ⟶
      intModule) = ModuleCat.ofHom (l g) :=
    singularHomology₀_hom_ext (X := TopCat.of Y) (R := intModule) fun y => by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact h y
  ext z
  exact ConcreteCategory.congr_hom h₁ z

/-- **A space with `H₀(Y; ℤ) ≅ ℤ` is path connected.** -/
theorem pathConnectedSpace_of_zeroth {P : Type} [TopologicalSpace P] [PathConnectedSpace P]
    (f : singularHomology intModule 0 (TopCat.of Y) →+
      singularHomology intModule 0 (TopCat.of P)) (hf : Bijective f) :
    PathConnectedSpace Y := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨g, hg⟩ := hf.2 (pointClass p)
  have hgen (z : singularHomology intModule 0 (TopCat.of Y)) : ∃ m : ℤ, z = m • g := by
    obtain ⟨m, hm⟩ := exists_eq_zsmul_pointClass p (f z)
    exact ⟨m, hf.1 (by rw [hm, map_zsmul, hg])⟩
  refine ⟨?_, fun x y => ?_⟩
  · by_contra h
    have := not_nonempty_iff.1 h
    have h₀ : Subsingleton (singularHomology intModule 0 (TopCat.of Y)) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_singularHomologyFunctor_zero_of_isEmpty intModule (TopCat.of Y))
    have h₁ : (1 : ℤ) • pointClass p = 0 := by
      rw [one_smul, ← hg, Subsingleton.elim g 0, map_zero]
    exact one_ne_zero (eq_zero_of_zsmul_pointClass_eq_zero p h₁)
  · by_contra h
    let w : Y → ℤ := fun z => if Joined x z then 1 else 0
    have hw : ∀ ⦃z z' : Y⦄, Path z z' → w z = w z' := fun z z' γ => by
      have : Joined x z ↔ Joined x z' :=
        ⟨fun h => h.trans ⟨γ⟩, fun h => h.trans (Joined.symm ⟨γ⟩)⟩
      simp only [w, this]
    obtain ⟨a, ha⟩ := hgen (pointClass x)
    obtain ⟨b, hb⟩ := hgen (pointClass y)
    have h₁ := zerothHom_pointClass w hw x
    have h₂ := zerothHom_pointClass w hw y
    rw [ha, map_zsmul, smul_eq_mul] at h₁
    rw [hb, map_zsmul, smul_eq_mul] at h₂
    have hx : w x = 1 := ite_eq_left (Joined.refl x)
    have hy : w y = 0 := ite_eq_right h
    rw [hx] at h₁
    rw [hy] at h₂
    have hb0 : b = 0 := (mul_eq_zero.1 h₂).resolve_right fun h₃ => by
      rw [h₃, mul_zero] at h₁
      exact zero_ne_one h₁
    have h₃ : (1 : ℤ) • pointClass y = 0 := by rw [one_smul, hb, hb0, zero_smul]
    exact one_ne_zero (eq_zero_of_zsmul_pointClass_eq_zero y h₃)

end Zeroth

/-- **Čech cohomology of a contractible compact space** vanishes in positive degrees. -/
theorem subsingleton_cohomology_of_contractible (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ContractibleSpace X] {p : ℕ} (hp : p ≠ 0) :
    Subsingleton (cohomology PUnit.{1} X ∅ intModule p) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{1}
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  exact ModuleCat.subsingleton_of_isZero ((isZero_cohomology_point intModule p).of_iso
    (cohomologyIsoOfHomotopyEquiv .rel intModule (p + 1) e).symm)

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-- The interior `X - B` is contractible. -/
theorem contractibleSpace_interior [ContractibleSpace X] :
    ContractibleSpace ↥(range c.bottom)ᶜ := by
  rw [← image_univ]
  exact c.contractibleSpace_compl univ

theorem isClosed_range_bottom : IsClosed (range c.bottom) := by
  have h : range c.bottom = c.toFun '' {p | (p.2 : ℝ) ≤ 0} := by
    ext x
    refine ⟨fun ⟨b, hb⟩ => ⟨(b, ⟨0, le_rfl, zero_le_two⟩), le_refl (0 : ℝ), hb⟩,
      fun ⟨⟨b, t⟩, ht, hx⟩ => ⟨b, ?_⟩⟩
    rw [← hx, bottom_eq]
    exact congrArg c.toFun (Prod.ext rfl (Subtype.ext (le_antisymm t.2.1 ht)))
  rw [h]
  exact c.isClosedEmbedding.isClosedMap _
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- The boundary, as a subspace of `X`. -/
def bottomHomeomorph : B ≃ₜ ↥(range c.bottom) :=
  Topology.IsEmbedding.toHomeomorph (f := c.bottom) (c.isClosedEmbedding.isEmbedding.comp
    (isEmbedding_prodMkLeft (⟨0, le_rfl, zero_le_two⟩ : Icc (0 : ℝ) 2)))

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]

/-- **Duality in the interior**: `Ȟ^p(X, B; ℤ) ≅ H_q(X - B; ℤ)`, `p + q = k + 3`. -/
theorem exists_interior_duality (p q : ℕ) (h : p + q = k + 3) :
    ∃ f : cohomology PUnit.{1} X (range c.bottom) intModule p →+
      singularHomology intModule q (TopCat.of ↥(range c.bottom)ᶜ), Bijective f := by
  have := c.contractibleSpace_interior
  let E := EuclideanSpace ℝ (Fin (k + 3))
  let x : ↥(range c.bottom)ᶜ := Classical.arbitrary _
  have hE : finrank ℝ E = k + 3 := finrank_euclideanSpace_fin
  obtain ⟨z⟩ : Nonempty (LocalOrientation ↥(range c.bottom)ᶜ x (k + 3)) :=
    exists_localOrientation_of_chart (E := E) x hE
  let o := HomologicalOrientation.ofSimplyConnectedSpace (E := E) x z
  have hC : (range (Subtype.val : ↥(range c.bottom)ᶜ → X))ᶜ = range c.bottom := by
    rw [Subtype.range_coe, compl_compl]
  exact ⟨(duality o hE intModule (Z := TopCat.of X)
    (j := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    c.isClosed_range_bottom.isOpen_compl.isOpenEmbedding_subtypeVal (C := range c.bottom)
      hC p q h).hom.toAddMonoidHom, bijective_duality o hE intModule _ _ p q h⟩

omit [ContractibleSpace X] in
/-- The cohomology of `B` and of its image in `X`. -/
theorem exists_boundary_iso [T2Space B] [CompactSpace B] (p : ℕ) :
    ∃ f : cohomology PUnit.{1} B ∅ intModule p →+
      cohomology PUnit.{1} ↥(range c.bottom) ∅ intModule p, Bijective f :=
  let e := (cohomologyIsoOfHomotopyEquiv .rel intModule p
    c.bottomHomeomorph.toHomotopyEquiv).symm.toLinearEquiv
  ⟨e.toLinearMap.toAddMonoidHom, e.bijective⟩

include c in
/-- **The boundary is a homology sphere**, part one: `Ȟ^p(B; ℤ) = 0` for `0 < p < k + 2`. -/
theorem subsingleton_cohomology_boundary [T2Space B] [CompactSpace B] {p : ℕ} (hp : p ≠ 0)
    (hpk : p < k + 2) : Subsingleton (cohomology PUnit.{1} B ∅ intModule p) := by
  obtain ⟨f, hf⟩ := c.exists_boundary_iso p
  have := c.contractibleSpace_interior
  obtain ⟨g, hg⟩ := c.exists_interior_duality (k := k) (p + 1) (k + 2 - p) (by lia)
  have h₀ := subsingleton_cohomology_of_contractible X hp
  have h₁ : Subsingleton (singularHomology intModule (k + 2 - p)
      (TopCat.of ↥(range c.bottom)ᶜ)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_contractibleSpace intModule _ (by lia))
  have h₂ := hg.1.subsingleton
  have h₃ : Subsingleton (cohomology PUnit.{1} ↥(range c.bottom) ∅ intModule p) :=
    ⟨fun x y => by
      rw [← sub_eq_zero]
      obtain ⟨z, hz⟩ := (exact_closedPair₂ _ intModule p c.isClosed_range_bottom (x - y)).1
        (Subsingleton.elim _ _)
      rw [← hz, Subsingleton.elim z 0, map_zero]⟩
  exact hf.1.subsingleton

include c in
/-- **The boundary is a homology sphere**, part two: `Ȟ^{k+2}(B; ℤ) ≅ H₀(X - B; ℤ)`. -/
theorem exists_top_iso [T2Space B] [CompactSpace B] :
    ∃ f : cohomology PUnit.{1} B ∅ intModule (k + 2) →+
      singularHomology intModule 0 (TopCat.of ↥(range c.bottom)ᶜ), Bijective f := by
  obtain ⟨f, hf⟩ := c.exists_boundary_iso (k + 2)
  obtain ⟨g, hg⟩ := c.exists_interior_duality (k := k) (k + 3) 0 rfl
  have h₀ := subsingleton_cohomology_of_contractible X (p := k + 2) (by lia)
  have h₁ := subsingleton_cohomology_of_contractible X (p := k + 3) (by lia)
  let δ := closedConnecting (range c.bottom) intModule (k + 2) c.isClosed_range_bottom
  have hδ : Bijective δ.hom.toAddMonoidHom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨z, hz⟩ := (exact_closedPair₂ _ intModule (k + 2) c.isClosed_range_bottom x).1 hx
      rw [← hz, Subsingleton.elim z 0, map_zero]
    · exact (exact_closedPair₃ _ intModule (k + 2) c.isClosed_range_bottom y).1
        (Subsingleton.elim _ _)
  exact ⟨(g.comp δ.hom.toAddMonoidHom).comp f, (hg.comp hδ).comp hf⟩

variable [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)

include c in
/-- **The complement `B - A` is path connected**: `H₀(B - A; ℤ) ≅ Ȟ^{k+2}(B, A; ℤ) ≅
Ȟ^{k+2}(B; ℤ) ≅ Ȟ^{k+3}(X, B; ℤ) ≅ H₀(X - B; ℤ) ≅ ℤ`, the dimension of `A` being `k`. -/
theorem pathConnectedSpace_compl (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2)))
      (k + 2)) (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) :
    PathConnectedSpace (complOpens hA) := by
  have := c.contractibleSpace_interior
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨f, hf⟩ := c.exists_top_iso (k := k)
  have hB : finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 2 := finrank_euclideanSpace_fin
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  let g := complDuality oB hB intModule hA (k + 2) 0 rfl
  have hg : Bijective g := bijective_complDuality oB hB intModule hA (k + 2) 0 rfl
  have h (p : ℕ) (hp : k < p) : Subsingleton (cohomology PUnit.{1} A ∅ intModule p) :=
    subsingleton_cohomology_of_lt oA hk intModule (Z := TopCat.of A) (j := 𝟙 _)
      IsOpenEmbedding.id (by simp) p hp
  have h₁ := h (k + 1) (by lia)
  have h₂ := h (k + 2) (by lia)
  let r := cohomologyMapOfSubset PUnit.{1} .rel (empty_subset A) intModule (k + 2)
  have hr : Bijective r := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨z, hz⟩ := (exact_closedPair₃ A intModule (k + 1) hA x).1 hx
      rw [← hz, Subsingleton.elim z 0, map_zero]
    · exact (exact_closedPair₁ A intModule (k + 2) hA y).1 (Subsingleton.elim _ _)
  let e : singularHomology intModule 0 (TopCat.of (complOpens hA)) ≃+
      cohomology PUnit.{1} B A intModule (k + 2) :=
    (AddEquiv.ofBijective g.hom.toAddMonoidHom hg).symm
  exact pathConnectedSpace_of_zeroth ((f.comp r.hom.toAddMonoidHom).comp e.toAddMonoidHom)
    ((hf.comp hr).comp e.bijective)

/-- The meridian of `A` at `a`, a class of `H₁(B - A; ℤ)`. -/
abbrev knotMeridian (a : A) : singularHomology intModule 1 (TopCat.of (complOpens hA)) :=
  have := isCompact_iff_compactSpace.1 hA.isCompact
  meridian oB finrank_euclideanSpace_fin hA oA finrank_euclideanSpace_fin rfl a

include c in
/-- **The meridians**: `H₀(A; ℤ) ≅ Ȟᵏ(A; ℤ) ≅ H₁(B - A; ℤ)`, the class of `a` going to the
meridian at `a`, for `k ≥ 1`. -/
theorem exists_meridian_iso (hk₀ : k ≠ 0) :
    ∃ f : singularHomology intModule 0 (TopCat.of A) →+
      singularHomology intModule 1 (TopCat.of (complOpens hA)), Bijective f ∧
        ∀ a, f (pointClass a) = knotMeridian oB hA oA a := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hB : finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 2 := finrank_euclideanSpace_fin
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have h₁ := bijective_alexanderDuality oB hB intModule hA k 1 rfl
    (c.subsingleton_cohomology_boundary (k := k) hk₀ (by lia))
    (c.subsingleton_cohomology_boundary (k := k) (Nat.succ_ne_zero k) (by lia))
  let e := (LinearEquiv.ofBijective (topDuality oA hk).hom (bijective_topDuality oA hk)).symm
  exact ⟨(alexanderDuality oB hB intModule hA k 1 rfl).hom.toAddMonoidHom.comp
    e.toLinearMap.toAddMonoidHom, h₁.comp e.bijective, fun a => rfl⟩

include c in
/-- **The meridians generate `H₁(B - A; ℤ)`**, for `k ≥ 0`: the homomorphism
`H₀(A; ℤ) → H₁(B - A; ℤ)` carrying the class of `a` to the meridian at `a` is surjective. -/
theorem exists_meridian_surjective :
    ∃ f : singularHomology intModule 0 (TopCat.of A) →+
      singularHomology intModule 1 (TopCat.of (complOpens hA)), Surjective f ∧
        ∀ a, f (pointClass a) = knotMeridian oB hA oA a := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hB : finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 2 := finrank_euclideanSpace_fin
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have h₁ := surjective_alexanderDuality oB hB intModule hA k 1 rfl
    (c.subsingleton_cohomology_boundary (k := k) (Nat.succ_ne_zero k) (by lia))
  let e := (LinearEquiv.ofBijective (topDuality oA hk).hom (bijective_topDuality oA hk)).symm
  exact ⟨(alexanderDuality oB hB intModule hA k 1 rfl).hom.toAddMonoidHom.comp
    e.toLinearMap.toAddMonoidHom, h₁.comp e.surjective, fun a => rfl⟩

include c in
/-- **Maps `B - A → S¹` are classified by their values on the meridians.** -/
theorem homotopic_iff_meridian {γ δ : C(complOpens hA, Circle)} :
    γ.Homotopic δ ↔ ∀ a, circlePairing γ (knotMeridian oB hA oA a) =
      circlePairing δ (knotMeridian oB hA oA a) := by
  have := c.pathConnectedSpace_compl hA oB oA
  have : LocallyPathConnectedSpace (complOpens hA) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 2))) _
  rw [← circlePairing_eq_iff_homotopic]
  refine ⟨fun h a => by rw [h], fun h => ?_⟩
  obtain ⟨f, hf, hfa⟩ := c.exists_meridian_surjective oB hA oA
  have h₁ : (circlePairing γ).comp f = (circlePairing δ).comp f :=
    zeroth_addHom_ext fun a => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hfa, h]
  exact (AddMonoidHom.cancel_right hf).1 h₁

include c in
/-- **Every locally constant function on `A` is the function of values on the meridians** of a map
`B - A → S¹`. -/
theorem exists_meridian_values (hk₀ : k ≠ 0) (w : LocallyConstant A ℤ) :
    ∃ γ : C(complOpens hA, Circle), ∀ a, circlePairing γ (knotMeridian oB hA oA a) = w a := by
  have := c.pathConnectedSpace_compl hA oB oA
  have : LocallyPathConnectedSpace (complOpens hA) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 2))) _
  have : SemilocallySimplyConnectedSpace (complOpens hA) :=
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 2)))).semilocallySimplyConnectedSpace _
  have : LocallyCompactSpace (complOpens hA) := (complOpens hA).isOpen.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (complOpens hA) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  obtain ⟨f, hf, hfa⟩ := c.exists_meridian_iso oB hA oA hk₀
  let e := (AddEquiv.ofBijective f hf).symm
  have hw : ∀ ⦃x y : A⦄, Path x y → w x = w y := fun x y γ => by
    have := (w.isLocallyConstant.comp_continuous γ.continuous).apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ (0 : unitInterval)) (mem_univ 1)
    rwa [comp_apply, comp_apply, γ.source, γ.target] at this
  obtain ⟨γ, hγ⟩ := exists_circlePairing_eq ((zerothHom w hw).comp e.toAddMonoidHom)
  refine ⟨γ, fun a => ?_⟩
  rw [hγ, ← hfa]
  exact (congrArg (zerothHom w hw) ((AddEquiv.ofBijective f hf).symm_apply_apply _)).trans
    (zerothHom_pointClass w hw a)

include c in
/-- The values on the meridians form a locally constant function on `A`. -/
theorem isLocallyConstant_circlePairing_meridian (hk₀ : k ≠ 0) (γ : C(complOpens hA, Circle)) :
    IsLocallyConstant fun a => circlePairing γ (knotMeridian oB hA oA a) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) A
  obtain ⟨f, hf, hfa⟩ := c.exists_meridian_iso oB hA oA hk₀
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [(IsOpen.pathComponent a).mem_nhds (mem_pathComponent_self a)] with b hb
  rw [← hfa, ← hfa, show pointClass b = pointClass a from ConcreteCategory.congr_hom
    (singularHomology₀Section_eq_of_joined (X := TopCat.of A) intModule (Joined.symm hb)) (1 : ℤ)]

end BoundaryCollar

end TopComb
