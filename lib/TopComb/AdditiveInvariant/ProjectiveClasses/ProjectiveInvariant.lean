module

public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeOrbits
public import TopComb.AdditiveInvariant.ProjectiveClasses.FreeComplexes

/-!
# The class of the chains as an additive invariant

Let `G` be a finite group and let `𝔄_G(1)` be the class of the pointed `G`-complexes of finite type
on which `G` acts freely away from the base point. The class of the reduced chains in the
Grothendieck group `K₀(ℤ[G])` of finitely generated projective `ℤ[G]`-modules is an additive
invariant for `𝔄_G(1)` (`MappingConeInvariant.projectiveClass`). It gives a homomorphism
`K(𝔄_G(1)) → K₀(ℤ[G])` (`ConeGroup.toProjectiveClassGroup`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti
  TauCeti.DerivedDeRham Function Topology Set TopComb.PointedGSpace

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

/-- **The class `𝔄_G(1)`** of the pointed `G`-complexes of finite type on which `G` acts freely
away from the base point. -/
abbrev IsFreeFiniteTypeGComplex : ObjectProperty (PointedGSpace.{0} G) :=
  ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk ⊥)

omit [TopologicalSpace G] in
theorem stabilizer_eq_bot_of_orbitTypeOf {X : Type} [MulAction G X] {x : X}
    (h : orbitTypeOf G x = OrbitType.mk ⊥) : MulAction.stabilizer G x = ⊥ := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj a).injective).1 ha

omit [TopologicalSpace G] in
theorem orbitTypeOf_eq_iff {X : Type} [MulAction G X] {x : X} :
    orbitTypeOf G x = OrbitType.mk ⊥ ↔ MulAction.stabilizer G x = ⊥ :=
  ⟨stabilizer_eq_bot_of_orbitTypeOf, fun h ↦ congrArg OrbitType.mk h⟩

variable [DiscreteTopology G] [Finite G]

theorem IsFreeFiniteTypeGComplex.isPerfect_chains {X : PointedGSpace.{0} G} [ContinuousSMul G X]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℤ[G])] (hX : IsFreeFiniteTypeGComplex X) :
    IsPerfect ℤ[G] (chains X) :=
  hX.1.isPerfect_chains fun x hx ↦ stabilizer_eq_bot_of_orbitTypeOf (hX.2 x hx)

/-- The class of the reduced singular chains of a pointed `G`-space of the class `𝔄_G(1)` in the
Grothendieck group of finitely generated projective `ℤ[G]`-modules. -/
def projectiveClass (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) :
    ProjectiveClassGroup ℤ[G] :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  haveI := X.property.1.continuousSMul
  perfectClass (chains X.obj)

/-- **The class of a mapping cone**: `[Z] = [Y] - [X]` for a cofibration sequence `X → Y → Z`. -/
theorem projectiveClass_of_isCofibrationSequence
    {X Y Z : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory} (f : X.obj ⟶ Y.obj)
    (p : Y.obj ⟶ Z.obj) (h : IsCofibrationSequence f p) :
    projectiveClass Z = projectiveClass Y - projectiveClass X := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  have := X.property.1.continuousSMul
  have := Y.property.1.continuousSMul
  have := Z.property.1.continuousSMul
  obtain ⟨K, -⟩ := X.property.1.exists_complex
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have : ContinuousSMul G (ConeCylinder X.obj) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  obtain ⟨e, he, -⟩ := h
  obtain ⟨i⟩ := nonempty_chains_iso ⟨e, he⟩
  exact (perfectClass_congr i).symm.trans (perfectClass_cone f
    (coneCylinderComplex K).isGCofibration
    X.property.isPerfect_chains Y.property.isPerfect_chains).2

/-- **The class of the chains is an additive invariant** for the class `𝔄_G(1)` with values in the
Grothendieck group `K₀(ℤ[G])` of finitely generated projective `ℤ[G]`-modules. -/
def MappingConeInvariant.projectiveClass :
    MappingConeInvariant (IsFreeFiniteTypeGComplex (G := G)) (ProjectiveClassGroup ℤ[G]) where
  k := TopComb.projectiveClass
  k_congr {X Y} h := by
    let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
    have := X.property.1.continuousSMul
    have := Y.property.1.continuousSMul
    obtain ⟨i⟩ := nonempty_chains_iso h
    exact perfectClass_congr i
  k_sequence f p h := by
    rw [projectiveClass_of_isCofibrationSequence f p h]
    abel

/-- **The homomorphism `K(𝔄_G(1)) → K₀(ℤ[G])`** which sends the class of `X` to the class of its
reduced chains. -/
def ConeGroup.toProjectiveClassGroup :
    ConeGroup (IsFreeFiniteTypeGComplex (G := G)) →+ ProjectiveClassGroup ℤ[G] :=
  ConeGroup.lift .projectiveClass

theorem ConeGroup.toProjectiveClassGroup_univ
    (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory) :
    ConeGroup.toProjectiveClassGroup ((ConeGroup.univ _).k X) = projectiveClass X :=
  ConeGroup.lift_univ _ X

omit [DiscreteTopology G] [Finite G] in
/-- **The description by projective resolutions**: if a bounded complex `P` of finitely generated
projective `ℤ[G]`-modules is quasi-isomorphic to the reduced singular chains of `X`, then the class
of `X` is the alternating sum `∑ (-1)ⁿ [Pₙ]`. -/
theorem projectiveClass_eq_eulerChar (X : (IsFreeFiniteTypeGComplex (G := G)).FullSubcategory)
    [ContinuousSMul G X.obj]
    {P : CochainComplex (finiteProjectiveModules ℤ[G]).FullSubcategory ℤ} {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (P.X n)) (f : forgetProjective.obj P ⟶ (groupRingComplex G).obj
      (pairActionComplex (GTopPair.spaceAction (⟨X.obj, ptSub X.obj⟩ : GTopPair G)) ℤ))
    (hf : QuasiIso f) : projectiveClass X = SplitK0.eulerChar.{0} P s := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  exact perfectClass_eq hs (@asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ f).2 hf))

end TopComb
