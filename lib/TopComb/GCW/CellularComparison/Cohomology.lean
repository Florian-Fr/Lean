module

public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.RepresentationTheory.Rep.Iso
public import TopComb.GCW.CellularComparison.ActionChains
public import TopComb.TransformationGroups.OrbitSpaceContractible.TrivialCoefficients

/-!
# Cellular and singular cohomology with arbitrary coefficients

* `TopComb.exists_cellularSingularMap`: for a relative CW complex `(C, D)` and a ring `R` there is
  a chain map from the cellular chains to the relative singular chains which induces the comparison
  isomorphism on homology; `TopComb.cellularSingularCohomologyIso` is the resulting isomorphism
  `Hⁿ(Hom(C_*(C, D; R), M)) ≅ Hⁿ(C, D; M)` for every module `M` over a commutative ring `R`.
* `TopComb.quasiIso_cellularToSingular`: with an action of `G` for which the cellular chain groups
  are projective representations, there is an equivariant quasi-isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti

universe u

namespace TopComb

section QuasiIso

variable {R G : Type u} [Ring R] [Monoid G]

/-- A map of complexes of representations is a quasi-isomorphism if the underlying map of
complexes of modules is one. -/
theorem quasiIso_of_forget {K L : ChainComplex (Rep R G) ℕ} (φ : K ⟶ L)
    (h : QuasiIso (((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).map φ)) :
    QuasiIso φ :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ (forget₂ (Rep R G) (ModuleCat R))).1 h

variable {R G : Type u} [CommRing R] [Monoid G]

/-- The cochain complex `Hom_G(L, M)` of a chain complex `L` of representations. -/
def repHomComplex (L : ChainComplex (Rep R G) ℕ) (M : Rep R G) : CochainComplex (ModuleCat R) ℕ :=
  L.linearYonedaObj R M

/-- A quasi-isomorphism `K → L` between complexes of projective representations induces
isomorphisms `Hⁿ(Hom_G(L, M)) ≅ Hⁿ(Hom_G(K, M))`. -/
def repHomComplexIso {K L : ChainComplex (Rep R G) ℕ} (φ : K ⟶ L) (hφ : QuasiIso φ)
    (hK : ∀ n, Projective (K.X n)) (hL : ∀ n, Projective (L.X n)) (M : Rep R G) (n : ℕ) :
    (repHomComplex L M).homology n ≅ (repHomComplex K M).homology n :=
  have : QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor R M).map φ.op) :=
    _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ R M
  let e := asIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map φ.op) n)
  e

end QuasiIso

section Cellular

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {G : Type u} [Monoid G] (ρ : G → (TopCat.of C ⟶ TopCat.of C))
  (hcell : ∀ g, IsCellular C C (ρ g))
  (hone : ρ 1 = 𝟙 _) (hmul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
  (R : Type u) [Ring R]

/-- The map of complexes of modules underlying an equivariant map from cellular to singular
chains. -/
def underlyingComparison (φ : relCellularActionComplex C ρ hcell hone hmul R ⟶
      singularActionComplex C ρ hcell hone hmul R) :
    cellularChainComplex C (ModuleCat.of R R) ⟶
      (complexBasePair C).singularChainComplex (ModuleCat.of R R) :=
  (relCellularForgetIso C ρ hcell hone hmul R).inv ≫
    ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).map φ ≫
      (pairActionForgetIso (complexPairAction C ρ hcell hone hmul) R).hom

/-- **An equivariant quasi-isomorphism from cellular to singular chains**: if the cellular chain
groups are projective representations, there is an equivariant chain map
`φ : C_*(C, D; R) → S(C, D; R)` which induces the comparison isomorphism on homology. -/
theorem exists_quasiIso_cellularToSingular
    (hproj : ∀ n, Projective ((relCellularActionComplex C ρ hcell hone hmul R).X n)) :
    ∃ φ : relCellularActionComplex C ρ hcell hone hmul R ⟶
        singularActionComplex C ρ hcell hone hmul R,
      QuasiIso φ ∧ ∀ n, HomologicalComplex.homologyMap
        (underlyingComparison C ρ hcell hone hmul R φ) n =
          (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom := by
  obtain ⟨φ, hφ⟩ := exists_cellularToSingular C ρ hcell hone hmul R hproj
  have key : ∀ n, HomologicalComplex.homologyMap
      (underlyingComparison C ρ hcell hone hmul R φ) n =
        (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom := fun n => by
    rw [← cancel_epi (HomologicalComplex.homologyπ _ n)]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have h1 : IsCycleOfClass (cellularChainComplex C (ModuleCat.of R R)) n
        ((cellularChainComplex C (ModuleCat.of R R)).iCycles n y)
        ((cellularChainComplex C (ModuleCat.of R R)).homologyπ n y) := ⟨y, rfl, rfl⟩
    exact (h1.map (underlyingComparison C ρ hcell hone hmul R φ)).unique (hφ n y)
  refine ⟨φ, quasiIso_of_forget φ ?_, key⟩
  have h : QuasiIso (underlyingComparison C ρ hcell hone hmul R φ) :=
    (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
      rw [key]
      infer_instance)
  rw [underlyingComparison] at h
  exact (quasiIso_iff_comp_right _ _).1 ((quasiIso_iff_comp_left _ _).1 h)

end Cellular

section Modules

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The cellular chain groups are projective as representations of the trivial group. -/
theorem projective_relCellular_trivial (R : Type u) [CommRing R] (n : ℕ) :
    Projective ((relCellularActionComplex C (fun _ : PUnit.{u + 1} => 𝟙 (TopCat.of C))
      (fun _ => isCellular_id C) rfl (fun _ _ => (Category.comp_id _).symm) R).X n) := by
  let L := relCellularActionComplex C (fun _ : PUnit.{u + 1} => 𝟙 (TopCat.of C))
      (fun _ => isCellular_id C) rfl (fun _ _ => (Category.comp_id _).symm) R
  let b : Module.Basis (cell C n) R (L.X n) := cellularChainBasis C R n
  have e : Rep.free R PUnit.{u + 1} (cell C n) ≅ L.X n := Rep.mkIso
    ((L.X n).ρ.freeEquivOfBasis b (Equiv.sigmaPUnit _) fun g h i => by
      obtain rfl : g = 1 := rfl
      rw [map_one, one_mul]
      rfl)
  exact Projective.of_iso e inferInstance

/-- **Cellular chains and singular chains** of a relative CW complex: there is a chain map which
induces the comparison isomorphism on homology. -/
theorem exists_cellularSingularMap (R : Type u) [CommRing R] :
    ∃ ψ : cellularChainComplex C (ModuleCat.of R R) ⟶
        (complexBasePair C).singularChainComplex (ModuleCat.of R R),
      ∀ n, HomologicalComplex.homologyMap ψ n =
        (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom :=
  have ⟨_, _, hφ⟩ := exists_quasiIso_cellularToSingular C (fun _ : PUnit.{u + 1} => 𝟙 (TopCat.of C))
    (fun _ => isCellular_id C) rfl (fun _ _ => (Category.comp_id _).symm) R
    (projective_relCellular_trivial C R)
  ⟨_, hφ⟩

/-- A chain map from cellular to singular chains inducing the comparison isomorphism. -/
def cellularSingularMap (R : Type u) [CommRing R] :
    cellularChainComplex C (ModuleCat.of R R) ⟶
      (complexBasePair C).singularChainComplex (ModuleCat.of R R) :=
  (exists_cellularSingularMap C R).choose

theorem homologyMap_cellularSingularMap (R : Type u) [CommRing R] (n : ℕ) :
    HomologicalComplex.homologyMap (cellularSingularMap C R) n =
      (cellularSingularHomologyIso C (ModuleCat.of R R) n).hom :=
  (exists_cellularSingularMap C R).choose_spec n

instance (R : Type u) [CommRing R] : QuasiIso (cellularSingularMap C R) :=
  (quasiIso_iff _).2 fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 (by
    rw [homologyMap_cellularSingularMap]
    infer_instance)

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

theorem quasiIso_cellularSingularMap_dual : QuasiIso
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map (cellularSingularMap C R).op) :=
  _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ R M

/-- **Cellular cohomology is singular cohomology**, with coefficients in an arbitrary module `M`
over a commutative ring `R`: `Hⁿ(Hom(C_*(C, D; R), M)) ≅ Hⁿ(C, D; M)`, for a relative CW complex
`(C, D)`. The isomorphism is inverse to the map induced by a chain map from cellular to singular
chains. -/
def cellularSingularCohomologyIso (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homology n ≅
      (TopPair.ofInclusion (X := TopCat.of X)
        (RelCWComplex.base_subset_complex (C := C) (D := D))).singularCohomology
          (ModuleCat.of R R) R M n :=
  have := quasiIso_cellularSingularMap_dual C R M
  (asIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map (cellularSingularMap C R).op) n)).symm ≪≫
      eqToIso (congrArg (fun P : TopPair => P.singularCohomology (ModuleCat.of R R) R M n)
        (complexBasePair_eq_ofInclusion C))

end Modules

end TopComb
