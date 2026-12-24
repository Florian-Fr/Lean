module

public import TopComb.Cech.Bockstein

@[expose] public section

/-!
# Čech cohomology with coefficients in a module, computed over the integers

Let `R` be a commutative ring and `M` an `R`-module. The group `Ȟⁿ(X, A; M)`, computed with cochains
that are `R`-linear on the chains with coefficients in `R`, is the group `Ȟⁿ(X, A; M)` computed with
integral cochains, where `M` is regarded as an abelian group: an additive map on the integral
chains extends uniquely to an `R`-linear map on the chains over `R`.

* `Cech.integralCohomologyIso M`: this isomorphism of abelian groups, natural in the space
  (`Cech.integralCohomologyIso_naturality`).

For `R = 𝔽_q` this is `Cech.modCohomologyIso`; the proof is the same.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex

namespace TopComb.Cech

universe u

/- The cochains over `ℤ` are built with the `ℤ`-linear structure of `ModuleCat ℤ`, and the
`ℤ`-module structure of an `R`-module is the one of `ModuleCat.restrictScalars`. -/
attribute [local instance 2000] ModuleCat.instLinear
attribute [local instance 2000] ModuleCat.isModule

variable (R : Type) [CommRing R]

/-- **Restriction of scalars from `R` to `ℤ`**: an `R`-module as an abelian group. -/
abbrev restrictInt : ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom R)

section Chains

variable {ι κ : Type u} {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}

/-- **Extension of the coefficients** from `ℤ` to `R` on chains, `C_n(K, L; ℤ) → C_n(K, L; R)`. -/
def castChain (n : ℕ) : Smith.RelChain K L ℤ n →+ Smith.RelChain K L R n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R)

/-- The coefficients of the image of a chain under the change of coefficients. -/
@[simp]
theorem castChain_apply (n : ℕ) (x : Smith.RelChain K L ℤ n) (c : Smith.RelCell K L n) :
    castChain R n x c = ((x c : ℤ) : R) :=
  rfl

/-- The change of coefficients on a multiple of one simplex. -/
theorem castChain_single {n : ℕ} (c : Smith.RelCell K L n) (r : ℤ) :
    castChain R n (Finsupp.single c r) = Finsupp.single c ((r : ℤ) : R) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- The change of coefficients is compatible with integral multiples. -/
theorem castChain_smul (n : ℕ) (z : ℤ) (x : Smith.RelChain K L ℤ n) :
    castChain R n (z • x) = (z : R) • castChain R n x := by
  ext c
  simp

/-- Extension of the coefficients commutes with the boundaries. -/
theorem castChain_boundary [LinearOrder ι] (n : ℕ) (x : Smith.RelChain K L ℤ (n + 1)) :
    castChain R n (Smith.RelChain.boundary ℤ n x) =
      Smith.RelChain.boundary R n (castChain R (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [castChain_single, Smith.RelChain.boundary_single, Smith.RelChain.boundary_single]
    ext d
    simp only [castChain_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Smith.RelChain.proj_apply, Finsupp.single_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- **Extension of the coefficients commutes with simplicial maps** on relative chains. -/
theorem castChain_map [LinearOrder ι] [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
    {L' : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (n : ℕ) (x : Smith.RelChain K L ℤ n) :
    castChain R n (Smith.RelChain.map ℤ f hf n x) =
      Smith.RelChain.map R f hf n (castChain R n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    rw [castChain_single]
    ext d
    simp only [Smith.RelChain.map, LinearMap.comp_apply, Smith.RelChain.incl_single,
      TauCeti.OrderedSimplicialChain.map_single, castChain_apply,
      Smith.RelChain.proj_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hinj : Function.Injective (f ∘ c.cell.vertexEmbedding)
    · have hcK : Finset.univ.image c.cell.vertexEmbedding ∈ K :=
        c.cell.image_vertexEmbedding ▸ c.cell.1.2
      obtain ⟨e, σ, he⟩ :=
        RealizationCell.exists_eq_vertexEmbedding_comp hinj (f.image_comp_mem hcK)
      rw [he, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
        TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp]
      simp only [Finsupp.smul_apply, Units.smul_def, Finsupp.single_apply]
      split_ifs <;> simp
    · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj,
        TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
      simp

end Chains

variable {R}
variable (M : ModuleCat.{u} R)

section Cochains

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι)

/-- **An `R`-linear cochain as an integral cochain**: `φ : C_n(K, L; R) → M` gives the additive map
`C_n(K, L; ℤ) → C_n(K, L; R) → M`. -/
def integralCochain {n : ℕ} (φ : Smith.RelChain K L R n →ₗ[R] M) :
    Smith.RelChain K L ℤ n →ₗ[ℤ] (restrictInt R).obj M where
  toFun x := φ (castChain R n x)
  map_add' x y := by
    rw [map_add, map_add]
    rfl
  map_smul' z x := by
    rw [castChain_smul, map_smul]
    rfl

/-- `R`-linear cochains as integral cochains, in one degree. -/
def integralCochainLinear (n : ℕ) :
    ((restrictInt R).obj (((Smith.relChainComplex K L R).linearYonedaObj R M).X n)) →ₗ[ℤ]
      ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ ((restrictInt R).obj M)).X n where
  toFun ψ := ModuleCat.ofHom (Y := (restrictInt R).obj M) (integralCochain M K L
    (ψ : (Smith.relChainComplex K L R).X n ⟶ M).hom)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `R`-linear cochains as integral cochains: the cochain map
`Hom_R(C(K, L; R), M) → Hom(C(K, L; ℤ), M)`. -/
def integralCochainMap :
    ((restrictInt R).mapHomologicalComplex _).obj
        ((Smith.relChainComplex K L R).linearYonedaObj R M) ⟶
      (Smith.relChainComplex K L ℤ).linearYonedaObj ℤ ((restrictInt R).obj M) where
  f n := ModuleCat.ofHom (X := (restrictInt R).obj
      (((Smith.relChainComplex K L R).linearYonedaObj R M).X n))
    (Y := ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ ((restrictInt R).obj M)).X n)
    (integralCochainLinear M K L n)
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    refine ModuleCat.hom_ext (LinearMap.ext fun ψ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    change (ψ : (Smith.relChainComplex K L R).X i ⟶ M).hom
        (castChain R i (((Smith.relChainComplex K L ℤ).d (i + 1) i).hom x)) =
      (ψ : (Smith.relChainComplex K L R).X i ⟶ M).hom
        (((Smith.relChainComplex K L R).d (i + 1) i).hom (castChain R (i + 1) x))
    rw [Smith.relChainComplex_d, Smith.relChainComplex_d]
    exact congrArg _ (castChain_boundary R i x)

/-- Integral cochains extend uniquely to `R`-linear cochains. -/
theorem bijective_integralCochainLinear (n : ℕ) :
    Function.Bijective (integralCochainLinear M K L n) := by
  constructor
  · intro ψ ψ' h
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)
    have h1 := congrArg (fun χ : ((Smith.relChainComplex K L ℤ).linearYonedaObj ℤ
      ((restrictInt R).obj M)).X n =>
        (χ : (Smith.relChainComplex K L ℤ).X n ⟶ (restrictInt R).obj M).hom
          (Finsupp.single c 1)) h
    change (ψ : (Smith.relChainComplex K L R).X n ⟶ M).hom
        (castChain R n (Finsupp.single c 1)) =
      (ψ' : (Smith.relChainComplex K L R).X n ⟶ M).hom (castChain R n (Finsupp.single c 1)) at h1
    rw [castChain_single, Int.cast_one] at h1
    exact h1
  · intro φ
    let φ' : Smith.RelChain K L ℤ n →ₗ[ℤ] (restrictInt R).obj M :=
      (φ : (Smith.relChainComplex K L ℤ).X n ⟶ (restrictInt R).obj M).hom
    let ψ : Smith.RelChain K L R n →ₗ[R] M :=
      Finsupp.linearCombination R fun c => (φ' (Finsupp.single c 1) : M)
    refine ⟨(ModuleCat.ofHom ψ : (Smith.relChainComplex K L R).X n ⟶ M),
      ModuleCat.hom_ext (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)⟩
    change ψ (castChain R n (Finsupp.single c 1)) = φ' (Finsupp.single c 1)
    rw [castChain_single, Int.cast_one]
    exact (Finsupp.linearCombination_single R 1 c).trans (one_smul R _)

/-- The comparison of integral cochain complexes is an isomorphism. -/
instance isIso_integralCochainMap : IsIso (integralCochainMap M K L) := by
  have : ∀ n, IsIso ((integralCochainMap M K L).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_integralCochainLinear M K L n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The cohomology `Hⁿ(K, L; M)` over `R`, as an abelian group, is the cohomology with integral
cochains. -/
def nerveIntegralCohomologyIso (n : ℕ) :
    (restrictInt R).obj (Smith.relCohomology K L R M n) ≅
      Smith.relCohomology K L ℤ ((restrictInt R).obj M) n :=
  ((((Smith.relChainComplex K L R).linearYonedaObj R M).sc n).mapHomologyIso
      (restrictInt R)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (asIso (integralCochainMap M K L))

variable {K L} {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

/-- The passage to integral cochains is natural in simplicial maps. -/
theorem integralCochainMap_naturality :
    ((restrictInt R).mapHomologicalComplex _).map
        (Smith.cochainMap (Smith.relChainComplexMap R f hf) M) ≫ integralCochainMap M K L =
      integralCochainMap M K' L' ≫
        Smith.cochainMap (Smith.relChainComplexMap ℤ f hf) ((restrictInt R).obj M) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun ψ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  change (ψ : (Smith.relChainComplex K' L' R).X n ⟶ M).hom
        (((Smith.relChainComplexMap R f hf).f n).hom (castChain R n x)) =
    (ψ : (Smith.relChainComplex K' L' R).X n ⟶ M).hom
      (castChain R n (((Smith.relChainComplexMap ℤ f hf).f n).hom x))
  rw [Smith.relChainComplexMap_f, Smith.relChainComplexMap_f]
  exact congrArg _ (castChain_map R f hf n x).symm

/-- The isomorphism `Cech.nerveIntegralCohomologyIso` is natural in simplicial maps. -/
theorem nerveIntegralCohomologyIso_naturality (n : ℕ) :
    (restrictInt R).map (Smith.cohomologyMap (Smith.relChainComplexMap R f hf) M n) ≫
        (nerveIntegralCohomologyIso M K L n).hom =
      (nerveIntegralCohomologyIso M K' L' n).hom ≫
        Smith.cohomologyMap (Smith.relChainComplexMap ℤ f hf) ((restrictInt R).obj M) n := by
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map
      (Smith.cochainMap (Smith.relChainComplexMap R f hf) M)) (restrictInt R)
  simp only [nerveIntegralCohomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, HomologicalComplex.homologyFunctor_map]
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) h).trans ?_
  rw [Category.assoc, Category.assoc]
  congr 1
  change HomologicalComplex.homologyMap (((restrictInt R).mapHomologicalComplex _).map
      (Smith.cochainMap (Smith.relChainComplexMap R f hf) M)) n ≫ _ = _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    integralCochainMap_naturality]

end Cochains

section Spaces

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (k : NerveKind) (A : Set X) (n : ℕ)

/-- The isomorphisms `Cech.nerveIntegralCohomologyIso` of the nerves as a natural isomorphism of
diagrams over the `G`-coverings. -/
def integralCohomologyNatIso :
    cohomologyDiagram G X k A M n ⋙ restrictInt R ≅
      cohomologyDiagram G X k A ((restrictInt R).obj M) n :=
  NatIso.ofComponents (fun 𝒰 => nerveIntegralCohomologyIso M 𝒰.nerve (𝒰.subnerve k A) n)
    fun _ => nerveIntegralCohomologyIso_naturality M _ _ n

/-- **Čech cohomology over `R` and over `ℤ`**: for an `R`-module `M`, the group `Ȟⁿ(X, A; M)`
computed over `R` is `Ȟⁿ(X, A; M)` computed with integral cochains, with `M` regarded as an abelian
group. -/
def integralCohomologyIso :
    (restrictInt R).obj (cohomology G X A M n k) ≅
      cohomology G X A ((restrictInt R).obj M) n k :=
  preservesColimitIso (restrictInt R) (cohomologyDiagram G X k A M n) ≪≫
    HasColimit.isoOfNatIso (integralCohomologyNatIso M k A n)

/-- The isomorphism `Cech.integralCohomologyIso` on the cohomology of the nerves. -/
@[reassoc]
theorem map_toCohomology_integralCohomologyIso_hom (𝒰 : GCovering G X) :
    (restrictInt R).map (toCohomology k A M n 𝒰) ≫ (integralCohomologyIso M k A n).hom =
      (nerveIntegralCohomologyIso M 𝒰.nerve (𝒰.subnerve k A) n).hom ≫
        toCohomology k A ((restrictInt R).obj M) n 𝒰 := by
  change (restrictInt R).map (colimit.ι (cohomologyDiagram G X k A M n) 𝒰) ≫
    (preservesColimitIso (restrictInt R) (cohomologyDiagram G X k A M n)).hom ≫
      (HasColimit.isoOfNatIso (integralCohomologyNatIso M k A n)).hom = _
  rw [ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
  rfl

variable {A n k}

/-- **The isomorphism `Cech.integralCohomologyIso` commutes with the maps of spaces.** -/
theorem integralCohomologyIso_naturality {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {B : Set Y} {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
    (hAB : A ⊆ f ⁻¹' B) :
    (restrictInt R).map (cohomologyMap k M n hf hfe hAB) ≫ (integralCohomologyIso M k A n).hom =
      (integralCohomologyIso M k B n).hom ≫
        cohomologyMap k ((restrictInt R).obj M) n hf hfe hAB := by
  refine (isColimitOfPreserves (restrictInt R) (colimit.isColimit _)).hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection hf hfe 𝒰
  change (restrictInt R).map (toCohomology k B _ n 𝒰) ≫ _ =
    (restrictInt R).map (toCohomology k B _ n 𝒰) ≫ _
  rw [← Functor.map_comp_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    Functor.map_comp_assoc, map_toCohomology_integralCohomologyIso_hom,
    map_toCohomology_integralCohomologyIso_hom_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (nerveIntegralCohomologyIso_naturality M _ _ n)

end Spaces

end TopComb.Cech
