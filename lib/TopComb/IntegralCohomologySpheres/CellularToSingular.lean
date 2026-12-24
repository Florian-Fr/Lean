module

public import TopComb.Cohomology.SpherePeriodAction
public import TopComb.GCW.CellularComparison.SimplexGenerators
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.EquivariantMap

/-!
# An equivariant map from singular to cellular chains

Let `G` be a discrete group and let `X` be a free `G`-complex. There is a chain map from the
singular chains of `X` to the cellular chains, both with integral coefficients and as complexes of
representations of `G`, which induces the comparison isomorphism between singular and cellular
homology (`TopComb.CellularToSingular.exists_singularToCellular`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Set Topology TauCeti TopComb.SpherePeriod

namespace TopComb.CellularToSingular

local notation "A" => ModuleCat.of ℤ ℤ

section Forget

variable {G : Type} [Group G]

theorem map_homologyπ_mapHomologyIso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Abelian 𝒞]
    [Abelian 𝒟] (S : ShortComplex 𝒞) (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.PreservesLeftHomologyOf S] :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  let l := S.leftHomologyData
  rw [l.mapHomologyIso_eq, l.mapCyclesIso_eq, Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv,
    Functor.mapIso_inv, Iso.symm_inv, Iso.symm_inv, ← Functor.map_comp_assoc,
    l.homologyπ_comp_homologyIso_hom, Functor.map_comp_assoc, Category.assoc]
  exact congrArg (F.map l.cyclesIso.hom ≫ ·) (l.map F).π_comp_homologyIso_inv

variable {c : ComplexShape ℕ} (C : HomologicalComplex (Rep.{0} ℤ G) c)

/-- A cycle of a complex of representations represents its homology class after forgetting the
action. -/
theorem isCycleOfClass_forget (i : ℕ) (y : (C.cycles i).V) :
    IsCycleOfClass (forgetComplex C) i ((C.iCycles i).hom y)
      ((forgetIso C i).hom ((C.homologyπ i).hom y)) := by
  let F := underlying G
  refine ⟨((C.sc i).mapCyclesIso F).inv y, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom ((Iso.inv_comp_eq _).2
      ((C.sc i).mapCyclesIso_hom_iCycles F).symm) y
  · exact (ConcreteCategory.congr_hom (map_homologyπ_mapHomologyIso (C.sc i) F) y).symm

end Forget

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X))

/-- The space `X` as the total space of the pair defined by the complex. -/
def toUniv : TopCat.of X ⟶ TopCat.of (univ : Set X) :=
  (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).inv

/-- The map from the singular chains of `X` to the relative singular chains of the pair `(X, ∅)`
defined by the complex. -/
def toPairChains : letI := K.toRelCWComplex
    (singularChains ℤ).obj (TopCat.of X) ⟶
      (complexBasePair (univ : Set X)).singularChainComplex A :=
  letI := K.toRelCWComplex
  (singularChains ℤ).map toUniv ≫ (complexBasePair (univ : Set X)).singularChainComplexπ A

theorem toPairChains_smul (g : G) : letI := K.toRelCWComplex
    (singularChains ℤ).map (smulTop G X g) ≫ toPairChains K =
      toPairChains K ≫ TopPair.singularChainComplexMap (K.pairAction.toHom g) A := by
  let := K.toRelCWComplex
  have h : smulTop G X g ≫ toUniv = toUniv ≫ K.smulHom g := rfl
  have h' := TopPair.singularChainComplexπ_pair_naturality (K.pairAction.toHom g) A
  have hf : TopPair.Hom.fst (K.pairAction.toHom g) = K.smulHom g :=
    complexBasePairMap_fst (univ : Set X) univ (K.isCellular_smulHom g)
  rw [hf] at h'
  have h₁ : (singularChains ℤ).map (smulTop G X g) ≫ (singularChains ℤ).map toUniv =
      (singularChains ℤ).map toUniv ≫ (singularChains ℤ).map (K.smulHom g) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg ((singularChains ℤ).map toUniv ≫ ·) h').trans
      (Category.assoc _ _ _).symm)))

/-- The equivariant map from the singular chains of `X` to the relative singular chains of
`(X, ∅)`. -/
def toSingularRep : singularChainsRep ℤ (TopCat.of X) G ⟶ K.singularRep where
  f n := Rep.ofHom
    { toLinearMap := ((toPairChains K).f n).hom
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        rw [singularChainsRepresentation_apply]
        exact ConcreteCategory.congr_hom
          (HomologicalComplex.congr_hom (toPairChains_smul K g) n) x }
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    ext x
    rw [singularChainsRep_d]
    refine (pairActionComplex_d_apply K.pairAction ℤ j _).trans ?_
    exact (ConcreteCategory.congr_hom ((toPairChains K).comm (j + 1) j) x).trans
      (congrArg ((toPairChains K).f j) (singularChainsRepDifferential_hom_apply ℤ _ G j x).symm)

variable (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)

theorem toSingularRep_apply (n : ℕ) (x : (singularChainsRep ℤ (TopCat.of X) G).X n) :
    ((toSingularRep K).f n).hom x = (toPairChains K).f n x := rfl

theorem equivariantComparison_apply (i : ℕ) (y : ((K.cellularChains ℤ).homology i).V) :
    (equivariantComparison K i).hom.hom y =
      (singular K i).hom ((forgetIso (K.cellularChains ℤ) i).hom y) := rfl

include hfree in
/-- **An equivariant chain map from singular to cellular chains.** For a free `G`-complex `X`
there is a chain map `ψ` from the singular chains of `X` to the cellular chains, as complexes of
representations of `G`, such that the comparison isomorphism maps the class of `ψ z` to the class
of `z`, for every singular cycle `z`. -/
theorem exists_singularToCellular :
    ∃ ψ : singularChainsRep ℤ (TopCat.of X) G ⟶ K.cellularChains ℤ,
      ∀ (i : ℕ) (z : ((singularChains ℤ).obj (TopCat.of X)).X i)
        (x : ((singularChains ℤ).obj (TopCat.of X)).homology i),
        IsCycleOfClass ((singularChains ℤ).obj (TopCat.of X)) i z x →
        ∀ y : ((K.cellularChains ℤ).cycles i).V,
          ((K.cellularChains ℤ).iCycles i).hom y = (ψ.f i).hom z →
          (equivariantComparison K i).hom.hom (((K.cellularChains ℤ).homologyπ i).hom y) = x := by
  let := K.toRelCWComplex
  let := RelCWComplex.toCWComplex (univ : Set X)
  have hf : ∀ x ∈ (univ : Set X), x ∉ (∅ : Set X) → MulAction.stabilizer G x = ⊥ :=
    fun x _ _ ↦ hfree x
  obtain ⟨κ, hκ, hκ'⟩ := K.exists_cellularSingularRep hf
  have := K.projective_singularRep hf
  have : ∀ n, Projective ((K.cellularChains ℤ).X n) := projective_chains K hfree
  obtain ⟨e, rfl⟩ := (ChainComplex.quasiIso_iff_of_projective κ).1 hκ
  refine ⟨toSingularRep K ≫ e.inv, fun i z x hz y hy ↦ ?_⟩
  let C := K.cellularChains ℤ
  let M := K.singularRep
  let ρ : forgetComplex M ≅ (complexBasePair (univ : Set X)).singularChainComplex A :=
    pairActionForgetIso K.pairAction ℤ
  let U := underlyingComparison (univ : Set X) K.smulHom K.isCellular_smulHom K.smulHom_one
    K.smulHom_mul ℤ e.hom
  let cl := (forgetIso C i).hom ((C.homologyπ i).hom y)
  -- the class of the cellular cycle in the relative singular homology
  have h₁ := ((isCycleOfClass_forget C i y).map (ordinary K).hom).map U
  have e₁ : U.f i ((ordinary K).hom.f i ((C.iCycles i).hom y)) =
      (e.hom.f i).hom ((C.iCycles i).hom y) := by
    let τ := relCellularForgetIso (univ : Set X) K.smulHom K.isCellular_smulHom K.smulHom_one
      K.smulHom_mul ℤ
    have hτ : (ordinary K).hom.f i = τ.hom.f i := rfl
    have hτ' (t) : τ.inv.f i (τ.hom.f i t) = t :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom τ.hom_inv_id i) t
    rw [hτ]
    exact congrArg (fun t ↦ (e.hom.f i).hom t) (hτ' _)
  -- the class of the singular cycle in the relative singular homology
  have h₂ := hz.map (toPairChains K)
  let θ : forgetComplex M ⟶ forgetComplex M :=
    ((underlying G).mapHomologicalComplex _).map (e.inv ≫ e.hom)
  have hθ : homologyMap θ i = 𝟙 _ := by
    refine (((underlying G).mapHomotopy e.homotopyInvHomId).homologyMap_eq i).trans ?_
    rw [CategoryTheory.Functor.map_id, homologyMap_id]
  have h₃ := ((h₂.map ρ.inv).map θ).map ρ.hom
  have hρ (t) : homologyMap ρ.hom i (homologyMap ρ.inv i t) = t := by
    rw [← ModuleCat.comp_apply, ← homologyMap_comp, Iso.inv_hom_id, homologyMap_id,
      ModuleCat.id_apply]
  rw [hθ, ModuleCat.id_apply, hρ] at h₃
  have e₃ : ρ.hom.f i (θ.f i (ρ.inv.f i ((toPairChains K).f i z))) =
      (e.hom.f i).hom ((C.iCycles i).hom y) := by
    rw [hy]
    rfl
  rw [e₁] at h₁
  rw [e₃] at h₃
  have h₄ := h₁.unique h₃
  -- comparison with the absolute homology groups
  let t := (cellularSingularHomologyIsoOfCWComplex (univ : Set X) A i).hom
    (homologyMap (ordinary K).hom i cl)
  have h₅ : (complexBasePair (univ : Set X)).singularHomologyπ A i t =
      homologyMap U i (homologyMap (ordinary K).hom i cl) := by
    rw [hκ']
    exact ConcreteCategory.congr_hom
      (cellularSingularHomologyIsoOfCWComplex_hom_comp_singularHomologyπ (univ : Set X) A i) _
  have h₆ : homologyMap (toPairChains K) i x = (complexBasePair (univ : Set X)).singularHomologyπ
      A i (homologyMap ((singularChains ℤ).map toUniv) i x) := by
    exact ConcreteCategory.congr_hom (homologyMap_comp _ _ i) x
  have h₇ : t = homologyMap ((singularChains ℤ).map toUniv) i x :=
    ((ModuleCat.mono_iff_injective ((complexBasePair (univ : Set X)).singularHomologyπ A i)).1
      inferInstance) (h₅.trans (h₄.trans h₆))
  rw [equivariantComparison_apply]
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj A
  let u : TopCat.of (univ : Set X) ≅ TopCat.of X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  change F.map u.hom t = x
  rw [h₇]
  exact (ConcreteCategory.congr_hom (F.map_comp u.inv u.hom) x).symm.trans (by
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl)

end TopComb.CellularToSingular
