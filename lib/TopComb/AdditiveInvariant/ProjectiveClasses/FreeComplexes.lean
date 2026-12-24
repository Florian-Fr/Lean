module

public import TopComb.AdditiveInvariant.PointedClasses.DeltaComplex
public import TopComb.AdditiveInvariant.ProjectiveClasses.PointedChains
public import TopComb.GCW.CellularComparison.SimplexGenerators

/-!
# The chains of a free pointed `G`-complex are perfect

Let `G` be a finite group and let `X` be a finite-dimensional pointed `G`-complex on which `G` acts
freely away from the base point. The cellular chains form a bounded complex of free `ℤ[G]`-modules,
and if the integral homology groups of `X` are finitely generated, then this complex is a perfect
complex of `ℤ[G]`-modules (`PointedGSpace.IsFiniteTypeGComplex.isPerfect_chains`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti
  TauCeti.DerivedDeRham Function Topology Set TopComb.PointedGSpace
  TopComb.GHomologyTheory

universe w

namespace TopComb

/-- The integral group ring of a finite group is noetherian. -/
instance isNoetherianRing_integralGroupRing (G : Type) [Group G] [Finite G] :
    IsNoetherianRing ℤ[G] := by
  have : Module.Finite ℤ ℤ[G] := inferInstance
  exact isNoetherian_of_tower ℤ (isNoetherian_of_isNoetherianRing_of_finite ℤ ℤ[G])

variable {G : Type} [Group G]

theorem isZero_groupRingComplex_X (C : ChainComplex (Rep ℤ G) ℕ) (i : ℤ)
    (h : ∀ n : ℕ, -(n : ℤ) = i → IsZero (C.X n)) :
    IsZero (((groupRingComplex G).obj C).X i) := by
  by_cases hi : ∃ n : ℕ, -(n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    exact ((Rep.toModuleMonoidAlgebra (k := ℤ) (G := G)).map_isZero (h n rfl)).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat (i := n) rfl)
  · exact HomologicalComplex.isZero_extend_X _ _ _ fun n hn ↦ hi ⟨n, hn⟩

theorem projective_groupRingComplex_X (C : ChainComplex (Rep ℤ G) ℕ)
    (h : ∀ n, Projective (C.X n)) (i : ℤ) :
    Module.Projective ℤ[G] (((groupRingComplex G).obj C).X i) := by
  rw [IsProjective.iff_projective]
  by_cases hi : ∃ n : ℕ, -(n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    refine Projective.of_iso (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat (i := n)
      rfl).symm ?_
    exact ((Rep.equivalenceModuleMonoidAlgebra (k := ℤ) (G := G)).map_projective_iff (C.X n)).2
      (h n)
  · exact Projective.of_iso (HomologicalComplex.isZero_extend_X _ _ _ fun n hn ↦
      hi ⟨n, hn⟩).isoZero.symm inferInstance

/-- The homology modules of the complex over the group ring are finitely generated if the homology
groups of the underlying complex of abelian groups are. -/
theorem finite_homology_groupRingComplex (C : ChainComplex (Rep ℤ G) ℕ)
    (h : ∀ n, Module.Finite ℤ
      ((((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _).obj C).homology n)) (i : ℤ) :
    Module.Finite ℤ[G] (((groupRingComplex G).obj C).homology i) := by
  by_cases hi : ∃ n : ℕ, -(n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    let D := (Rep.toModuleMonoidAlgebra.mapHomologicalComplex _).obj C
    let e₁ : ((groupRingComplex G).obj C).homology (-(n : ℤ)) ≅ D.homology n :=
      D.extendHomologyIso ComplexShape.embeddingDownNat rfl
    let e₂ : D.homology n ≅ Rep.toModuleMonoidAlgebra.obj (C.homology n) :=
      (C.sc n).mapHomologyIso Rep.toModuleMonoidAlgebra
    let e₃ : (((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _).obj C).homology n ≅
        (forget₂ (Rep ℤ G) (ModuleCat ℤ)).obj (C.homology n) :=
      (C.sc n).mapHomologyIso (forget₂ (Rep ℤ G) (ModuleCat ℤ))
    have h₁ : Module.Finite ℤ (C.homology n) :=
      (Module.Finite.equiv_iff e₃.toLinearEquiv).1 (h n)
    have h₂ : Module.Finite ℤ (Rep.toModuleMonoidAlgebra.obj (C.homology n)) :=
      (Module.Finite.congr_int (A := C.homology n)
        (B := Rep.toModuleMonoidAlgebra.obj (C.homology n)) (AddEquiv.refl (C.homology n))).1 h₁
    refine (Module.Finite.equiv_iff (e₁ ≪≫ e₂).toLinearEquiv).2 ?_
    exact Module.Finite.of_restrictScalars_finite ℤ ℤ[G] _
  · have : Subsingleton (((groupRingComplex G).obj C).homology i) :=
      ModuleCat.subsingleton_of_isZero (HomologicalComplex.extend_exactAt _ _ _ fun n hn ↦
        hi ⟨n, hn⟩).isZero_homology
    infer_instance

/-- The homology of the relative singular chains with coefficients in the `ℤ`-module `ℤ` and the
integral homology group of the pair. -/
theorem nonempty_singularHomology_addEquiv [TopologicalSpace G] (P : GTopPair.{0} G) (n : ℕ) :
    Nonempty (((GTopPair.spacePair P).singularChainComplex (ModuleCat.of ℤ ℤ)).homology n ≃+
      ((integralFixedPointHomology (⊥ : Subgroup G)).h n).obj P) := by
  let F : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := forget₂ _ _
  let φ := (GTopPair.fixedPairIso P)
  have hφ : IsIso (TopPair.singularChainComplexMap φ.hom (ModuleCat.of ℤ ℤ)) :=
    ⟨TopPair.singularChainComplexMap φ.inv _, by
      rw [← singularChainComplexMap_comp_eq, Iso.hom_inv_id, singularChainComplexMap_id_eq], by
      rw [← singularChainComplexMap_comp_eq, Iso.inv_hom_id, singularChainComplexMap_id_eq]⟩
  let K := (FixedPointHomology.fixedPair (⊥ : Subgroup G) P).singularChainComplex
    (ModuleCat.of ℤ ℤ)
  let e₁ : F.obj (((GTopPair.spacePair P).singularChainComplex (ModuleCat.of ℤ ℤ)).homology n) ≅
      F.obj (K.homology n) := F.mapIso (HomologicalComplex.homologyMapIso (asIso
        (TopPair.singularChainComplexMap φ.hom (ModuleCat.of ℤ ℤ))) n).symm
  let e₂ : F.obj (K.homology n) ≅ ((F.mapHomologicalComplex _).obj K).homology n :=
    ((K.sc n).mapHomologyIso F).symm
  let e₃ : ((F.mapHomologicalComplex _).obj K).homology n ≅
      ((FixedPointHomology.fixedPair (⊥ : Subgroup G) P).singularChainComplex
        (F.obj (ModuleCat.of ℤ ℤ))).homology n :=
    HomologicalComplex.homologyMapIso (TopPair.singularChainComplexCompIso F _ _) n
  exact ⟨(e₁ ≪≫ e₂ ≪≫ e₃).addCommGroupIsoToAddEquiv⟩

theorem RelGCWComplex.isEmpty_cell_of_skeletonLT_eq [TopologicalSpace G] {X : Type}
    [TopologicalSpace X] [MulAction G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D) {N : ℕ}
    (h : K.skeletonLT N = C) {n : ℕ} (hn : N ≤ n) : IsEmpty (K.cell n) :=
  ⟨fun j ↦ (K.charMap_center_mem n j).2 (K.skeletonLT_mono hn (h.symm.subset
    (K.skeletonLT_subset _ (K.charMap_center_mem n j).1)))⟩

/-- Two maps into a pair given by a subset are equal if they agree on the spaces. -/
theorem _root_.TopPair.hom_ext_of_ofSubset {P : TopPair.{0}} {X : TopCat.{0}} {A : Set X}
    (f g : P ⟶ TopPair.ofSubset A) (h : TopPair.Hom.fst f = TopPair.Hom.fst g) : f = g := by
  ext x : 2
  · refine Subtype.ext ?_
    have hf := ConcreteCategory.congr_hom f.w x
    have hg := ConcreteCategory.congr_hom g.w x
    exact hf.trans ((ConcreteCategory.congr_hom h _).trans hg.symm)
  · exact ConcreteCategory.congr_hom h x

theorem isFinitelyGenerated_ptSub [TopologicalSpace G] {X : PointedGSpace.{0} G}
    [ContinuousSMul G X] {H : Subgroup G}
    (hX : (integralFixedPointHomology H).IsFinitelyGeneratedOn X) :
    (integralFixedPointHomology H).IsFinitelyGenerated (⟨X, ptSub X⟩ : GTopPair G) := by
  refine IsFinitelyGenerated.pair (P := (⟨X, ptSub X⟩ : GTopPair G)) ?_ hX
  let a : EquivariantMap G (point.{0} G) (ptSub X) :=
    ⟨⟨fun _ ↦ ⟨X.pt, rfl⟩, continuous_const⟩, fun g _ ↦ Subtype.ext (X.smul_pt g).symm⟩
  let b : EquivariantMap G (ptSub X) (point.{0} G) :=
    ⟨⟨fun _ ↦ (point G).pt, continuous_const⟩, fun _ _ ↦ rfl⟩
  exact (IsFinitelyGenerated.congr (GTopPair.ofMap a) fun q ↦
    (integralFixedPointHomology H).bijective_map_of_inverse q _ (GTopPair.ofMap b)
      (fun _ ↦ Subsingleton.elim (α := point.{0} G) _ _) fun x ↦ Subtype.ext x.2.symm).1
        (isFinitelyGeneratedOn_point H)

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]

/-- **The reduced singular chains of a free pointed `G`-complex of finite type are a perfect
complex** of `ℤ[G]`-modules: they are quasi-isomorphic to the cellular chains, a bounded complex of
free modules with finitely generated homology. -/
theorem PointedGSpace.IsFiniteTypeGComplex.isPerfect_chains {X : PointedGSpace.{0} G}
    [ContinuousSMul G X] (hX : IsFiniteTypeGComplex X)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥) :
    IsPerfect ℤ[G] (chains X) := by
  obtain ⟨K, N, hN⟩ := hX.exists_complex
  have : T2Space X := t2Space_of_complex K
  let := K.toRelCWComplex
  have hf : ∀ x ∈ (univ : Set X), x ∉ ({X.pt} : Set X) → MulAction.stabilizer G x = ⊥ :=
    fun x _ hx ↦ hfree x hx
  have h0 : ((RelCWComplex.skeletonLT (univ : Set X) 0 : _) : Set X) = {X.pt} := by
    rw [← Nat.cast_zero, K.coe_skeletonLT_toRelCWComplex, K.skeletonLT_zero]
  let ψ : TauCeti.complexBasePair (univ : Set X) ≅
      GTopPair.spacePair (⟨X, ptSub X⟩ : GTopPair G) :=
    { hom := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.subset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.superset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  have hψ (g : G) : K.pairAction.toHom g ≫ ψ.hom =
      ψ.hom ≫ (GTopPair.spaceAction (⟨X, ptSub X⟩ : GTopPair G)).toHom g := by
    refine TopPair.hom_ext_of_ofSubset _ _ ?_
    refine (congrArg (· ≫ TopPair.Hom.fst ψ.hom) (complexBasePairMap_fst _ _ _)).trans ?_
    ext x
    rfl
  have e : K.pairAction.derivedChains ≅ chains X := @asIso _ _ _ _ _
    (PairAction.isIso_derivedMap_of_iso ψ hψ)
  have hq : QuasiIso ((groupRingComplex G).map (K.cellularSingularRep hf)) :=
    (quasiIso_groupRingComplex_map_iff _).2 (K.quasiIso_cellularSingularRep hf)
  have e' : Q.obj ((groupRingComplex G).obj (K.cellularChains ℤ)) ≅ K.pairAction.derivedChains :=
    @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).2 hq)
  refine ObjectProperty.IsClosedUnderIsomorphisms.of_iso (P := IsPerfect ℤ[G]) (e' ≪≫ e) ?_
  refine isPerfect_of_projective N (-(N : ℤ)) _ ?_ ?_ (projective_groupRingComplex_X _ fun n ↦
    Projective.of_iso (K.cellularChainsIsoFree ℤ n (K.isotropy_eq_bot_of_free hf n))
      inferInstance) fun i ↦ ?_
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    refine isZero_groupRingComplex_X _ i fun n hn ↦ ?_
    have := K.isEmpty_cell_of_skeletonLT_eq hN (n := n) (by lia)
    exact K.isZero_cellularChains_X_of_isEmpty ℤ n
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ isZero_groupRingComplex_X _ i fun n hn ↦ by lia
  · have hi := asIso (HomologicalComplex.homologyMap
      ((groupRingComplex G).map (K.cellularSingularRep hf)) i)
    refine (Module.Finite.equiv_iff hi.toLinearEquiv).2 ?_
    have hi' : QuasiIso ((groupRingComplex G).map (pairActionMap ℤ ψ.hom hψ)) :=
      (isIso_Q_map_iff_quasiIso _ _).1 (PairAction.isIso_derivedMap_of_iso ψ hψ)
    refine (Module.Finite.equiv_iff (asIso (HomologicalComplex.homologyMap
      ((groupRingComplex G).map (pairActionMap ℤ ψ.hom hψ)) i)).toLinearEquiv).2 ?_
    refine finite_homology_groupRingComplex _ (fun n ↦ ?_) i
    refine (Module.Finite.equiv_iff (HomologicalComplex.homologyMapIso
      (pairActionForgetIso (GTopPair.spaceAction ⟨X, ptSub X⟩) ℤ) n).toLinearEquiv).2 ?_
    refine (Module.Finite.congr_int
      (nonempty_singularHomology_addEquiv (⟨X, ptSub X⟩ : GTopPair G) n).some).2 ?_
    exact isFinitelyGenerated_ptSub (hX.isFinitelyGeneratedOn (isClosed_discrete _)) n

end TopComb
