module

public import TopComb.Mackey.BredonHomology.Projective
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Homotopy invariance and excision for Bredon homology and cohomology

Let `G` be a finite group and `M` a Mackey functor. If a `G`-map `h : (X, A) → (Y, B)` induces
isomorphisms on the singular homology of the pairs `(Hom_G(S, X), Hom_G(S, A))` for all
transitive `G`-sets `S`, then it induces isomorphisms on Bredon homology and cohomology with
coefficients in `M` (`MackeyFunctor.isIso_bredonHomology_map`,
`MackeyFunctor.isIso_bredonCohomology_map`): over the orbit category the
chain functors are projective, so `h` is a chain homotopy equivalence. This gives

* `MackeyFunctor.bredonHomology_map_eq`, `MackeyFunctor.bredonCohomology_map_eq`: `G`-homotopic
  maps of pairs induce the same homomorphism;
* `MackeyFunctor.isIso_bredonHomology_excision`, `MackeyFunctor.isIso_bredonCohomology_excision`:
  excision of an invariant subset whose closure lies in the interior of the subspace

(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1), (9.4), (9.5)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair

/-- An additive equivalence as an isomorphism of `ℤ`-modules. -/
def intModuleIso {A B : ModuleCat.{u + 1} ℤ} (e : A ≃+ B) : A ≅ B where
  hom := ModuleCat.ofHom (functorIntLinear e.toAddMonoidHom)
  inv := ModuleCat.ofHom (functorIntLinear e.symm.toAddMonoidHom)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

theorem isIso_homologyMap_hom {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}
    {K L : HomologicalComplex C c} [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    (e : HomotopyEquiv K L) (i : ι) : IsIso (HomologicalComplex.homologyMap e.hom i) :=
  (e.toHomologyIso i).isIso_hom

/-- A functor which inverts a common retraction of two maps identifies the two maps. -/
theorem map_comp_eq_of_isIso {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B Z : C}
    {i₀ i₁ : A ⟶ B} (p : B ⟶ A) (h₀ : i₀ ≫ p = 𝟙 A) (h₁ : i₁ ≫ p = 𝟙 A) (hp : IsIso (F.map p))
    (f : B ⟶ Z) : F.map (i₀ ≫ f) = F.map (i₁ ≫ f) := by
  have h : F.map i₀ = F.map i₁ := by
    rw [← cancel_mono (F.map p), ← F.map_comp, ← F.map_comp, h₀, h₁]
  rw [F.map_comp, F.map_comp, h]

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G)

/-- The Bredon chain complex formed over the transitive `G`-sets. -/
def orbitChains : GSpacePair G ⥤ ChainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  orbitSystem G ⋙
    (functorTensor (orbitInclusion G ⋙ M.covariantModule)).mapHomologicalComplex _

/-- The Bredon cochain complex formed over the transitive `G`-sets. -/
def orbitCochains : (GSpacePair G)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  (orbitSystem G).op ⋙
    TauCeti.ChainComplex.linearYonedaFunctor ℤ ((orbitInclusion G).op ⋙ M.contravariantModule)

/-- **The chain complex (9.4) can be formed over the orbit category.** -/
def orbitChainsIso : M.orbitChains ≅ M.bredonChains :=
  NatIso.ofComponents (fun P => HomologicalComplex.Hom.isoOfComponents
      (fun n => intModuleIso (M.tensorOrbitEquiv (((bredonSystem G).obj P).X n)))
      fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun z =>
        (M.tensorOrbitEquiv_naturality (((bredonSystem G).obj P).d i j) z).symm))
    fun h => HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z =>
      M.tensorOrbitEquiv_naturality (((bredonSystem G).map h).f n) z)

/-- **The cochain complex (9.5) can be formed over the orbit category.** -/
def orbitCochainsIso : M.bredonCochains ≅ M.orbitCochains :=
  NatIso.ofComponents (fun P => HomologicalComplex.Hom.isoOfComponents
      (fun n => intModuleIso
        (M.homOrbitEquiv (((bredonSystem G).obj P.unop).X n)).toAddEquiv)
      fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    fun _ => HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable [Finite G] {P Q : GSpacePair G} (h : P ⟶ Q)

omit [Finite G] in
theorem quasiIso_orbitSystem_map (hh : ∀ (S : OrbitSets G) (n : ℕ),
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) h) TopPair.intCoeff.{u} n)) :
    QuasiIso ((orbitSystem G).map h) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro S
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact hh S.unop n

/-- A `G`-map inducing isomorphisms on the homology of all fixed point pairs is a chain homotopy
equivalence over the orbit category. -/
theorem homotopyEquivalences_orbitSystem_map (hh : ∀ (S : OrbitSets G) (n : ℕ),
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) h) TopPair.intCoeff.{u} n)) :
    HomologicalComplex.homotopyEquivalences _ _ ((orbitSystem G).map h) :=
  (ChainComplex.quasiIso_iff_of_projective _).1 (quasiIso_orbitSystem_map h hh)

/-- A `G`-map inducing isomorphisms on the homology of all fixed point pairs induces isomorphisms
on Bredon homology. -/
theorem isIso_bredonHomology_map (hh : ∀ (S : OrbitSets G) (n : ℕ),
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) h) TopPair.intCoeff.{u} n)) (n : ℕ) :
    IsIso ((M.bredonHomology n).map h) := by
  obtain ⟨e, he⟩ := homotopyEquivalences_orbitSystem_map h hh
  have h1 : IsIso (HomologicalComplex.homologyMap (M.orbitChains.map h) n) := by
    have h2 : M.orbitChains.map h = ((functorTensor (orbitInclusion G ⋙
        M.covariantModule)).mapHomotopyEquiv e).hom :=
      congrArg (((functorTensor (orbitInclusion G ⋙
        M.covariantModule)).mapHomologicalComplex _).map) he.symm
    rw [h2]
    exact isIso_homologyMap_hom _ n
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight M.orbitChainsIso
    (HomologicalComplex.homologyFunctor _ _ n)) h).1 h1

/-- A `G`-map inducing isomorphisms on the homology of all fixed point pairs induces isomorphisms
on Bredon cohomology. -/
theorem isIso_bredonCohomology_map (hh : ∀ (S : OrbitSets G) (n : ℕ),
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) h) TopPair.intCoeff.{u} n))
    (n : ℕ) : IsIso ((M.bredonCohomology n).map h.op) := by
  obtain ⟨e, he⟩ := homotopyEquivalences_orbitSystem_map h hh
  have h1 : IsIso (HomologicalComplex.homologyMap (M.orbitCochains.map h.op) n) := by
    have h2 : M.orbitCochains.map h.op = (e.linearYonedaFunctorMap ℤ
        ((orbitInclusion G).op ⋙ M.contravariantModule)).hom := by
      rw [HomotopyEquiv.linearYonedaFunctorMap_hom]
      exact congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor ℤ
        ((orbitInclusion G).op ⋙ M.contravariantModule)).map (Quiver.Hom.op φ)) he.symm
    rw [h2]
    exact isIso_homologyMap_hom _ n
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight M.orbitCochainsIso
    (HomologicalComplex.homologyFunctor _ _ n)) h.op).2 h1

/-! ### Homotopy invariance -/

omit [Finite G] in
variable (P) in
/-- The straight-line contraction `(x, t) ↦ (x, τ t)` on the fixed points of a cylinder. -/
def cylinderContraction (S : Action FintypeCat.{u} G) :
    (homMap (𝟙 S) (P.cylinderProj ≫ P.cylinderIncl 0)).hom.Homotopy
      (homMap (𝟙 S) (𝟙 P.cylinder)).hom where
  toFun x := ⟨fun s => ((x.2 s).1, x.1 * (x.2 s).2), fun g s => by rw [map_smul]; rfl⟩
  continuous_toFun := continuous_hom_iff.2 fun s =>
    have h : Continuous fun x : unitInterval × (S.V →[G] P.cylinder.carrier) => x.2 s :=
      (continuous_eval_hom s).comp continuous_snd
    (continuous_fst.comp h).prodMk (continuous_fst.mul (continuous_snd.comp h))
  map_zero_left _ := MulActionHom.ext fun _ => Prod.ext rfl (zero_mul _)
  map_one_left _ := MulActionHom.ext fun _ => Prod.ext rfl (one_mul _)

omit [Finite G] in
variable (P) in
/-- The contraction of the fixed points of a cylinder, as a homotopy of maps of pairs. -/
def cylinderPairContraction (S : Action FintypeCat.{u} G) :
    TopPair.Homotopy (fixedPairMap (𝟙 S) P.cylinderProj ≫ fixedPairMap (𝟙 S) (P.cylinderIncl 0))
      (𝟙 (fixedPairObj S P.cylinder)) := by
  rw [fixedPairMap_comp, ← fixedPairMap_id S P.cylinder, Category.id_comp]
  exact TopPair.ofSubsetHomotopy (B := homSub S P.cylinder) (B' := homSub S P.cylinder)
    (cylinderContraction P S) fun _ _ hx => hx

omit [Finite G] in
theorem isIso_fixedPairMap_cylinderProj (P : GSpacePair G) (S : Action FintypeCat.{u} G) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S) P.cylinderProj)
      TopPair.intCoeff.{u} n) := by
  have h : fixedPairMap (𝟙 S) (P.cylinderIncl 0) ≫ fixedPairMap (𝟙 S) P.cylinderProj =
      𝟙 (fixedPairObj S P) := by
    rw [fixedPairMap_comp, cylinderIncl_proj, Category.id_comp, fixedPairMap_id]
  have H : TopPair.Homotopy (fixedPairMap (𝟙 S) (P.cylinderIncl 0) ≫
      fixedPairMap (𝟙 S) P.cylinderProj) (𝟙 (fixedPairObj S P)) := by
    rw [h]
    exact TopPair.Homotopy.refl _
  exact TopPair.isIso_singularHomologyMap _ _ (cylinderPairContraction P S) H _ n

/-- **Homotopy invariance of Bredon homology**: `G`-homotopic maps of pairs induce the same
homomorphism. -/
theorem bredonHomology_map_eq {f₀ f₁ : P ⟶ Q} (H : GHomotopic f₀ f₁) (n : ℕ) :
    (M.bredonHomology n).map f₀ = (M.bredonHomology n).map f₁ := by
  obtain ⟨F, rfl, rfl⟩ := H
  exact map_comp_eq_of_isIso (M.bredonHomology n) P.cylinderProj (P.cylinderIncl_proj 0)
    (P.cylinderIncl_proj 1) (M.isIso_bredonHomology_map P.cylinderProj
      (fun S => isIso_fixedPairMap_cylinderProj P S.obj) n) F

/-- **Homotopy invariance of Bredon cohomology**: `G`-homotopic maps of pairs induce the same
homomorphism. -/
theorem bredonCohomology_map_eq {f₀ f₁ : P ⟶ Q} (H : GHomotopic f₀ f₁) (n : ℕ) :
    (M.bredonCohomology n).map f₀.op = (M.bredonCohomology n).map f₁.op := by
  obtain ⟨F, rfl, rfl⟩ := H
  have := M.isIso_bredonCohomology_map P.cylinderProj
    (fun S => isIso_fixedPairMap_cylinderProj P S.obj) n
  exact Quiver.Hom.op_inj (map_comp_eq_of_isIso (M.bredonCohomology n).rightOp P.cylinderProj
    (P.cylinderIncl_proj 0) (P.cylinderIncl_proj 1) (isIso_op _) F)

/-! ### Excision -/

section Excision

variable (P) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)

/-- The set of `G`-maps with values in a subset. -/
def homInto (S : Action FintypeCat.{u} G) (V : Set P.carrier) : Set (S.V →[G] P.carrier) :=
  {f | ∀ s, f s ∈ V}

omit [Finite G] in
variable {P} in
theorem isOpen_homInto {S : Action FintypeCat.{u} G} {V : Set P.carrier} (hV : IsOpen V) :
    IsOpen (homInto P S V) := by
  have : homInto P S V = ⋂ s, (fun f : S.V →[G] P.carrier => f s) ⁻¹' V := by
    ext f
    simp [homInto]
  rw [this]
  exact isOpen_iInter_of_finite fun s => hV.preimage (continuous_eval_hom s)

omit [Finite G] in
theorem isInducing_coe_hom (S : Action FintypeCat.{u} G) :
    Topology.IsInducing fun (f : S.V →[G] P.carrier) s => f s :=
  ⟨rfl⟩

omit [Finite G] in
theorem isEmbedding_homMap_exciseIncl (S : Action FintypeCat.{u} G) :
    Topology.IsEmbedding (homMap (𝟙 S) (P.exciseIncl A hA)) := by
  refine ⟨?_, fun α β h => MulActionHom.ext fun s => Subtype.ext
    (DFunLike.congr_fun (F := S.V →[G] P.carrier) h s)⟩
  refine ((isInducing_coe_hom P S).of_comp_iff).1 ?_
  have h : Topology.IsInducing (P.exciseIncl A hA).toMap := ⟨rfl⟩
  exact (Topology.IsInducing.piMap fun _ : S.V => h).comp (isInducing_coe_hom (P.excise A hA) S)

omit [Finite G] in
include hA in
theorem homInto_union (hAU : closure A ⊆ interior P.sub) (S : OrbitSets G)
    (f : S.obj.V →[G] P.carrier) :
    f ∈ homInto P S.obj (interior P.sub) ∨ f ∈ homInto P S.obj (closure A)ᶜ := by
  obtain ⟨s₀, hs₀⟩ := S.property
  have hcl : ∀ (g : G), ∀ x ∈ closure A, g • x ∈ closure A := fun g x hx =>
    map_mem_closure (continuous_const_smul g) hx (hA g)
  by_cases h : f s₀ ∈ closure A
  · refine Or.inl fun s => hAU ?_
    obtain ⟨g, rfl⟩ := hs₀ s
    rw [map_smul]
    exact hcl g _ h
  · refine Or.inr fun s hs => h ?_
    obtain ⟨g, rfl⟩ := hs₀ s
    rw [map_smul] at hs
    simpa using hcl g⁻¹ _ hs

omit [Finite G] in
theorem exists_homMap_exciseIncl {S : Action FintypeCat.{u} G} {f : S.V →[G] P.carrier}
    (hf : f ∈ homInto P S (closure A)ᶜ) :
    ∃ α : S.V →[G] (P.excise A hA).carrier, homMap (𝟙 S) (P.exciseIncl A hA) α = f :=
  ⟨⟨fun s => ⟨f s, fun h => hf s (subset_closure h)⟩, fun g s => Subtype.ext (map_smul f g s)⟩,
    rfl⟩

omit [Finite G] in
theorem isIso_fixedPairMap_exciseIncl (hAU : closure A ⊆ interior P.sub) (S : OrbitSets G)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) (P.exciseIncl A hA))
      TopPair.intCoeff.{u} n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover TopPair.intCoeff.{u}
    (fixedPairMap (𝟙 S.obj) (P.exciseIncl A hA)) ?_ ?_
    (fun b : Bool => homInto P S.obj (bif b then interior P.sub else (closure A)ᶜ)) ?_ ?_ ?_ n
  · rw [fixedPairMap_fst]
    exact isEmbedding_homMap_exciseIncl P A hA S.obj
  · intro α hα
    rw [TopPair.range_ofSubset_map] at hα ⊢
    rw [fixedPairMap_fst] at hα
    exact hα
  · intro b
    refine isOpen_homInto ?_
    cases b
    · exact isClosed_closure.isOpen_compl
    · exact isOpen_interior
  · rw [Set.eq_univ_iff_forall]
    intro f
    rcases homInto_union P A hA hAU S f with h | h
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  · intro b
    cases b
    · refine Or.inr fun f hf => ?_
      rw [fixedPairMap_fst]
      exact exists_homMap_exciseIncl P A hA hf
    · refine Or.inl fun f hf => ?_
      rw [TopPair.range_ofSubset_map]
      exact fun s => interior_subset (hf s)

/-- **Excision for Bredon homology**: `H_n(X ∖ A, U ∖ A; M) ≅ H_n(X, U; M)` for an invariant
subset `A` whose closure lies in the interior of `U`. -/
theorem isIso_bredonHomology_excision (hAU : closure A ⊆ interior P.sub) (n : ℕ) :
    IsIso ((M.bredonHomology n).map (P.exciseIncl A hA)) :=
  M.isIso_bredonHomology_map _ (isIso_fixedPairMap_exciseIncl P A hA hAU) n

/-- **Excision for Bredon cohomology**: `H^n(X, U; M) ≅ H^n(X ∖ A, U ∖ A; M)` for an invariant
subset `A` whose closure lies in the interior of `U`. -/
theorem isIso_bredonCohomology_excision (hAU : closure A ⊆ interior P.sub) (n : ℕ) :
    IsIso ((M.bredonCohomology n).map (P.exciseIncl A hA).op) :=
  M.isIso_bredonCohomology_map _ (isIso_fixedPairMap_exciseIncl P A hA hAU) n

end Excision

end MackeyFunctor

end TopComb
