module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TopComb.PersistenceModules.PersistentHomology
public import TopComb.PersistenceModules.SimplexBars

/-!
# Simplicial and singular persistent homology modulo two

The persistent homology of a filtered simplicial complex is defined by the singular homology of the
realizations (`homologyModule`) or, modulo two, by the simplicial chain complexes
(`PreAbstractSimplicialComplex.persistentHomologyDiagram`). The two persistence modules are
isomorphic (`homologyModuleIso`). So the pairing of simplices describes the bars of the persistent
homology of the realizations (`nonempty_simplexDecomposition_homologyModule`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set PreAbstractSimplicialComplex TopComb.Persistence AlgebraicTopology
open AbstractSimplicialComplex (RealizationCell)
open TauCeti (OrderedSimplicialChain orderedSimplicialChainComplex orderedSimplicialChainComplexMap
  orderedSimplicialChainComplex_X)
open scoped Classical

namespace TopComb.PersistenceModules

variable {X : Type} {K L : PreAbstractSimplicialComplex X}

/-- An auxiliary linear order of the vertices of a complex, induced by a well-order of the ambient
set. -/
abbrev vertexOrder (K : PreAbstractSimplicialComplex X) : LinearOrder (vertexSet K) :=
  letI o : LinearOrder (vertexSet K) :=
    @LinearOrder.lift' _ _ (linearOrderOfSTO WellOrderingRel) Subtype.val Subtype.val_injective
  { o with
    toDecidableEq := fun a b ↦ Subtype.instDecidableEq a b
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      rw [o.compare_eq_compareOfLessAndEq]
      congr }

attribute [local instance] vertexOrder

/-- A cell of the realization of a complex, as a simplex. -/
def cellSimplex {n : ℕ} (c : RealizationCell (onVertices K) n) : K.Simplex n :=
  ⟨c.1.1.image Subtype.val, mem_onVertices.1 c.1.2, by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact c.2⟩

theorem cellSimplex_bijective (n : ℕ) :
    Function.Bijective (cellSimplex : RealizationCell (onVertices K) n → K.Simplex n) := by
  constructor
  · intro c d h
    exact Subtype.ext (Subtype.ext
      (Finset.image_injective Subtype.val_injective (congrArg Subtype.val h)))
  · rintro ⟨σ, hσ, hn⟩
    have hv : ∀ x ∈ σ, x ∈ vertexSet K := fun x hx ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
    have himg : (σ.subtype (· ∈ vertexSet K)).image Subtype.val = σ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hv x hx⟩, hx, rfl⟩⟩
    refine ⟨⟨⟨σ.subtype (· ∈ vertexSet K), mem_onVertices.2 (himg.symm ▸ hσ)⟩, ?_⟩,
      Subtype.ext himg⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hn]

theorem cellSimplex_subset_iff {n m : ℕ} {c : RealizationCell (onVertices K) n}
    {d : RealizationCell (onVertices K) m} :
    (cellSimplex d).1 ⊆ (cellSimplex c).1 ↔ d.1.1 ⊆ c.1.1 :=
  Finset.image_subset_image_iff Subtype.val_injective

/-- The identification of ordered chains modulo two with chains of simplices. -/
def chainComparison (K : PreAbstractSimplicialComplex X) (n : ℕ) :
    OrderedSimplicialChain (onVertices K) (ZMod 2) n ≃ₗ[ZMod 2] K.ZModTwoChain n :=
  Finsupp.domLCongr (Equiv.ofBijective _ (cellSimplex_bijective n))

theorem chainComparison_single {n : ℕ} (c : RealizationCell (onVertices K) n) (a : ZMod 2) :
    chainComparison K n (Finsupp.single c a) = Finsupp.single (cellSimplex c) a :=
  Finsupp.domLCongr_single _ _ _

theorem chainComparison_apply {n : ℕ} (x : OrderedSimplicialChain (onVertices K) (ZMod 2) n)
    (c : RealizationCell (onVertices K) n) : chainComparison K n x (cellSimplex c) = x c := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
  | single d a =>
    rw [chainComparison_single, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (cellSimplex_bijective n).1.eq_iff rfl rfl

theorem chainComparison_boundary (n : ℕ) :
    (chainComparison K n).toLinearMap ∘ₗ OrderedSimplicialChain.boundary (ZMod 2) n =
      K.zmodTwoBoundary n ∘ₗ (chainComparison K (n + 1)).toLinearMap := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring (Finsupp.ext fun τ ↦ ?_)
  obtain ⟨d, rfl⟩ := (cellSimplex_bijective n).2 τ
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
  rw [chainComparison_apply, OrderedSimplicialChain.boundary_single_one, chainComparison_single,
    zmodTwoBoundary_single, one_smul]
  by_cases h : d.1.1 ⊆ c.1.1
  · rw [zmodTwoBoundaryCell_apply_of_subset (cellSimplex_subset_iff.2 h)]
    exact h2 _ ((OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff _ c d).2 h)
  · rw [zmodTwoBoundaryCell_apply_of_not_subset (mt cellSimplex_subset_iff.1 h)]
    exact OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ c d h

theorem strictMonoOn_onVerticesMap_id (h : ∀ σ ∈ L, σ.image id ∈ K) (s : Set (vertexSet L)) :
    StrictMonoOn (onVerticesMap id h) s := by
  intro x _ y _ hxy
  exact hxy

theorem chainComparison_map (hLK : L ≤ K) (h : ∀ σ ∈ L, σ.image id ∈ K) (n : ℕ) :
    (chainComparison K n).toLinearMap ∘ₗ
        OrderedSimplicialChain.map (ZMod 2) (onVerticesMap id h) n =
      zmodTwoChainMap hLK n ∘ₗ (chainComparison L n).toLinearMap := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
  rw [OrderedSimplicialChain.map_single_of_strictMonoOn _ _ (strictMonoOn_onVerticesMap_id h _),
    chainComparison_single, chainComparison_single, zmodTwoChainMap_single]
  refine congrArg (Finsupp.single · 1) (Subtype.ext ?_)
  have hmap : (c.map (onVerticesMap id h) (strictMonoOn_onVerticesMap_id h _).injOn).1.1 =
      c.1.1.image (onVerticesMap id h) :=
    Finset.coe_injective (by rw [RealizationCell.coe_map_face, Finset.coe_image])
  refine (congrArg (Finset.image Subtype.val) hmap).trans ?_
  rw [Finset.image_image]
  rfl

/-- The comparison of the chain complexes of a simplicial complex modulo two. -/
def chainComplexComparison (K : PreAbstractSimplicialComplex X) :
    orderedSimplicialChainComplex (onVertices K) (ZMod 2) ≅ K.zmodTwoChainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (orderedSimplicialChainComplex_X (ZMod 2) n) ≪≫
      (chainComparison K n).toModuleIso ≪≫ eqToIso (K.zmodTwoChainComplex_X n).symm) (by
    rintro i j rfl
    simp only [Iso.trans_hom, eqToIso.hom, TauCeti.orderedSimplicialChainComplex_d,
      zmodTwoChainComplex_d, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (chainComparison_boundary j).symm)

theorem chainComplexComparison_naturality (hLK : L ≤ K) (h : ∀ σ ∈ L, σ.image id ∈ K) :
    orderedSimplicialChainComplexMap (ZMod 2) (onVerticesMap id h) ≫
        (chainComplexComparison K).hom =
      (chainComplexComparison L).hom ≫ zmodTwoChainComplexMap hLK := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simp only [HomologicalComplex.comp_f, TauCeti.orderedSimplicialChainComplexMap_f,
    chainComplexComparison, HomologicalComplex.Hom.isoOfComponents_hom_f, Iso.trans_hom,
    eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact ModuleCat.hom_ext (chainComparison_map hLK h n)

private theorem naturality_aux {C : Type*} [Category* C] {A A' B B' M M' : C} {S : A ⟶ A'}
    {i : B ≅ A} {i' : B' ≅ A'} {o : B ⟶ B'} {e : B ≅ M} {e' : B' ≅ M'} {z : M ⟶ M'}
    (h1 : o ≫ i'.hom = i.hom ≫ S) (h2 : o ≫ e'.hom = e.hom ≫ z) :
    S ≫ (i'.symm ≪≫ e').hom = (i.symm ≪≫ e).hom ≫ z := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← h2, Iso.symm_hom, Iso.symm_hom,
    Iso.eq_inv_comp, ← reassoc_of% h1, Iso.hom_inv_id_assoc]

variable {P : Type*} [LinearOrder P] {F : P → PreAbstractSimplicialComplex X}

/-- **Simplicial and singular persistent homology agree modulo two.** The persistent homology of the
realizations of a filtered simplicial complex, with coefficients in the field with two elements, is
isomorphic to the persistence module of the homology of the simplicial chain complexes. -/
def homologyModuleIso (hF : Monotone F) (n : ℕ) :
    homologyModule (ZMod 2) F hF n ≅ hF.functor ⋙ zmodTwoHomologyFunctor X n :=
  NatIso.ofComponents (fun p ↦
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology (onVertices (F p)) (ZMod 2) n).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (chainComplexComparison (F p)))
    fun {p q} a ↦ by
      have h := image_id_mem_of_le F hF (leOfHom a)
      have h2 := congrArg (HomologicalComplex.homologyMap · n)
        (chainComplexComparison_naturality (hF (leOfHom a)) h)
      simp only [HomologicalComplex.homologyMap_comp] at h2
      exact naturality_aux
        (AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality
          (onVerticesMap id h) (fun m c ↦ strictMonoOn_onVerticesMap_id h _) (ZMod 2) n) h2

/-- The barcode of the persistent homology modulo two of the realizations of the sublevel complexes
of a weight function: a pair `(σ, τ)` of simplices gives the bar `[w σ, w τ)`, and a positive
simplex `σ` without a partner gives the bar `[w σ, ∞)`. -/
theorem nonempty_simplexDecomposition_homologyModule {Q : Type*} [LinearOrder Q]
    (hK : K.faces.Finite) {w : Finset X → Q} (hw : K.IsFaceMonotone w) {p : Finset X → P}
    (hp : InjOn p K.faces) (hpw : ∀ σ ∈ K, ∀ τ ∈ K, w σ < w τ → p σ < p τ) (n : ℕ) :
    Nonempty (IntervalDecomposition
      (homologyModule (ZMod 2) (K.weightSublevel hw) (fun _ _ ↦ K.weightSublevel_mono hw) n)
      fun σ : {σ : K.Simplex n // IsPositive p σ} ↦ simplexBar w p σ.1) :=
  (nonempty_simplexDecomposition hK hw hp hpw n).map fun D ↦
    D.ofIso (homologyModuleIso (fun _ _ ↦ K.weightSublevel_mono hw) n).symm

end TopComb.PersistenceModules
