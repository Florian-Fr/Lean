module

public import TopComb.Smith.Singular
public import TopComb.Smith.PairSequence
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Isomorphisms
import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import all TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
import all TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative simplicial homology and relative singular homology

For a complex `K` with linearly ordered vertices and a set `S` of vertices, the relative
simplicial homology `H_n(K, K|S; k)` of `K` modulo its full subcomplex on `S` has the same rank
over a field `k` as the relative singular homology `H_n(|K|, |K|S|; k)`, where `|K|S|` is the set
of points of `|K|` supported on `S` (`Smith.rank_relHomology_restrictSubcomplex`).

The comparison runs through the long exact sequences of the two pairs. The comparison of
simplicial with singular homology (TauCeti's `orderedSimplicialHomologyIsoSingularHomology`) is
natural for simplicial maps increasing on every simplex
(`Smith.orderedSimplicialHomologyIsoSingularHomology_naturality`), so it identifies the maps
`H_n(K|S) → H_n(K)` and `H_n(|K|S|) → H_n(|K|)`. Over a field, the rank of the relative group is
`rk coker(H_n(K|S) → H_n(K)) + rk ker(H_{n−1}(K|S) → H_{n−1}(K))`
(`Smith.rank_eq_of_range_eq_ker`), on both sides.

Relative singular homology `H_n(X, A; R)` of a space and a subset is TauCeti's singular homology
of the pair `TopPair.ofSubset A` (`Smith.singularPairHomology`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith
section Rank

universe u

variable {k : Type u} [DivisionRing k] {A B C A' B' A₂ B₂ : Type u} [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup A₂]
  [AddCommGroup B₂] [Module k A] [Module k B] [Module k C] [Module k A'] [Module k B']
  [Module k A₂] [Module k B₂]

open LinearMap in
/-- **The rank of the middle of an exact sequence** `A → B → C → A' → B'` of vector spaces:
`rk C = rk (B ⧸ im(A → B)) + rk ker(A' → B')`. -/
theorem rank_eq_of_range_eq_ker (i : A →ₗ[k] B) (π : B →ₗ[k] C) (δ : C →ₗ[k] A')
    (i' : A' →ₗ[k] B') (h₁ : range i = ker π) (h₂ : range π = ker δ) (h₃ : range δ = ker i') :
    Module.rank k C = Module.rank k (B ⧸ range i) + Module.rank k (ker i') := by
  rw [← δ.rank_range_add_rank_ker, h₃, ← h₂, add_comm, h₁]
  rw [π.quotKerEquivRange.rank_eq]

open LinearMap in
/-- **The rank of the end of an exact sequence** `A → B → C → 0` of vector spaces:
`rk C = rk (B ⧸ im(A → B))`. -/
theorem rank_eq_of_range_eq_ker_of_surjective (i : A →ₗ[k] B) (π : B →ₗ[k] C)
    (h₁ : range i = ker π) (hπ : Function.Surjective π) :
    Module.rank k C = Module.rank k (B ⧸ range i) := by
  rw [h₁, (π.quotKerEquivOfSurjective hπ).rank_eq]

open LinearMap in
/-- Isomorphic maps have cokernels of the same rank. -/
theorem rank_quotient_range_congr (eA : A ≃ₗ[k] A₂) (eB : B ≃ₗ[k] B₂) {i : A →ₗ[k] B}
    {i₂ : A₂ →ₗ[k] B₂} (h : i₂ ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ i) :
    Module.rank k (B ⧸ range i) = Module.rank k (B₂ ⧸ range i₂) := by
  have hr : (range i).map eB.toLinearMap = range i₂ := by
    rw [← range_comp, ← h, range_comp_of_range_eq_top _ eA.range]
  exact (Submodule.Quotient.equiv _ _ eB hr).rank_eq

open LinearMap in
/-- Isomorphic maps have kernels of the same rank. -/
theorem rank_ker_congr (eA : A ≃ₗ[k] A₂) (eB : B ≃ₗ[k] B₂) {i : A →ₗ[k] B}
    {i₂ : A₂ →ₗ[k] B₂} (h : i₂ ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ i) :
    Module.rank k (ker i) = Module.rank k (ker i₂) := by
  have hk : (ker i).map eA.toLinearMap = ker i₂ := by
    have : ker i = (ker i₂).comap eA.toLinearMap := by
      rw [← ker_comp, h, LinearEquiv.ker_comp]
    rw [this, Submodule.map_comap_eq_of_surjective eA.surjective]
  exact (eA.ofSubmodules _ _ hk).rank_eq
end Rank

section Naturality

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (K : AbstractSimplicialComplex ι)
  (L : AbstractSimplicialComplex κ)
  (f : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex)
  (R : Type) [Ring R]

/-- **The comparison of simplicial with singular homology is natural** for simplicial maps
increasing on every simplex: `H_n(L) → H_n(K)` corresponds to the map induced by the realization
`|L| → |K|`. -/
theorem orderedSimplicialHomologyIsoSingularHomology_naturality
    (hf : ∀ n (c : RealizationCell L n), StrictMonoOn f (↑c.1.1 : Set κ)) (n : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) n ≫
        (orderedSimplicialHomologyIsoSingularHomology K R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology L R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom f.realizationMap) := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  have h1 := f.cellularChainComplexRealizationIso_hom_naturality hf R
  have h1' : orderedSimplicialChainComplexMap R f ≫ (cellularChainComplexRealizationIso K R).inv =
      (cellularChainComplexRealizationIso L R).inv ≫ cellularChainComplexMap
        (Set.univ : Set L.Realization) (Set.univ : Set K.Realization) f.isCellular_realizationMap
        (ModuleCat.of R R) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have h2 := cellularSingularHomologyIsoOfCWComplex_hom_naturality
    (Set.univ : Set L.Realization) (Set.univ : Set K.Realization) f.isCellular_realizationMap
    (ModuleCat.of R R) n
  simp only [orderedSimplicialHomologyIsoSingularHomology, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, Iso.symm_hom, cellularSingularHomologyIsoUniv_hom]
  rw [← HomologicalComplex.homologyMap_comp_assoc, h1', HomologicalComplex.homologyMap_comp,
    Category.assoc, reassoc_of% h2, ← Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.map_comp]
  rfl

/-- The identification `C(K, ∅) ≅ C(K)` of relative with ordered chains is natural. -/
theorem relChainComplexMap_comp_relChainComplexBotIso_hom
    (hf : ∀ ⦃s : Finset κ⦄, s ∈ (⊥ : PreAbstractSimplicialComplex κ) →
      s.image f ∈ (⊥ : PreAbstractSimplicialComplex ι)) :
    relChainComplexMap R f hf ≫ (relChainComplexBotIso K R).hom =
      (relChainComplexBotIso L R).hom ≫ orderedSimplicialChainComplexMap R f := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h : ∀ y : RelChain L ⊥ R n, RelChain.incl R n (RelChain.map R f hf n y) =
      OrderedSimplicialChain.map R f n (RelChain.incl R n y) := fun y => by
    rw [RelChain.map, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (RelChain.botLinearEquiv (K := K) R n).right_inv _
  exact h x

end Naturality

section Classical

attribute [local instance] Classical.decEq

/-- The realized vertex inclusion pushes the barycentric coordinates forward. -/
theorem restrictInclusion_realizationMap_val {ι : Type} (K : AbstractSimplicialComplex ι)
    (S : Set ι) (y : (K.restrict S).Realization) :
    ((K.restrictInclusion S).realizationMap y).1 = Finsupp.mapDomain Subtype.val y.1 := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_restrictInclusion]

end Classical

section Polyhedron

variable {ι : Type} (K : AbstractSimplicialComplex ι) (S : Set ι)

/-- The polyhedron `|K|S|` of the full subcomplex on `S`: the points of `|K|` supported on `S`. -/
def restrictPolyhedron : Set K.Realization := {x | (x.1.support : Set ι) ⊆ S}

end Polyhedron

section Pair

variable {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (S : Set ι) (k : Type)
  [Field k]

/-- Relative singular homology `H_n(X, A; R)` of a space and a subset. -/
abbrev singularPairHomology (R : Type) [Ring R] (X : Type) [TopologicalSpace X] (A : Set X)
    (n : ℕ) : ModuleCat.{0} R :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularHomology (ModuleCat.of R R) n

/-- The comparison with singular homology carries `H_n(K|S) → H_n(K)` to the map induced by the
realization `|K|S| → |K|`. -/
theorem homologyMap_pairInclusion_comp (n : ℕ) :
    HomologicalComplex.homologyMap (pairInclusion K S k) n ≫
        (relHomologyBotIsoSingularHomology k K n).hom =
      (relHomologyBotIsoSingularHomology k (K.restrict S) n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
          (ModuleCat.of k k)).map (TopCat.ofHom (restrictIncl K S).realizationMap) := by
  have h1 := relChainComplexMap_comp_relChainComplexBotIso_hom K (K.restrict S)
    (restrictIncl K S) k restrictInclusion_mapsTo
  have h2 := orderedSimplicialHomologyIsoSingularHomology_naturality K (K.restrict S)
    (restrictIncl K S) k (fun _ c => by simpa using (Subtype.strictMono_coe _).strictMonoOn _) n
  simp only [relHomologyBotIsoSingularHomology, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp_assoc, pairInclusion, h1,
    HomologicalComplex.homologyMap_comp, Category.assoc, h2, Category.assoc]


/-- The realization of `K|S → K` is the restriction homeomorphism `|K|S| ≅ |K|S|` followed by
the inclusion. -/
theorem realizationMap_restrictIncl (x : (K.restrict S).Realization) :
    (restrictIncl K S).realizationMap x = (K.restrictRealizationHomeomorph S x).1 := by
  rw [restrictRealizationHomeomorph_apply]
  refine Subtype.ext ((PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x).trans
    (restrictInclusion_realizationMap_val K S x).symm)

/-- **Relative simplicial homology of a full subcomplex is relative singular homology**: for the
full subcomplex `K|S`, `H_n(K, K|S; k) ≅ H_n(|K|, |K|S|; k)` have the same rank over a field `k`,
where `|K|S|` is the set of points of `|K|` supported on `S`. -/
theorem rank_relHomology_restrictSubcomplex (n : ℕ) :
    Module.rank k ((relChainComplex K (restrictSubcomplex K S) k).homology n) =
      Module.rank k (singularPairHomology k K.Realization (restrictPolyhedron K S) n) := by
  let P := TopPair.ofSubset (X := TopCat.of K.Realization) (restrictPolyhedron K S)
  have hse := pairShortComplex_shortExact (K := K) (S := S) k
  let φ : (K.restrict S).Realization ≃ₜ restrictPolyhedron K S :=
    (K.restrictRealizationHomeomorph S).trans (Homeomorph.refl _)
  let eA : ∀ m, (relChainComplex (K.restrict S) ⊥ k).homology m ≃ₗ[k]
      singularHomologyModule k (restrictPolyhedron K S) m := fun m =>
    (relHomologyBotEquivSingular k (K.restrict S) m).trans (singularHomologyEquivOfHomeomorph k φ m)
  let eB : ∀ m, (relChainComplex K ⊥ k).homology m ≃ₗ[k]
      singularHomologyModule k K.Realization m := fun m =>
    relHomologyBotEquivSingular k K m
  have sq : ∀ m, (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of k k) m).hom ∘ₗ
      (eA m).toLinearMap = (eB m).toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (pairInclusion K S k) m).hom := by
    intro m
    have h := homologyMap_pairInclusion_comp K S k m
    have hmap : TopCat.ofHom (restrictIncl K S).realizationMap =
        (TopCat.isoOfHomeo φ).hom ≫ P.map := by
      refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
      exact realizationMap_restrictIncl K S x
    rw [hmap] at h
    erw [Functor.map_comp] at h
    refine LinearMap.ext fun x => ?_
    exact (congrArg (fun f => ModuleCat.Hom.hom f x) h).symm
  let T := pairShortComplex K S k
  have e₂ := fun m => (hse.homology_exact₂ m).moduleCat_range_eq_ker
  have e₃ := fun m => (hse.homology_exact₃ (m + 1) m rfl).moduleCat_range_eq_ker
  have e₁ := fun m => (hse.homology_exact₁ (m + 1) m rfl).moduleCat_range_eq_ker
  have f₂ := fun m =>
    (P.singularHomology_exact_space (ModuleCat.of k k) m).moduleCat_range_eq_ker
  have f₃ := fun m =>
    (P.singularHomology_exact_relative (ModuleCat.of k k) (m + 1) m).moduleCat_range_eq_ker
  have f₁ := fun m =>
    (P.singularHomology_exact_subspace (ModuleCat.of k k) (m + 1) m).moduleCat_range_eq_ker
  cases n with
  | zero =>
    have : Epi (T.g.f 0) :=
      (ModuleCat.epi_iff_surjective _).mpr (pairProjection_surjective (K := K) (S := S) k)
    have : Epi (HomologicalComplex.homologyMap T.g 0) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel T.g 0 (fun j => by simp)
    have hs := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap T.g 0)).mp this
    have ht := (ModuleCat.epi_iff_surjective (P.singularHomologyπ (ModuleCat.of k k) 0)).mp
      inferInstance
    refine (rank_eq_of_range_eq_ker_of_surjective _ _ (e₂ 0) hs).trans
      ((rank_quotient_range_congr (eA 0) (eB 0) (sq 0)).trans
        (rank_eq_of_range_eq_ker_of_surjective _ _ (f₂ 0) ht).symm)
  | succ m =>
    refine (rank_eq_of_range_eq_ker _ _ _ _ (e₂ (m + 1)) (e₃ m) (e₁ m)).trans
      (Eq.trans ?_ (rank_eq_of_range_eq_ker _ _ _ _ (f₂ (m + 1)) (f₃ m) (f₁ m)).symm)
    exact congrArg₂ (· + ·) (rank_quotient_range_congr (eA _) (eB _) (sq _))
      (rank_ker_congr (eA m) (eB m) (sq m))

/-- `H_n(K, K|S; k)` and `H_n(|K|, |K|S|; k)` have the same `ℕ∞`-valued rank. -/
theorem rankENat_relHomology_restrictSubcomplex (n : ℕ) :
    rankENat k ((relChainComplex K (restrictSubcomplex K S) k).homology n) =
      rankENat k (singularPairHomology k K.Realization (restrictPolyhedron K S) n) :=
  congrArg Cardinal.toENat (rank_relHomology_restrictSubcomplex K S k n)

end Pair

section Transport

variable (R : Type) [Ring R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y}

/-- A homeomorphism of pairs induces isomorphisms of relative singular homology. -/
def singularPairHomologyEquivOfHomeomorph (e : X ≃ₜ Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) :
    singularPairHomology R X A n ≃ₗ[R] singularPairHomology R Y B n :=
  (TopPair.singularHomologyMapIso (R := ModuleCat.of R R)
    (TopPair.ofSubsetIso (X := TopCat.of X) (Y := TopCat.of Y) e h) n).toLinearEquiv

end Transport

end TopComb.Smith
