module

public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TopComb.Trisp.Cohomology

/-!
# Chapter 3, Section 5: Functoriality of simplicial homology and cohomology

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.5, pp. 55–56: Remarks 3.34, 3.35 and
3.36.

The chain groups of an abstract simplicial complex `K` are the free modules on the simplices, where
a simplex is oriented by a linear order of the vertices of `K`. For a tuple `v` of vertices that
span a simplex, `tupleChain R v` is the oriented simplex `[v₀, …, vₙ]`; it is zero if two of the
vertices are equal. A simplicial map need not preserve the orders.

A trisp map from `S` to `T` is a `TrispMap S T`, and `F.toHom` is the corresponding map of
simplicial sets.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopComb TopComb.GluingData TauCeti

open scoped Simplicial

universe v u u'

namespace CombinatorialAlgebraicTopology

/-! ### Simplicial maps of abstract simplicial complexes -/

section Complexes

open PreAbstractSimplicialComplex

variable {V W Z : Type u} [LinearOrder V] [LinearOrder W] [LinearOrder Z]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
  {P : AbstractSimplicialComplex Z} (R : Type u) [Ring R]

/-- **Remark 3.34** (p. 55): the maps on chains and on homology that are induced by simplicial maps
of abstract simplicial complexes are functorial: the identity map induces the identity map, and a
composition of two maps induces the composition of the induced maps. The induced map of chains sends
`[v₀, …, vₙ]` to `[f v₀, …, f vₙ]`. -/
theorem remark_3_34 (f : SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (g : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) :
    (∀ (n : ℕ) (v : Fin (n + 1) → V), Finset.univ.image v ∈ K →
      OrderedSimplicialChain.map R f n (OrderedSimplicialChain.tupleChain R v) =
        OrderedSimplicialChain.tupleChain R (f ∘ v)) ∧
    orderedSimplicialChainComplexMap R (SimplicialMap.id K.toPreAbstractSimplicialComplex) = 𝟙 _ ∧
    orderedSimplicialChainComplexMap R (g.comp f) =
      orderedSimplicialChainComplexMap R f ≫ orderedSimplicialChainComplexMap R g ∧
    ∀ n, HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R
        (SimplicialMap.id K.toPreAbstractSimplicialComplex)) n = 𝟙 _ ∧
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R (g.comp f)) n =
        HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) n ≫
          HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R g) n := by
  refine ⟨fun n v hv => OrderedSimplicialChain.map_tupleChain f hv,
    orderedSimplicialChainComplexMap_id R, orderedSimplicialChainComplexMap_comp R f g,
    fun n => ⟨?_, ?_⟩⟩
  · rw [orderedSimplicialChainComplexMap_id, HomologicalComplex.homologyMap_id]
  · rw [orderedSimplicialChainComplexMap_comp, HomologicalComplex.homologyMap_comp]

end Complexes

/-! ### Trisp maps -/

section Homology

variable {S T U : GluingData.{u}} {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A]
  (R : A)

/-- **Remark 3.34** (p. 55), for trisps: the maps on homology that are induced by trisp maps are
functorial. -/
theorem remark_3_34_trisp (F : TrispMap S T) (G : TrispMap T U) (n : ℕ) :
    homologyMap R (TrispMap.id S).toHom n = 𝟙 _ ∧
    homologyMap R (F.comp G).toHom n = homologyMap R F.toHom n ≫ homologyMap R G.toHom n := by
  constructor
  · rw [TrispMap.toHom_id, homologyMap_id]
  · rw [TrispMap.toHom_comp, homologyMap_comp]

/-- **Remark 3.35** (p. 56): a trisp map `F` from `S` to `T` induces a chain map of the augmented
simplicial chain complexes and hence maps of the reduced homology groups, in the same direction. The
chain map is the identity on the summand of the empty simplex. It sends a simplex `s` to the simplex
`F s` if `F s` has the same dimension as `s`, and to zero if `F s` has a smaller dimension. -/
theorem remark_3_35 (F : TrispMap S T) :
    ∃ φ : S.augmentedChainComplex R ⟶ T.augmentedChainComplex R,
      φ.f 0 = 𝟙 R ∧
      (∀ (n : ℕ) (s : S.Simplex n),
        (∀ t : T.Simplex n, F.image s = ofSimplex t →
          (ιChain R s : R ⟶ (S.augmentedChainComplex R).X (n + 1)) ≫ φ.f (n + 1) = ιChain R t) ∧
        (F.dim s < n →
          (ιChain R s : R ⟶ (S.augmentedChainComplex R).X (n + 1)) ≫ φ.f (n + 1) = 0)) ∧
      ∀ n, reducedHomologyMap R F.toHom n = HomologicalComplex.homologyMap φ (n + 1) :=
  ⟨augmentedChainMap R F.toHom, rfl, fun _ s => ⟨fun t h => F.ιChain_chainMap R s t h,
    fun h => F.ιChain_chainMap_eq_zero R s h⟩, fun _ => rfl⟩

/-- **Remark 3.35** (p. 56), functoriality: the identity map induces the identity on reduced
homology, and a composition of trisp maps induces the composition of the induced maps. -/
theorem remark_3_35_functorial (F : TrispMap S T) (G : TrispMap T U) (n : ℕ) :
    reducedHomologyMap R (TrispMap.id S).toHom n = 𝟙 _ ∧
    reducedHomologyMap R (F.comp G).toHom n =
      reducedHomologyMap R F.toHom n ≫ reducedHomologyMap R G.toHom n := by
  constructor
  · rw [TrispMap.toHom_id, reducedHomologyMap_id]
  · rw [TrispMap.toHom_comp, reducedHomologyMap_comp]

end Homology

section Cohomology

variable {S T U : GluingData.{u}} (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- **Remark 3.36** (p. 56): a trisp map `F` from `S` to `T` induces linear maps of the cochain
groups in the opposite direction, which commute with the coboundary maps, and hence maps of the
cohomology groups in the opposite direction. The value of the image of a cochain `c` at a simplex
`s` is `c (F s)` if `F s` has the same dimension as `s`, and zero if `F s` has a smaller
dimension. -/
theorem remark_3_36 (F : TrispMap S T) :
    ∃ φ : ∀ n, (T.Simplex n → M) →ₗ[k] (S.Simplex n → M),
      (∀ (n : ℕ) (c : T.Simplex n → M),
        S.coboundary k M n (φ n c) = φ (n + 1) (T.coboundary k M n c)) ∧
      (∀ (n : ℕ) (c : T.Simplex n → M) (s : S.Simplex n),
        (∀ t : T.Simplex n, F.image s = ofSimplex t → φ n c s = c t) ∧
        (F.dim s < n → φ n c s = 0)) ∧
      ∃ Φ : T.cochains k M ⟶ S.cochains k M, (∀ n, Φ.f n = ModuleCat.ofHom (φ n)) ∧
        ∀ n, cohomologyMap k M F.toHom n = (T.cohomologyCochainsIso k M n).inv ≫
          HomologicalComplex.homologyMap Φ n ≫ (S.cohomologyCochainsIso k M n).hom :=
  ⟨cochainPullback k M F.toHom, fun _ c => coboundary_cochainPullback k M F.toHom c,
    fun _ c s => ⟨fun t h => F.cochainPullback_apply k M c s t h,
      fun h => F.cochainPullback_apply_eq_zero k M c s h⟩,
    cochainMap k M F.toHom, fun _ => rfl, fun _ => rfl⟩

/-- **Remark 3.36** (p. 56), functoriality: the identity map induces the identity on cohomology, and
a composition of trisp maps induces the composition of the induced maps in the opposite order. -/
theorem remark_3_36_functorial (F : TrispMap S T) (G : TrispMap T U) (n : ℕ) :
    cohomologyMap k M (TrispMap.id S).toHom n = 𝟙 _ ∧
    cohomologyMap k M (F.comp G).toHom n =
      cohomologyMap k M G.toHom n ≫ cohomologyMap k M F.toHom n := by
  constructor
  · rw [TrispMap.toHom_id, cohomologyMap_id]
  · rw [TrispMap.toHom_comp, cohomologyMap_comp]

end Cohomology

end CombinatorialAlgebraicTopology
