module

public import TopComb.Cohomology.DualitySmallChains
public import TopComb.Cohomology.CapSingularCover

@[expose] public section

/-! # Relative chains subordinate to an open cover and compact supports -/

noncomputable section

open CategoryTheory Limits HomologicalComplex TopCat

universe w v u

namespace TopComb

/-- A relative class supported on `K ∪ L`, with `K ⊆ U` and `L ⊆ V`, has
a cycle representative split between `U \ L`, `V \ K`, and `U ∩ V`. -/
theorem exists_relativeHomology_split_of_two_open_members
    {k : Type u} [Ring k] {X : TopCat.{0}} (R : ModuleCat.{0} k)
    {U V K L : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hK : IsClosed K) (hL : IsClosed L) (hKU : K ⊆ U) (hLV : L ⊆ V) (n : ℕ)
    (a : ↑((TopPair.ofSubset (K ∪ L)ᶜ).singularHomology (C := ModuleCat.{0} k) R n)) :
    ∃ (x : ((toSSet.obj (of ↥(U \ L))).chainComplex R).X n)
      (y : ((toSSet.obj (of ↥(V \ K))).chainComplex R).X n)
      (w : ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).X n)
      (z : ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).cycles n),
      ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplexπ R).f n
        ((SSet.chainComplexMap (singularSubtype (U \ L)) R).f n x +
          (SSet.chainComplexMap (singularSubtype (V \ K)) R).f n y +
          (SSet.chainComplexMap (singularSubtype (U ∩ V)) R).f n w) =
        ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).iCycles n z ∧
      ((TopPair.ofSubset (K ∪ L)ᶜ).singularChainComplex R).homologyπ n z = a := by
  let P := TopPair.ofSubset (K ∪ L)ᶜ
  let W : Fin 3 → Set P.fst := ![U \ L, V \ K, U ∩ V]
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    fin_cases i
    · exact hU.sdiff hL
    · exact hV.sdiff hK
    · exact hU.inter hV
  have hcover : ⋃ i, W i = Set.univ := by
    refine Set.eq_univ_of_forall fun m => ?_
    have hm : m ∈ U ∪ V := hUV.symm ▸ Set.mem_univ m
    by_cases hmu : m ∈ U
    · by_cases hmv : m ∈ V
      · exact Set.mem_iUnion.2 ⟨2, show m ∈ U ∩ V from ⟨hmu, hmv⟩⟩
      · exact Set.mem_iUnion.2 ⟨0, show m ∈ U \ L from ⟨hmu, fun hmL => hmv (hLV hmL)⟩⟩
    · exact Set.mem_iUnion.2 ⟨1, show m ∈ V \ K from ⟨hm.resolve_left hmu, fun hmK => hmu (hKU hmK)⟩⟩
  have hcov := exists_relativeHomology_decomposition_of_finite_open_cover R P
    (ι := Fin 3) W hW hcover n a
  obtain ⟨c, z, hz, hclass⟩ := hcov
  refine ⟨c 0, c 1, c 2, z, ?_, hclass⟩
  let t (i : Fin 3) : ((toSSet.obj X).chainComplex R).X n :=
    ((SSet.chainComplexMap (singularSubtype (W i)) R).f n).hom (c i)
  exact (congrArg (((P.singularChainComplexπ R).f n).hom) (Fin.sum_univ_three t)).symm.trans hz

/-- The boundary of an absolute lift of a relative cycle has a lift in the
chain complex of the relative subspace. -/
theorem exists_singular_boundary_lift_of_relative_cycle
    {k : Type u} [Ring k] {X : TopCat.{w}} (R : ModuleCat.{max w v} k)
    (A : Set X) (n : ℕ)
    (c : ((toSSet.obj X).chainComplex R).X (n + 1))
    (z : ((TopPair.ofSubset A).singularChainComplex R).cycles (n + 1))
    (hz : ((TopPair.ofSubset A).singularChainComplexπ R).f (n + 1) c =
      ((TopPair.ofSubset A).singularChainComplex R).iCycles (n + 1) z) :
    ∃ dz : ((toSSet.obj (of ↥A)).chainComplex R).X n,
      ((toSSet.obj X).chainComplex R).d (n + 1) n c =
        (SSet.chainComplexMap (singularSubtype A) R).f n dz := by
  let P := TopPair.toSSetPair.obj (TopPair.ofSubset A)
  let Q := P.chainComplex R
  let π := P.chainComplexπ R
  have hp : π.f n (((toSSet.obj X).chainComplex R).d (n + 1) n c) = 0 := by
    have hm := Hom.comm_apply π (n + 1) n c
    exact hm.symm.trans ((congrArg (Q.d (n + 1) n ·) hz).trans (Q.moduleCat_d_iCycles_apply (n + 1) n z))
  have hex := (P.chainComplexXSplitting R n).exact
  obtain ⟨dz, hdz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex _ hp
  exact ⟨dz, hdz.symm⟩

end TopComb
