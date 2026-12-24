module

public import TopComb.Hom.CellularCohomology
public import TopComb.HomPlus.Cochains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# The singular cohomology of `Hom₊(T, G)`

The cochain complex `JoinComplex.cochainComplex R L M` of a subcomplex `L` of the join
`∗_{x ∈ V} Δ^W` computes the singular cohomology of the geometric realization of `L`.

* `JoinComplex.realizationHomeomorph`: the realization of `L` is homeomorphic to the space of the
  complex `JoinComplex.lexCells L` of products of simplices with one factor.
* `JoinComplex.realizationCohomologyIso`: `Hⁿ(|L|; M) ≅ Hⁿ(cochainComplex R L M)`.
* `homPlusCohomologyIso`: the case of the complex `Hom₊(r, s)`, where `r` has no loops.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.2.1, p. 354.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb

namespace JoinComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
  {L : JoinComplex V W}

omit [LinearOrder V] [LinearOrder W] in
theorem sum_eq_one_of_realization {K : AbstractSimplicialComplex (V × W)} (x : K.Realization) :
    ∑ p, x.1 p = 1 := by
  obtain ⟨σ, _, hx⟩ := AbstractSimplicialComplex.mem_realization_iff.1 x.2
  have h := AbstractSimplicialComplex.StandardSimplex.sum_eq_one ⟨x.1, hx⟩
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

omit [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W] in
theorem nonneg_of_realization {K : AbstractSimplicialComplex (V × W)} (x : K.Realization)
    (p : V × W) : 0 ≤ x.1 p := by
  obtain ⟨σ, _, hx⟩ := AbstractSimplicialComplex.mem_realization_iff.1 x.2
  exact AbstractSimplicialComplex.StandardSimplex.nonneg ⟨x.1, hx⟩ p

/-- The barycentric coordinates of a point of the realization, as a point of the space of
`lexCells L`. -/
def realizationToPointSet {K : AbstractSimplicialComplex (V × W)}
    (h : K.toPreAbstractSimplicialComplex = L.toSimplicial) (x : K.Realization) :
    (lexCells L).pointSet := by
  have hx : x.1.support ∈ L.toSimplicial := h ▸ K.support_mem x
  refine ⟨fun _ p => x.1 (ofLex p), fun _ p => nonneg_of_realization x _, fun _ => ?_, ?_⟩
  · exact (Fintype.sum_equiv ofLex _ _ fun _ => rfl).trans (sum_eq_one_of_realization x)
  · refine ⟨fun _ => ⟨lexGraph (fibres x.1.support), ?_⟩, mem_lexCells.2 ⟨_, hx.2, rfl⟩, ?_⟩
    · rw [lexGraph, map_nonempty, graph_fibres]
      exact hx.1
    · intro _ p hp
      rw [mem_lexGraph, mem_fibres]
      exact Finsupp.mem_support_iff.2 hp

theorem continuous_realizationToPointSet {K : AbstractSimplicialComplex (V × W)}
    (h : K.toPreAbstractSimplicialComplex = L.toSimplicial) :
    Continuous (realizationToPointSet h) :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun p =>
    (continuous_apply (ofLex p)).comp K.continuous_realization_coe) _

theorem bijective_realizationToPointSet {K : AbstractSimplicialComplex (V × W)}
    (h : K.toPreAbstractSimplicialComplex = L.toSimplicial) :
    Function.Bijective (realizationToPointSet h) := by
  constructor
  · intro x y hxy
    refine Subtype.ext (Finsupp.ext fun p => ?_)
    exact congrFun (congrFun (congrArg Subtype.val hxy) PUnit.unit) (toLex p)
  · rintro ⟨y, h₀, h₁, θ, hθ, hy⟩
    obtain ⟨η, hη, hη'⟩ := mem_lexCells.1 hθ
    let x : V × W →₀ ℝ := Finsupp.equivFunOnFinite.symm fun p => y PUnit.unit (toLex p)
    have hs : graph η ∈ K := by
      have h' : graph η ∈ L.toSimplicial := by
        refine ⟨?_, by rwa [fibres_graph]⟩
        have := (θ PUnit.unit).2
        rwa [← hη', lexGraph, map_nonempty] at this
      rw [← h] at h'
      exact h'
    refine ⟨⟨x, AbstractSimplicialComplex.mem_realization_iff.2 ⟨graph η, hs, ?_⟩⟩, ?_⟩
    · simp only [coe_image]
      refine AbstractSimplicialComplex.mem_standardSimplex_iff.2 ?_
      refine ⟨fun p => h₀ _ _, ?_, fun p hp => ?_⟩
      · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact (Fintype.sum_equiv toLex _ _ fun _ => rfl).trans (h₁ PUnit.unit)
      · have := hy PUnit.unit (toLex p) (Finsupp.mem_support_iff.1 hp)
        rw [← hη', mem_lexGraph] at this
        exact mem_graph.2 this
    · exact Subtype.ext rfl

/-- **The realization** of the simplicial complex of `L` is homeomorphic to the space of the complex
`lexCells L`. -/
def realizationHomeomorph {K : AbstractSimplicialComplex (V × W)}
    (h : K.toPreAbstractSimplicialComplex = L.toSimplicial) :
    K.Realization ≃ₜ (lexCells L).pointSet :=
  (continuous_realizationToPointSet h).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_realizationToPointSet h))

variable (R : Type u) [CommRing R]

/-- **The cochain complex of `L` computes the singular cohomology** of the realization, with
coefficients in `M`. -/
def realizationCohomologyIso {K : AbstractSimplicialComplex (V × W)}
    (h : K.toPreAbstractSimplicialComplex = L.toSimplicial) (M : ModuleCat.{u} R) (n : ℕ) :
    (TopCat.of K.Realization).singularCohomology (ModuleCat.of R R) R M n ≅
      (cochainComplex R L M).homology n :=
  (realizationHomeomorph h).symm.toHomotopyEquiv.singularCohomologyIso (ModuleCat.of R R) R M n ≪≫
    ProductComplex.cellCohomologyIso R (lexCells L) M n ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainIso R L M).symm

end JoinComplex

variable {V W : Type} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W] {R : Type}
  [CommRing R]

/-- **The singular cohomology of `Hom₊(r, s)`** is the cohomology of the cochain complex of the
simplices, where `r` is a relation without loops. -/
def homPlusCohomologyIso (r : V → V → Prop) (s : W → W → Prop) [Std.Irrefl r]
    (M : ModuleCat.{0} R) (n : ℕ) :
    Postnikov.H (homPlusComplex r s).Realization M n ≅
      (JoinComplex.cochainComplex R (homPlusCells r s) M).homology n :=
  JoinComplex.realizationCohomologyIso (L := homPlusCells r s) (K := homPlusComplex r s) R rfl M n

end TopComb
