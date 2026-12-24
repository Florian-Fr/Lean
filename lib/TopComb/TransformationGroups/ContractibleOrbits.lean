module

public import TopComb.Cech.InfiniteSphere
public import TopComb.TransformationGroups.NonprincipalConnected

/-! # The nonprincipal locus of a contractible manifold -/

@[expose] public section

open Set MulAction

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ}

include hG in
/-- Bredon's connectedness conclusion on contractible manifolds, both upstairs and
on the orbit space. Empty nonprincipal loci are allowed. -/
theorem isPreconnected_nonprincipal_of_contractible {M : Type*} [TopologicalSpace M]
    [T2Space M] [ParacompactSpace M] [ContractibleSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M)
    (h : (∃ x₀ : M, ∀ g : G, g • x₀ = x₀) ∨
      ∃ x : M, IsPrincipalOrbit G x ∧ lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : M | ¬IsPrincipalOrbit G x} ∧
    IsPreconnected ((Quotient.mk (orbitRel G M)) '' {x : M | ¬IsPrincipalOrbit G x}) := by
  have hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0 := by
    intro p hp
    have := Fact.mk hp
    exact Cech.isAcyclic_of_contractibleSpace.isModCohomologyDisk p
  have hc := isPreconnected_singular_union_exceptional hG hM (n := n) hacyc h
  have := hG.isTopologicalGroup
  obtain ⟨H, hH, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hM
  have he : {x : M | IsSingularOrbit G x ∨ IsExceptionalOrbit G x} =
      {x : M | ¬IsPrincipalOrbit G x} := Set.ext fun _ =>
    isSingularOrbit_or_isExceptionalOrbit_iff hH
  rw [he] at hc
  exact ⟨hc, hc.image _ continuous_quotient_mk'.continuousOn⟩

include hG in
/-- On Euclidean space no cohomological hypothesis is necessary. -/
theorem isPreconnected_euclidean_singular_union_exceptional
    [MulAction G (EuclideanSpace ℝ (Fin n))] [ContinuousSMul G (EuclideanSpace ℝ (Fin n))]
    (hM : IsLocallySmooth G (EuclideanSpace ℝ (Fin n)))
    (h : (∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ g : G, g • x₀ = x₀) ∨
      ∃ x : EuclideanSpace ℝ (Fin n), IsPrincipalOrbit G x ∧
        lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin n) |
      IsSingularOrbit G x ∨ IsExceptionalOrbit G x} := by
  apply isPreconnected_singular_union_exceptional hG hM (n := n) _ h
  intro p hp
  have := Fact.mk hp
  exact Cech.isAcyclic_of_contractibleSpace.isModCohomologyDisk p

end TopComb
