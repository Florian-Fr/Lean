module

public import TopComb.Cohomology.DoubleCover.SimplicialComplexFormula

/-!
# Chapter 8, Section 8.3.4: Combinatorial construction of Stiefel–Whitney classes

D. N. Kozlov, *Combinatorial Algebraic Topology*, pp. 124–125: displays (8.6) and (8.7).

The group `ℤ₂` is the group `ℤˣ = {1, -1}`; it acts on a simplicial complex `K` by simplicial maps
such that the action on the space `X = |K|` is free. The set `A` of vertices contains exactly one
element of each orbit, and `B` is its complement.

The vertices have a partial order which is total on each simplex and which is preserved by the
action; such an order exists (`section_8_3_4_order`). The quotient `X / ℤ₂` is then the space of the
quotient trisp `orbitGluing (orderedAction K hG)`, whose simplices are the orbits of the simplices
of `K`. The generator `τ_δ` of the cochain complex of the quotient is the cochain with the value `1`
on the orbit of the simplex `δ` and the value `0` on the other orbits.

A simplex `v₀ < v₁ < ⋯ < v_k` is multicoloured if its vertices are alternately elements of `A` and
of `B`. The coefficients are the field `F` with two elements, and `power (w₁ hp) n` is the power
`ϖ₁(X)ⁿ⁺¹`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Topology MulAction
open _root_.AbstractSimplicialComplex TauCeti.SetLike
open TopComb TopComb.GluingData TopComb.Height TopComb.Height.DoubleCover
open scoped Simplicial

namespace CombinatorialAlgebraicTopology

variable {V : Type} [MulAction ℤˣ V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction ℤˣ]

/-- **An invariant order of the vertices** (p. 124). If a simplicial involution has no fixed point
on the space of `K`, then there is a partial order of the vertices which is total on each simplex
and is preserved by the involution. -/
theorem section_8_3_4_order
    (h : letI := realizationMulAction K ℤˣ
      ∀ (g : ℤˣ) (x : K.Realization), g • x = x → g = 1) :
    ∃ _ : PartialOrder V, IsOrderedComplex K ∧ ∀ g : ℤˣ, StrictMono (g • · : V → V) :=
  exists_orderedComplex_of_conditionA' (conditionA'_of_free_realization h)

omit [K.IsSimplicialAction ℤˣ] in
/-- **The division of the vertices** (p. 124). If an involution of a set fixes no element, then the
set is the union of two disjoint sets `A` and `B` such that every orbit contains exactly one element
of `A` and one element of `B`. -/
theorem section_8_3_4_division (h : ∀ v : V, (-1 : ℤˣ) • v ≠ v) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      ∀ v : V, (v ∈ A ∧ (-1 : ℤˣ) • v ∈ B) ∨ (v ∈ B ∧ (-1 : ℤˣ) • v ∈ A) := by
  obtain ⟨A, hA⟩ := exists_transversal_of_involution h
  refine ⟨A, Aᶜ, Set.union_compl_self A, disjoint_compl_right, fun v ↦ ?_⟩
  have h1 := hA v
  by_cases hv : v ∈ A
  · exact .inl ⟨hv, fun h ↦ h1.1 h hv⟩
  · exact .inr ⟨hv, h1.2 hv⟩

/-- **The orbit space** (p. 124): the orbit map `X → X / ℤ₂` is a double cover. -/
theorem section_8_3_4_cover
    (h : letI := realizationMulAction K ℤˣ
      ∀ (g : ℤˣ) (x : K.Realization), g • x = x → g = 1) :
    letI := realizationMulAction K ℤˣ
    IsQuotientCoveringMap (Quotient.mk (orbitRel ℤˣ K.Realization)) ℤˣ :=
  isQuotientCoveringMap_realization K h

variable [PartialOrder V]

omit [MulAction ℤˣ V] [K.IsSimplicialAction ℤˣ] in
/-- **Multicoloured simplices** (p. 125): the simplices `v₀ < ⋯ < v_k` such that for each `i < k`
exactly one of the vertices `vᵢ`, `vᵢ₊₁` is an element of `A`. For `k = 1` these are the edges with
one vertex in `A` and one vertex in `B`. -/
theorem section_8_3_4_multicoloured {A : Set V} {k : ℕ} (σ : (orderedGluing K).Simplex k) :
    IsMulticoloured (orderedVertexSet K A) σ ↔
      ∀ i : Fin k, orderedVertex σ i.succ ∈ A ↔ orderedVertex σ i.castSucc ∉ A :=
  isMulticoloured_orderedVertexSet_iff σ

/-- **The generators of the cochain complex of the quotient** (p. 125): `τ_{γ(δ)} = τ_δ` for the
involution `γ`. -/
theorem section_8_3_4_generators (hG : ∀ g : ℤˣ, StrictMono (g • · : V → V)) {k : ℕ}
    (δ : (orderedGluing K).Simplex k) :
    orbitCochain (orderedAction K hG) ((orderedAction K hG (-1)).asHom.app _ δ) =
      orbitCochain (orderedAction K hG) δ :=
  orbitCochain_app (-1) δ

variable {A : Set V} {B : Type} [TopologicalSpace B]

/-- **Display (8.7)** (p. 125). Let `p : X → B` be the orbit map of a free simplicial involution on
`X = |K|`, and let `k = n + 1`. The space `B` is the space of the quotient trisp `K / ℤ₂`, and
`ϖ₁(X)ᵏ` is the class of the cocycle `∑ τ_σ`, where `σ` runs through a set `T` of representatives of
the orbits of the multicoloured `k`-simplices, one representative for each orbit. -/
theorem display_8_7 (hK : IsOrderedComplex K) (hG : ∀ g : ℤˣ, StrictMono (g • · : V → V))
    (hA : ∀ v : V, (-1 : ℤˣ) • v ∈ A ↔ v ∉ A) {p : C(K.Realization, B)}
    (hp : letI := realizationMulAction K ℤˣ; IsQuotientCoveringMap p ℤˣ) (n : ℕ)
    (T : Finset ((orderedGluing K).Simplex (n + 1)))
    (hT : ∀ σ ∈ T, IsMulticoloured (orderedVertexSet K A) σ)
    (hu : ∀ σ : (orderedGluing K).Simplex (n + 1), IsMulticoloured (orderedVertexSet K A) σ →
      ∃! σ' ∈ T, (orbitsπ (orderedAction K hG)).app _ σ' =
        (orbitsπ (orderedAction K hG)).app _ σ) :
    letI := realizationMulAction K ℤˣ
    ∃ e : (orbitGluing (orderedAction K hG)).Space ≃ₜ B,
      (∀ z, e (GluingData.orbitSpaceMap (orderedAction K hG) z) =
        p (orderedSpaceHomeomorph hK z)) ∧
      ∃ hc : ∑ σ ∈ T, orbitCochain (orderedAction K hG) σ ∈
          (orbitGluing (orderedAction K hG)).cocycles F F (n + 1),
        ((orbitGluing (orderedAction K hG)).cohomologyIsoSingular F F (n + 1)).hom
            (cocycleClass F F ⟨_, hc⟩) =
          TopCat.singularCohomologyMap (TopCat.ofHom ⟨e, e.continuous⟩) (n + 1)
            (power (w₁ hp) n) := by
  have h := exists_class_multicolouredCochain hK hG hA hp n
  rwa [multicolouredCochain_eq_sum_representatives T hT hu] at h

/-- **Display (8.6)** (p. 125). In the situation of display (8.7), the class `ϖ₁(X)` is the class of
the cocycle `∑ τ_e`, where `e` runs through a set `T` of representatives of the orbits of the
multicoloured edges, one representative for each orbit. -/
theorem display_8_6 (hK : IsOrderedComplex K) (hG : ∀ g : ℤˣ, StrictMono (g • · : V → V))
    (hA : ∀ v : V, (-1 : ℤˣ) • v ∈ A ↔ v ∉ A) {p : C(K.Realization, B)}
    (hp : letI := realizationMulAction K ℤˣ; IsQuotientCoveringMap p ℤˣ)
    (T : Finset ((orderedGluing K).Simplex 1))
    (hT : ∀ e ∈ T, orderedVertex e 1 ∈ A ↔ orderedVertex e 0 ∉ A)
    (hu : ∀ e : (orderedGluing K).Simplex 1, (orderedVertex e 1 ∈ A ↔ orderedVertex e 0 ∉ A) →
      ∃! e' ∈ T, (orbitsπ (orderedAction K hG)).app _ e' =
        (orbitsπ (orderedAction K hG)).app _ e) :
    letI := realizationMulAction K ℤˣ
    ∃ e : (orbitGluing (orderedAction K hG)).Space ≃ₜ B,
      (∀ z, e (GluingData.orbitSpaceMap (orderedAction K hG) z) =
        p (orderedSpaceHomeomorph hK z)) ∧
      ∃ hc : ∑ σ ∈ T, orbitCochain (orderedAction K hG) σ ∈
          (orbitGluing (orderedAction K hG)).cocycles F F 1,
        ((orbitGluing (orderedAction K hG)).cohomologyIsoSingular F F 1).hom
            (cocycleClass F F ⟨_, hc⟩) =
          TopCat.singularCohomologyMap (TopCat.ofHom ⟨e, e.continuous⟩) 1 (w₁ hp) := by
  have h1 (e : (orderedGluing K).Simplex 1) : IsMulticoloured (orderedVertexSet K A) e ↔
      (orderedVertex e 1 ∈ A ↔ orderedVertex e 0 ∉ A) := by
    rw [isMulticoloured_orderedVertexSet_iff, Fin.forall_fin_one]
    rfl
  exact display_8_7 hK hG hA hp 0 T (fun e he ↦ (h1 e).2 (hT e he)) fun e he ↦ hu e ((h1 e).1 he)

/-- **Display (8.7) for infinite complexes and for trisps** (p. 125). Let `ℤ₂` act on a trisp `S`
with the space `X`, and let `A` be a set of vertices which contains exactly one element of each
orbit of vertices. Then `ϖ₁(X)ⁿ⁺¹` is the class of the cochain of the quotient trisp with the value
`1` on the orbits of the multicoloured `n + 1`-simplices and the value `0` on the other orbits. The
number of simplices can be infinite. -/
theorem display_8_7_trisp {S : GluingData.{0}} {ρ : ℤˣ →* End S} {A : Set (S.Simplex 0)}
    (hA : IsTransversal ρ A) (n : ℕ) :
    letI := spaceMulAction ρ
    ∃ hc : multicolouredCochain ρ A (n + 1) ∈ (orbitGluing ρ).cocycles F F (n + 1),
      ((orbitGluing ρ).cohomologyIsoSingular F F (n + 1)).hom (cocycleClass F F ⟨_, hc⟩) =
        power (w₁ (isQuotientCoveringMap ρ hA.eq_one)) n :=
  class_multicolouredCochain hA n

/-- **The value of a power on a simplex** (p. 125): the only `n + 1`-simplices of the quotient on
which the cochain of display (8.7) has the value `1` are the orbits of the multicoloured
simplices. -/
theorem display_8_7_values {S : GluingData.{0}} {ρ : ℤˣ →* End S} {A : Set (S.Simplex 0)}
    (hA : IsTransversal ρ A) {n : ℕ} (σ : S.Simplex n) :
    multicolouredCochain ρ A n ((orbitsπ ρ).app _ σ) = 1 ↔
      ∀ i : Fin n, GluingData.vertex σ i.succ ∈ A ↔ GluingData.vertex σ i.castSucc ∉ A := by
  classical
  refine Iff.trans ?_ (hA.isMulticolouredOrbit_iff σ)
  rw [multicolouredCochain]
  split_ifs with h <;> simp [h]

end CombinatorialAlgebraicTopology
