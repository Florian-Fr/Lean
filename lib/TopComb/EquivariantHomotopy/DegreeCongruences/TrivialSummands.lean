module

public import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
public import TopComb.EquivariantHomotopy.DegreeCongruences.DiagonalRepresentations
public import TopComb.EquivariantHomotopy.DegreeCongruences.WeylCoefficients

/-!
# The coefficients of the congruences for representations with a trivial summand

Let `V` and `W` be unitary representations of a group `G`. The numbers `n(V - W, C)` and `n(H, K)`
do not change if a trivial representation is added to `V` and to `W`.

* `TopComb.UnitaryRep.value_addTrivial`: the numbers `λ₋₁(V_C)(g)`.
* `TopComb.UnitaryRep.degreeNumber_addTrivial`: the numbers `n(V - W, C)`.
* `TopComb.UnitaryRep.weylCoefficient_addTrivial`: the numbers `n(H, K)`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.7)–(5.14), pp. 135–136.
-/

@[expose] public section

noncomputable section

open Module TauCeti Polynomial

namespace TopComb.UnitaryRep

open ExteriorCharacters BurnsideRing

section Values

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem finrank_fixed_addTrivial (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (H : Subgroup G) :
    finrank ℂ (fixed (addTrivial ρ) H) = finrank ℂ (fixed ρ H) + 1 := by
  rw [(fixedAddTrivial ρ H).toLinearEquiv.finrank_eq, finrank_prod_complex]

/-- The characteristic polynomial of a direct sum is the product. -/
theorem det_sumRep {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [FiniteDimensional ℂ V'] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (ρ' : G →* (V' ≃ₗᵢ[ℂ] V')) (g : G) (t : ℂ) :
    LinearMap.det (1 - t • toRep (sumRep ρ ρ') g) =
      LinearMap.det (1 - t • toRep ρ g) * LinearMap.det (1 - t • toRep ρ' g) := by
  have h1 := LinearMap.det_conj (1 - t • toRep (sumRep ρ ρ') g)
    (WithLp.linearEquiv 2 ℂ (V × V'))
  have h2 : ((WithLp.linearEquiv 2 ℂ (V × V')) : WithLp 2 (V × V') →ₗ[ℂ] V × V') ∘ₗ
      (1 - t • toRep (sumRep ρ ρ') g) ∘ₗ ((WithLp.linearEquiv 2 ℂ (V × V')).symm :
        V × V' →ₗ[ℂ] WithLp 2 (V × V')) =
      (1 - t • toRep ρ g).prodMap (1 - t • toRep ρ' g) :=
    LinearMap.ext fun x ↦ Prod.ext rfl rfl
  rw [← h1, h2, LinearMap.det_prodMap]

theorem det_addTrivial (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) (t : ℂ) :
    LinearMap.det (1 - t • toRep (addTrivial ρ) g) =
      LinearMap.det (1 - t • toRep ρ g) * (1 - t) := by
  have h : (1 : ℂ →ₗ[ℂ] ℂ) - t • toRep (1 : G →* (ℂ ≃ₗᵢ[ℂ] ℂ)) g = (1 - t) • 1 :=
    LinearMap.ext fun x ↦ by
      change x - t • x = (1 - t) • x
      rw [sub_smul, one_smul]
  rw [addTrivial, det_sumRep, h, LinearMap.det_smul, map_one, finrank_self, pow_one, mul_one]

/-- The number `λ₋₁(V_C)(g)` does not change if a trivial representation is added to `V`. -/
theorem value_addTrivial [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) :
    value (contRep (addTrivial ρ)) g = value (contRep ρ) g := by
  obtain ⟨q, hq, hv⟩ := exists_polynomial_value ρ g
  rw [hv]
  refine value_contRep_eq (addTrivial ρ) g q fun t ↦ ?_
  rw [det_addTrivial, hq, finrank_fixed_addTrivial, pow_succ]
  ring

end Values

section Numbers

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- The numbers `n(V - W, C)` depend only on the numbers `λ₋₁(V_C)(g)` and `λ₋₁(W_C)(g)`. -/
theorem degreeNumber_congr [Finite G] {V' W' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
    {σ : G →* (W ≃ₗᵢ[ℂ] W)} {ρ' : G →* (V' ≃ₗᵢ[ℂ] V')} {σ' : G →* (W' ≃ₗᵢ[ℂ] W')}
    (h : ∀ [Fintype G] [TopologicalSpace G] [DiscreteTopology G] (g : G),
      value (contRep ρ') g = value (contRep ρ) g ∧ value (contRep σ') g = value (contRep σ) g)
    (C : Subgroup G) : degreeNumber ρ' σ' C = degreeNumber ρ σ C := by
  let _ := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  rw [degreeNumber_eq, degreeNumber_eq, number, number]
  refine congrArg (fun r ↦ genSum r C) (funext fun g ↦ ?_)
  rw [ratio, ratio, (h g).1, (h g).2]

/-- **The numbers `n(V - W, C)`** do not change if a trivial representation is added. -/
theorem degreeNumber_addTrivial [Finite G] (C : Subgroup G) :
    degreeNumber (addTrivial ρ) (addTrivial σ) C = degreeNumber ρ σ C :=
  degreeNumber_congr (fun g ↦ ⟨value_addTrivial ρ g, value_addTrivial σ g⟩) C

theorem value_weylRep_addTrivial (H : Subgroup G) [Fintype H.WeylGroup]
    [TopologicalSpace H.WeylGroup] [DiscreteTopology H.WeylGroup] (w : H.WeylGroup) :
    value (contRep (weylRep (addTrivial ρ) H)) w = value (contRep (weylRep ρ H)) w := by
  rw [← value_addTrivial (weylRep ρ H) w]
  refine (value_contRep_congr (fixedAddTrivial ρ H) fun v ↦ ?_).symm
  obtain ⟨n, rfl⟩ := H.normalizerQuotientMk_surjective w
  refine congrArg (WithLp.toLp 2) (Prod.ext (Subtype.ext ?_) ?_)
  · refine Eq.trans ?_ (coe_weylRep_mk ρ H n _).symm
    exact congrArg (WithLp.fst (p := 2)) (coe_weylRep_mk (addTrivial ρ) H n v)
  · have h := congrArg (fun x : WithLp 2 (V × ℂ) ↦ x.snd) (coe_weylRep_mk (addTrivial ρ) H n v)
    exact h

/-- **The coefficients `n(H, K)`** do not change if a trivial representation is added. -/
theorem weylCoefficient_addTrivial (H : Subgroup G) [Finite H.WeylGroup] (K : Subgroup G) :
    weylCoefficient (addTrivial ρ) (addTrivial σ) H K = weylCoefficient ρ σ H K :=
  finsum_congr fun L ↦ degreeNumber_congr
    (fun w ↦ ⟨value_weylRep_addTrivial ρ H w, value_weylRep_addTrivial σ H w⟩) L.1

end Numbers

end TopComb.UnitaryRep
