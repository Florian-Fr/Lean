module

public import TopComb.EquivariantHomotopy.DegreeCongruences.DegreeCharacters
public import TopComb.GroupTheory.ExteriorInvolution

/-!
# Fixed point degrees of equivariant maps for the group of order two

Let `V` and `W` be unitary representations of a group `G` of order two with `dim V^G = dim W^G` and
`dim V = dim W + s`, `s > 0`. The degree of every `G`-map `f : S(V) → S(W)` on the fixed points is
divisible by `2 ^ (s + 1)` (`TopComb.UnitaryRep.two_pow_dvd_fixedDegree`). The character of the
element `a ∈ R(G)` of `f` vanishes at the neutral element, since `f` has degree zero; hence `a` is
an integral multiple of `1 - σ` for the sign representation `σ`.

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.12), p. 136.
-/

@[expose] public section

noncomputable section

open Module TauCeti

namespace TopComb.UnitaryRep

open ExteriorCharacters

/-- **tom Dieck, II(5.12)**. For the group of order two, `s > 0` further complex sign summands in
the source imply that the degree on the fixed points is divisible by `2 ^ (s + 1)`. -/
theorem two_pow_dvd_fixedDegree {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}
    (hc : Nat.card G = 2) (f : EquivariantMap G (Sphere ρ) (Sphere σ)) {s : ℕ} (hs : 0 < s)
    (hfix : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    (hd : finrank ℂ V = finrank ℂ W + s) : (2 : ℤ) ^ (s + 1) ∣ fixedDegree f ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨a, ha, -⟩ := exists_degreeEquation f
  refine ha.order_two hc ?_ ?_ s ?_
  · rw [fixedDegree_bot, degree_eq]
    exact RadialMap.complexDegree_of_finrank_ne (by omega) _
  · rw [dimensions_contRep, dimensions_contRep, hfix]
  · rw [(contRepEquiv ρ).finrank_eq, (contRepEquiv σ).finrank_eq, hd]

end TopComb.UnitaryRep
