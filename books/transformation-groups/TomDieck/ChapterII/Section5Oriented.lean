module

public import TopComb.EquivariantHopf.OrientedEquivalences.Universes

/-!
# Chapter II, Section 5: oriented homotopy equivalences for finite groups

T. tom Dieck, *Transformation Groups*, Section II.5, p. 139: (5.19), Exercise 2, for a finite group
`G`. The statement for a torus is in `TomDieck.ChapterII.Section5Circle`, whose notation is used
here. A complex representation is a finite-dimensional complex inner product space with a
homomorphism to the group of linear isometries, `S(V)` is `UnitaryRep.Sphere ρ`, and `V ⊕ U` is
`UnitaryRep.sumRep ρ τ`.

**Degrees.** The degree of `f^H : S(V^H) → S(W^H)` for the canonical orientations of the complex
vector spaces is `UnitaryRep.fixedDegree f H`.

* If `V^H = W^H = 0`, then `f^H` is the map of the empty space to itself, and its degree is `1`.
  Hence there is no condition at these groups.
* If the dimensions of `V^H` and `W^H` are different, the degree is `0`. Hence a `G`-map with
  `d(f^H) = 1` for all `H` exists only if `dim V^H = dim W^H` for all `H`.
* If `dim V^H = 1`, then `f^H` is a map of circles. This case needs no special treatment.

The proof is an induction over the isotropy groups of `S(V)` with the equivariant Hopf theorem
(4.11), including the case `n(K) = 1`.
-/

@[expose] public section

noncomputable section

open Metric Module TopComb TopComb.UnitaryRep

namespace TomDieck

section Exercise

variable {G : Type*} [Group G] [Finite G] {V W U : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (U ≃ₗᵢ[ℂ] U)}

/-- **Exercise II(5.19), 2** (p. 139), for a finite group `G`. Let `V`, `W`, `U` be complex
representations of `G`. If `S(V ⊕ U)` and `S(W ⊕ U)` are oriented homotopy equivalent, that is, if
there is a `G`-map `f` between them such that all `f^H` have degree one for the canonical
orientations, then the same holds for `S(V)` and `S(W)`. -/
theorem exercise_II_5_19_2
    (hf : ∃ f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)),
      ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 :=
  let ⟨f, h⟩ := hf
  exists_oriented_of_sum f h

/-- **Exercise II(5.19), 2** (p. 139), with the converse: `S(V ⊕ U)` and `S(W ⊕ U)` are oriented
homotopy equivalent if and only if `S(V)` and `S(W)` are. For the converse one takes the join with
the identity of `S(U)`. -/
theorem exercise_II_5_19_2_iff :
    (∃ f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)),
      ∀ H, fixedDegree f H = 1) ↔
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 :=
  ⟨exercise_II_5_19_2, fun ⟨g, hg⟩ ↦ ⟨joinMap g (idMap τ), fixedDegree_joinMap_idMap hg⟩⟩

omit [Finite G] in
/-- **The dimensions in Exercise II(5.19), 2** (p. 139): if there is a `G`-map `f : S(V) → S(W)`
such that all `f^H` have degree one, then `dim V^H = dim W^H` for all `H`. -/
theorem exercise_II_5_19_2_dimensions (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    (hf : ∀ H, fixedDegree f H = 1) (H : Subgroup G) :
    finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
  finrank_fixed_eq_of_fixedDegree_ne_zero (by rw [hf]; exact one_ne_zero)

end Exercise

/-- **The definition in Exercise II(5.19), 2** (p. 139), for a finite group `G`. A `G`-map
`f : S(V) → S(W)` such that all `f^H` have degree one is a `G`-homotopy equivalence, and it has a
`G`-homotopy inverse `g` such that all `g^H` have degree one. Here `G`, `V` and `W` lie in the
lowest universe. -/
theorem exercise_II_5_19_2_equivalence {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (hf : ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere σ) (Sphere ρ), (∀ H, fixedDegree g H = 1) ∧
      IsGHomotopic G (g.toContinuousMap.comp f.toContinuousMap) (ContinuousMap.id _) ∧
      IsGHomotopic G (f.toContinuousMap.comp g.toContinuousMap) (ContinuousMap.id _) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_oriented_inverse f hf
  have e1 : (compMap g f).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap :=
    ContinuousMap.ext (compMap_apply g f)
  have e2 : (compMap f g).toContinuousMap = f.toContinuousMap.comp g.toContinuousMap :=
    ContinuousMap.ext (compMap_apply f g)
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨g, hg, h1, h2⟩

end TomDieck
