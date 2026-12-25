module

public import KushkuleyBalanov.Chapter3.CompactDegreeFormula
public import TopComb.EquivariantHopf.ManifoldClassification.Classification
public import TopComb.EquivariantHopf.ManifoldClassification.CodimensionOne
public import TopComb.EquivariantHopf.ManifoldClassification.Realization

/-!
# Chapter 5, Theorem 5.5 and Corollary 5.3 for finite groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 107–111. Let a finite group `G` act on a closed manifold `M` and orthogonally on `V`, let `S` be
the unit sphere of `V`, let `A` be a closed invariant subset of `M`, and let `f : A → S` be an
equivariant map. Suppose that `dim M^H ≤ dim S^H` for the isotropy groups `H` of the points of
`M ∖ A`. For finite groups this is the condition `dim M^H ≤ dim S^H + dim W(H)` of the book, and the
sets of orbit types `O_*(M ∖ A, S)` and `O_**(M ∖ A, S)` agree. They consist of the orbit types
`(K)` of points of `M ∖ A` with `dim M^K = dim S^K` (`equalDimensionTypesOff`).

* `theorem_5_5_a`: `f` extends to an equivariant map `M → S`.
* `theorem_5_5_b`: the formula for the difference of the degrees of two extensions `Φ` and `Ψ` on
  the sets `M^H`, with integers `b(K)` for `(K)` in `O_*(M ∖ A, S)`.
* `theorem_5_5_c`: every family `b(K)` is realized, for each extension `Ψ`, by an extension `Φ`.
* `theorem_5_5_d`: if the condition (5.25) holds, `Φ` and `Ψ` are equivariantly homotopic if and
  only if `b = 0`. `theorem_5_5_d_iff`: the equivalence of the condition (5.25) for one subgroup `H`
  and of the classification by the degree over `M^H`.
* `corollary_5_3_b`, `corollary_5_3_b_degree`, `corollary_5_3_c`, `corollary_5_3_d`: the case of
  the set `A` of the points `x` with `dim M^{G_x} > dim S^{G_x}` and of a constant map.

## The form of the statements

*The degree formula.* As in `theorem_3_1` the contribution of `(K)` in the row of `H` is the sum of
the coefficients `α(K, g⁻¹ H g)` over the points `g K` of `G / K` which are fixed by `H`
(`fixedCosetSum`). It is equal to the printed product `α(K, H) |N(H, K)|` if the action of `N(H)` is
concordant with the orientations of `M^H` and `S^H`, and if the points of `G / K` fixed by `H` form
one orbit of `N(H)`, for example if `H` is a normal subgroup. The forms with the numbers `|N(H, K)|`
are `theorem_5_5_b_normalizer`, `theorem_5_5_b_of_normal`, `theorem_5_5_c_normalizer`. The formulas
hold for all subgroups `H` for which `M^H` is a closed connected oriented manifold of the dimension
of `S^H` (`TopComb.OrbitDegree.FixedRow`).

*Manifolds.* The action on `M` is assumed to be locally linear. Smooth actions have this property,
`TopComb.OrbitDegree.isLocallyLinear_of_contMDiff`. The book requires connected fixed sets, and the
spheres `S^H` are used in the positive dimensions `dim V^H - 1 ≥ 1`.

*The set `A`.* The parts (c) and (d) are stated for closed invariant sets `A`; the assumption that
`A` is a `G`-ENR is not used.

*The condition (5.25).* The formalization uses the form of `theorem_5_4_d`: the homomorphism
`𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)`, `n = dim S^H`, is injective
(`TopComb.OrbitDegree.TopDegreeCondition`). It is expressed by an equivariant cell structure of `M`.
Closed smooth `G`-manifolds have such structures by
`TopComb.EquivariantTriangulation.nonempty_gCWComplex_of_smooth`, and the condition does not depend
on the choice, `theorem_5_5_condition_iff`. It holds for nilpotent groups, in particular for abelian
groups, `theorem_5_5_condition_of_isNilpotent`. The equivalence in part (d) is stated, as for
Theorem 5.4(d), for one subgroup `H` and homotopies relative to `M^{>H}`.

*Corollary 5.3.* The set `A = {x | dim M^{G_x} > dim S^{G_x}}` is assumed to be closed, as in
Theorem 5.5. The part (a) concerns infinite groups.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

section Types

variable {G : Type} {X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- The chosen subgroup of an orbit type in `O_*(X ∖ A, Y)` is the isotropy group of a point outside
`A`. -/
theorem exists_stabilizer_eq_out {A : Set X} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {L : OrbitType G}
    (hL : L ∈ equalDimensionTypesOff X Y A ⊥) : ∃ x ∉ A, stabilizer G x = L.out := by
  obtain ⟨-, x, hx, hL⟩ := hL
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hL.trans (OrbitType.mk_out L).symm)
  exact ⟨g • x, fun h => hx (by simpa using hA g⁻¹ _ h),
    (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg⟩

variable (G Y) in
/-- **The set `A` of Corollary 5.3** (p. 108): the points `x` of `X` with
`dim X^{G_x} > dim Y^{G_x}`. -/
def excessDimensionSet : Set X :=
  {x | coveringDim (fixedSubMulAction (stabilizer G x) Y) <
    coveringDim (fixedSubMulAction (stabilizer G x) X)}

theorem smul_mem_excessDimensionSet [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (g : G)
    {x : X} (hx : x ∈ excessDimensionSet G Y) : g • x ∈ excessDimensionSet G Y := by
  have h : OrbitType.mk (stabilizer G (g • x)) = OrbitType.mk (stabilizer G x) :=
    orbitTypeOf_smul G g x
  change coveringDim _ < coveringDim _
  rw [coveringDim_fixed_of_orbitType_eq X h, coveringDim_fixed_of_orbitType_eq Y h]
  exact hx

theorem smul_mem_of_eq_excessDimensionSet [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {A : Set X} (hA : A = excessDimensionSet G Y) : ∀ g : G, ∀ x ∈ A, g • x ∈ A := by
  subst hA
  exact fun g _ hx => smul_mem_excessDimensionSet g hx

end Types

section General

variable {G : Type} [Group G] [Finite G] {M V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  {A : Set M}

section Formula

include hρ

/-- **Theorem 5.5(a)** (p. 107). Let `dim M^H ≤ dim S^H` for the isotropy groups `H` of the points
of `M ∖ A`. Every equivariant map from the closed invariant set `A` to the unit sphere `S` of `V`
extends to an equivariant map `M → S`. -/
theorem theorem_5_5_a (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hA g a a.2⟩ = g • f a) :
    ∃ Φ : C(M, sphere (0 : V) 1), (∀ (g : G) x, Φ (g • x) = g • Φ x) ∧ ∀ a : A, Φ a = f a :=
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  exists_equivariant_extension_unitSphere hρ hAc hA hd f hf

/-- **Theorem 5.5(b)** (pp. 107–108). Let `dim M^K ≤ dim S^K` for the isotropy groups `K` of the
points of `M ∖ A`, and let the sets `M^K` for `(K)` in `O_*(M ∖ A, S)` be connected. Let `Φ` and `Ψ`
be equivariant maps from `M` to `S` which agree on `A`. There are integers `b(K)`, for `(K)` in
`O_*(M ∖ A, S)`, such that for each subgroup `H` for which `M^H` and `S^H` are connected oriented
manifolds of the same positive dimension

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the second sum is over the points `g K` of `G / K` which are fixed by `H`. -/
theorem theorem_5_5_b (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A) :
    ∃ b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L, b L * fixedCosetSum (X L) r := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  exact exists_degree_sub_eq_sum_types hM (isEquiv_of_smul hρ hΨ)
    (isEquiv_of_smul hρ hΦ) hAc hA
    (related_of_eqOn (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ) h.symm)
    (fun y hy => dimLE_of_coveringDim_le hρ (hd y hy)) (fun L => (X L).model)
    (fun L => hK L.1 L.2) fun x hxA hx => ⟨⟨orbitTypeOf G x,
      (mem_equalDimensionTypes_iff M _).mpr
        ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, coveringDim_eq_of_dimEq hρ (hd x hxA) hx⟩,
      x, hxA, rfl⟩, (OrbitType.mk_out _).symm⟩

/-- **The existence of the normal maps** (p. 46) for the orbit types in `O_*(M ∖ A, S)`. -/
theorem exists_normalMap_off (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {L : OrbitType G} (hL : L ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A ⊥)
    (hK : IsPreconnected (fixedSubMulAction L.out M : Set M)) : Nonempty (NormalMap ρ M L.out) := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨x, hxA, hx⟩ := exists_stabilizer_eq_out hA hL
  have hdim := hL.1.2.2
  rw [← hx] at hK hdim ⊢
  obtain ⟨T, _, _, _, τ, hτ⟩ := hM x
  obtain ⟨D⟩ := exists_normalModel_of_dimLE hM hAc
    (fun y hy => dimLE_of_coveringDim_le hρ (hd y hy)) hxA τ hτ
    (finrank_fix_eq_of_coveringDim_eq hρ hM hK τ hdim)
  exact ⟨{ a := x, T := T, tube := τ, model := D }⟩

/-- **Theorem 5.5(c)** (p. 108). Under the assumptions of `theorem_5_5_b` let the spheres `S^K` for
`(K)` in `O_*(M ∖ A, S)` have positive dimension. For each equivariant map `Ψ : M → S` and each
family of integers `b(K)`, for `(K)` in `O_*(M ∖ A, S)`, there is an equivariant map `Φ : M → S`
which agrees with `Ψ` on `A`, such that the formula of `theorem_5_5_b` holds with the given integers
`b(K)` for all `H`. -/
theorem theorem_5_5_c (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (h2 : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      2 ≤ finrank ℝ (fixedVec ρ L.out))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x), EqOn Φ Ψ A ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L, b L * fixedCosetSum (X L) r := by
  obtain ⟨Φ, hΦ, h₁, h₂⟩ := exists_change_sum hM hAc hA (fun L => (X L).model)
    (fun L => hK L.1 L.2) (fun L => h2 L.1 L.2)
    (fun L => ⟨L.2.2.choose, L.2.2.choose_spec.1,
      L.2.2.choose_spec.2.trans (OrbitType.mk_out L.1).symm⟩) (isEquiv_of_smul hρ hΨ) b
  exact ⟨Φ, fun g x => Subtype.ext ((hΦ g x).trans (hρ g (Φ x)).symm), h₁, h₂⟩

end Formula

section Normalizer

variable [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
  [DecidableLE (OrbitType G)]
  (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
    NormalMap ρ M L.1.out) {H : Subgroup G} (r : FixedRow ρ M H)
  (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ)

/-- **The right side of the formula with the numbers `|N(H, K)|`** (p. 108), where the sum is over
the orbit types `(K)` in `O_*(M ∖ A, S, H)`, that is, those with `(H) ≤ (K)`. Let the action of
`N(H)` be concordant with the orientations of `M^H` and `S^H`, and for each of these orbit types let
the points of `G / K` fixed by `H` form the orbit of the coset `K` under `N(H)`. -/
theorem sum_fixedCosetSum_eq_normalizer (hr : r.NormalizerConcordant)
    (h : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      OrbitType.mk H ≤ L → range (normalizerCosetMap H L.out) = fixedPoints H (G ⧸ L.out)) :
    ∑ L, b L * fixedCosetSum (X L) r =
      ∑ L with OrbitType.mk H ≤ L.1,
        alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs with hL
  · rw [fixedCosetSum_eq_of_range (X L) r hr (h L.1 L.2 hL)]
    ring
  · change b L * r.orbitCoeff (X L).model = 0
    rw [r.orbitCoeff_eq_zero (X L).model fun g hg => hL ?_, mul_zero]
    rw [← OrbitType.mk_out L.1, orbitType_mk_le_mk_iff]
    refine ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    simpa using hg k hk

/-- The right side of the formula with the numbers `|N(H, K)|` for a normal subgroup `H`. -/
theorem sum_fixedCosetSum_eq_of_normal [H.Normal] (hr : r.NormalizerConcordant) :
    ∑ L, b L * fixedCosetSum (X L) r =
      ∑ L with OrbitType.mk H ≤ L.1,
        alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  refine sum_fixedCosetSum_eq_normalizer X r b hr fun L _ hL =>
    range_normalizerCosetMap_of_normal ?_
  rw [← OrbitType.mk_out L, orbitType_mk_le_mk_iff] at hL
  obtain ⟨g, hg⟩ := hL
  intro h hh
  have := hg ⟨g⁻¹ * h * g, by simpa using ‹H.Normal›.conj_mem h hh g⁻¹, rfl⟩
  simpa [mul_assoc] using this

end Normalizer

section FormulaNormalizer

include hρ

/-- **Theorem 5.5(b) with the numbers `|N(H, K)|`** (p. 108): the integers `b(K)` of `theorem_5_5_b`
satisfy

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`,

where the sum is over the orbit types `(K)` in `O_*(M ∖ A, S, H)`, for each subgroup `H` such that
the action of `N(H)` is concordant with the orientations of `M^H` and `S^H`, and such that for each
of these orbit types the points of `G / K` fixed by `H` form the orbit of the coset `K` under
`N(H)`. -/
theorem theorem_5_5_b_normalizer (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A) :
    ∃ b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), r.NormalizerConcordant →
        (∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
          OrbitType.mk H ≤ L → range (normalizerCosetMap H L.out) = fixedPoints H (G ⧸ L.out)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  obtain ⟨b, hb⟩ := theorem_5_5_b hρ hM hAc hA hd hK X Φ Ψ hΦ hΨ h
  exact ⟨b, fun H r hr h' => (hb H r).trans (sum_fixedCosetSum_eq_normalizer X r b hr h')⟩

/-- **Theorem 5.5(b) for the normal subgroups `H`** (p. 108), in particular for all subgroups of an
abelian group and for `H = e`: the printed formula
`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem theorem_5_5_b_of_normal (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A) :
    ∃ b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ,
      ∀ (H : Subgroup G) [H.Normal] (r : FixedRow ρ M H), r.NormalizerConcordant →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  obtain ⟨b, hb⟩ := theorem_5_5_b hρ hM hAc hA hd hK X Φ Ψ hΦ hΨ h
  exact ⟨b, fun H _ r hr => (hb H r).trans (sum_fixedCosetSum_eq_of_normal X r b hr)⟩

/-- **Theorem 5.5(c) with the numbers `|N(H, K)|`** (p. 108). For each equivariant map `Ψ : M → S`
and each family of integers `b(K)`, for `(K)` in `O_*(M ∖ A, S)`, there is an equivariant map
`Φ : M → S` which agrees with `Ψ` on `A`, such that
`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|` for the subgroups `H` which satisfy the
conditions in `theorem_5_5_b_normalizer`. -/
theorem theorem_5_5_c_normalizer (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (h2 : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      2 ≤ finrank ℝ (fixedVec ρ L.out))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x), EqOn Φ Ψ A ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), r.NormalizerConcordant →
        (∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
          OrbitType.mk H ≤ L → range (normalizerCosetMap H L.out) = fixedPoints H (G ⧸ L.out)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  obtain ⟨Φ, hΦ, h₁, h₂⟩ := theorem_5_5_c hρ hM hAc hA hK h2 X Ψ hΨ b
  exact ⟨Φ, hΦ, h₁, fun H r hr h' => (h₂ H r).trans (sum_fixedCosetSum_eq_normalizer X r b hr h')⟩

end FormulaNormalizer

/-! ### Corollary 5.3 -/

section ExcessDimension

include hρ

/-- **Corollary 5.3(b)** (pp. 108–109). Let `A` be the set of the points `x` of `M` with
`dim M^{G_x} > dim S^{G_x}`, and let `A` be closed. Let `y` be a point of `S` which is fixed by `G`,
and let `Φ : M → S` be an equivariant map with `Φ(x) = y` for `x` in `A`. There are integers `b(K)`,
for `(K)` in `O_*(M ∖ A, S)`, such that for each subgroup `H` for which `M^H` and `S^H` are
connected oriented manifolds of the same positive dimension

`deg(Φ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the second sum is over the points `g K` of `G / K` which are fixed by `H`. -/
theorem corollary_5_3_b (hM : IsLocallyLinear G M)
    (hAe : A = excessDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (h : ∀ x ∈ A, Φ x = y) :
    ∃ b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
      r.deg Φ (isEquiv_of_smul hρ hΦ) = ∑ L, b L * fixedCosetSum (X L) r := by
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨b, hb⟩ := theorem_5_5_b hρ hM hAc (smul_mem_of_eq_excessDimensionSet hAe)
    (fun x hx => not_lt.mp fun h => hx (hAe.ge h)) hK X Φ (ContinuousMap.const M y) hΦ
    (fun g _ => (hy g).symm) h
  refine ⟨b, fun H r => ?_⟩
  rw [← hb H r, FixedRow.deg_const, sub_zero]

/-- **Corollary 5.3(b)** (p. 108), the degree of `Φ` on `M`: the integers `b(K)` of
`corollary_5_3_b` satisfy `deg Φ = ∑ α(K, e) b(K) |G / K|`, if the action of `G` is concordant with
the orientations of `M` and `S`. For a finite group `G` the group `T` of the book is trivial, and
`χ(G / K) = |G / K|`. -/
theorem corollary_5_3_b_degree (hM : IsLocallyLinear G M)
    (hAe : A = excessDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (h : ∀ x ∈ A, Φ x = y) (r : FixedRow ρ M (⊥ : Subgroup G))
    (hr : r.NormalizerConcordant) :
    ∃ b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ,
      r.deg Φ (isEquiv_of_smul hρ hΦ) = ∑ L, alpha (X L) r * b L * L.1.out.index := by
  classical
  obtain ⟨b, hb⟩ := corollary_5_3_b hρ hM hAe hAc hK X hy Φ hΦ h
  refine ⟨b, (hb ⊥ r).trans ((sum_fixedCosetSum_eq_of_normal X r b hr).trans ?_)⟩
  rw [Finset.filter_true_of_mem fun L _ => (orbitType_mk_mono bot_le).trans
    (OrbitType.mk_out L.1).le]
  exact Finset.sum_congr rfl fun L _ => by rw [card_normalizerCosets_bot]

/-- **Corollary 5.3(c)** (p. 109). Under the assumptions of `corollary_5_3_b` let the spheres `S^K`
for `(K)` in `O_*(M ∖ A, S)` have positive dimension. For each family of integers `b(K)`, for `(K)`
in `O_*(M ∖ A, S)`, there is an equivariant map `Φ : M → S` with `Φ(x) = y` for `x` in `A` which
satisfies the formula of `corollary_5_3_b` with the given integers. -/
theorem corollary_5_3_c (hM : IsLocallyLinear G M)
    (hAe : A = excessDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (hK : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (h2 : ∀ L ∈ (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      2 ≤ finrank ℝ (fixedVec ρ L.out))
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
      (∀ x ∈ A, Φ x = y) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg Φ (isEquiv_of_smul hρ hΦ) = ∑ L, b L * fixedCosetSum (X L) r := by
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨Φ, hΦ, h, hb⟩ := theorem_5_5_c hρ hM hAc
    (smul_mem_of_eq_excessDimensionSet hAe) hK h2 X (ContinuousMap.const M y)
    (fun g _ => (hy g).symm) b
  refine ⟨Φ, hΦ, h, fun H r => ?_⟩
  rw [← hb H r, FixedRow.deg_const, sub_zero]

end ExcessDimension

end General

section Classification

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)] [ContinuousSMul G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  {A : Set M} (K : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ

/-- **Theorem 5.5(d)** (p. 108). Let `dim M^H ≤ dim S^H ≥ 1` and let `M^H` be connected for the
isotropy groups `H` of the points of `M ∖ A`. If `dim M^H = dim S^H`, let `M^H` be oriented, let the
action of `N(H)` be concordant with the orientations of `M^H` and `S^H`, and let the condition
(5.25) hold for `H`. Let `Φ` and `Ψ` be equivariant maps from `M` to `S` which agree on `A`, and let
`b(K)` be integers which satisfy the formula of `theorem_5_5_b`. Then `Φ` and `Ψ` are equivariantly
homotopic if and only if `b(K) = 0` for all `(K)` in `O_*(M ∖ A, S)`. -/
theorem theorem_5_5_d (hM : IsLocallyLinear G M) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hconn : ∀ x ∉ A, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    (h2 : ∀ x ∉ A, 2 ≤ finrank ℝ (fixedVec ρ (stabilizer G x)))
    (R : ∀ H ∈ isotropyTypesOff G A, coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) → FixedRow ρ M H)
    (hR : ∀ H hH h, (R H hH h).NormalizerConcordant)
    (h25 : ∀ H ∈ isotropyTypesOff G A, coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) → TopDegreeCondition ρ K H)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A)
    (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ)
    (hb : ∀ (H : Subgroup G) (r : FixedRow ρ M H),
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ L, b L * fixedCosetSum (X L) r) :
    IsGHomotopic G Φ Ψ ↔ ∀ L, b L = 0 := by
  have h2' : ∀ H ∈ isotropyTypesOff G A, 2 ≤ finrank ℝ (fixedVec ρ H) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h2 x hx
  have hS (H : Subgroup G) (hH : H ∈ isotropyTypesOff G A) :
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) =
        (finrank ℝ (fixedVec ρ H) - 1 : ℕ) :=
    coveringDim_fixedSphere hρ (Nat.sub_add_cancel ((h2' H hH).trans' one_le_two)).symm
  have hF (H : Subgroup G) : coveringDim (fixedPoints H M) = coveringDim (fixedSubMulAction H M) :=
    (fixedPointsEquivFixedSubMulAction M H).coveringDim_congr
  have hdim (H : Subgroup G) (hH : H ∈ isotropyTypesOff G A)
      (h' : coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ)) :
      coveringDim (fixedSubMulAction H M) =
        coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) := by
    rw [hS H hH, ← hF, h']
  rw [isGHomotopic_iff_deg_eq (f₁ := ⟨Φ, hΦ⟩) (f₂ := ⟨Ψ, hΨ⟩) hρ K hM hAc hA
    (by rintro _ ⟨x, hx, rfl⟩; exact hconn x hx) h2'
    (fun H hH => by
      rw [hF, ← hS H hH]
      obtain ⟨x, hx, rfl⟩ := hH
      exact hd x hx)
    (fun H hH h' => R H hH (hdim H hH h')) (fun H hH h' => h25 H hH (hdim H hH h')) h]
  constructor
  · intro h'
    have hL (L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))) :
        L.1.out ∈ isotropyTypesOff G A := exists_stabilizer_eq_out hA L.2
    have hL' (L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))) := L.2.1.2.2
    refine (forall_deg_eq_iff (fun L L' hLL => Subtype.ext ((OrbitType.mk_out L.1).symm.trans
      (hLL.trans (OrbitType.mk_out L'.1)))) (fun L => (X L).model)
      (fun L => R L.1.out (hL L) (hL' L)) (fun L => hR _ _ _) (isEquiv_of_smul hρ hΦ)
      (isEquiv_of_smul hρ hΨ) b fun L => hb _ _).mp fun L => ?_
    exact h' L.1.out (hL L) (by rw [hF, hL' L, hS _ (hL L)])
  · intro h' H hH hd'
    have := hb H (R H hH (hdim H hH hd'))
    rw [Finset.sum_eq_zero fun L _ => by rw [h' L, zero_mul], sub_eq_zero] at this
    exact this

/-- **Theorem 5.5(d)** (p. 108), the equivalence for one subgroup. Suppose that there is an
equivariant map `M → S`. Let `H` be a subgroup for which `M^H` is a closed connected oriented
manifold of the dimension of `S^H`. The condition (5.25) holds for `H` if and only if any two
`W(H)`-maps `M^H → S^H` which agree on `M^{>H}` and have the same degree are `W(H)`-homotopic
relative to `M^{>H}`. -/
theorem theorem_5_5_d_iff (hM : IsLocallyLinear G M) {H : Subgroup G} (r : FixedRow ρ M H)
    (Φ : GMap G M (sphere (0 : V) 1)) :
    TopDegreeCondition ρ K H ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) → r.mapDeg hρ f = r.mapDeg hρ g →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) :=
  have := hM.metrizableSpace
  topDegreeCondition_iff hρ K r Φ

/-- The condition (5.25) in Theorem 5.5(d) does not depend on the equivariant cell structure. -/
theorem theorem_5_5_condition_iff (hM : IsLocallyLinear G M) {H : Subgroup G} (r : FixedRow ρ M H)
    (Φ : GMap G M (sphere (0 : V) 1)) (K' : RelGCWComplex.{0, 0} G (univ : Set M) ∅) :
    TopDegreeCondition ρ K H ↔ TopDegreeCondition ρ K' H :=
  (theorem_5_5_d_iff hρ K hM r Φ).trans (theorem_5_5_d_iff hρ K' hM r Φ).symm

/-- **Remark 5.6** (p. 107) for Theorem 5.5(d): the condition (5.25) holds if `G` is nilpotent, in
particular if `G` is abelian, and if the action of `N(H)` is concordant with the orientations of
`M^H` and `S^H`. -/
theorem theorem_5_5_condition_of_isNilpotent [Group.IsNilpotent G] (hM : IsLocallyLinear G M)
    {H : Subgroup G} (r : FixedRow ρ M H) (hr : r.NormalizerConcordant) :
    TopDegreeCondition ρ K H :=
  topDegreeCondition_of_isNilpotent hρ K hM r hr

/-- **Corollary 5.3(d)** (p. 109). Let `A` be the set of the points `x` of `M` with
`dim M^{G_x} > dim S^{G_x}`, let `A` be closed, and let `y` be a point of `S` which is fixed by `G`.
Let the assumptions of `theorem_5_5_d` hold for the isotropy groups of the points of `M ∖ A`. An
equivariant map `Φ : M → S` with `Φ(x) = y` for `x` in `A`, with integers `b(K)` as in
`corollary_5_3_b`, is equivariantly homotopic to the constant map with the value `y` if and only if
`b(K) = 0` for all `(K)` in `O_*(M ∖ A, S)`. -/
theorem corollary_5_3_d (hM : IsLocallyLinear G M)
    (hAe : A = excessDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    (hconn : ∀ x ∉ A,
      IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    (h2 : ∀ x ∉ A,
      2 ≤ finrank ℝ (fixedVec ρ (stabilizer G x)))
    (R : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedSubMulAction H M) = coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) →
        FixedRow ρ M H)
    (hR : ∀ H hH h, (R H hH h).NormalizerConcordant)
    (h25 : ∀ H ∈ isotropyTypesOff G A,
      coveringDim (fixedSubMulAction H M) = coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) →
        TopDegreeCondition ρ K H)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))]
    (X : ∀ L : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)),
      NormalMap ρ M L.1.out)
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (h : ∀ x ∈ A, Φ x = y)
    (b : (equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) → ℤ)
    (hb : ∀ (H : Subgroup G) (r : FixedRow ρ M H),
      r.deg Φ (isEquiv_of_smul hρ hΦ) = ∑ L, b L * fixedCosetSum (X L) r) :
    IsGHomotopic G Φ (ContinuousMap.const M y) ↔ ∀ L, b L = 0 :=
  theorem_5_5_d hρ K hM hAc (smul_mem_of_eq_excessDimensionSet hAe)
    (fun x hx => not_lt.mp fun h => hx (hAe.ge h)) hconn h2 R hR h25 X Φ
    (ContinuousMap.const M y) hΦ (fun g _ => (hy g).symm) h b fun H r => by
      rw [← hb H r, FixedRow.deg_const, sub_zero]

end Classification

end KushkuleyBalanov
