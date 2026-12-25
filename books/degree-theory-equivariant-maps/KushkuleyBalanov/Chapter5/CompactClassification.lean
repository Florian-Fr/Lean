module

public import KushkuleyBalanov.Chapter3.CompactDegreeFamily
public import KushkuleyBalanov.Chapter5.ManifoldClassification
public import TopComb.EquivariantHopf.CompactClassification.Classification
public import TopComb.EquivariantHopf.CompactClassification.MaximalRankRows
public import TopComb.EquivariantHopf.CompactClassification.Realization

/-!
# Chapter 5, Theorem 5.5 and Corollary 5.3 for compact Lie groups

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 107–109. Let a compact Lie group `G` with a maximal torus `T` act on a closed manifold `M` and
orthogonally on `V`, let `S` be the unit sphere of `V`, let `A` be a closed invariant subset of `M`,
and let `f : A → S` be an equivariant map. Suppose that `dim M^H ≤ dim S^H + dim W(H)` for the
isotropy groups `H` of the points of `M ∖ A`. The case of finite groups is
`KushkuleyBalanov.Chapter5.ManifoldClassification`.

* `theorem_5_5_a_lie`: `f` extends to an equivariant map `M → S`.
* `theorem_5_5_b_vanishing`, `theorem_5_5_b_lie`: the degrees of two extensions agree if `(T)` does
  not belong to `O_**(M ∖ A, S)`; the formulas for the differences of the degrees on `M` and on the
  fixed sets `M^H` with one family of integers `b(K)` if `(T)` belongs to `O_**(M ∖ A, S)`.
  `theorem_5_5_b_maximalRank`: the formulas for the fixed sets without a condition on `M^T`.
* `exists_normalMap_off_lie`: existence of the normal maps.
* `theorem_5_5_c_lie`: every family `b(K)` is realized, for each extension `Ψ`, by an extension `Φ`.
* `theorem_5_5_d_lie`: if the condition (5.25) holds, `Φ` and `Ψ` are equivariantly homotopic if and
  only if `b = 0`. `theorem_5_5_d_iff_lie`: the equivalence of the condition (5.25) for one subgroup
  `H` and of the classification by the degree over `M^H`.
* `corollary_5_3_a_lie`, `corollary_5_3_a_extension`, `corollary_5_3_b_lie`, `corollary_5_3_c_lie`,
  `corollary_5_3_d_lie`: the comparison with a constant map `μ`, where `A` is the set of the points
  `x` with `dim M^{G_x} > dim S^{G_x} + dim W(G_x)`.

## The form of the statements

*Orbit types.* The isotropy groups `K ≥ T` have finite Weyl groups, so the condition of the theorem
gives `dim M^K ≤ dim S^K` for them. As in Theorem 3.2, the set `O_**(M ∖ A, S, T)` then consists of
the orbit types `(K) ≥ (T)` of the points outside `A` with `dim M^K = dim S^K`
(`equalDimensionTypesOff`), together with the normal maps (`NormalMap`), and `K L ≥ T` denotes a
representative of the orbit type `L`, see `exists_representative`. A maximal torus need not be
an isotropy group. The condition `(T) ∈ O_**(M ∖ A, S)` is expressed by the fixed sets: `M^T` is not
contained in `A`, `dim M^T = dim S^T`, and there is a normal map for `T`.

*The degree formula.* As in `theorem_3_2`, the contribution of `(K)` in the row of `H` is the sum of
the coefficients `α(K, g⁻¹ H g)` over the points `g K` of `G / K` which are fixed by `H`
(`fixedPointSum`). It is the printed product `α(K, H) |N(H, K)|` if the action of `N(H)` is
concordant with the orientations of `M^H` and `S^H`, and if these points form one orbit of `N(H)`;
the theorems contain this form as well. The formulas hold with one family `b(K)` for all subgroups
`H` which contain a conjugate of `T`, and for which `M^H` is a closed connected oriented manifold of
the dimension of `S^H` (`TopComb.OrbitDegree.FixedRow`).

*Manifolds.* The action on `M` is assumed to be locally smooth. The fixed sets `M^H` for the
isotropy groups `H` in question are connected. The spheres `S^H` with finite `W(H)` which are used
in the parts (c) and (d) have positive dimension.

*The set `A`.* The parts (c) and (d) are stated for closed invariant sets `A`; the assumption that
`A` is a `G`-ENR is not used. In Corollary 5.3 the set `A` is assumed to be closed.

*The condition (5.25).* The formalization uses the form of `theorem_5_4_d`: for the isotropy groups
`H` with finite `W(H)` and `dim M^H = dim S^H = n`, the homomorphism
`𝔥ⁿ_{W(H)}(M^H, M^{>H}; πₙ(S^H)) → Hⁿ(M^H; ℤ)` is injective
(`TopComb.OrbitDegree.LieTopDegreeCondition`). It is expressed by an equivariant cell structure
of `M`, and does not depend on its choice, `theorem_5_5_condition_iff_lie`. The equivalence in part
(d) is stated, as for finite groups, for one subgroup `H` and homotopies relative to `M^{>H}`.

*Corollary 5.3(a).* The statement `deg Φ = 0` is proved for all equivariant maps `Φ` if
`dim M^T < dim S^T` or `M^T = ∅`, and for the maps `Φ` with `Φ = μ` on `A` if `(T)` does not belong
to `O_**(M ∖ A, S)`. For `dim M^T > dim S^T` the condition `Φ = μ` on `A` is used: let the circle
group act by scalars on `ℂ²`, and let `D` be the disc bundle of the tautological line bundle over
`ℂP¹` with the projection `D → D⁴`. The boundary of `D³ × D` is a closed manifold `M` with
`M^T = S² × ℂP¹`, and the induced equivariant map from `M` to the boundary `S⁶` of `D³ × D⁴` has
degree one, while `(S⁶)^T = S²`. A similar example, with maps from `S² × S³` to `S⁵`, is formalized
in `KushkuleyBalanov.Chapter3.BlowDownExample`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
  TopComb.OrbitDegreeCompact TopComb.OrbitDegreeMaximalRank
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

section Types

variable {G : Type} {X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

variable (G Y) in
/-- **The set `A` of Corollary 5.3** (p. 108) for a compact Lie group: the points `x` of `X` with
`dim X^{G_x} > dim Y^{G_x} + dim W(G_x)`. -/
def excessWeylDimensionSet : Set X :=
  {x | coveringDim (fixedSubMulAction (stabilizer G x) Y) +
    coveringDim (WeylGroup (stabilizer G x)) < coveringDim (fixedSubMulAction (stabilizer G x) X)}

theorem smul_mem_of_eq_excessWeylDimensionSet [IsTopologicalGroup G] [ContinuousConstSMul G X]
    [ContinuousConstSMul G Y] {A : Set X} (hA : A = excessWeylDimensionSet G Y) :
    ∀ g : G, ∀ x ∈ A, g • x ∈ A := by
  subst hA
  intro g x hx
  have h : OrbitType.mk (stabilizer G (g • x)) = OrbitType.mk (stabilizer G x) :=
    orbitTypeOf_smul G g x
  change coveringDim _ + coveringDim (NormalizerQuotient _) < coveringDim _
  rw [coveringDim_fixed_of_orbitType_eq X h, coveringDim_fixed_of_orbitType_eq Y h,
    coveringDim_normalizerQuotient_congr h]
  exact hx

end Types

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  (hc : Continuous fun p : G × V => ρ p.1 p.2) {T : Subgroup G} {A : Set M}

/-! ### Theorem 5.5(a) -/

section Existence

include hρ hc

omit [CompactSpace G] [FiniteDimensional ℝ V] in
private theorem continuousSMul_sphere : ContinuousSMul G (sphere (0 : V) 1) := by
  refine ⟨continuous_induced_rng.mpr ?_⟩
  exact (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
    fun p => (hρ p.1 p.2).symm

include hG hM

/-- **Theorem 5.5(a)** (p. 107). Let `dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of
the points of `M ∖ A`. Every equivariant map from the closed invariant set `A` to the unit sphere
`S` of `V` extends to an equivariant map `M → S`. -/
theorem theorem_5_5_a_lie (hAc : IsClosed A) (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hA g a a.2⟩ = g • f a) :
    ∃ Φ : C(M, sphere (0 : V) 1), (∀ (g : G) x, Φ (g • x) = g • Φ x) ∧ ∀ a : A, Φ a = f a :=
  have := metrizableSpace_of_isLocallySmooth hG hM
  have := continuousSMul_sphere hρ hc
  exists_equivariant_extension_unitSphere_of_lie hG hρ hAc hA
    ((hM.finite_image_orbitTypeOf hG isCompact_univ).subset (image_mono (subset_univ _))) hd f hf

end Existence

/-! ### The dimensions -/

section Dimensions

include hG

omit [CompactSpace M] in
/-- The isotropy groups of maximal rank have finite Weyl groups. -/
private theorem finite_weylGroup_stabilizer (hT : IsMaximalTorus T) {x : M}
    (hx : T ≤ stabilizer G x) :
    Finite (WeylGroup (stabilizer G x)) ∧ coveringDim (WeylGroup (stabilizer G x)) = 0 := by
  have := hG.isTopologicalGroup
  have hc : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have := remark_3_1_maximalRank hG hT hc hx
  exact ⟨this, coveringDim_normalizerQuotient_eq_zero hc⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompactSpace M] in
/-- The condition on the dimensions for the isotropy groups of maximal rank. -/
private theorem dim_le_of_maximalRank (hT : IsMaximalTorus T)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x))) :
    ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) := fun x hx hTx => by
  have h := hd x hx
  rwa [(finite_weylGroup_stabilizer hG hT hTx).2, add_zero] at h

include hρ hM

/-- A generic point of `M^T` outside `A`. -/
private theorem exists_generic (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hconn : IsPreconnected (fixedSubMulAction T M : Set M))
    (hTA : ¬ (fixedSubMulAction T M : Set M) ⊆ A) :
    ∃ y ∉ A, ∃ n : ℕ, T ≤ stabilizer G y ∧ finrank ℝ (fixedVec ρ (stabilizer G y)) = n + 1 ∧
      coveringDim (fixedSubMulAction T M) ≤ coveringDim (fixedSubMulAction (stabilizer G y) M) ∧
      coveringDim (fixedSubMulAction (stabilizer G y) M) ≤ n := by
  obtain ⟨x, hxT, hxA⟩ := not_subset.mp hTA
  have : Finite (NormalizerQuotient T) := by
    have := hG.isTopologicalGroup
    have := hG.t2Space
    exact remark_3_1_maximalRank hG hT hT.isTorus.isClosed le_rfl
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨y, hy, hTy, hle⟩ := exists_coveringDim_fixed_le hG hM hT.isTorus.isClosed hconn
    hAc.isOpen_compl hxA hxT
  have h₀ := finrank_pos_of_coveringDim_le_add hρ (hd y hy)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ (fixedVec ρ (stabilizer G y)) = n + 1 :=
    ⟨_, (Nat.sub_add_cancel h₀).symm⟩
  exact ⟨y, hy, n, hTy, hn, hle, (dim_le_of_maximalRank hG hT hd y hy hTy).trans
    (coveringDim_fixedSphere hρ hn).le⟩

/-- The dimension of `M^T` if `M^T` is not contained in `A`. -/
private theorem dim_torus_le (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hconn : IsPreconnected (fixedSubMulAction T M : Set M))
    (hTA : ¬ (fixedSubMulAction T M : Set M) ⊆ A) : coveringDim (fixedSubMulAction T M) ≤
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)) := by
  obtain ⟨y, -, n, hTy, hn, h₁, h₂⟩ := exists_generic hρ hG hM hT hAc hd hconn hTA
  exact (h₁.trans h₂).trans ((le_coveringDim_fixedSphere_iff hρ).mpr
    (hn.ge.trans (Submodule.finrank_mono (fixedVec_mono hTy))))

end Dimensions

/-! ### Theorem 5.5(b) -/

section Formula

omit [CompactSpace G] [CompactSpace M] [ContinuousSMul G M] [T2Space M] [TopologicalSpace G]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Equivariant maps with the same restriction to `A` are equivariantly homotopic over `A`. -/
private theorem homotopicOver_of_eqOn (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    {Φ Ψ : C(M, sphere (0 : V) 1)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (h : EqOn Φ Ψ A) :
    EquivariantlyHomotopicOver hA Φ Ψ :=
  ⟨⟨fun p => Φ p.1, by fun_prop⟩, fun g x _ => hΦ g x, fun _ => rfl, fun x => h x.2⟩

include hρ hG hM hc

/-- **Theorem 5.5(b)** (p. 107), the case that `(T)` does not belong to `O_**(M ∖ A, S)`. Let
`dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the points of `M ∖ A`, and let `M^T`
be connected. If `M^T` is contained in `A`, or if `dim M^T ≠ dim S^T`, any two equivariant
extensions `Φ` and `Ψ` of a map `f : A → S` have the same degree. -/
theorem theorem_5_5_b_vanishing (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hconn : IsPreconnected (fixedSubMulAction T M : Set M))
    (hTO : (fixedSubMulAction T M : Set M) ⊆ A ∨ coveringDim (fixedSubMulAction T M) ≠
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EqOn Φ Ψ A) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = r.deg Ψ (isEquiv_of_smul hρ hΨ) := by
  refine theorem_3_2'_a hρ hG hM hc hT.isTorus hAc hA ?_ r Φ Ψ hΦ hΨ
    (homotopicOver_of_eqOn hA hΦ h)
  by_cases hTA : (fixedSubMulAction T M : Set M) ⊆ A
  · exact Or.inl hTA
  · exact Or.inr ((dim_torus_le hρ hG hM hT hAc hd hconn hTA).lt_of_ne (hTO.resolve_left hTA))

end Formula

/-! ### Existence of the normal maps -/

section NormalMaps

include hρ hG hM hc

/-- **The existence of the normal maps** (observation 3) on p. 45) for the orbit types in
`O_*(M ∖ A, S, T)`. Let `K` be the isotropy group of a point outside the closed set `A`, let `M^K`
be connected with `dim M^K = dim S^K`, and let `dim M^L ≤ dim S^L` for the isotropy groups
`L = K ∩ G_y` of the action of `K` at the points `y` outside `A`. Then there is a normal map
for `K`. -/
theorem exists_normalMap_off_lie (hAc : IsClosed A) {K : Subgroup G} {x : M} (hx : x ∉ A)
    (hxK : stabilizer G x = K) (hK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hdim : coveringDim (fixedSubMulAction K M) =
      coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    (hd : ∀ y ∉ A, coveringDim (fixedSubMulAction (K ⊓ stabilizer G y) M) ≤
      coveringDim (fixedSubMulAction (K ⊓ stabilizer G y) (sphere (0 : V) 1))) :
    Nonempty (NormalMap ρ M K) := by
  have := hG.isTopologicalGroup
  have hKc : IsClosed (K : Set G) := hxK ▸
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨S, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hKc (x := x) fun k hk => by
    rwa [← hxK] at hk
  have h₁ := coveringDim_fixed_eq_finrank hG hM hKc hK τ
  have h₂ := (le_coveringDim_fixedSphere_iff (ρ := ρ) hρ).mp (h₁.symm.trans hdim).le
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ (fixedVec ρ K) = m + 1 :=
    ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have h₃ : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
    rw [h₁, coveringDim_fixedSphere hρ hm, Nat.cast_inj] at hdim
    rw [hm, hdim]
  obtain ⟨D⟩ := exists_normalModel_of_dim hG hKc hc hM τ hAc.isOpen_compl hx h₃
    fun y hy n hn => (le_coveringDim_fixedSphere_iff hρ).mp (hn.trans (hd y hy))
  exact ⟨{ a := x, T := S, tube := τ, model := D }⟩

end NormalMaps

/-! ### Theorem 5.5(c) -/

section Realization

variable [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)]
  {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ V] in
/-- The orbit types `(K)` with `(H) ≰ (K)` do not contribute. -/
private theorem sum_fixedPointSum [ContinuousConstSMul G M] [FiniteDimensional ℝ V]
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (X : ∀ L, NormalMap ρ M (K L))
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ) {H : Subgroup G}
    (r : FixedRow ρ M H) :
    ∑ L, b L * fixedPointSum (X L) r =
      ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs with hL
  · rfl
  · rw [fixedPointSum_eq_zero (X L) r (by rwa [hKL L]), mul_zero]

omit [TopologicalSpace G] [CompactSpace G] in
/-- The right side of the formula with the numbers `|N(H, K)|`. -/
private theorem sum_fixedPointSum_normalizer [ContinuousConstSMul G M]
    (X : ∀ L, NormalMap ρ M (K L))
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ) {H : Subgroup G}
    (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (h : ∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
      range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) :
    ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r =
      ∑ L with OrbitType.mk H ≤ L.1,
        alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) :=
  Finset.sum_congr rfl fun L hL => by
    rw [fixedPointSum_eq_of_range (X L) r hr (h L (Finset.mem_filter.mp hL).2)]
    ring

omit [CompactSpace G] [CompactSpace M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)] in
include hG in
/-- The orbit types of maximal rank have closed representatives. -/
private theorem isClosed_representative (hKL : ∀ L, OrbitType.mk (K L) = L.1)
    (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) : IsClosed (K L : Set G) := by
  have := hG.isTopologicalGroup
  obtain ⟨-, x, -, hx⟩ := L.2
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hx.trans (hKL L).symm)
  rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
  exact TauCeti.isClosed_stabilizer (x := g • x) (continuous_id.smul continuous_const)

include hG in
/-- The sum in the formula for the degree on `M` is the difference of the degrees on `M^T`. -/
private theorem deg_sub_eq_mul (hT : IsMaximalTorus T)
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L) (X : ∀ L, NormalMap ρ M (K L))
    (r : FixedRow ρ M T) (hr : r.NormalizerConcordant)
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ) {a d d' : ℤ}
    (h₁ : d = a * ∑ L, alpha (X L) r * b L * Cech.eulerChar (G ⧸ K L) ∅)
    (h₂ : d' = ∑ L with OrbitType.mk T ≤ L.1, b L * fixedPointSum (X L) r) : d = a * d' := by
  rw [h₁, h₂, ← sum_fixedPointSum hKL]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [fixedPointSum_maximalTorus hG hT (isClosed_representative hG hKL L) (hTK L) (X L) r hr]
  ring

include hρ hG hM hc

/-- **Theorem 5.5(c)** (p. 108). Let `dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of
the points of `M ∖ A`. Let `K L ≥ T` be a representative of each orbit type `L` in
`O_**(M ∖ A, S, T)` with a normal map, such that `M^{K L}` is connected and `S^{K L}` has positive
dimension. For each equivariant map `Ψ : M → S` and each family of integers `b(K)`, for `(K)` in
`O_**(M ∖ A, S, T)`, there is an equivariant map `Φ : M → S` which agrees with `Ψ` on `A`, such that
for all subgroups `H` which contain a conjugate of `T`, and for which `M^H` and `S^H` are connected
oriented manifolds of the same positive dimension,

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the first sum is over the orbit types `(K)` in `O_**(M ∖ A, S, H)`, and the second sum is over
the points `g K` of `G / K` which are fixed by `H`. If the action of `N(H)` is concordant with the
orientations, and if for each of these orbit types the points of `G / K` fixed by `H` form the orbit
of the coset `K` under `N(H)`, this is the printed formula
`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem theorem_5_5_c_lie (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (h2 : ∀ L, 2 ≤ finrank ℝ (fixedVec ρ (K L))) (X : ∀ L, NormalMap ρ M (K L))
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x), EqOn Φ Ψ A ∧
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.NormalizerConcordant →
        (∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
          range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := continuousSMul_sphere hρ hc
  obtain ⟨Φ, hΦ, h₁, h₂⟩ := exists_equivariant_degree_sub_eq_sum hG hM hρ hAc hA hT hd hTK
    (fun L => by
      obtain ⟨-, x, hx, hL⟩ := L.2
      exact ⟨x, hx, hL.trans (hKL L).symm⟩) hK (fun L => (X L).model) h2 b
    (isEquiv_of_smul hρ hΨ)
  have h₃ (H : Subgroup G) (r : FixedRow ρ M H) (hH : OrbitType.mk T ≤ OrbitType.mk H) :
      r.deg Φ hΦ - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r :=
    (h₂ H hH r).trans (sum_fixedPointSum hKL X b r)
  exact ⟨Φ, fun g x => Subtype.ext ((hΦ g x).trans (hρ g (Φ x)).symm), h₁, h₃,
    fun H r hH hr h => (h₃ H r hH).trans (sum_fixedPointSum_normalizer X b r hr h)⟩

omit [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)] in
/-- A change of the degree on `M^T`. -/
private theorem exists_deg_torus_ne (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hTA : ¬ (fixedSubMulAction T M : Set M) ⊆ A)
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M)) (X : ∀ L, NormalMap ρ M (K L))
    (r : FixedRow ρ M T) (hr : r.NormalizerConcordant)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x), EqOn Φ Ψ A ∧
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) ≠ 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := continuousSMul_sphere hρ hc
  have : ConnectedSpace (fixedSubMulAction T M) := r.connectedSpace
  have hconn : IsPreconnected (fixedSubMulAction T M : Set M) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨y, hyA, n, hTy, hn, h₁, h₂⟩ := exists_generic hρ hG hM hT hAc hd hconn hTA
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have hrT : finrank ℝ (fixedVec ρ T) = r.m + 1 + 1 := r.fact.out
  have hdT : coveringDim (fixedSubMulAction T M) = (r.m + 1 : ℕ) :=
    (fixedPointsEquivFixedSubMulAction M T).coveringDim_congr.symm.trans r.coveringDim_eq
  have hmn : r.m + 1 ≤ n := by
    rw [hdT] at h₁
    exact_mod_cast h₁.trans h₂
  have hnm : n + 1 ≤ r.m + 1 + 1 := by
    rw [← hn, ← hrT]
    exact Submodule.finrank_mono (fixedVec_mono hTy)
  have hdim : coveringDim (fixedSubMulAction (stabilizer G y) M) =
      coveringDim (fixedSubMulAction (stabilizer G y) (sphere (0 : V) 1)) := by
    rw [coveringDim_fixedSphere hρ hn]
    refine h₂.antisymm (le_trans ?_ h₁)
    rw [hdT]
    exact_mod_cast (by omega : n ≤ r.m + 1)
  let L₀ : equalDimensionTypesOff M (sphere (0 : V) 1) A T := ⟨orbitTypeOf G y,
    (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono hTy, ⟨y, rfl⟩, hdim⟩, y, hyA, rfl⟩
  have hL₀ : OrbitType.mk (K L₀) = OrbitType.mk (stabilizer G y) := hKL L₀
  have hV : finrank ℝ (fixedVec ρ (K L₀)) = finrank ℝ (fixedVec ρ T) := by
    refine (Submodule.finrank_mono (fixedVec_mono (hTK L₀))).antisymm ?_
    have h₃ := coveringDim_fixed_of_orbitType_eq (sphere (0 : V) 1) hL₀
    rw [coveringDim_fixedSphere hρ hn] at h₃
    have := (le_coveringDim_fixedSphere_iff hρ).mp h₃.ge
    omega
  have hKc : IsClosed (K L₀ : Set G) := by
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hL₀.symm
    rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact TauCeti.isClosed_stabilizer (x := g • y) (continuous_id.smul continuous_const)
  have : Finite (NormalizerQuotient T) := remark_3_1_maximalRank hG hT hT.isTorus.isClosed le_rfl
  obtain ⟨Φ, hΦ, h₃, h₄⟩ := exists_equivariant_degree_sub_eq_sum hG hM hρ hAc hA hT hd
    (ι := Unit) (K := fun _ => K L₀) (fun _ => hTK L₀) (fun _ => ⟨y, hyA, hL₀.symm⟩)
    (fun _ => hK L₀) (fun _ => (X L₀).model) (fun _ => by rw [hV, hrT]; omega) (fun _ => 1)
    (isEquiv_of_smul hρ hΨ)
  refine ⟨Φ, fun g x => Subtype.ext ((hΦ g x).trans (hρ g (Φ x)).symm), h₃, ?_⟩
  rw [h₄ T le_rfl r, Finset.univ_unique, Finset.sum_singleton, one_mul]
  refine fixedCosetCoeff_ne_zero r hr (X L₀).model (hTK L₀) hV
    (finite_fixedCosets hG hT.isTorus.isClosed hKc) fun g hg => ?_
  have h₅ := (mk_mem_fixedPoints_iff g).mpr hg
  rw [← range_normalizerCosetMap_maximalTorus hG hT hKc (hTK L₀)] at h₅
  obtain ⟨q, hq⟩ := h₅
  induction q using QuotientGroup.induction_on with | H m => ?_
  exact ⟨m, m.2, hq⟩

/-- **Theorem 5.5(b)** (pp. 107–108), the case that `(T)` belongs to `O_**(M ∖ A, S)`. Let
`dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of the points of `M ∖ A`. Suppose that
`M^T` is not contained in `A`, that there is a normal map for `T`, and that `M^T` and `S^T` are
connected oriented manifolds of the same positive dimension on which `N(T)` acts concordantly. Let
`K L ≥ T` be a representative of each orbit type `L` in `O_**(M ∖ A, S, T)` with a normal map, such
that `M^{K L}` is connected. Let `f : A → S` be an equivariant map. There is a unique integer `a`
such that for any two equivariant extensions `Φ` and `Ψ` of `f` there are integers `b(K)`, for `(K)`
in `O_**(M ∖ A, S, T)`, with the following properties.

* `deg Φ - deg Ψ = a ∑ α(K, T) b(K) χ(G / K)`, where the sum is over `O_**(M ∖ A, S, T)`.
* For all subgroups `H` which contain a conjugate of `T`, and for which `M^H` and `S^H` are
  connected oriented manifolds of the same positive dimension,
  `deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`, where the first sum is over the orbit
  types `(K)` in `O_**(M ∖ A, S, H)`, and the second sum is over the points `g K` of `G / K` which
  are fixed by `H`. If the action of `N(H)` is concordant with the orientations, and if for each of
  these orbit types the points of `G / K` fixed by `H` form the orbit of the coset `K` under `N(H)`,
  this is the printed formula `deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem theorem_5_5_b_lie (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hTA : ¬ (fixedSubMulAction T M : Set M) ⊆ A)
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) (f : C(A, sphere (0 : V) 1))
    (hf : ∀ (g : G) (a : A), f ⟨g • (a : M), hA g a a.2⟩ = g • f a) :
    ∃! a : ℤ, ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), (∀ x : A, Φ x = f x) → (∀ x : A, Ψ x = f x) →
      ∃ b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ,
        (r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          a * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅) ∧
        (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
        ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.NormalizerConcordant →
          (∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
            range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
          r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ L with OrbitType.mk H ≤ L.1,
              alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := hG.isTopologicalGroup
  have key := theorem_3_2' hρ hG hM hc hT hAc hA (dim_le_of_maximalRank hG hT hd) hKL hTK hK X₀ X r
    r' hr'
  obtain ⟨a, ha⟩ := key
  refine ⟨a, fun Φ Ψ hΦ hΨ h h' => ha Φ Ψ hΦ hΨ (homotopicOver_of_eqOn hA hΨ fun x hx =>
    (h' ⟨x, hx⟩).trans (h ⟨x, hx⟩).symm), fun a' ha' => ?_⟩
  obtain ⟨Ψ, hΨ, hΨf⟩ := theorem_5_5_a_lie hρ hG hM hc hAc hA hd f hf
  obtain ⟨Φ, hΦ, hΦΨ, hne⟩ := exists_deg_torus_ne hρ hG hM hc hT hAc hA hd hTA hKL hTK hK X r' hr'
    Ψ hΨ
  obtain ⟨b, h₁, h₂, -⟩ := ha Φ Ψ hΦ hΨ (homotopicOver_of_eqOn hA hΨ fun x hx => (hΦΨ hx).symm)
  obtain ⟨b', h₁', h₂', -⟩ := ha' Φ Ψ hΦ hΨ (fun x => (hΦΨ x.2).trans (hΨf x)) hΨf
  have e₁ := deg_sub_eq_mul hG hT hKL hTK X r' hr' b h₁ (h₂ T r' le_rfl)
  have e₂ := deg_sub_eq_mul hG hT hKL hTK X r' hr' b' h₁' (h₂' T r' le_rfl)
  exact mul_right_cancel₀ hne (e₂.symm.trans e₁)

/-- **Theorem 5.5(b) for the fixed sets** (p. 108), without conditions on `M^T`. Under the
assumptions of `theorem_5_5_b_lie` on the isotropy groups and on the representatives `K L`, there
are integers `b(K)`, for `(K)` in `O_**(M ∖ A, S, T)`, which satisfy the formulas of
`theorem_5_5_b_lie` for the degrees on the fixed sets `M^H`, for all subgroups `H` which contain a
conjugate of `T`. -/
theorem theorem_5_5_b_maximalRank (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M)) (X : ∀ L, NormalMap ρ M (K L))
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A) :
    ∃ b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ,
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.NormalizerConcordant →
        (∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
          range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) :=
  have := hG.isTopologicalGroup
  theorem_3_2'_maximalRank hρ hG hM hc hT hAc hA (dim_le_of_maximalRank hG hT hd) hKL hTK hK X Φ Ψ
    hΦ hΨ (homotopicOver_of_eqOn hA hΨ h.symm)

/-! ### Corollary 5.3(a)–(c) -/

omit [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)] in
/-- **Corollary 5.3(a)** (p. 108) for all equivariant maps. Let `S` contain a fixed point of `G`,
and let `dim M^T < dim S^T` or `M^T = ∅`. Every equivariant map from `M` to `S` has degree zero. For
an infinite group `G` this is the case that `(T)` does not belong to `O_**(M, S)` under the
condition `dim M^T ≤ dim S^T`. -/
theorem corollary_5_3_a_lie (hT : IsMaximalTorus T)
    (hTO : (fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) = 0 := by
  rw [theorem_3_2_a hρ hG hM hc hT.isTorus hTO r Φ (ContinuousMap.const M y) hΦ
    fun g _ => (hy g).symm, FixedRow.deg_const]

omit [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)] in
/-- **Corollary 5.3(a)** (p. 108) for the extensions of the constant map on `A`. Let `A` be the set
of the points `x` of `M` with `dim M^{G_x} > dim S^{G_x} + dim W(G_x)`, let `A` be closed, and let
`M^T` be connected. Let `y` be a point of `S` which is fixed by `G`, and let `Φ : M → S` be an
equivariant map with `Φ(x) = y` for `x` in `A`. If `(T)` does not belong to `O_**(M ∖ A, S)`, that
is, if `M^T` is contained in `A` or `dim M^T ≠ dim S^T`, the degree of `Φ` is zero. -/
theorem corollary_5_3_a_extension (hT : IsMaximalTorus T)
    (hAe : A = excessWeylDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    (hconn : IsPreconnected (fixedSubMulAction T M : Set M))
    (hTO : (fixedSubMulAction T M : Set M) ⊆ A ∨ coveringDim (fixedSubMulAction T M) ≠
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (h : ∀ x ∈ A, Φ x = y) : r.deg Φ (isEquiv_of_smul hρ hΦ) = 0 := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ hc
  rw [theorem_5_5_b_vanishing hρ hG hM hc hT hAc (smul_mem_of_eq_excessWeylDimensionSet hAe)
    (fun x hx => not_lt.mp fun h => hx (hAe.ge h)) hconn hTO r Φ (ContinuousMap.const M y) hΦ
    (fun g _ => (hy g).symm) h, FixedRow.deg_const]

/-- **Corollary 5.3(b)** (pp. 108–109). Let `A` be the set of the points `x` of `M` with
`dim M^{G_x} > dim S^{G_x} + dim W(G_x)`, and let `A` be closed. Let `y` be a point of `S` which is
fixed by `G`. Let the assumptions of `theorem_5_5_b_lie` hold for `T` and for the representatives
`K L ≥ T` of the orbit types in `O_**(M ∖ A, S, T)`. There is a unique integer `a` such that for
each equivariant map `Φ : M → S` with `Φ(x) = y` for `x` in `A` there are integers `b(K)`, for `(K)`
in `O_**(M ∖ A, S, T)`, with the following properties.

* `deg Φ = a ∑ α(K, T) b(K) χ(G / K)`, where the sum is over `O_**(M ∖ A, S, T)`.
* For all subgroups `H` which contain a conjugate of `T`, and for which `M^H` and `S^H` are
  connected oriented manifolds of the same positive dimension,
  `deg(Φ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`, where the first sum is over the orbit types `(K)` in
  `O_**(M ∖ A, S, H)`, and the second sum is over the points `g K` of `G / K` which are fixed by
  `H`. Under the conditions on `H` in `theorem_5_5_b_lie` this is the printed formula
  `deg(Φ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem corollary_5_3_b_lie (hT : IsMaximalTorus T)
    (hAe : A = excessWeylDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    (hTA : ¬ (fixedSubMulAction T M : Set M) ⊆ A)
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) {y : sphere (0 : V) 1}
    (hy : ∀ g : G, g • y = y) :
    ∃! a : ℤ, ∀ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
      (∀ x ∈ A, Φ x = y) → ∃ b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ,
        (r.deg Φ (isEquiv_of_smul hρ hΦ) =
          a * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅) ∧
        (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.deg Φ (isEquiv_of_smul hρ hΦ) =
            ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
        ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.NormalizerConcordant →
          (∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
            range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
          r.deg Φ (isEquiv_of_smul hρ hΦ) =
            ∑ L with OrbitType.mk H ≤ L.1,
              alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ hc
  have hA := smul_mem_of_eq_excessWeylDimensionSet hAe
  have hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)) := fun x hx => not_lt.mp fun h => hx (hAe.ge h)
  have hμ : ∀ (g : G) (x : M), ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    fun g _ => (hy g).symm
  obtain ⟨a, ha⟩ := theorem_3_2' hρ hG hM hc hT hAc hA (dim_le_of_maximalRank hG hT hd) hKL hTK hK
    X₀ X r r' hr'
  refine ⟨a, fun Φ hΦ h => ?_, fun a' ha' => ?_⟩
  · obtain ⟨b, h₁, h₂, h₃⟩ := ha Φ (ContinuousMap.const M y) hΦ hμ
      (homotopicOver_of_eqOn hA hμ fun x hx => (h x hx).symm)
    simp only [FixedRow.deg_const, sub_zero] at h₁ h₂ h₃
    exact ⟨b, h₁, h₂, h₃⟩
  · obtain ⟨Φ, hΦ, h, hne⟩ := exists_deg_torus_ne hρ hG hM hc hT hAc hA hd hTA hKL hTK hK X r' hr'
      (ContinuousMap.const M y) hμ
    obtain ⟨b, h₁, h₂, -⟩ := ha Φ (ContinuousMap.const M y) hΦ hμ
      (homotopicOver_of_eqOn hA hμ h.symm)
    obtain ⟨b', h₁', h₂', -⟩ := ha' Φ hΦ h
    rw [FixedRow.deg_const, sub_zero] at hne h₁
    have h₂ := h₂ T r' le_rfl
    rw [FixedRow.deg_const, sub_zero] at h₂
    have e₁ := deg_sub_eq_mul hG hT hKL hTK X r' hr' b h₁ h₂
    have e₂ := deg_sub_eq_mul hG hT hKL hTK X r' hr' b' h₁' (h₂' T r' le_rfl)
    exact mul_right_cancel₀ hne (e₂.symm.trans e₁)

/-- **Corollary 5.3(c)** (p. 109). Under the assumptions of `corollary_5_3_b_lie` on `A` and `y` let
`K L ≥ T` be a representative of each orbit type `L` in `O_**(M ∖ A, S, T)` with a normal map, such
that `M^{K L}` is connected and `S^{K L}` has positive dimension. For each family of integers
`b(K)`, for `(K)` in `O_**(M ∖ A, S, T)`, there is an equivariant map `Φ : M → S` with `Φ(x) = y`
for `x` in `A` which satisfies the formulas of `corollary_5_3_b_lie` for the degrees on the fixed
sets `M^H` with the given integers. -/
theorem corollary_5_3_c_lie (hT : IsMaximalTorus T)
    (hAe : A = excessWeylDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (h2 : ∀ L, 2 ≤ finrank ℝ (fixedVec ρ (K L))) (X : ∀ L, NormalMap ρ M (K L))
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ) :
    ∃ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
      (∀ x ∈ A, Φ x = y) ∧
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.NormalizerConcordant →
        (∀ L : equalDimensionTypesOff M (sphere (0 : V) 1) A T, OrbitType.mk H ≤ L.1 →
          range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := hG.isTopologicalGroup
  have := continuousSMul_sphere hρ hc
  obtain ⟨Φ, hΦ, h, h₁, h₂⟩ := theorem_5_5_c_lie hρ hG hM hc hT hAc
    (smul_mem_of_eq_excessWeylDimensionSet hAe) (fun x hx => not_lt.mp fun h => hx (hAe.ge h)) hKL
    hTK hK h2 X (ContinuousMap.const M y) (fun g _ => (hy g).symm) b
  simp only [FixedRow.deg_const, sub_zero] at h₁ h₂
  exact ⟨Φ, hΦ, h, h₁, h₂⟩

end Realization

/-! ### Theorem 5.5(d) and Corollary 5.3(d) -/

section Classification

variable [ContinuousSMul G (sphere (0 : V) 1)] (C : RelGCWComplex.{0, 0} G (univ : Set M) ∅)

include hρ hG hM

/-- **Theorem 5.5(d)** (p. 108). Let `dim M^H ≤ dim S^H + dim W(H)` for the isotropy groups `H` of
the points of `M ∖ A`, with strict inequality if `W(H)` is infinite, and let the sets `M^H` be
connected. For those `H` with finite `W(H)` let `dim S^H ≥ 1`. For those with finite `W(H)` and
`dim M^H = dim S^H` let `M^H` be oriented, and let the condition (5.25) hold for `H`. If in addition
`(H) ≥ (T)`, that is, if `(H)` belongs to `O_**(M ∖ A, S, T)`, let the action of `N(H)` be
concordant with the orientations of `M^H` and `S^H`.

Let `Φ` and `Ψ` be equivariant maps from `M` to `S` which agree on `A`, with
`deg(Φ | M^H) = deg(Ψ | M^H)` for the groups `H` with finite `W(H)` and `dim M^H = dim S^H` for
which `(H)` does not belong to `O_**(M ∖ A, S, T)`, and let `b(K)` be integers which satisfy the
formula of `theorem_5_5_b_maximalRank` for the groups `H` which contain a conjugate of `T`. Then `Φ`
and `Ψ` are equivariantly homotopic if and only if `b(K) = 0` for all `(K)` in
`O_**(M ∖ A, S, T)`. -/
theorem theorem_5_5_d_lie (hT : IsMaximalTorus T) (hAc : IsClosed A)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
        coveringDim (WeylGroup (stabilizer G x)))
    (hi : ∀ x ∉ A, Infinite (WeylGroup (stabilizer G x)) →
      coveringDim (fixedSubMulAction (stabilizer G x) M) <
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
          coveringDim (WeylGroup (stabilizer G x)))
    (hconn : ∀ x ∉ A, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    (h2 : ∀ x ∉ A, Finite (WeylGroup (stabilizer G x)) →
      2 ≤ finrank ℝ (fixedVec ρ (stabilizer G x)))
    (R : ∀ H ∈ isotropyTypesOff G A, Finite (WeylGroup H) → coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) → FixedRow ρ M H)
    (hR : ∀ H hH hW h, OrbitType.mk T ≤ OrbitType.mk H → (R H hH hW h).NormalizerConcordant)
    (h25 : ∀ H ∈ isotropyTypesOff G A, Finite (WeylGroup H) →
      coveringDim (fixedSubMulAction H M) = coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) →
        LieTopDegreeCondition ρ hG C H)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L) (X : ∀ L, NormalMap ρ M (K L))
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EqOn Φ Ψ A)
    (hdeg : ∀ H hH hW h, ¬ OrbitType.mk T ≤ OrbitType.mk H →
      (R H hH hW h).deg Φ (isEquiv_of_smul hρ hΦ) = (R H hH hW h).deg Ψ (isEquiv_of_smul hρ hΨ))
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ)
    (hb : ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) :
    IsGHomotopic G Φ Ψ ↔ ∀ L, b L = 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have h2' : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
      2 ≤ finrank ℝ (fixedVec ρ H) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h2 x hx
  have hS (H : Subgroup G) (hH : H ∈ isotropyTypesOff G A) (hW : Finite (NormalizerQuotient H)) :
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ) :=
    coveringDim_fixedSphere hρ (Nat.sub_add_cancel ((h2' H hH hW).trans' one_le_two)).symm
  have hF (H : Subgroup G) : coveringDim (fixedPoints H M) = coveringDim (fixedSubMulAction H M) :=
    (fixedPointsEquivFixedSubMulAction M H).coveringDim_congr
  have hdim (H : Subgroup G) (hH : H ∈ isotropyTypesOff G A) (hW : Finite (NormalizerQuotient H))
      (h' : coveringDim (fixedPoints H M) = (finrank ℝ (fixedVec ρ H) - 1 : ℕ)) :
      coveringDim (fixedSubMulAction H M) =
        coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) := by
    rw [hS H hH hW, ← hF, h']
  rw [isGHomotopic_iff_deg_eq_of_lie (f₁ := ⟨Φ, hΦ⟩) (f₂ := ⟨Ψ, hΨ⟩) hG hM hρ C hAc hA
    (by rintro _ ⟨x, hx, rfl⟩; exact hconn x hx) h2'
    (fun H hH hW => by
      rw [hF, ← hS H hH hW]
      obtain ⟨x, hx, rfl⟩ := hH
      have hc : IsClosed (stabilizer G x : Set G) :=
        TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
      have h' := hd x hx
      rwa [show coveringDim (WeylGroup (stabilizer G x)) = 0 from
        coveringDim_normalizerQuotient_eq_zero hc, add_zero] at h')
    (fun H hH hW => by
      rw [hF]
      obtain ⟨x, hx, rfl⟩ := hH
      exact hi x hx hW)
    (fun H hH hW h' => R H hH hW (hdim H hH hW h'))
    (fun H hH hW h' => h25 H hH hW (hdim H hH hW h')) h]
  -- the representatives are isotropy groups of points outside `A`
  have hL (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) : K L ∈ isotropyTypesOff G A := by
    obtain ⟨-, x, hx, hxL⟩ := L.2
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hxL.trans (hKL L).symm)
    exact ⟨g • x, fun h' => hx (by simpa using hA g⁻¹ _ h'),
      (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg⟩
  have hKc (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) : IsClosed (K L : Set G) := by
    obtain ⟨x, -, hx⟩ := hL L
    rw [← hx]
    exact TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have hW (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) :
      Finite (NormalizerQuotient (K L)) := remark_3_1_maximalRank hG hT (hKc L) (hTK L)
  have hL' (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) :
      coveringDim (fixedSubMulAction (K L) M) =
        coveringDim (fixedSubMulAction (K L) (sphere (0 : V) 1)) := by
    have h' := (hKL L).trans (OrbitType.mk_out L.1).symm
    rw [coveringDim_fixed_of_orbitType_eq M h',
      coveringDim_fixed_of_orbitType_eq (sphere (0 : V) 1) h']
    exact L.2.1.2.2
  have hTL (L : equalDimensionTypesOff M (sphere (0 : V) 1) A T) :
      OrbitType.mk T ≤ OrbitType.mk (K L) := orbitType_mk_mono (hTK L)
  constructor
  · intro h'
    refine (forall_deg_eq_iff_of_lie hG (fun L L' hLL => Subtype.ext ((hKL L).symm.trans
      (hLL.trans (hKL L')))) hKc hW (fun L => (X L).model)
      (fun L => R (K L) (hL L) (hW L) (hL' L)) (fun L => hR _ _ _ _ (hTL L))
      (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ) b fun L => ?_).mp fun L => ?_
    · exact (hb _ _ (hTL L)).trans (sum_fixedPointSum hKL X b _).symm
    · exact h' (K L) (hL L) (hW L) (by rw [hF, hL' L, hS _ (hL L) (hW L)])
  · intro h' H hH hW hd'
    by_cases hTH : OrbitType.mk T ≤ OrbitType.mk H
    · have h₁ := hb H (R H hH hW (hdim H hH hW hd')) hTH
      rw [Finset.sum_eq_zero fun L _ => by rw [h' L, zero_mul], sub_eq_zero] at h₁
      exact h₁
    · exact hdeg H hH hW (hdim H hH hW hd') hTH

/-- **Theorem 5.5(d)** (p. 108), the equivalence for one subgroup. Suppose that there is an
equivariant map `M → S`. Let `H` be a closed subgroup with finite Weyl group for which `M^H` is a
closed connected oriented manifold of the dimension of `S^H`. The condition (5.25) holds for `H` if
and only if any two `W(H)`-maps `M^H → S^H` which agree on `M^{>H}` and have the same degree are
`W(H)`-homotopic relative to `M^{>H}`. -/
theorem theorem_5_5_d_iff_lie {H : Subgroup G} (hHc : IsClosed (H : Set G))
    (hW : Finite (WeylGroup H)) (r : FixedRow ρ M H) (Φ : GMap G M (sphere (0 : V) 1)) :
    LieTopDegreeCondition ρ hG C H ↔
      ∀ f g : C(fixedPoints H M, fixedPoints H (sphere (0 : V) 1)),
        (∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) →
        (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) →
        EqOn f g ((↑) ⁻¹' fixedAbove H M) → r.mapDeg hρ f = r.mapDeg hρ g →
          EquivariantHomotopicRel (NormalizerQuotient H) f g ((↑) ⁻¹' fixedAbove H M) :=
  have := metrizableSpace_of_isLocallySmooth hG hM
  lieTopDegreeCondition_iff hG hρ C hHc hW r Φ

/-- The condition (5.25) in Theorem 5.5(d) does not depend on the equivariant cell structure. -/
theorem theorem_5_5_condition_iff_lie {H : Subgroup G} (hHc : IsClosed (H : Set G))
    (hW : Finite (WeylGroup H)) (r : FixedRow ρ M H) (Φ : GMap G M (sphere (0 : V) 1))
    (C' : RelGCWComplex.{0, 0} G (univ : Set M) ∅) :
    LieTopDegreeCondition ρ hG C H ↔ LieTopDegreeCondition ρ hG C' H :=
  (theorem_5_5_d_iff_lie hρ hG hM C hHc hW r Φ).trans
    (theorem_5_5_d_iff_lie hρ hG hM C' hHc hW r Φ).symm

/-- **Corollary 5.3(d)** (p. 109). Let `A` be the set of the points `x` of `M` with
`dim M^{G_x} > dim S^{G_x} + dim W(G_x)`, let `A` be closed, and let `y` be a point of `S` which is
fixed by `G`. Let the assumptions of `theorem_5_5_d_lie` hold for the isotropy groups of the points
of `M ∖ A`. Let `Φ : M → S` be an equivariant map with `Φ(x) = y` for `x` in `A`, such that
`deg(Φ | M^H) = 0` for the groups `H` with finite `W(H)` and `dim M^H = dim S^H` for which `(H)`
does not belong to `O_**(M ∖ A, S, T)`, and let `b(K)` be integers as in `corollary_5_3_b_lie`. Then
`Φ` is equivariantly homotopic to the constant map with the value `y` if and only if `b(K) = 0` for
all `(K)` in `O_**(M ∖ A, S, T)`. -/
theorem corollary_5_3_d_lie (hT : IsMaximalTorus T)
    (hAe : A = excessWeylDimensionSet G (sphere (0 : V) 1)) (hAc : IsClosed A)
    (hi : ∀ x ∉ A, Infinite (WeylGroup (stabilizer G x)) →
      coveringDim (fixedSubMulAction (stabilizer G x) M) <
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) +
          coveringDim (WeylGroup (stabilizer G x)))
    (hconn : ∀ x ∉ A, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    (h2 : ∀ x ∉ A, Finite (WeylGroup (stabilizer G x)) →
      2 ≤ finrank ℝ (fixedVec ρ (stabilizer G x)))
    (R : ∀ H ∈ isotropyTypesOff G A, Finite (WeylGroup H) → coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) → FixedRow ρ M H)
    (hR : ∀ H hH hW h, OrbitType.mk T ≤ OrbitType.mk H → (R H hH hW h).NormalizerConcordant)
    (h25 : ∀ H ∈ isotropyTypesOff G A, Finite (WeylGroup H) →
      coveringDim (fixedSubMulAction H M) = coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) →
        LieTopDegreeCondition ρ hG C H)
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L) (X : ∀ L, NormalMap ρ M (K L))
    {y : sphere (0 : V) 1} (hy : ∀ g : G, g • y = y)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (h : ∀ x ∈ A, Φ x = y)
    (hdeg : ∀ H hH hW h, ¬ OrbitType.mk T ≤ OrbitType.mk H →
      (R H hH hW h).deg Φ (isEquiv_of_smul hρ hΦ) = 0)
    (b : equalDimensionTypesOff M (sphere (0 : V) 1) A T → ℤ)
    (hb : ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
      r.deg Φ (isEquiv_of_smul hρ hΦ) =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) :
    IsGHomotopic G Φ (ContinuousMap.const M y) ↔ ∀ L, b L = 0 :=
  have := hG.isTopologicalGroup
  theorem_5_5_d_lie hρ hG hM C hT hAc (smul_mem_of_eq_excessWeylDimensionSet hAe)
    (fun x hx => not_lt.mp fun h => hx (hAe.ge h)) hi hconn h2 R hR h25 hKL hTK X Φ
    (ContinuousMap.const M y) hΦ (fun g _ => (hy g).symm) h
    (fun H hH hW h' hTH => by rw [hdeg H hH hW h' hTH, FixedRow.deg_const]) b
    fun H r hTH => by rw [← hb H r hTH, FixedRow.deg_const, sub_zero]

end Classification

end KushkuleyBalanov
