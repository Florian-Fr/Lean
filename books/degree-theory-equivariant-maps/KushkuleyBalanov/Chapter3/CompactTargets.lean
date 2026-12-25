module

public import KushkuleyBalanov.Chapter3.CompactDegreeFamily
public import KushkuleyBalanov.Chapter3.DegreeCorollariesTarget
public import TopComb.Index.OrbitDegreeMaximalRank.CollapseTarget

/-!
# Chapter 3, §3.1.5. Target manifolds for compact Lie groups

Corollary 3.6 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 51), for compact Lie groups `G`. The group acts on closed manifolds `M` and `N`, and `N` has a
fixed point `y` of `G`. As for finite groups in `KushkuleyBalanov.corollary_3_6`, the target `N` is
compared with the unit sphere of `ℝ ⊕ U` by the equivariant collapse `N → S(ℝ ⊕ U)`, where `U` is
the representation of a linear chart at `y`.

* `corollary_3_6_maximalRank`: Theorem 3.2(c) for maps to `N`, with one family of integers for all
  subgroups of maximal rank;
* `corollary_3_6_compact`: Theorem 3.2(b) and (c) for two maps to `N` with one family of integers;
* `corollary_3_6_a`: part (a), the formula for one map;
* `corollary_3_6_vanishing`: Theorem 3.2(a) for maps to `N`;
* `corollary_3_6_torus`: parts (b) and (c), the maps for a torus;
* `corollary_3_6_e_torus`, `corollary_3_6_e_degree`, `corollary_3_6_e_formula`: part (e) for the
  cases (c) and (a).

Part (d) is a statement about finite groups, `corollary_3_6_pGroup`, and `corollary_3_6_self` is
part (e) for this case.

## Comparison with the printed statements

* *Theorem 3.2.* The formulas are used in the form of `theorem_3_2`, with `dim M^K ≤ dim N^K` for
  the isotropy groups `K` of the points of `M` which contain the maximal torus `T`. The condition
  `(T) ∈ O_**(M, N)` is expressed by the data for the degree on `M^T` and by a normal map for `T`.
* *Part (e).* For `M = N` the number `a` of part (a), and the number `α` of part (c), is equal to
  `1` if source and target have the same orientations of `M` and of `M^T`. Then
  `deg Φ = deg(Φ | M^T)`. The coefficients `α(K, T)` remain in the formula of part (a). In this case
  the normal map for `T` exists.

The actions are assumed to be locally smooth, and the fixed sets in the rows of the formulas are
closed connected oriented manifolds of positive dimension, as recorded in
`TopComb.OrbitDegree.DegreeRow`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
  TopComb.OrbitDegreeCompact TopComb.OrbitDegreeMaximalRank
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

section Target

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [MulAction G N]
  [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup G) y)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hN : IsLocallySmooth G N)
  (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))

include hG hN hc

/-- The fixed sets of a closed subgroup in `N` and in the unit sphere of `ℝ ⊕ U` have the same
dimensions. -/
theorem coveringDim_compactTarget {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    letI := sphereAction τ.collapseRep
    coveringDim (fixedSubMulAction K (sphere (0 : WithLp 2 (ℝ × U)) 1)) =
      coveringDim (fixedSubMulAction K N) :=
  coveringDim_fixedSphere_collapseRep_of_isClosed hG hN hK
    (isPreconnected_fixed (mem_fixedPoints_of_linearTube τ) hc K) τ

omit [CompactSpace M] in
/-- The sets `O_*(M, N, B)` and `O_*(M, S(ℝ ⊕ U), B)` are equal. -/
theorem equalDimensionTypes_compactTarget (B : Subgroup G) :
    letI := sphereAction τ.collapseRep
    equalDimensionTypes M N B = equalDimensionTypes M (sphere (0 : WithLp 2 (ℝ × U)) 1) B := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  have := continuousConstSMul_unitSphere (ρ := τ.collapseRep) fun _ _ => rfl
  ext L
  by_cases h : L ∈ range (orbitTypeOf G : M → OrbitType G)
  · obtain ⟨x, rfl⟩ := h
    change OrbitType.mk (stabilizer G x) ∈ _ ↔ OrbitType.mk (stabilizer G x) ∈ _
    rw [mem_equalDimensionTypes_iff, mem_equalDimensionTypes_iff,
      coveringDim_compactTarget τ hG hN hc
        (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))]
  · exact iff_of_false (fun hL => h (And.left (And.right hL)))
      fun hL => h (And.left (And.right hL))

variable (hM : IsLocallySmooth G M) {T : Subgroup G} (hT : IsMaximalTorus T)

omit hN hc hG [TopologicalSpace G] [CompactSpace G] [CompactSpace M] [T2Space M] [CompactSpace N]
  [ContinuousSMul G M] [ContinuousSMul G N] in
/-- The composition of an equivariant map with the collapse is equivariant. -/
private theorem collapse_comp_smul {Φ : C(M, N)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (g : G)
    (x : M) : letI := sphereAction τ.collapseRep
    τ.collapse.comp Φ (g • x) = g • τ.collapse.comp Φ x :=
  Subtype.ext (τ.isEquiv_collapse_comp hΦ g x)

include hM

/-! ### The formulas for a maximal torus -/

section Formula

include hT

variable (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
    coveringDim (fixedSubMulAction (stabilizer G x) N))
  [Fintype (equalDimensionTypes M N T)] [DecidableLE (OrbitType G)]
  {K : equalDimensionTypes M N T → Subgroup G} (hKL : ∀ L, OrbitType.mk (K L) = L.1)
  (hTK : ∀ L, T ≤ K L) (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))

include hd hKL hTK hK

/-- **Corollary 3.6** (p. 51), Theorem 3.2(c) for maps to a manifold, with one family of integers
for all subgroups of maximal rank. Let the compact Lie group `G` with the maximal torus `T` act on
the closed manifolds `M` and `N`, let `y` be a fixed point of `G` in `N` with a linear chart `U`,
let the fixed sets in `N` of the isotropy groups be connected, and let `dim M^K ≤ dim N^K` for the
isotropy groups `K ≥ T` of the points of `M`. Let `K L ≥ T` be a representative of each orbit type
`L` in `O_*(M, N, T)`, with a normal map. For equivariant maps `Φ` and `Ψ` from `M` to `N` there are
integers `b(K)` such that for all subgroups `H` which contain a conjugate of `T`, and for which
`M^H` and `N^H` are connected oriented manifolds of the same positive dimension,

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the first sum is over the orbit types `(K)` in `O_*(M, N, H)`, and the second sum is over the
points `g K` of `G / K` which are fixed by `H`. The inner sum is `α(K, H) |N(H, K)|` in the cases of
`fixedPointSum_eq_of_range`. -/
theorem corollary_3_6_maximalRank (X : ∀ L, NormalMap τ.collapseRep M (K L)) (Φ Ψ : C(M, N))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M N T → ℤ, ∀ (H : Subgroup G) (r : DegreeRow M N H),
      OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ - r.deg Ψ hΨ =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  have key : ∀ O : Set (OrbitType G),
      O = equalDimensionTypes M (sphere (0 : WithLp 2 (ℝ × U)) 1) T → ∀ [Fintype O]
      {K : O → Subgroup G}, (∀ L, OrbitType.mk (K L) = L.1) → (∀ L, T ≤ K L) →
      (∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M)) →
      ∀ X : ∀ L, NormalMap τ.collapseRep M (K L), ∃ b : O → ℤ,
        ∀ (H : Subgroup G) (r : FixedRow τ.collapseRep M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.deg (τ.collapse.comp Φ) (τ.isEquiv_collapse_comp hΦ) -
            r.deg (τ.collapse.comp Ψ) (τ.isEquiv_collapse_comp hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r := by
    rintro O rfl _ K hKL hTK hK X
    obtain ⟨b, hb, -⟩ := theorem_3_2_maximalRank (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM hT
      (fun x hx => (hd x hx).trans (coveringDim_compactTarget τ hG hN hc
        (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).ge)
      hKL hTK hK X _ _ (collapse_comp_smul τ hΦ) (collapse_comp_smul τ hΨ)
    exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := key _ (equalDimensionTypes_compactTarget τ hG hN hc T) hKL hTK hK X
  refine ⟨b, fun H r hH => ?_⟩
  rw [← hb H (r.toFixedRow τ) hH, r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ]

omit hd hK hG hN hc hM hT hTK [CompactSpace G] [CompactSpace M] [ContinuousSMul G N] [T2Space N]
  [CompactSpace N] [Fintype (equalDimensionTypes M N T)] [DecidableLE (OrbitType G)] in
/-- The representatives of the orbit types are closed subgroups. -/
private theorem isClosed_representative [IsTopologicalGroup G]
    (L : equalDimensionTypes M N T) : IsClosed (K L : Set G) := by
  obtain ⟨x, hx⟩ := And.left (And.right L.2)
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (Eq.trans hx (hKL L).symm)
  rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
  exact TauCeti.isClosed_stabilizer (x := g • x) (continuous_id.smul continuous_const)

/-- The integers of `corollary_3_6_maximalRank` with the formula for the row of `T`. -/
private theorem exists_family_target (X : ∀ L, NormalMap τ.collapseRep M (K L))
    (r' : DegreeRow M N T) (hr' : (r'.toFixedRow τ).NormalizerConcordant) (Φ Ψ : C(M, N))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M N T → ℤ,
      r'.deg Φ hΦ - r'.deg Ψ hΨ =
        ∑ L, alpha (X L) (r'.toFixedRow τ) * b L * Cech.eulerChar (G ⧸ K L) ∅ ∧
      ∀ (H : Subgroup G) (r : DegreeRow M N H),
        OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ - r.deg Ψ hΨ =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  have := hG.isTopologicalGroup
  obtain ⟨b, hb⟩ := corollary_3_6_maximalRank τ hG hN hc hM hT hd hKL hTK hK X Φ Ψ hΦ hΨ
  refine ⟨b, (hb T r' le_rfl).trans ?_, hb⟩
  rw [Finset.filter_true_of_mem fun L _ => (hKL L) ▸ orbitType_mk_mono (hTK L)]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [fixedPointSum_maximalTorus hG hT (isClosed_representative hKL L) (hTK L) (X L) _ hr']
  ring

omit hd hKL hTK hK hN hc [Fintype (equalDimensionTypes M N T)] [DecidableLE (OrbitType G)] hT in
/-- The degrees on `M` and on `M^T` for a torus `T` with a normal map. -/
private theorem degree_sub_eq_mul_target (hT : IsTorus T) (X₀ : NormalMap τ.collapseRep M T)
    (r : DegreeRow M N ⊥) (r' : DegreeRow M N T) (Φ Ψ : C(M, N))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    r.deg Φ hΦ - r.deg Ψ hΨ = alpha X₀ (r'.toFixedRow τ) * alpha X₀ (r.toFixedRow τ) *
      (r'.deg Φ hΦ - r'.deg Ψ hΨ) := by
  have h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by
    rw [Subgroup.mem_bot.mp hx]
    simp
  have h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by simpa using hx
  have key := degree_sub_eq_mul_of_isTorus hG hM (continuous_collapseRep τ)
    (τ.isEquiv_collapse_comp hΨ) (τ.isEquiv_collapse_comp hΦ) isClosed_empty
    (fun _ _ h => h.elim)
    (related_empty (τ.isEquiv_collapse_comp hΨ) (τ.isEquiv_collapse_comp hΦ)) hT (r.toFixedRow τ)
    (r'.toFixedRow τ) X₀.model h₀ h₁
  rw [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ, r'.deg_toFixedRow τ hΦ,
    r'.deg_toFixedRow τ hΨ] at key
  rw [key, alpha, alpha, dite_eq_left h₀, dite_eq_left h₁]
  rfl

/-- **Corollary 3.6** (p. 51), Theorem 3.2(b) and (c) for maps to a manifold with one family of
integers. In the situation of `corollary_3_6_maximalRank` suppose in addition that there is a normal
map for `T`, and that `M^T` and `N^T` are connected oriented manifolds of the same positive
dimension on which `N(T)` acts concordantly. There is an integer `a`, which does not depend on the
maps, such that for equivariant maps `Φ` and `Ψ` from `M` to `N` there are integers `b(K)`, for
`(K)` in `O_*(M, N, T)`, with `deg Φ - deg Ψ = a ∑ α(K, T) b(K) χ(G / K)`, and with the formula of
`corollary_3_6_maximalRank` for all subgroups `H` of maximal rank. -/
theorem corollary_3_6_compact (X₀ : NormalMap τ.collapseRep M T)
    (X : ∀ L, NormalMap τ.collapseRep M (K L)) (r : DegreeRow M N ⊥) (r' : DegreeRow M N T)
    (hr' : (r'.toFixedRow τ).NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), ∃ b : equalDimensionTypes M N T → ℤ,
        r.deg Φ hΦ - r.deg Ψ hΨ =
          a * ∑ L, alpha (X L) (r'.toFixedRow τ) * b L * Cech.eulerChar (G ⧸ K L) ∅ ∧
        ∀ (H : Subgroup G) (r : DegreeRow M N H),
          OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ - r.deg Ψ hΨ =
            ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  refine ⟨alpha X₀ (r'.toFixedRow τ) * alpha X₀ (r.toFixedRow τ), fun Φ Ψ hΦ hΨ => ?_⟩
  obtain ⟨b, h₁, h₂⟩ := exists_family_target τ hG hN hc hM hT hd hKL hTK hK X r' hr' Φ Ψ hΦ hΨ
  refine ⟨b, ?_, h₂⟩
  rw [← h₁]
  exact degree_sub_eq_mul_target τ hG hM hT.isTorus X₀ r r' Φ Ψ hΦ hΨ

/-- **Corollary 3.6 (a)** (p. 51). In the situation of `corollary_3_6_compact` there is an integer
`a`, which does not depend on the map, such that for each equivariant map `Φ` from `M` to `N` there
are integers `b(K)`, for `(K)` in `O_*(M, N, T)`, with `deg Φ = a ∑ α(K, T) b(K) χ(G / K)`. The same
integers give the degrees on the fixed sets of all subgroups `H` of maximal rank by
`deg(Φ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`. -/
theorem corollary_3_6_a (X₀ : NormalMap τ.collapseRep M T)
    (X : ∀ L, NormalMap τ.collapseRep M (K L)) (r : DegreeRow M N ⊥) (r' : DegreeRow M N T)
    (hr' : (r'.toFixedRow τ).NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
      ∃ b : equalDimensionTypes M N T → ℤ,
        r.deg Φ hΦ =
          a * ∑ L, alpha (X L) (r'.toFixedRow τ) * b L * Cech.eulerChar (G ⧸ K L) ∅ ∧
        ∀ (H : Subgroup G) (r : DegreeRow M N H), OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  obtain ⟨a, ha⟩ := corollary_3_6_compact τ hG hN hc hM hT hd hKL hTK hK X₀ X r r' hr'
  have h (g : G) (x : M) : ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    (mem_fixedPoints_of_linearTube τ g).symm
  refine ⟨a, fun Φ hΦ => ?_⟩
  obtain ⟨b, h₁, h₂⟩ := ha Φ (ContinuousMap.const M y) hΦ h
  refine ⟨b, ?_, fun H r hH => ?_⟩
  · rw [← h₁, deg_const_target τ r h, sub_zero]
  · rw [← h₂ H r hH, deg_const_target τ r h, sub_zero]

end Formula

include τ in
/-- **Corollary 3.6** (p. 51), Theorem 3.2(a) for maps to a manifold; for `G = T` this is part (b).
Let `T` be a torus in the compact Lie group `G`, for example a maximal torus, such that
`dim M^T < dim N^T` or `M^T = ∅`. Each equivariant map from `M` to `N` has degree zero. -/
theorem corollary_3_6_vanishing (hT : IsTorus T)
    (hd : (fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T N)) (r : DegreeRow M N ⊥) (Φ : C(M, N))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) : r.deg Φ hΦ = 0 := by
  let _ := sphereAction τ.collapseRep
  have := hG.t2Space
  have h (g : G) (x : M) : ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    (mem_fixedPoints_of_linearTube τ g).symm
  have key := theorem_3_2_a (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM (continuous_collapseRep τ)
    hT (fun hx => (hd hx).trans_eq (coveringDim_compactTarget τ hG hN hc hT.isClosed).symm)
    (r.toFixedRow τ) _ _ (collapse_comp_smul τ hΦ) (collapse_comp_smul τ h)
  rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ h, deg_const_target τ r h] at key

end Target

/-! ### Parts (b) and (c): the maps for a torus -/

section Torus

variable {G : Type} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G]
  {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [MulAction G N]
  [ContinuousSMul G N] {y : N}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)

include hG hM

/-- **Corollary 3.6 (b) and (c)** (p. 51), under the condition `dim M^K ≤ dim N^K` for the isotropy
groups `K` of the points of `M`. Let the torus `G` act on the closed connected oriented manifolds
`M` and `N` of the same positive dimension, let `N^G` be non-empty, and let the fixed sets in `N` of
the isotropy groups be connected.

(b) If `(G)` does not belong to `O_*(M, N)`, each equivariant map from `M` to `N` has degree zero.

(c) If `(G)` belongs to `O_*(M, N)`, and if `M^G` and `N^G` are connected oriented manifolds of
positive dimension, there is an integer `α`, which does not depend on the maps, such that
`deg Φ = α deg(Φ | M^G)` for each equivariant map `Φ`. -/
theorem corollary_3_6_torus (hN : IsLocallySmooth G N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    (hy : y ∈ fixedPoints G N) (r : DegreeRow M N ⊥) :
    (OrbitType.mk ⊤ ∉ equalDimensionTypes M N (⊥ : Subgroup G) →
      ∀ (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x), r.deg Φ hΦ = 0) ∧
    (OrbitType.mk ⊤ ∈ equalDimensionTypes M N (⊥ : Subgroup G) →
      ∀ r' : DegreeRow M N ⊤, ∃ α : ℤ, ∀ (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
        r.deg Φ hΦ = α * r'.deg Φ hΦ) := by
  have := hG.isTopologicalGroup
  obtain ⟨U, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hN isClosed_univ (K := ⊤) (x := y)
    fun g _ => hy g
  let _ := sphereAction τ.collapseRep
  obtain ⟨h₁, h₂⟩ := corollary_3_3 (σ := τ.collapseRep) (fun _ _ => rfl) hG hM
    (continuous_collapseRep τ) (fun x => (hd x).trans (coveringDim_compactTarget τ hG hN hc
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).ge)
    (r.toFixedRow τ)
  rw [← equalDimensionTypes_compactTarget τ hG hN hc] at h₁ h₂
  have h (g : G) (x : M) : ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    (hy g).symm
  refine ⟨fun ht Φ hΦ => ?_, fun ht r' => ?_⟩
  · have := h₁ ht _ _ (collapse_comp_smul τ hΦ) (collapse_comp_smul τ h)
    rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ h, deg_const_target τ r h] at this
  · obtain ⟨α, -, hα⟩ := h₂ ht (r'.toFixedRow τ)
    refine ⟨α, fun Φ hΦ => ?_⟩
    have := hα _ (collapse_comp_smul τ hΦ)
    rwa [r.deg_toFixedRow τ hΦ, r'.deg_toFixedRow τ hΦ] at this

/-- **Corollary 3.6 (e)** (p. 51) for part (c). Let the torus `G` act on the closed connected
oriented manifold `M` of positive dimension with connected fixed sets of the isotropy groups, and
let `M^G` be a connected oriented manifold of positive dimension. Then `deg Φ = deg(Φ | M^G)` for
each equivariant map `Φ` from `M` to itself. -/
theorem corollary_3_6_e_torus
    (hc : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (fixedSubMulAction (⊥ : Subgroup G) M)]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' (fixedSubMulAction (⊤ : Subgroup G) M)]
    (h₁ : ConnectedSpace (fixedSubMulAction (⊥ : Subgroup G) M))
    (h₂ : ConnectedSpace (fixedSubMulAction (⊤ : Subgroup G) M)) {m m' : ℕ}
    (hE : finrank ℝ E = m + 1) (hE' : finrank ℝ E' = m' + 1)
    (o : HomologicalOrientation (fixedSubMulAction (⊥ : Subgroup G) M) E (m + 1))
    (o' : HomologicalOrientation (fixedSubMulAction (⊤ : Subgroup G) M) E' (m' + 1))
    (Φ : C(M, M)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    (selfRow h₁ hE o).deg Φ hΦ = (selfRow h₂ hE' o').deg Φ hΦ := by
  obtain ⟨y⟩ := h₂.toNonempty
  have hy : (y : M) ∈ fixedPoints G M := fun g => y.2 g (Subgroup.mem_top g)
  obtain ⟨α, hα⟩ := (corollary_3_6_torus hG hM hM hc (fun _ => le_rfl) hy (selfRow h₁ hE o)).2
    ((mem_equalDimensionTypes_iff M M).mpr ⟨orbitType_mk_mono bot_le,
      ⟨y, (Subgroup.eq_top_iff' _).mpr hy⟩, rfl⟩) (selfRow h₂ hE' o')
  have h := hα (ContinuousMap.id M) fun _ _ => rfl
  rw [deg_id_selfRow, deg_id_selfRow, mul_one] at h
  rw [hα Φ hΦ, ← h, one_mul]

end Torus

/-! ### Part (e) for a maximal torus -/

section Self

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] {y : M}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  (hc : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M)) {T : Subgroup G}
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E (fixedSubMulAction (⊥ : Subgroup G) M)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' (fixedSubMulAction T M)]
  (h₁ : ConnectedSpace (fixedSubMulAction (⊥ : Subgroup G) M))
  (h₂ : ConnectedSpace (fixedSubMulAction T M)) {m m' : ℕ}
  (hE : finrank ℝ E = m + 1) (hE' : finrank ℝ E' = m' + 1)
  (o : HomologicalOrientation (fixedSubMulAction (⊥ : Subgroup G) M) E (m + 1))
  (o' : HomologicalOrientation (fixedSubMulAction T M) E' (m' + 1))

include hG hM hc

/-- **Corollary 3.6 (e)** (p. 51) for part (a): the number `a` is `1`. Let the compact Lie group `G`
act on the closed connected oriented manifold `M` of positive dimension with a fixed point and with
connected fixed sets of the isotropy groups. Let `T` be a torus in `G`, for example a maximal torus,
such that `M^T` is a connected oriented manifold of positive dimension. Then
`deg Φ = deg(Φ | M^T)` for each equivariant map `Φ` from `M` to itself. -/
theorem corollary_3_6_e_degree (hT : IsTorus T) (hy : y ∈ fixedPoints G M) (Φ : C(M, M))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    (selfRow h₁ hE o).deg Φ hΦ = (selfRow h₂ hE' o').deg Φ hΦ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨U, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM isClosed_univ (K := ⊤) (x := y)
    fun g _ => hy g
  let _ := sphereAction τ.collapseRep
  obtain ⟨X₀⟩ := exists_normalMap_of_fixedRow (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM
    (continuous_collapseRep τ) hT.isClosed ((selfRow h₂ hE' o').toFixedRow τ) fun z =>
      (coveringDim_compactTarget τ hG hM hc (hT.isClosed.inter
        (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)))).ge
  have h (g : G) (x : M) : ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    (hy g).symm
  have key (Ψ : C(M, M)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :=
    degree_sub_eq_mul_target τ hG hM hT X₀ (selfRow h₁ hE o) (selfRow h₂ hE' o') Ψ
      (ContinuousMap.const M y) hΨ h
  simp only [deg_const_target τ _ h, sub_zero] at key
  have h₃ := key (ContinuousMap.id M) fun _ _ => rfl
  rw [deg_id_selfRow, deg_id_selfRow, mul_one] at h₃
  rw [key Φ hΦ, ← h₃, one_mul]

/-- **Corollary 3.6 (e)** (p. 51) for part (a), the formula. In the situation of `corollary_3_6_a`
with `N = M`, and with the same orientations of `M` and of `M^T` in the source and in the target,
for each equivariant map `Φ` from `M` to itself there are integers `b(K)`, for the orbit types `(K)`
of `M` with `(T) ≤ (K)`, such that `deg Φ = ∑ α(K, T) b(K) χ(G / K)`. The same integers give the
degrees on the fixed sets of all subgroups `H` of maximal rank by
`deg(Φ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`. -/
theorem corollary_3_6_e_formula (hT : IsMaximalTorus T) (τ : LinearTube M U (⊤ : Subgroup G) y)
    [Fintype (equalDimensionTypes M M T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypes M M T → Subgroup G} (hKL : ∀ L, OrbitType.mk (K L) = L.1)
    (hTK : ∀ L, T ≤ K L) (X : ∀ L, NormalMap τ.collapseRep M (K L)) (Φ : C(M, M))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    ∃ b : equalDimensionTypes M M T → ℤ,
      (selfRow h₁ hE o).deg Φ hΦ = ∑ L, alpha (X L) ((selfRow h₂ hE' o').toFixedRow τ) * b L *
        Cech.eulerChar (G ⧸ K L) ∅ ∧
      ∀ (H : Subgroup G) (r : DegreeRow M M H), OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  have hy := mem_fixedPoints_of_linearTube τ
  have h (g : G) (x : M) : ContinuousMap.const M y (g • x) = g • ContinuousMap.const M y x :=
    (hy g).symm
  obtain ⟨b, h₃, h₄⟩ := exists_family_target τ hG hM hc hM hT (fun _ _ => le_rfl) hKL hTK
    (fun L => isPreconnected_fixed hy hc (K L)) X (selfRow h₂ hE' o')
    (normalizerConcordant_toFixedRow τ fun _ _ => rfl) Φ (ContinuousMap.const M y) hΦ h
  refine ⟨b, ?_, fun H r hH => ?_⟩
  · rw [← h₃, deg_const_target τ _ h, sub_zero]
    exact corollary_3_6_e_degree hG hM hc h₁ h₂ hE hE' o o' hT.isTorus hy Φ hΦ
  · rw [← h₄ H r hH, deg_const_target τ r h, sub_zero]

end Self

end KushkuleyBalanov
