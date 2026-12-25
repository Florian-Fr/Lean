module

public import KushkuleyBalanov.Chapter3.CompactDegreeFormula
public import TopComb.Index.OrbitDegreeMaximalRank.MaximalRankFormula

/-!
# Chapter 3, §3.1. One family of integers for all subgroups of maximal rank

Theorem 3.2, parts (b) and (c), and Theorem 3.2′, parts (b) and (c), of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (pp. 50, 54), with a common family of
integers `b(K) = b(K, Φ, Ψ)`. A compact Lie group `G` with a maximal torus `T` acts on a closed
manifold `M` and on the unit sphere `S = S(V)` of an orthogonal representation. For equivariant maps
`Φ` and `Ψ` from `M` to `S` the integers `b(K)` are indexed by the orbit types `(K)` in
`O_*(M, S, T)`, and the same integers give the difference of the degrees on `M` and on the fixed
sets `M^H` for all subgroups `H` of maximal rank.

* `fixedPointSum`: the contribution of an orbit type to the row of `H`;
* `fixedPointSum_maximalTorus`: this contribution for `H = T`;
* `theorem_3_2`: Theorem 3.2(b) and (c) with one family of integers;
* `theorem_3_2_maximalRank`: Theorem 3.2(c) for all `H` at once, without conditions on `M^T`;
* `theorem_3_2'`, `theorem_3_2'_maximalRank`: the forms relative to a closed invariant set.

## Comparison with the printed statements

* *Dimensions.* As in `theorem_3_2_b`, it is assumed that `dim M^K ≤ dim S^K` for the isotropy
  groups `K ≥ T`; in the relative form for those of the points outside `A`.
* *Multiplicities.* The sum in part (c) is over the orbit types `(K)` in `O_*(M, S, H)`. As in
  `theorem_3_1`, the contribution of `(K)` in the row of `H` is the sum `∑ α(K, g⁻¹ H g)` over the
  points `g K` of `G / K` which are fixed by `H`. It is the printed product `α(K, H) |N(H, K)|` if
  these points form one orbit of the normalizer `N(H)`, and the theorems contain this form as well.
  For `H = T` this holds by Lemma 3.9. The two numbers can differ, see `card_fixedPoints_fourGroup`
  for a finite group, whose maximal torus is trivial.
* *Subgroups.* The subgroups `H` of maximal rank are those which contain a conjugate of `T`, that is
  `(T) ≤ (H)`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
  TopComb.OrbitDegreeCompact TopComb.OrbitDegreeMaximalRank
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

variable {G : Type} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-! ### The contribution of an orbit type -/

section Contribution

variable [ContinuousConstSMul G M] {K H : Subgroup G}

/-- **The contribution of the orbit type `(K)` in the row of `H`** for a compact Lie group: the sum
over the points `g K` of `G / K` which are fixed by `H` of the coefficients `α(K, g⁻¹ H g)`. The
number of these points is finite if `H` has maximal rank. -/
def fixedPointSum (X : NormalMap ρ M K) (r : FixedRow ρ M H) : ℤ :=
  fixedCosetCoeff r X.model

/-- For a finite group the contribution is that of `theorem_3_1`. -/
theorem fixedPointSum_eq_fixedCosetSum [Finite G] (X : NormalMap ρ M K) (r : FixedRow ρ M H) :
    fixedPointSum X r = fixedCosetSum X r :=
  fixedCosetCoeff_eq_orbitCoeff r X.model

/-- **The contribution `α(K, H) |N(H, K)|` of the printed formula.** Let the points of `G / K` which
are fixed by `H` form the orbit of the coset `K` under the normalizer `N(H)`, and let the action of
`N(H)` on `M^H` and on `S^H` be concordant with the orientations, as on p. 45. Then the contribution
of the orbit type `(K)` in the row of `H` is `α(K, H) |N(H, K)|`. -/
theorem fixedPointSum_eq_of_range (X : NormalMap ρ M K) (r : FixedRow ρ M H)
    (hr : r.NormalizerConcordant) (h : range (normalizerCosetMap H K) = fixedPoints H (G ⧸ K)) :
    fixedPointSum X r = alpha X r * Nat.card (normalizerCosets H K) := by
  have h₁ : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K := by
    rw [← mk_mem_fixedPoints_iff, ← h]
    exact ⟨((1 : Subgroup.normalizer (H : Set G)) : normalizerCosets H K), rfl⟩
  have h₂ := fixedCosetCoeff_eq_card_mul r hr X.model h₁ fun g' hg' => by
    have h₃ := (mk_mem_fixedPoints_iff g').mpr hg'
    rw [← h] at h₃
    obtain ⟨q, hq⟩ := h₃
    induction q using QuotientGroup.induction_on with | H n => ?_
    exact ⟨n, n.2, (n : G)⁻¹ * g', QuotientGroup.eq.mp hq, by group⟩
  have h₃ : Nat.card {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} =
      Nat.card (normalizerCosets H K) := by
    refine (Nat.card_congr ((Equiv.ofInjective _ (normalizerCosetMap_injective H K)).trans
      (Equiv.subtypeEquivRight fun q => ?_))).symm
    rw [h, ← mk_mem_fixedPoints_iff, QuotientGroup.out_eq']
  rw [fixedPointSum, h₂, h₃, mul_comm, alpha, dite_eq_left h₁]
  rfl

/-- An orbit type `(K)` with `(H) ≰ (K)` does not contribute to the row of `H`. -/
theorem fixedPointSum_eq_zero (X : NormalMap ρ M K) (r : FixedRow ρ M H)
    (h : ¬ OrbitType.mk H ≤ OrbitType.mk K) : fixedPointSum X r = 0 := by
  refine fixedCosetCoeff_eq_zero r X.model fun g hg => h (orbitType_mk_le_mk_iff.mpr ⟨g⁻¹, ?_⟩)
  rintro _ ⟨k, hk, rfl⟩
  simpa using hg k hk

end Contribution

/-! ### The formulas -/

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G M]
  [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  {T : Subgroup G} {A : Set M}

include hG in
omit hM [CompactSpace G] [ContinuousSMul G M] [MulAction G (sphere (0 : V) 1)] in
/-- **The contribution `α(K, T) χ(G / K)` in the row of a maximal torus `T ≤ K`** (Theorem 3.2(b) on
p. 50 and Lemma 3.9 on p. 72). -/
theorem fixedPointSum_maximalTorus [CompactSpace G] [ContinuousConstSMul G M]
    (hT : IsMaximalTorus T) {K : Subgroup G} (hK : IsClosed (K : Set G)) (hTK : T ≤ K)
    (X : NormalMap ρ M K) (r : FixedRow ρ M T) (hr : r.NormalizerConcordant) :
    fixedPointSum X r = alpha X r * Cech.eulerChar (G ⧸ K) ∅ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  rw [fixedPointSum_eq_of_range X r hr (range_normalizerCosetMap_maximalTorus hG hT hK hTK),
    lemma_3_9_cech hG hT hK hTK]
  rfl

include hG hM

/-- The integers `b(K)` for maps which are related on `A`. -/
private theorem exists_family (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {O : Set (OrbitType G)} [Fintype O] (hO : O ⊆ range (orbitTypeOf G : M → OrbitType G))
    (hcov : ∀ x ∉ A, orbitTypeOf G x ∈ equalDimensionTypes M (sphere (0 : V) 1) T →
      orbitTypeOf G x ∈ O)
    {K : O → Subgroup G} (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap ρ M (K L)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : Related ρ A Ψ Φ) [DecidableLE (OrbitType G)] :
    ∃ b : O → ℤ,
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.NormalizerConcordant → (∀ L : O, OrbitType.mk H ≤ L.1 →
          range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L))) ∧
      ∀ r' : FixedRow ρ M T, r'.NormalizerConcordant →
        r'.deg Φ (isEquiv_of_smul hρ hΦ) - r'.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := continuousConstSMul_unitSphere hρ
  have hKc (L : O) : IsClosed (K L : Set G) := by
    obtain ⟨x, hx⟩ := hO L.2
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hx.trans (hKL L).symm)
    rw [← hg, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact TauCeti.isClosed_stabilizer (x := g • x) (continuous_id.smul continuous_const)
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_of_maximalRank hG hM (isEquiv_of_smul hρ hΨ)
    (isEquiv_of_smul hρ hΦ) hA hAi h hT
    (fun y hy hyT n hn => (le_coveringDim_fixedSphere_iff hρ).mp
      (hn.trans (hd y hy fun g hg => hyT g hg))) hKc hTK
    (fun L => (X L).model) hK fun y hy hyT hn => by
      obtain ⟨n, hn, hV⟩ := hn
      have hle : T ≤ stabilizer G y := fun g hg => hyT g hg
      exact ⟨⟨orbitTypeOf G y, hcov y hy ((mem_equalDimensionTypes_iff M _).mpr
        ⟨orbitType_mk_mono hle, ⟨y, rfl⟩,
          (hd y hy hle).antisymm ((coveringDim_fixedSphere hρ hV).trans_le hn)⟩)⟩,
        (hKL ⟨orbitTypeOf G y, _⟩).symm⟩
  have h₁ (H : Subgroup G) (r : FixedRow ρ M H) (hH : OrbitType.mk T ≤ OrbitType.mk H) :
      r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
        ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r := by
    refine (hb H hH r).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    split_ifs with hL
    · rfl
    · have h₀ := fixedPointSum_eq_zero (X L) r (by rwa [hKL L])
      rw [fixedPointSum] at h₀
      rw [h₀, mul_zero]
  refine ⟨b, h₁, fun H r hH hr hN => (h₁ H r hH).trans (Finset.sum_congr rfl fun L hL => ?_),
    fun r' hr' => (h₁ T r' le_rfl).trans ?_⟩
  · rw [fixedPointSum_eq_of_range (X L) r hr (hN L (Finset.mem_filter.mp hL).2)]
    ring
  · rw [Finset.filter_true_of_mem fun L _ => by
      rw [← hKL L]
      exact orbitType_mk_mono (hTK L)]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [fixedPointSum_maximalTorus hG hT (hKc L) (hTK L) (X L) r' hr']
    ring

/-- **Theorem 3.2(c) for all subgroups of maximal rank with one family of integers** (p. 50), under
the condition `dim M^K ≤ dim S^K` for the isotropy groups `K` which contain the maximal torus `T`.
Let `K L ≥ T` be a representative of each orbit type `L` in `O_*(M, S, T)`, with a normal map. For
equivariant maps `Φ` and `Ψ` there are integers `b(K)` such that for all subgroups `H` which contain
a conjugate of `T`, and for which `M^H` and `S^H` are connected oriented manifolds of the same
positive dimension,

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the first sum is over the orbit types `(K)` in `O_*(M, S, H)`, and the second sum is over the
points `g K` of `G / K` which are fixed by `H`. If the action of `N(H)` is concordant with the
orientations, and if for each of these orbit types the points of `G / K` fixed by `H` form the orbit
of the coset `K` under `N(H)`, this is the printed formula

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem theorem_3_2_maximalRank (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap ρ M (K L)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) T → ℤ,
      (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
        r.NormalizerConcordant →
        (∀ L : equalDimensionTypes M (sphere (0 : V) 1) T, OrbitType.mk H ≤ L.1 →
          range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨b, h₁, h₂, -⟩ := exists_family hρ hG hM hT isClosed_empty (fun _ _ h => h.elim)
    (fun x _ => hd x) (O := equalDimensionTypes M (sphere (0 : V) 1) T)
    (fun _ hL => And.left (And.right hL)) (fun _ _ h => h) hKL hTK hK X Φ Ψ hΦ hΨ
    (related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ))
  exact ⟨b, h₁, h₂⟩

variable (hc : Continuous fun p : G × V => ρ p.1 p.2)

include hc

/-- The number `a` for maps which are related on `A`. -/
private theorem degree_sub_eq_mul (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (X₀ : NormalMap ρ M T) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : Related ρ A Ψ Φ) :
    r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
      alpha X₀ r' * alpha X₀ r *
        (r'.deg Φ (isEquiv_of_smul hρ hΦ) - r'.deg Ψ (isEquiv_of_smul hρ hΨ)) := by
  have h₀ : ∀ x ∈ (⊥ : Subgroup G), (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by
    rw [Subgroup.mem_bot.mp hx]
    simp
  have h₁ : ∀ x ∈ T, (1 : G)⁻¹ * x * 1 ∈ T := fun x hx => by simpa using hx
  rw [degree_sub_eq_mul_of_isTorus hG hM hc (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ) hA hAi
    h hT.isTorus r r' X₀.model h₀ h₁, alpha, alpha, dite_eq_left h₀, dite_eq_left h₁]
  rfl

/-- **Theorem 3.2(b) and (c) with one family of integers** (p. 50), under the condition
`dim M^K ≤ dim S^K` for the isotropy groups `K` which contain the maximal torus `T`. Suppose that
there is a normal map for `T`, and that `M^T` and `S^T` are connected oriented manifolds of the same
positive dimension on which `N(T)` acts concordantly. Let `K L ≥ T` be a representative of each
orbit type `L` in `O_*(M, S, T)`, with a normal map. There is an integer `a`, which does not depend
on the maps, such that for equivariant maps `Φ` and `Ψ` there are integers `b(K)`, for `(K)` in
`O_*(M, S, T)`, with the following properties.

(b) `deg Φ - deg Ψ = a ∑ α(K, T) b(K) χ(G / K)`, where the sum is over `O_*(M, S, T)`.

(c) For all subgroups `H` which contain a conjugate of `T`, and for which `M^H` and `S^H` are
connected oriented manifolds of the same positive dimension,
`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`, where the first sum is over the orbit types
`(K)` in `O_*(M, S, H)`, and the second sum is over the points `g K` of `G / K` which are fixed by
`H`. If the action of `N(H)` is concordant with the orientations, and if for each of these orbit
types the points of `G / K` fixed by `H` form the orbit of the coset `K` under `N(H)`, this is the
printed formula `deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`. -/
theorem theorem_3_2 (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x),
      ∃ b : equalDimensionTypes M (sphere (0 : V) 1) T → ℤ,
        (r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          a * ∑ L, alpha (X L) r' * b L * Cech.eulerChar (G ⧸ K L) ∅) ∧
        (∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) r) ∧
        ∀ (H : Subgroup G) (r : FixedRow ρ M H), OrbitType.mk T ≤ OrbitType.mk H →
          r.NormalizerConcordant →
          (∀ L : equalDimensionTypes M (sphere (0 : V) 1) T, OrbitType.mk H ≤ L.1 →
            range (normalizerCosetMap H (K L)) = fixedPoints H (G ⧸ K L)) →
          r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ L with OrbitType.mk H ≤ L.1,
              alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := continuousConstSMul_unitSphere hρ
  refine ⟨alpha X₀ r' * alpha X₀ r, fun Φ Ψ hΦ hΨ => ?_⟩
  have h := related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ)
  obtain ⟨b, h₁, h₂, h₃⟩ := exists_family hρ hG hM hT isClosed_empty (fun _ _ h => h.elim)
    (fun x _ => hd x) (O := equalDimensionTypes M (sphere (0 : V) 1) T)
    (fun _ hL => And.left (And.right hL)) (fun _ _ h => h) hKL hTK hK X Φ Ψ hΦ hΨ h
  refine ⟨b, ?_, h₁, h₂⟩
  rw [← h₃ r' hr']
  exact degree_sub_eq_mul hρ hG hM hc hT isClosed_empty (fun _ _ h => h.elim) X₀ r r' Φ Ψ hΦ hΨ h

/-! ### The relative form -/

include hρ in
omit hG hM [CompactSpace G] in
/-- An equivariant homotopy over `A` relates the maps on `A`. -/
private theorem related_of_homotopicOver [CompactSpace G] [IsTopologicalGroup G] (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {Φ Ψ : C(M, sphere (0 : V) 1)}
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EquivariantlyHomotopicOver hAi Φ Ψ) : Related ρ A Φ Ψ := by
  obtain ⟨F, hF, h₀, h₁⟩ := h
  exact related_of_homotopy hc (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ) hA hAi F
    (fun _ _ _ => by rw [hF, hρ]) h₀ h₁

/-- **Theorem 3.2′(c) for all subgroups of maximal rank with one family of integers** (p. 54), under
the condition `dim M^K ≤ dim S^K` for the isotropy groups `K` of points outside `A` which contain
the maximal torus `T`. The formulas of `theorem_3_2_maximalRank` hold for maps which are
equivariantly homotopic over the closed invariant set `A`, with the sums over the orbit types in
`O_*(M \ A, S, H)`. -/
theorem theorem_3_2'_maximalRank (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap ρ M (K L)) (Φ Ψ : C(M, sphere (0 : V) 1))
    (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (h : EquivariantlyHomotopicOver hAi Ψ Φ) :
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
            alpha (X L) r * b L * Nat.card (normalizerCosets H (K L)) := by
  have := hG.isTopologicalGroup
  obtain ⟨b, h₁, h₂, -⟩ := exists_family hρ hG hM hT hA hAi hd
    (O := equalDimensionTypesOff M (sphere (0 : V) 1) A T)
    (fun _ hL => And.left (And.right (And.left hL))) (fun x hx h => ⟨h, ⟨x, hx, rfl⟩⟩)
    hKL hTK hK X Φ Ψ hΦ hΨ (related_of_homotopicOver hρ hc hA hAi hΨ hΦ h)
  exact ⟨b, h₁, h₂⟩

/-- **Theorem 3.2′(b) and (c) with one family of integers** (p. 54), under the condition
`dim M^K ≤ dim S^K` for the isotropy groups `K` of points outside `A` which contain the maximal
torus `T`. The formulas of `theorem_3_2` hold for maps which are equivariantly homotopic over the
closed invariant set `A`, with the sums over the orbit types in `O_*(M \ A, S, T)` and
`O_*(M \ A, S, H)`. The integer `a` is the same for all pairs of maps, and the integers `b(K)` are
the same for all subgroups `H` of maximal rank. -/
theorem theorem_3_2' (hT : IsMaximalTorus T) (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypesOff M (sphere (0 : V) 1) A T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypesOff M (sphere (0 : V) 1) A T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X₀ : NormalMap ρ M T) (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (r' : FixedRow ρ M T) (hr' : r'.NormalizerConcordant) :
    ∃ a : ℤ, ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), EquivariantlyHomotopicOver hAi Ψ Φ →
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
  refine ⟨alpha X₀ r' * alpha X₀ r, fun Φ Ψ hΦ hΨ hh => ?_⟩
  have h := related_of_homotopicOver hρ hc hA hAi hΨ hΦ hh
  obtain ⟨b, h₁, h₂, h₃⟩ := exists_family hρ hG hM hT hA hAi hd
    (O := equalDimensionTypesOff M (sphere (0 : V) 1) A T)
    (fun _ hL => And.left (And.right (And.left hL))) (fun x hx h => ⟨h, ⟨x, hx, rfl⟩⟩)
    hKL hTK hK X Φ Ψ hΦ hΨ h
  refine ⟨b, ?_, h₁, h₂⟩
  rw [← h₃ r' hr']
  exact degree_sub_eq_mul hρ hG hM hc hT hA hAi X₀ r r' Φ Ψ hΦ hΨ h

end KushkuleyBalanov
