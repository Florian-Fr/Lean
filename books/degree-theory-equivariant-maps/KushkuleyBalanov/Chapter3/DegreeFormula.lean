module

public import KushkuleyBalanov.Chapter3.EqualTypes
public import KushkuleyBalanov.Chapter3.Normalizer
public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.Index.OrbitDegree.LocallyLinear
public import TopComb.Index.OrbitDegree.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Chapter 3, §3.1. The degrees of equivariant maps on the fixed sets, for finite groups

Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 48), with Corollaries 3.1 and 3.2. A finite group `G` acts on a closed manifold `M` and on the
unit sphere `S = S(V)` of an orthogonal representation. The differences of the degrees of two
equivariant maps on the fixed sets `M^H` are given by integers `b(K)`, one for each orbit type `(K)`
in `O_*(M, S)`, and by the coefficients `α(K, H)` of p. 46, the degrees of maps between the normal
spheres.

* `NormalMap ρ M K`: the choice of the normal map for the orbit type `(K)`, from which the
  coefficients are defined; `exists_normalMap`: its existence;
* `fixedCosetSum`: the sum over the points `g K` of `G / K` which are fixed by `H` of the
  coefficients `α(K, g⁻¹ H g)`;
* `theorem_3_1`, `corollary_3_1`, `corollary_3_2`: the statements of p. 48;
* `theorem_3_1_normalizer`: the form with the numbers `|N(H, K)|`.

## Comparison with the printed statement

The statements of this module differ from the printed ones in two points.

* *Dimensions.* The statement here assumes `dim M^K ≤ dim S^K` for the isotropy groups `K` of the
  points of `M`. This is the condition of observation 3) on p. 45. Under this condition the sets of
  orbit types `O_*` and `O_**` agree. The orbit types with `dim M^K > dim S^K` are not in
  `O_*(M, S)`, and they may contribute to the differences of the degrees.
* *Multiplicities.* In the row of `H` the orbit type `(K)` contributes one summand for each point
  `g K` of `G / K` which is fixed by `H`, with the coefficient `α(K, g⁻¹ H g)`. In the printed form
  the summand is `α(K, H) |N(H, K)|`. The two agree if the points of `G / K` fixed by `H` form one
  orbit of the normalizer `N(H)`. This holds if `H` is a normal subgroup, in particular for all
  abelian groups `G` and for `H = e`, and for `H = K`; see `theorem_3_1_normalizer` and
  `fixedCosetSum_self`. The numbers differ for the alternating group of degree four, its four-group
  `K` and a subgroup `H` of order two; see `card_fixedPoints_fourGroup`.

The action on `M` is assumed to be locally linear. Smooth actions have this property,
`TopComb.OrbitDegree.isLocallyLinear_of_contMDiff`. The fixed sets in the rows of the formula are
closed connected oriented manifolds of positive dimension, and the orientations of `M^H` and `S^H`
are arbitrary, as recorded in `TopComb.OrbitDegree.FixedRow`. The coefficient `α(K, H)` is the local
degree at the origin of the sum of a linear isomorphism along `M^K` and of the cone over the map of
the normal spheres, computed with these orientations. It is the degree of the map of the normal
spheres up to the sign given by the orientations; `α(K, K) = ± 1`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Normal maps and their coefficients -/

/-- **The choice of a normal map for the orbit type `(K)`** (pp. 45–46): a point `a` of `M^K` with a
linear chart `T` for `K`, a linear isomorphism of `T^K × ℝ` with `V^K`, and a `K`-equivariant map
from the normal directions of `T^K` to the orthogonal complement of `V^K` without zeros outside `0`.
On the directions fixed by a subgroup `H` of `K` it gives the maps `f_{K,H}` of p. 46. -/
structure NormalMap (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (M : Type) [TopologicalSpace M] [MulAction G M]
    (K : Subgroup G) where
  /-- A point of the fixed set of `K`. -/
  a : M
  /-- The representation of `K` near this point. -/
  T : Type
  [normedAddCommGroup : NormedAddCommGroup T]
  [innerProductSpace : InnerProductSpace ℝ T]
  [finiteDimensional : FiniteDimensional ℝ T]
  /-- The chart. -/
  tube : LinearTube M T K a
  /-- The isomorphism along the fixed set and the map of the normal directions. -/
  model : NormalModel tube ρ

attribute [instance] NormalMap.normedAddCommGroup NormalMap.innerProductSpace
  NormalMap.finiteDimensional

variable {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {K H : Subgroup G}

/-- **The coefficient `α(K, g⁻¹ H g)`** (p. 46) in the row of `H`, for `g⁻¹ H g ≤ K`: the local
degree of the normal map on the `H`-fixed directions at the point `g a`. -/
def coefficient (X : NormalMap ρ M K) (r : FixedRow ρ M H) (g : G)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) : ℤ :=
  r.coeff X.model hg

/-- **The contribution of the orbit type `(K)` in the row of `H`**: the sum over the points `g K` of
`G / K` which are fixed by `H` of the coefficients `α(K, g⁻¹ H g)`. -/
def fixedCosetSum [Finite G] (X : NormalMap ρ M K) (r : FixedRow ρ M H) : ℤ :=
  letI := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  ∑ q : {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}, coefficient X r q.1.out q.2

/-- The coefficient depends only on the coset `g K`. -/
theorem coefficient_eq_of_mk_eq (X : NormalMap ρ M K) (r : FixedRow ρ M H) {g g' : G}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) (hg' : ∀ h ∈ H, g'⁻¹ * h * g' ∈ K)
    (h : (g : G ⧸ K) = g') : coefficient X r g' hg' = coefficient X r g hg :=
  r.coeff_mul_right X.model hg hg' (QuotientGroup.eq.mp h)

/-- **The matching conjugate.** Let `r'` be the row of `H' = g⁻¹ H g`, with orientations which are
concordant with those of the row of `H` under the translation by `g`. The coefficient of the point
`g K` in the row of `H` is the coefficient `α(K, H')` in the row of `H'`. -/
theorem coefficient_eq_of_concordant (X : NormalMap ρ M K) {H' : Subgroup G} {g : G}
    {r : FixedRow ρ M H} {r' : FixedRow ρ M H'} {hn : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H}
    (hc : r.Concordant r' hn) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (hg' : ∀ h ∈ H', (1 : G)⁻¹ * h * 1 ∈ K) : coefficient X r g hg = coefficient X r' 1 hg' :=
  (FixedRow.coeff_translate hc X.model hg hg' (mul_one g).symm).symm

/-- The coefficient `α(K, K)` is `1` or `-1`. On p. 46 it is set to be `1`. -/
theorem coefficient_self (X : NormalMap ρ M K) (r : FixedRow ρ M K)
    (hg : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) : coefficient X r 1 hg = 1 ∨ coefficient X r 1 hg = -1 :=
  r.coeff_self X.model hg

/-! ### The numbers `|N(H, K)|` -/

open Classical in
/-- **The coefficient `α(K, H)`** (p. 46) for `H ≤ K`, extended by zero to the other subgroups. -/
def alpha (X : NormalMap ρ M K) (r : FixedRow ρ M H) : ℤ :=
  if h : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K then coefficient X r 1 h else 0

/-- The number `α(K, K)` is `1` or `-1`. -/
theorem alpha_self (X : NormalMap ρ M K) (r : FixedRow ρ M K) : alpha X r = 1 ∨ alpha X r = -1 := by
  rw [alpha, dite_eq_left fun h hh => by simpa using hh]
  exact coefficient_self X r _

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousConstSMul G M] in
/-- A coset `g K` is fixed by `H` if and only if `g⁻¹ H g ≤ K`. -/
theorem mk_mem_fixedPoints_iff (g : G) :
    (g : G ⧸ K) ∈ fixedPoints H (G ⧸ K) ↔ ∀ h ∈ H, g⁻¹ * h * g ∈ K := by
  constructor
  · intro hf h hh
    have := hf ⟨h, hh⟩
    change ((h * g : G) : G ⧸ K) = g at this
    simpa [mul_assoc] using QuotientGroup.eq.mp this.symm
  · rintro hf ⟨h, hh⟩
    change ((h * g : G) : G ⧸ K) = g
    exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using hf h hh)).symm

/-- **The contribution `α(K, H) |N(H, K)|` of the printed formula.** Let the points of `G / K` which
are fixed by `H` form the orbit of the coset `K` under the normalizer `N(H)`, and let the action of
`N(H)` on `M^H` and on `S^H` be concordant with the orientations, as on p. 45. Then the contribution
of the orbit type `(K)` in the row of `H` is `α(K, H) |N(H, K)|`. -/
theorem fixedCosetSum_eq_of_range [Finite G] (X : NormalMap ρ M K) (r : FixedRow ρ M H)
    (hr : r.NormalizerConcordant)
    (h : range (normalizerCosetMap H K) = fixedPoints H (G ⧸ K)) :
    fixedCosetSum X r = alpha X r * Nat.card (normalizerCosets H K) := by
  have h₁ : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K := by
    rw [← mk_mem_fixedPoints_iff, ← h]
    exact ⟨((1 : Subgroup.normalizer (H : Set G)) : normalizerCosets H K), rfl⟩
  have h₂ := r.orbitCoeff_eq_card_mul hr X.model h₁ fun g' hg' => by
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
  change r.orbitCoeff X.model = _
  rw [h₂, h₃, mul_comm, alpha, dite_eq_left h₁]
  rfl

/-- If `H` is a normal subgroup which is contained in `K`, all points of `G / K` are fixed by `H`
and they form one orbit of `N(H) = G`. -/
theorem range_normalizerCosetMap_of_normal [H.Normal] (h : H ≤ K) :
    range (normalizerCosetMap H K) = fixedPoints H (G ⧸ K) := by
  refine (range_normalizerCosetMap_subset h).antisymm fun q _ => ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  exact ⟨((⟨g, by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g⟩ :
    Subgroup.normalizer (H : Set G)) : normalizerCosets H K), rfl⟩

/-- The points of `G / K` which are fixed by the finite group `K` form one orbit of `N(K)`. -/
theorem range_normalizerCosetMap_self [Finite G] :
    range (normalizerCosetMap K K) = fixedPoints K (G ⧸ K) := by
  refine (range_normalizerCosetMap_subset le_rfl).antisymm fun q hq => ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  have h := (mk_mem_fixedPoints_iff g).mp hq
  have hg : g⁻¹ ∈ Subgroup.normalizer (K : Set G) := by
    refine Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge ?_
      (Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective).ge)
    rintro _ ⟨k, hk, rfl⟩
    simpa using h k hk
  exact ⟨((⟨g, by simpa using (Subgroup.normalizer (K : Set G)).inv_mem hg⟩ :
    Subgroup.normalizer (K : Set G)) : normalizerCosets K K), rfl⟩

/-- **The contribution of the orbit type `(K)` in the row of `K`** is `α(K, K) |N(K, K)|`, where
`α(K, K) = ± 1` and `N(K, K)` is the Weyl group of `K`. -/
theorem fixedCosetSum_self [Finite G] (X : NormalMap ρ M K) (r : FixedRow ρ M K)
    (hr : r.NormalizerConcordant) :
    fixedCosetSum X r = alpha X r * Nat.card (normalizerCosets K K) :=
  fixedCosetSum_eq_of_range X r hr range_normalizerCosetMap_self

/-! ### The theorem -/

section Theorem

variable [Finite G] [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

omit [Finite G] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
include hρ in
/-- Equivariance expressed by the representation. -/
theorem isEquiv_of_smul {φ : C(M, sphere (0 : V) 1)}
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) : IsEquiv ρ φ := fun g x => by rw [hφ, hρ]

omit [Finite G] [FiniteDimensional ℝ V] in
include hρ in
/-- The action on the unit sphere of an orthogonal representation is continuous. -/
theorem continuousConstSMul_unitSphere : ContinuousConstSMul G (sphere (0 : V) 1) :=
  ⟨fun g => continuous_induced_rng.mpr (((ρ g).continuous.comp continuous_subtype_val).congr
    fun x => (hρ g x).symm)⟩

include hρ

/-- **Existence of the normal maps** (p. 46, observation 3) on p. 45). If `dim M^K ≤ dim S^K` for
the isotropy groups `K`, there is a normal map for each orbit type `(K)` in `O_*(M, S)` with
connected fixed set. -/
theorem exists_normalMap (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {L : OrbitType G} (hL : L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hK : IsPreconnected (fixedSubMulAction L.out M : Set M)) : Nonempty (NormalMap ρ M L.out) := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨-, ⟨x, hx⟩, hdim⟩ := (mem_equalDimensionTypes_iff M (sphere (0 : V) 1)).mp
    (show OrbitType.mk L.out ∈ _ from (OrbitType.mk_out L).symm ▸ hL)
  rw [← hx] at hK hdim ⊢
  obtain ⟨T, _, _, _, τ, hτ⟩ := hM x
  obtain ⟨D⟩ := exists_normalModel_of_dimLE hM isClosed_empty
    (fun y _ => dimLE_of_coveringDim_le hρ (hd y)) (notMem_empty x) τ hτ
    (finrank_fix_eq_of_coveringDim_eq hρ hM hK τ hdim)
  exact ⟨{ a := x, T := T, tube := τ, model := D }⟩

/-- **Theorem 3.1** (p. 48), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K` of
the points of `M`. Let `Φ` and `Ψ` be equivariant maps from `M` to the unit sphere `S` of `V`. There
are integers `b(K)`, for `(K)` in `O_*(M, S)`, such that for each subgroup `H` for which `M^H` and
`S^H` are connected oriented manifolds of the same positive dimension

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the first sum is over the orbit types `(K)` in `O_*(M, S, H)`, and the second sum is over the
points `g K` of `G / K` which are fixed by `H`. The statement here assumes the inequality of the
dimensions, and the second sum takes the place of the product `α(K, H) |N(H, K)|` of the printed
formula, with which it agrees in the cases of `theorem_3_1_normalizer`. -/
theorem theorem_3_1 (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedCosetSum (X L) r := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_types hM (isEquiv_of_smul hρ hΨ)
    (isEquiv_of_smul hρ hΦ) isClosed_empty (fun _ _ h => h.elim)
    (related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ))
    (fun y _ => dimLE_of_coveringDim_le hρ (hd y)) (fun L => (X L).model)
    (fun L => hK L.1 L.2) fun x _ hx => ⟨⟨orbitTypeOf G x, (mem_equalDimensionTypes_iff M _).mpr
      ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, coveringDim_eq_of_dimEq hρ (hd x) hx⟩⟩,
      (OrbitType.mk_out _).symm⟩
  refine ⟨b, fun H r => (hb H r).trans ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs with h
  · rfl
  · rw [r.orbitCoeff_eq_zero (X L).model fun g hg => h ?_, mul_zero]
    rw [← OrbitType.mk_out L.1, orbitType_mk_le_mk_iff]
    refine ⟨g⁻¹, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    simpa using hg k hk

/-- **Theorem 3.1 with the numbers `|N(H, K)|`** (p. 48), under the condition `dim M^K ≤ dim S^K`
for the isotropy groups `K` of the points of `M`. The integers `b(K)` of `theorem_3_1` satisfy

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`,

where the sum is over the orbit types `(K)` in `O_*(M, S, H)`, for each subgroup `H` such that the
action of `N(H)` is concordant with the orientations of `M^H` and `S^H`, and such that for each of
these orbit types the points of `G / K` fixed by `H` form the orbit of the coset `K` under `N(H)`.
The second condition holds for the normal subgroups `H`, see `theorem_3_1_of_normal`. -/
theorem theorem_3_1_normalizer (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H), r.NormalizerConcordant →
        (∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), OrbitType.mk H ≤ L →
          range (normalizerCosetMap H L.out) = fixedPoints H (G ⧸ L.out)) →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  obtain ⟨b, hb⟩ := theorem_3_1 hρ hM hd hK X Φ Ψ hΦ hΨ
  refine ⟨b, fun H r hr h => (hb H r).trans (Finset.sum_congr rfl fun L hL => ?_)⟩
  rw [fixedCosetSum_eq_of_range (X L) r hr (h L.1 L.2 (Finset.mem_filter.mp hL).2)]
  ring

/-- **Theorem 3.1 for the normal subgroups `H`** (p. 48), in particular for all subgroups of an
abelian group and for `H = e`, under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
of the points of `M`: the printed formula `deg(Φ | M^H) - deg(Ψ | M^H) = ∑ α(K, H) b(K) |N(H, K)|`.
-/
theorem theorem_3_1_of_normal (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) → ℤ,
      ∀ (H : Subgroup G) [H.Normal] (r : FixedRow ρ M H), r.NormalizerConcordant →
        r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) =
          ∑ L with OrbitType.mk H ≤ L.1,
            alpha (X L) r * b L * Nat.card (normalizerCosets H L.1.out) := by
  obtain ⟨b, hb⟩ := theorem_3_1_normalizer hρ hM hd hK X Φ Ψ hΦ hΨ
  refine ⟨b, fun H _ r hr => hb H r hr fun L _ hL => range_normalizerCosetMap_of_normal ?_⟩
  rw [← OrbitType.mk_out L, orbitType_mk_le_mk_iff] at hL
  obtain ⟨g, hg⟩ := hL
  intro h hh
  have := hg ⟨g⁻¹ * h * g, by simpa using ‹H.Normal›.conj_mem h hh g⁻¹, rfl⟩
  simpa [mul_assoc] using this

/-- **Corollary 3.1** (p. 48), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
of the points of `M`. If `G` has a fixed point in the unit sphere `S` of `V`, the degrees of an
equivariant map `Φ : M → S` on the fixed sets are given by integers `b(K)`, for `(K)` in
`O_*(M, S)`, by the formula of `theorem_3_1`. -/
theorem corollary_3_1 (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (hS : (fixedPoints G (sphere (0 : V) 1)).Nonempty)
    (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) :
    ∃ b : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) → ℤ,
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg Φ (isEquiv_of_smul hρ hΦ) =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedCosetSum (X L) r := by
  obtain ⟨y, hy⟩ := hS
  obtain ⟨b, hb⟩ := theorem_3_1 hρ hM hd hK X Φ (ContinuousMap.const M y) hΦ
    fun g _ => (hy g).symm
  refine ⟨b, fun H r => ?_⟩
  rw [← hb H r, FixedRow.deg_const, sub_zero]

/-- **Corollary 3.2** (p. 48) for a finite `p`-group `G`, under the condition `dim M^K ≤ dim S^K`
for the isotropy groups `K` of the points of `M`. Let `M` be a closed connected oriented manifold of
the same positive dimension as the unit sphere `S` of `V`.

(a) If `(G)` does not belong to `O_*(M, S)`, the degrees of any two equivariant maps from `M` to `S`
are congruent modulo `p`.

(b) If `(G)` belongs to `O_*(M, S)`, and if `M^G` and `S^G` are connected oriented manifolds of
positive dimension, there is an integer `α`, which does not depend on the maps, such that
`deg Φ - deg Ψ ≡ α (deg(Φ | M^G) - deg(Ψ | M^G))` modulo `p` for any two equivariant maps, and
`deg Φ ≡ α deg(Φ | M^G)` for each equivariant map.

The sets of orbit types `O_*` and `O_**` agree under the condition on the dimensions. -/
theorem corollary_3_2 {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) :
    (OrbitType.mk ⊤ ∉ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) →
      ∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x),
        r.deg Φ (isEquiv_of_smul hρ hΦ) ≡ r.deg Ψ (isEquiv_of_smul hρ hΨ) [ZMOD p]) ∧
    (OrbitType.mk ⊤ ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) →
      ∀ r' : FixedRow ρ M ⊤, ∃ α : ℤ,
        (∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
          (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x),
          r.deg Φ (isEquiv_of_smul hρ hΦ) - r.deg Ψ (isEquiv_of_smul hρ hΨ) ≡
            α * (r'.deg Φ (isEquiv_of_smul hρ hΦ) - r'.deg Ψ (isEquiv_of_smul hρ hΨ)) [ZMOD p]) ∧
        ∀ (Φ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
          r.deg Φ (isEquiv_of_smul hρ hΦ) ≡ α * r'.deg Φ (isEquiv_of_smul hρ hΦ) [ZMOD p]) := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  have hd' (x : M) (_ : x ∉ (∅ : Set M)) : DimLE ρ x := dimLE_of_coveringDim_le hρ (hd x)
  constructor
  · intro ht Φ Ψ hΦ hΨ
    refine degree_modEq_of_not_dimEq hG hM _ _ isClosed_empty (fun _ _ h => h.elim)
      (related_empty (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ)) hd' (fun x _ hx he => ht ?_) r
    have h := coveringDim_eq_of_dimEq hρ (hd x) he
    rw [hx] at h
    exact (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, hx⟩, h⟩
  · intro ht r'
    obtain ⟨-, ⟨x, hx⟩, hdim⟩ := (mem_equalDimensionTypes_iff M (sphere (0 : V) 1)).mp ht
    obtain ⟨T, _, _, _, τ, hτ⟩ := hM x
    have hpre : IsPreconnected (fixedSubMulAction (⊤ : Subgroup G) M : Set M) :=
      have := r'.connectedSpace
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have h₁ : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G x)) := by
      rw [← hx] at hpre hdim
      exact finrank_fix_eq_of_coveringDim_eq hρ hM hpre τ hdim
    obtain ⟨D⟩ := exists_normalModel_of_dimLE hM isClosed_empty hd' (notMem_empty x) τ hτ h₁
    obtain ⟨X⟩ : Nonempty (NormalMap ρ M (⊤ : Subgroup G)) := by
      rw [← hx]
      exact ⟨{ a := x, T := T, tube := τ, model := D }⟩
    have key (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) :=
      degree_sub_modEq_mul hG hM (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ) isClosed_empty
        (fun _ _ h => h.elim) (related_empty (isEquiv_of_smul hρ hΨ) (isEquiv_of_smul hρ hΦ)) hd'
        X.model r r'
    refine ⟨r'.orbitCoeff X.model * r.orbitCoeff X.model, key, fun Φ hΦ => ?_⟩
    -- the comparison with a constant map
    have : Nontrivial (fixedVec ρ (⊤ : Subgroup G)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [r'.fact.out]; exact Nat.succ_pos _)
    obtain ⟨y, hy⟩ : (sphere (0 : fixedVec ρ (⊤ : Subgroup G)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    let z : sphere (0 : V) 1 := ⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp hy)⟩
    have h := key Φ (ContinuousMap.const M z) hΦ fun g _ =>
      Subtype.ext ((hρ g z).trans (y.2 g (Subgroup.mem_top g))).symm
    rwa [FixedRow.deg_const, FixedRow.deg_const, sub_zero, sub_zero] at h

end Theorem

/-! ### The two multiplicities for the alternating group of degree four -/

section FourGroup

open Equiv

/-- The four-group in the alternating group of degree four: the elements of square `1`. -/
def fourGroup : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {g | g * g = 1}
  one_mem' := one_mul 1
  mul_mem' := by
    have h : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := by
      decide
    exact fun {a b} => h a b
  inv_mem' := by
    intro a ha
    change a⁻¹ * a⁻¹ = 1
    rw [← mul_inv_rev, show a * a = 1 from ha, inv_one]

/-- The element `(0 1)(2 3)` of the alternating group of degree four. -/
def doubleSwap : alternatingGroup (Fin 4) :=
  ⟨swap 0 1 * swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- **The two multiplicities.** Let `G` be the alternating group of degree four, `K` the four-group
and `H` a subgroup of order two of `K`. All three points of `G / K` are fixed by `H`, and
`|N(H, K)| = 1`. So the contributions of the orbit type `(K)` in the row of `H` in `theorem_3_1` and
in the form with the numbers `|N(H, K)|` are different sums in this case. -/
theorem card_fixedPoints_fourGroup :
    Subgroup.zpowers doubleSwap ≤ fourGroup ∧
      Nat.card (fixedPoints (Subgroup.zpowers doubleSwap)
        (alternatingGroup (Fin 4) ⧸ fourGroup)) = 3 ∧
      Nat.card (normalizerCosets (Subgroup.zpowers doubleSwap) fourGroup) = 1 := by
  have hle : Subgroup.zpowers doubleSwap ≤ fourGroup := by
    rw [Subgroup.zpowers_le]
    change doubleSwap * doubleSwap = 1
    decide
  have hc : ∀ g k : alternatingGroup (Fin 4), k * k = 1 →
      g⁻¹ * k * g * (g⁻¹ * k * g) = 1 := fun g k hk => by
    rw [show g⁻¹ * k * g * (g⁻¹ * k * g) = g⁻¹ * (k * k) * g by group, hk, mul_one,
      inv_mul_cancel]
  have hn : ∀ g : alternatingGroup (Fin 4),
      g * doubleSwap * g⁻¹ = 1 ∨ g * doubleSwap * g⁻¹ = doubleSwap → g * g = 1 := by decide
  refine ⟨hle, ?_, ?_⟩
  · have h : fixedPoints (Subgroup.zpowers doubleSwap) (alternatingGroup (Fin 4) ⧸ fourGroup) =
        Set.univ := Set.eq_univ_of_forall fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      exact (mk_mem_fixedPoints_iff g).mpr fun h hh => hc g h (hle hh)
    rw [h, Nat.card_congr (Equiv.Set.univ _)]
    have h₁ : Nat.card fourGroup = 4 := by
      rw [show Nat.card fourGroup = Nat.card {g : alternatingGroup (Fin 4) // g * g = 1} from rfl,
        Nat.card_eq_fintype_card]
      decide
    have h₂ : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have h₃ := fourGroup.card_mul_index
    rw [h₁, h₂] at h₃
    change fourGroup.index = 3
    omega
  · rw [card_normalizerCosets, Subgroup.relIndex_eq_one]
    intro g hg
    have h₁ : g * doubleSwap * g⁻¹ ∈ Subgroup.zpowers doubleSwap :=
      (Subgroup.mem_normalizer_iff.mp hg _).mp (Subgroup.mem_zpowers _)
    have h₂ : orderOf doubleSwap = 2 := orderOf_eq_prime (by decide) (by decide)
    refine hn g ?_
    obtain ⟨n, hn'⟩ := Subgroup.mem_zpowers_iff.mp h₁
    rw [← hn', ← zpow_mod_orderOf, h₂]
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · exact Or.inl (by rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_zero])
    · exact Or.inr (by rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_one])

end FourGroup

end KushkuleyBalanov
