module

public import KushkuleyBalanov.Chapter3.CompactDegreeFormula
public import KushkuleyBalanov.Chapter5.ExistenceOfMaps
public import TopComb.EquivariantHopf.CompactClassification.Extension
public import TopComb.Index.OrbitDegreeCorollaries.DivisibleOrbits
public import TopComb.Index.OrbitDegreeCorollaries.TargetManifold

/-!
# Chapter 5, Remark 5.9. Existence of equivariant maps, for smooth actions

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 116–117. Theorem 5.6 gives `Hₙ(N) ≠ 0` for a `G`-space `N` with an equivariant map `M → N`, if
there is an equivariant map `Ψ` from the `n`-manifold `M` to an `n`-sphere `S` whose degree is prime
to the greatest common divisor `α(G)` of the numbers `|G / H|` for the isotropy groups `H` of `M`.
Remark 5.9 states that for smooth actions of compact Lie groups the theorem has a form which is
compatible with Theorems 3.1 and 3.2, and leaves this form to the reader. This module states it.
Here `S` is the unit sphere of an orthogonal representation, and the number `α(G)` is replaced by
the greatest common divisor of the numbers which determine the degrees in Theorems 3.1 and 3.2. Only
the orbit types in `O_*(M, S)` contribute to it, and it suffices that it does not divide the degree
of `Ψ`. For a finite group `G` and the degree on `M` it is a multiple of `α(G)`.

* `remark_5_9_finite`: finite groups, by Theorem 3.1. If the degree of `Ψ` on `M^H` is not divisible
  by the greatest common divisor of the contributions of the orbit types `(K)` in the row of `H`,
  which are `α(K, H) |N(H, K)|` in the printed form, then `H_i(N^H) ≠ 0` for `i = dim M^H`;
* `remark_5_9_finite_index`: the row of the trivial group with the numbers `|G / K|`, as in
  Theorem 5.6;
* `remark_5_9`: compact Lie groups, by Theorem 3.2 and Corollary 3.5, with the Euler characteristics
  `χ(G / K)` for the orbit types `(K)` of maximal rank;
* `remark_5_9_unique`, `remark_5_9_torus`: if no orbit type of maximal rank belongs to `O_*(M, S)`,
  or if `dim M^T < dim S^T` for a torus `T` in `G`, it suffices that the degree of `Ψ` is not zero;
* `remark_5_9_fixed`: the fixed sets of the subgroups with finite Weyl group, by Corollary 3.4 and
  Theorem 3.2(c).

As in the statements of Chapter 3, `dim M^K ≤ dim S^K` for the isotropy groups `K` of `M` which
occur in the formulas. The condition on `N` is that of Theorem 5.6 for finite groups. For compact
Lie groups it is the condition `dim N^D ≤ dim S^D + dim W(D)` for the isotropy groups `D` of `N`, of
which there are finitely many up to conjugation, as in Theorem 5.5(a).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
open TauCeti.Lie (IsTorus IsMaximalTorus)

namespace KushkuleyBalanov

/-! ### Factorization of the degree -/

section Factorization

variable {G : Type*} [Group G] {M V N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  [TopologicalSpace N] [MetrizableSpace N] [MulAction G N]

/-- The singular homology group `Hₙ(X; ℤ)`. -/
abbrev IntegralHomology (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

omit [FiniteDimensional ℝ V] [CompactSpace M] [ContinuousConstSMul G M] [T2Space M]
  [MetrizableSpace N] in
include hρ in
/-- The composition of equivariant maps `M → N → S` is equivariant. -/
theorem isEquiv_comp {ψ : C(N, sphere (0 : V) 1)} (hψ : ∀ (g : G) y, ψ (g • y) = g • ψ y)
    {f : C(M, N)} (hf : ∀ (g : G) x, f (g • x) = g • f x) : IsEquiv ρ (ψ.comp f) :=
  isEquiv_of_smul hρ fun g x => (congrArg ψ (hf g x)).trans (hψ g (f x))

/-- **Factorization of the degree through fixed sets.** If a composition `M → N → S` of equivariant
maps has nonzero degree on the `H`-fixed points, then `N^H` has nontrivial homology in the dimension
of `M^H`, and `dim M^H ≤ dim N^H`. -/
theorem nontrivial_homology_of_deg_ne_zero {H : Subgroup G} (r : FixedRow ρ M H)
    {ψ : C(N, sphere (0 : V) 1)} (hψ : ∀ (g : G) y, ψ (g • y) = g • ψ y) {f : C(M, N)}
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (h : r.deg (ψ.comp f) (isEquiv_comp hρ hψ hf) ≠ 0) :
    Nontrivial (IntegralHomology (r.m + 1) (fixedSubMulAction H N)) ∧
      ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction H N) := by
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  have : MetrizableSpace (fixedSubMulAction H N) := IsEmbedding.subtypeVal.metrizableSpace
  let f' : C(fixedSubMulAction H M, fixedSubMulAction H N) := mapFixed H f hf
  let ψ' : C(fixedSubMulAction H N, sphere (0 : fixedVec ρ H) 1) :=
    ⟨fun y => ⟨⟨ψ y, fun h hh => by rw [← hρ, ← hψ, y.2 h hh]⟩,
      mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp (ψ y).2)⟩, by fun_prop⟩
  have h' : r.o.degree r.oS r.finrank_eq (ψ'.comp f') ≠ 0 := h
  constructor
  · rw [← not_subsingleton_iff_nontrivial]
    exact fun hs => h' (degree_comp_eq_zero_of_subsingleton_homology r.o r.finrank_eq r.oS
      finrank_euclideanSpace_fin hs ψ' f')
  · by_contra hlt
    exact h' (degree_comp_eq_zero_of_hasCoveringDimLE r.o r.finrank_eq r.oS
      (coveringDim_lt_iff.mp (not_le.mp hlt)) (Nat.lt_succ_self r.m) ψ' f')

omit [MetrizableSpace N] in
/-- The points fixed by the trivial group are all points. -/
theorem nontrivial_homology_bot {n : ℕ}
    (h₁ : Nontrivial (IntegralHomology n (fixedSubMulAction (⊥ : Subgroup G) N)))
    (h₂ : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (⊥ : Subgroup G) N)) :
    Nontrivial (IntegralHomology n N) ∧ (n : WithBot ℕ∞) ≤ coveringDim N := by
  let e := fixedSubMulActionBotHomeomorph G N
  exact ⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo e)).toLinearEquiv.toEquiv.nontrivial_congr.mp h₁,
    h₂.trans_eq e.coveringDim_congr⟩

/-- The case of the trivial group: if a composition `M → N → S` of equivariant maps has nonzero
degree, then `Hₙ(N) ≠ 0` for `n = dim M`, and `n ≤ dim N`. -/
theorem nontrivial_homology_of_deg_bot_ne_zero (r : FixedRow ρ M ⊥)
    {ψ : C(N, sphere (0 : V) 1)} (hψ : ∀ (g : G) y, ψ (g • y) = g • ψ y) {f : C(M, N)}
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (h : r.deg (ψ.comp f) (isEquiv_comp hρ hψ hf) ≠ 0) :
    Nontrivial (IntegralHomology (r.m + 1) N) ∧ ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  obtain ⟨h₁, h₂⟩ := nontrivial_homology_of_deg_ne_zero hρ r hψ hf h
  exact nontrivial_homology_bot h₁ h₂

end Factorization

/-! ### Finite groups -/

section Finite

variable {G : Type*} [Group G] [Finite G] {M V N : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  [TopologicalSpace N] [MetrizableSpace N] [MulAction G N] [ContinuousConstSMul G N]

include hρ

/-- **Remark 5.9 for finite groups** (p. 117), the form of Theorem 5.6 compatible with Theorem 3.1.
Let the finite group `G` act locally linearly, for example smoothly, on the closed manifold `M`, let
`S` be the unit sphere of the orthogonal representation `V`, and let `dim M^K ≤ dim S^K` for the
isotropy groups `K` of the points of `M`. Let `Ψ : M → S` be an equivariant map, and let `H` be a
subgroup such that the degree of `Ψ` on `M^H` is not divisible by the greatest common divisor of the
contributions of the orbit types `(K) ≥ (H)` in `O_*(M, S)` in the row of `H`, see `fixedCosetSum`;
they are the numbers `α(K, H) |N(H, K)|` in the cases of `fixedCosetSum_eq_of_range`. Let `N` be a
metric `G`-space with the condition of Theorem 5.6 on the fixed sets of `S`. If there is an
equivariant map `f : M → N`, then `H_i(N^H; ℤ) ≠ 0` for `i = dim M^H`, and `dim M^H ≤ dim N^H`. -/
theorem remark_5_9_finite (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))]
    [DecidableLE (OrbitType G)]
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) {H : Subgroup G}
    (r : FixedRow ρ M H)
    (hdvd : ¬ ({L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) |
      OrbitType.mk H ≤ L.1} : Finset _).gcd (fun L => fixedCosetSum (X L) r) ∣
        r.deg Ψ (isEquiv_of_smul hρ hΨ))
    (hN : FixedSetsConnected G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) (fixedSubMulAction H N)) ∧
      ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction H N) := by
  have := continuousConstSMul_unitSphere hρ
  obtain ⟨n, hn⟩ := hN
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_of_orbitTypes (G := G) (X := N)
    (Y := sphere (0 : V) 1) n (fun x => (hn x).1) (fun x => (hn x).2)
  have hψf (g : G) (x : M) : ψ.comp f (g • x) = g • ψ.comp f x :=
    (congrArg ψ (hf g x)).trans (hψ g (f x))
  refine nontrivial_homology_of_deg_ne_zero hρ r hψ hf fun h₀ => hdvd ?_
  obtain ⟨b, hb⟩ := theorem_3_1 hρ hM hd hK X Ψ (ψ.comp f) hΨ hψf
  have h := hb H r
  rw [h₀, sub_zero] at h
  rw [h]
  exact Finset.dvd_sum fun L hL => (Finset.gcd_dvd hL).mul_left _

/-- **Remark 5.9 for finite groups with the numbers `|G / K|`** (p. 117). In the situation of
`remark_5_9_finite` let the degree of `Ψ : M → S` be prime to a number `d ≠ 1` which divides
`|G / K|` for the isotropy groups `K` of the points of `M` with `dim M^K = dim S^K`. If there is an
equivariant map `f : M → N`, then `Hₙ(N; ℤ) ≠ 0` for `n = dim M`, and `n ≤ dim N`. In Theorem 5.6
the number `d` divides `|G / K|` for all isotropy groups `K` of `M`. -/
theorem remark_5_9_finite_index (hM : IsLocallyLinear G M)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hc : ∀ x : M, IsPreconnected (fixedSubMulAction (stabilizer G x) M : Set M))
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (r : FixedRow ρ M ⊥)
    {d : ℕ} (hd1 : d ≠ 1)
    (hdvd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        d ∣ (stabilizer G x).index)
    (hcop : IsCoprime (r.deg Ψ (isEquiv_of_smul hρ hΨ)) d)
    (hN : FixedSetsConnected G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) N) ∧ ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  classical
  have := continuousConstSMul_unitSphere hρ
  let _ : Fintype (equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)) :=
    Fintype.ofFinite _
  -- the representatives of the orbit types are isotropy groups
  have key (L) (hL : L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)) :
      (∃ x : M, stabilizer G x = L.out) ∧ coveringDim (fixedSubMulAction L.out M) =
        coveringDim (fixedSubMulAction L.out (sphere (0 : V) 1)) := by
    obtain ⟨-, ⟨x, hx⟩, hdim⟩ := (mem_equalDimensionTypes_iff M (sphere (0 : V) 1)).mp
      (show OrbitType.mk L.out ∈ _ from (OrbitType.mk_out L).symm ▸ hL)
    exact ⟨⟨x, hx⟩, hdim⟩
  have hK (L) (hL : L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)) :
      IsPreconnected (fixedSubMulAction L.out M : Set M) := by
    obtain ⟨⟨x, hx⟩, -⟩ := key L hL
    exact hx ▸ hc x
  let X (L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G)) : NormalMap ρ M L.1.out :=
    (exists_normalMap hρ hM hd L.2 (hK L.1 L.2)).some
  have hgcd : (d : ℤ) ∣ ({L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) |
      OrbitType.mk ⊥ ≤ L.1} : Finset _).gcd (fun L => fixedCosetSum (X L) r) := by
    refine Finset.dvd_gcd fun L _ => ?_
    obtain ⟨⟨x, hx⟩, he⟩ := key L.1 L.2
    refine Dvd.dvd.trans ?_ (r.index_dvd_orbitCoeff (X L).model)
    rw [← hx] at he ⊢
    exact Int.natCast_dvd_natCast.mpr (hdvd x he)
  obtain ⟨h₁, h₂⟩ := remark_5_9_finite hρ hM hd hK X Ψ hΨ r (fun h => hd1 (Nat.isUnit_iff.mp
    (Int.ofNat_isUnit.mp (hcop.isUnit_of_dvd' (hgcd.trans h) dvd_rfl)))) hN f hf
  exact nontrivial_homology_bot h₁ h₂

end Finite

/-! ### Compact Lie groups -/

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M V N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  (hc : Continuous fun p : G × V => ρ p.1 p.2)
  [TopologicalSpace N] [MetrizableSpace N] [MulAction G N] [ContinuousSMul G N]

/-- **The condition on the target `N`** in Remark 5.9 for compact Lie groups: `N` has finitely many
orbit types, and `dim N^D ≤ dim S^D + dim W(D)` for the isotropy groups `D` of the points of `N`. It
gives an equivariant map from `N` to `S`, see `exists_equivariant_map_sphere`. -/
def FixedSetsBounded (G N S : Type) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [MulAction G N] [TopologicalSpace S] [MulAction G S] : Prop :=
  (range (orbitTypeOf G : N → OrbitType G)).Finite ∧
    ∀ y : N, coveringDim (fixedSubMulAction (stabilizer G y) N) ≤
      coveringDim (fixedSubMulAction (stabilizer G y) S) + coveringDim (WeylGroup (stabilizer G y))

include hρ hG hc

/-- There is an equivariant map from `N` to the unit sphere `S`. -/
theorem exists_equivariant_map_sphere (hN : FixedSetsBounded G N (sphere (0 : V) 1)) :
    ∃ ψ : C(N, sphere (0 : V) 1), ∀ (g : G) y, ψ (g • y) = g • ψ y := by
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ⟨continuous_induced_rng.mpr ((hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).congr fun p => (hρ p.1 p.2).symm)⟩
  obtain ⟨ψ, hψ, -⟩ := exists_equivariant_extension_unitSphere_of_lie hG hρ isClosed_empty
    (fun _ _ h => h.elim) (hN.1.subset (image_subset_range _ _)) (fun y _ => hN.2 y)
    ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩ fun _ x => x.2.elim
  exact ⟨ψ, hψ⟩

include hM

/-- **Remark 5.9** (p. 117), the form of Theorem 5.6 compatible with Theorem 3.2(b) and
Corollary 3.5. Let the compact Lie group `G` with the maximal torus `T` act locally smoothly on the
closed connected oriented manifold `M` of dimension `n`, and let `S` be the unit sphere of the
orthogonal representation `V`, with the assumptions of `corollary_3_5`. Let `Ψ : M → S` be an
equivariant map whose degree is not divisible by the greatest common divisor of the Euler
characteristics `χ(G / K)` for the orbit types `(K)` of maximal rank in `O_*(M, S)`. Let `N` be a
metric `G`-space with the condition `FixedSetsBounded`. If there is an equivariant map `f : M → N`,
then `Hₙ(N; ℤ) ≠ 0`, and `n ≤ dim N`. -/
theorem remark_5_9 {T : Subgroup G} (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    [Fintype (equalDimensionTypes M (sphere (0 : V) 1) T)]
    {K : equalDimensionTypes M (sphere (0 : V) 1) T → Subgroup G}
    (hKL : ∀ L, OrbitType.mk (K L) = L.1) (hTK : ∀ L, T ≤ K L)
    (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap ρ M (K L)) (r : FixedRow ρ M ⊥)
    (h : ((fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
        coveringDim (fixedSubMulAction T (sphere (0 : V) 1))) ∨
      ∃ r' : FixedRow ρ M T, r'.NormalizerConcordant ∧ Nonempty (NormalMap ρ M T))
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hdvd : ¬ (Finset.univ.gcd fun L => Cech.eulerChar (G ⧸ K L) ∅) ∣
      r.deg Ψ (isEquiv_of_smul hρ hΨ))
    (hN : FixedSetsBounded G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) N) ∧ ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_sphere hρ hG hc hN
  refine nontrivial_homology_of_deg_bot_ne_zero hρ r hψ hf fun h₀ => hdvd ?_
  have key := corollary_3_5 hρ hG hM hc hT hd hKL hTK hK X r h (ψ.comp f) Ψ
    (fun g x => (congrArg ψ (hf g x)).trans (hψ g (f x))) hΨ
  rw [h₀] at key
  simpa using key.dvd

/-- **Remark 5.9 without orbit types of maximal rank** (p. 117), by Corollary 3.5. If no orbit type
of maximal rank belongs to `O_*(M, S)`, in particular if no isotropy group of `M` has maximal rank,
the conclusion of `remark_5_9` holds if the degree of `Ψ` is not zero. -/
theorem remark_5_9_unique {T : Subgroup G} (hT : IsMaximalTorus T)
    (hd : ∀ x : M, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (he : equalDimensionTypes M (sphere (0 : V) 1) T = ∅) (r : FixedRow ρ M ⊥)
    (h : ((fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
        coveringDim (fixedSubMulAction T (sphere (0 : V) 1))) ∨
      ∃ r' : FixedRow ρ M T, r'.NormalizerConcordant ∧ Nonempty (NormalMap ρ M T))
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hne : r.deg Ψ (isEquiv_of_smul hρ hΨ) ≠ 0)
    (hN : FixedSetsBounded G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) N) ∧ ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_sphere hρ hG hc hN
  refine nontrivial_homology_of_deg_bot_ne_zero hρ r hψ hf fun h₀ => hne ?_
  exact (corollary_3_5_unique hρ hG hM hc hT hd he r h Ψ (ψ.comp f) hΨ
    fun g x => (congrArg ψ (hf g x)).trans (hψ g (f x))).trans h₀

/-- **Remark 5.9 for a torus without fixed points of full dimension** (p. 117), by Theorem 3.2(a).
Let `T` be a torus in `G` with `M^T = ∅` or `dim M^T < dim S^T`. The conclusion of `remark_5_9`
holds if the degree of `Ψ` is not zero. No condition on the dimensions of the other fixed sets of
`M` is needed. -/
theorem remark_5_9_torus {T : Subgroup G} (hT : IsTorus T)
    (hd : (fixedSubMulAction T M : Set M).Nonempty → coveringDim (fixedSubMulAction T M) <
      coveringDim (fixedSubMulAction T (sphere (0 : V) 1))) (r : FixedRow ρ M ⊥)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hne : r.deg Ψ (isEquiv_of_smul hρ hΨ) ≠ 0)
    (hN : FixedSetsBounded G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) N) ∧ ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim N := by
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_sphere hρ hG hc hN
  refine nontrivial_homology_of_deg_bot_ne_zero hρ r hψ hf fun h₀ => hne ?_
  exact (theorem_3_2_a hρ hG hM hc hT hd r Ψ (ψ.comp f) hΨ
    fun g x => (congrArg ψ (hf g x)).trans (hψ g (f x))).trans h₀

/-- **Remark 5.9 for fixed sets** (p. 117), by Corollary 3.4; this covers the subgroups `H` of
maximal rank in Theorem 3.2(c). Let `H` be a closed subgroup with finite Weyl group, and let `K i`,
`X i` be as in `corollary_3_4`. If the degree of `Ψ` on `M^H` is not divisible by the greatest
common divisor of the numbers `α(K i, H) |N(H, K i)|`, and if there is an equivariant map
`f : M → N`, then `H_i(N^H; ℤ) ≠ 0` for `i = dim M^H`, and `dim M^H ≤ dim N^H`. -/
theorem remark_5_9_fixed {H : Subgroup G} (hH : IsClosed (H : Set G)) [Finite (WeylGroup H)]
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {ι : Type*} [Fintype ι] {K : ι → Subgroup G} (hKc : ∀ i, IsClosed (K i : Set G))
    (hHK : ∀ i, H ≤ K i) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (hcov : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) =
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) →
        ∃ i, ∃ n ∈ Subgroup.normalizer (H : Set G), stabilizer G (n • x) = K i)
    (X : ∀ i, NormalMap ρ M (K i)) (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (Ψ : C(M, sphere (0 : V) 1)) (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x)
    (hdvd : ¬ (Finset.univ.gcd fun i => alpha (X i) r * Nat.card (normalizerCosets H (K i))) ∣
      r.deg Ψ (isEquiv_of_smul hρ hΨ))
    (hN : FixedSetsBounded G N (sphere (0 : V) 1)) (f : C(M, N))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    Nontrivial (IntegralHomology (r.m + 1) (fixedSubMulAction H N)) ∧
      ((r.m + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction H N) := by
  obtain ⟨ψ, hψ⟩ := exists_equivariant_map_sphere hρ hG hc hN
  refine nontrivial_homology_of_deg_ne_zero hρ r hψ hf fun h₀ => hdvd ?_
  obtain ⟨b, hb⟩ := corollary_3_4 hρ hG hM hH hd hKc hHK hK hcov X Ψ (ψ.comp f) hΨ
    fun g x => (congrArg ψ (hf g x)).trans (hψ g (f x))
  have h := hb r hr
  rw [h₀, sub_zero] at h
  rw [h]
  refine Finset.dvd_sum fun i hi => (Finset.gcd_dvd hi).trans ⟨b i, by ring⟩

end Compact

end KushkuleyBalanov
