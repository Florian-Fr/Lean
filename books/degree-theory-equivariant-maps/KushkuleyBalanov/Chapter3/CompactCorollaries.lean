module

public import KushkuleyBalanov.Chapter3.CompactTargets
public import TopComb.Index.OrbitDegreeCompactCorollaries.CommutativeWeyl
public import TopComb.Index.OrbitDegreeCompactCorollaries.IsotropyCongruence
public import TopComb.Index.OrbitDegreeCompactCorollaries.NormalModelPair
public import TopComb.Index.OrbitDegreeCompactCorollaries.SemifreeDegree

/-!
# Chapter 3, §§3.1.5 and 3.1.6. Relations between the coefficients for compact Lie groups

Corollaries 3.6 (for maps which are homotopic over a closed invariant set), 3.7 (c), (d), 3.8, 3.9
and 3.10 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(pp. 51–54), for compact Lie groups. For finite groups see
`KushkuleyBalanov.corollary_3_8`, `KushkuleyBalanov.corollary_3_9` and
`KushkuleyBalanov.corollary_3_10`. The target `N` is compared with the unit sphere of `ℝ ⊕ U` by the
equivariant collapse, as in `KushkuleyBalanov.corollary_3_6_compact`.

* `corollary_3_6_vanishing_relative`, `corollary_3_6_relative`: maps to a manifold `N` which are
  equivariantly homotopic over a closed invariant set `A`, as in Theorem 3.2′;
* `corollary_3_7_c`, `corollary_3_7_d`: semi-free actions of infinite compact Lie groups;
* `corollary_3_8_compact`, `corollary_3_8_compact_target`: the congruence of the coefficients;
* `corollary_3_9_compact`, `corollary_3_9_compact_target`: equality for a choice of the normal maps;
* `corollary_3_10_compact`, `corollary_3_10_compact_target`: the degrees for abelian groups, if the
  orbit types of maximal rank form a chain.

## Comparison with the printed statements

* *Corollary 3.6 over `A`.* The remark on p. 54 that the results can be stated in relative form is
  carried out for Theorem 3.2′. The conditions concern the points outside `A` only.
* *Corollary 3.7.* In part (c) the condition on the dimensions of `M^G` and `N^G` is contained in
  the data for the degrees. Part (d) is stated for `dim M^G < dim N^G` and for empty `M^G`, as part
  (b) in `KushkuleyBalanov.corollary_3_7_b`; this is the condition on the dimensions of Theorem 3.2.
* *Corollary 3.8.* The group `W(K, H)` is finite, and the points of `M^H` have only finitely many
  isotropy groups. The second condition is satisfied if `W(H)` is finite, as in Corollary 3.4, and
  if `G` is abelian. The number `α(K, K) = ± 1` appears as a factor for arbitrary orientations.
* *Corollaries 3.9 and 3.10.* As for finite groups, the isotropy groups are assumed to be comparable
  with the groups of the chain, see `ComparableIsotropy`. In Corollary 3.10 all conditions concern
  the isotropy groups which contain `T` only, as in Theorem 3.2.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
open TopComb.OrbitDegreeCompact TopComb.OrbitDegreeMaximalRank TauCeti.Lie

namespace KushkuleyBalanov

/-! ### Corollary 3.6 for maps which are homotopic over a closed invariant set -/

section Relative

variable {G : Type} [Group G] [TopologicalSpace G] {M N : Type} [TopologicalSpace M]
  [MulAction G M] [TopologicalSpace N] [MulAction G N] {A : Set M}

/-- **Equivariant homotopy over a closed invariant set `A`** (p. 53) for maps to a `G`-space `N`: an
equivariant homotopy `A × [0, 1] → N` between the restrictions of `Φ` and `Ψ`. -/
def TargetHomotopicOver (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (Φ Ψ : C(M, N)) : Prop :=
  ∃ F : C(A × unitInterval, N),
    (∀ (g : G) (x : A) s, F (⟨g • (x : M), hA g x x.2⟩, s) = g • F (x, s)) ∧
      (∀ x : A, F (x, 0) = Φ x) ∧ ∀ x : A, F (x, 1) = Ψ x

variable [T2Space N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {y : N}
  (τ : LinearTube N U (⊤ : Subgroup G) y)

omit [TopologicalSpace G] in
/-- The collapse maps equivariant homotopies over `A` to equivariant homotopies over `A`. -/
theorem TargetHomotopicOver.collapse [FiniteDimensional ℝ U]
    {hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A} {Φ Ψ : C(M, N)} (h : TargetHomotopicOver hA Φ Ψ) :
    letI := sphereAction τ.collapseRep
    EquivariantlyHomotopicOver hA (τ.collapse.comp Φ) (τ.collapse.comp Ψ) := by
  obtain ⟨F, h₀, h₁, h₂⟩ := h
  refine ⟨τ.collapse.comp F, fun g x s => Subtype.ext ?_, fun x => ?_, fun x => ?_⟩
  · rw [ContinuousMap.comp_apply, h₀]
    exact τ.isEquiv_collapse g _
  · rw [ContinuousMap.comp_apply, h₁, ContinuousMap.comp_apply]
  · rw [ContinuousMap.comp_apply, h₂, ContinuousMap.comp_apply]

variable [CompactSpace G] [T2Space M] [CompactSpace M] [ContinuousSMul G M] [CompactSpace N]
  [ContinuousSMul G N] [FiniteDimensional ℝ U]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hN : IsLocallySmooth G N)
  (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
  (hM : IsLocallySmooth G M) {T : Subgroup G} (hA : IsClosed A)
  (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)

include hG hN hc hM hA

include τ in
/-- **Corollary 3.6 for Theorem 3.2′ (a)** (pp. 51 and 54). Let `T` be a torus in the compact Lie
group `G`, for example a maximal torus, such that `M^T ⊆ A` or `dim M^T < dim N^T`. Equivariant maps
from `M` to `N` which are equivariantly homotopic over the closed invariant set `A` have the same
degree. -/
theorem corollary_3_6_vanishing_relative (hT : IsTorus T)
    (hd : (fixedSubMulAction T M : Set M) ⊆ A ∨
      coveringDim (fixedSubMulAction T M) < coveringDim (fixedSubMulAction T N))
    (r : DegreeRow M N ⊥) (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : TargetHomotopicOver hAi Φ Ψ) :
    r.deg Φ hΦ = r.deg Ψ hΨ := by
  let _ := sphereAction τ.collapseRep
  have := hG.t2Space
  have key := theorem_3_2'_a (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM (continuous_collapseRep τ)
    hT hA hAi (hd.imp id fun hd => hd.trans_eq (coveringDim_compactTarget τ hG hN hc
      hT.isClosed).symm) (r.toFixedRow τ) (τ.collapse.comp Φ) (τ.collapse.comp Ψ)
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΦ g x))
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΨ g x)) (h.collapse τ)
  rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ] at key

/-- **Corollary 3.6 for Theorem 3.2′ (b) and (c)** (pp. 51 and 54), with one family of integers.
Let the compact Lie group `G` with the maximal torus `T` act on the closed manifolds `M` and `N`,
let `y` be a fixed point of `G` in `N` with a linear chart `U`, and let the fixed sets in `N` of the
isotropy groups be connected. Let `A` be a closed invariant set in `M` such that
`dim M^K ≤ dim N^K` for the isotropy groups `K ≥ T` of the points outside `A`. Let `K L ≥ T` be a
representative of each orbit type `L` in `O_*(M \ A, N, T)`, with a normal map. For equivariant maps
`Φ` and `Ψ` from `M` to `N` which are equivariantly homotopic over `A` there are integers `b(K)`
such that for all subgroups `H` which contain a conjugate of `T`, and for which `M^H` and `N^H` are
connected oriented manifolds of the same positive dimension,

`deg(Φ | M^H) - deg(Ψ | M^H) = ∑ b(K) ∑ α(K, g⁻¹ H g)`,

where the first sum is over the orbit types `(K)` in `O_*(M \ A, N, H)`, and the second sum is over
the points `g K` of `G / K` which are fixed by `H`. If there is a normal map for `T`, and if `M^T`
and `N^T` are connected oriented manifolds of the same positive dimension on which `N(T)` acts
concordantly, then `deg Φ - deg Ψ = a ∑ α(K, T) b(K) χ(G / K)` with an integer `a` which does not
depend on the maps. -/
theorem corollary_3_6_relative (hT : IsMaximalTorus T)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    [Fintype (equalDimensionTypesOff M N A T)] [DecidableLE (OrbitType G)]
    {K : equalDimensionTypesOff M N A T → Subgroup G} (hKL : ∀ L, OrbitType.mk (K L) = L.1)
    (hTK : ∀ L, T ≤ K L) (hK : ∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M))
    (X : ∀ L, NormalMap τ.collapseRep M (K L)) :
    (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
      (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hAi Ψ Φ →
      ∃ b : equalDimensionTypesOff M N A T → ℤ, ∀ (H : Subgroup G) (r : DegreeRow M N H),
        OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ - r.deg Ψ hΨ =
          ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ)) ∧
    ∀ (_ : NormalMap τ.collapseRep M T) (r : DegreeRow M N ⊥) (r' : DegreeRow M N T),
      (r'.toFixedRow τ).NormalizerConcordant →
      ∃ a : ℤ, ∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hAi Ψ Φ →
        ∃ b : equalDimensionTypesOff M N A T → ℤ,
          r.deg Φ hΦ - r.deg Ψ hΨ =
            a * ∑ L, alpha (X L) (r'.toFixedRow τ) * b L * Cech.eulerChar (G ⧸ K L) ∅ ∧
          ∀ (H : Subgroup G) (r : DegreeRow M N H),
            OrbitType.mk T ≤ OrbitType.mk H → r.deg Φ hΦ - r.deg Ψ hΨ =
              ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  have hd' (x : M) (hx : x ∉ A) (hxT : T ≤ stabilizer G x) :=
    (hd x hx hxT).trans (coveringDim_compactTarget τ hG hN hc
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).ge
  have hs {Φ : C(M, N)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (g : G) (x : M) :
      τ.collapse.comp Φ (g • x) = g • τ.collapse.comp Φ x :=
    Subtype.ext (τ.isEquiv_collapse_comp hΦ g x)
  have hO : equalDimensionTypesOff M N A T =
      equalDimensionTypesOff M (sphere (0 : WithLp 2 (ℝ × U)) 1) A T :=
    congrArg (· ∩ orbitTypeOf G '' Aᶜ) (equalDimensionTypes_compactTarget τ hG hN hc T)
  -- the statements for an arbitrary name `O` of the set of orbit types
  have key : ∀ O : Set (OrbitType G),
      O = equalDimensionTypesOff M (sphere (0 : WithLp 2 (ℝ × U)) 1) A T → ∀ [Fintype O]
      {K : O → Subgroup G}, (∀ L, OrbitType.mk (K L) = L.1) → (∀ L, T ≤ K L) →
      (∀ L, IsPreconnected (fixedSubMulAction (K L) M : Set M)) →
      ∀ X : ∀ L, NormalMap τ.collapseRep M (K L),
      (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hAi Ψ Φ → ∃ b : O → ℤ,
        ∀ (H : Subgroup G) (r : DegreeRow M N H), OrbitType.mk T ≤ OrbitType.mk H →
          r.deg Φ hΦ - r.deg Ψ hΨ =
            ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ)) ∧
      ∀ (_ : NormalMap τ.collapseRep M T) (r : DegreeRow M N ⊥) (r' : DegreeRow M N T),
        (r'.toFixedRow τ).NormalizerConcordant →
        ∃ a : ℤ, ∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
          (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hAi Ψ Φ → ∃ b : O → ℤ,
          r.deg Φ hΦ - r.deg Ψ hΨ =
            a * ∑ L, alpha (X L) (r'.toFixedRow τ) * b L * Cech.eulerChar (G ⧸ K L) ∅ ∧
          ∀ (H : Subgroup G) (r : DegreeRow M N H), OrbitType.mk T ≤ OrbitType.mk H →
            r.deg Φ hΦ - r.deg Ψ hΨ =
              ∑ L with OrbitType.mk H ≤ L.1, b L * fixedPointSum (X L) (r.toFixedRow τ) := by
    rintro O rfl _ K hKL hTK hK X
    refine ⟨fun Φ Ψ hΦ hΨ h => ?_, fun X₀ r r' hr' => ?_⟩
    · obtain ⟨b, hb, -⟩ := theorem_3_2'_maximalRank (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM
        (continuous_collapseRep τ) hT hA hAi hd' hKL hTK hK X _ _ (hs hΦ) (hs hΨ) (h.collapse τ)
      refine ⟨b, fun H r hH => ?_⟩
      rw [← hb H (r.toFixedRow τ) hH, r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ]
    · obtain ⟨a, ha⟩ := theorem_3_2' (ρ := τ.collapseRep) (fun _ _ => rfl) hG hM
        (continuous_collapseRep τ) hT hA hAi hd' hKL hTK hK X₀ X (r.toFixedRow τ)
        (r'.toFixedRow τ) hr'
      refine ⟨a, fun Φ Ψ hΦ hΨ h => ?_⟩
      obtain ⟨b, h₁, h₂, -⟩ := ha _ _ (hs hΦ) (hs hΨ) (h.collapse τ)
      refine ⟨b, ?_, fun H r hH => ?_⟩
      · rw [← h₁, r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ]
      · rw [← h₂ H (r.toFixedRow τ) hH, r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ]
  exact key _ hO hKL hTK hK X

end Relative

/-! ### Corollary 3.7 (c) and (d) -/

section SemiFree

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Infinite G]
  {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [MulAction G N]
  [ContinuousSMul G N]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
  (hN : IsLocallySmooth G N) (hsf : ∀ x : M, stabilizer G x = ⊥ ∨ stabilizer G x = ⊤)

include hG hM hN hsf

/-- **Corollary 3.7 (c)** (p. 52). Let the infinite compact Lie group `G` act locally smoothly on
the closed manifolds `M` and `N`, semi-freely on `M`. Let `M` and `N` be connected oriented
manifolds of the same positive dimension, and let the fixed sets `M^G` and `N^G` be connected
oriented manifolds of the same positive dimension. There is an integer `α`, which does not depend on
the maps, such that `deg Φ = α deg(Φ | M^G)` for each equivariant map `Φ` from `M` to `N`. If the
action on `N` is also semi-free, `α` is `1` or `-1`. -/
theorem corollary_3_7_c (r : DegreeRow M N (⊥ : Subgroup G)) (r' : DegreeRow M N (⊤ : Subgroup G)) :
    ∃ α : ℤ, (∀ (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x),
        r.deg Φ hΦ = α * r'.deg Φ hΦ) ∧
      ((∀ y : N, stabilizer G y = ⊥ ∨ stabilizer G y = ⊤) → α = 1 ∨ α = -1) := by
  obtain ⟨⟨y, hy'⟩⟩ := r'.connectedSpace'.toNonempty
  have hy : y ∈ fixedPoints G N := fun g => hy' g (Subgroup.mem_top g)
  obtain ⟨U, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hN isClosed_univ (K := ⊤) (x := y)
    fun g _ => hy g
  obtain ⟨α, h₁, h₂⟩ := exists_degree_sub_eq_mul_of_semifree hG hM (continuous_collapseRep τ) hsf
    (r.toFixedRow τ) (r'.toFixedRow τ)
  refine ⟨α, fun Φ hΦ => ?_, fun hsf' => h₂ fun v hv g hg => ?_⟩
  · have h (g : G) (x : M) : ContinuousMap.const M y (g • x) =
        g • ContinuousMap.const M y x := (hy g).symm
    have key := h₁ _ _ (τ.isEquiv_collapse_comp h) (τ.isEquiv_collapse_comp hΦ)
    rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ h, r'.deg_toFixedRow τ hΦ,
      r'.deg_toFixedRow τ h, deg_const_target τ r h, deg_const_target τ r' h, sub_zero,
      sub_zero] at key
  · have hτ : τ.IsTube := fun _ _ _ _ => Subgroup.mem_top _
    have h₂ (g : G) : τ.collapseRep g v = v ↔ g ∈ stabilizer G (τ.e v.snd) := by
      rw [hτ.mem_stabilizer_iff]
      refine ⟨fun h => ⟨Subgroup.mem_top g, congrArg (fun w : WithLp 2 (ℝ × U) => w.snd) h⟩, ?_⟩
      rintro ⟨_, h⟩
      exact WithLp.ofLp_injective 2 (Prod.ext rfl h)
    have h₃ := (h₂ g).mp hg
    rcases hsf' (τ.e v.snd) with h | h
    · rwa [h, Subgroup.mem_bot] at h₃
    · exact (hv fun l _ => (h₂ l).mpr (h.symm ▸ Subgroup.mem_top l)).elim

/-- **Corollary 3.7 (d)** (p. 52). Let the infinite compact Lie group `G` act locally smoothly on
the closed connected oriented manifolds `M` and `N` of the same positive dimension, semi-freely on
`M`. Let `N^G` be non-empty, let the fixed sets in `N` of the isotropy groups be connected, and let
`M^G` be empty or `dim M^G < dim N^G`. Then each equivariant map from `M` to `N` has degree zero. -/
theorem corollary_3_7_d (r : DegreeRow M N (⊥ : Subgroup G)) (hne : (fixedPoints G N).Nonempty)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : (fixedPoints G M).Nonempty → coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) <
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) N))
    (Φ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) : r.deg Φ hΦ = 0 := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨y, hy⟩ := hne
  obtain ⟨U, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hN isClosed_univ (K := ⊤) (x := y)
    fun g _ => hy g
  obtain ⟨T, hT, hT₁⟩ := exists_isTorus_ne_bot hG
  have hfM (x : M) : x ∈ fixedSubMulAction T M ↔ x ∈ fixedSubMulAction (⊤ : Subgroup G) M := by
    refine ⟨fun hx => ?_, fun hx k _ => hx k (Subgroup.mem_top k)⟩
    have h : T ≤ stabilizer G x := fun k hk => hx k hk
    rcases hsf x with h' | h'
    · exact (hT₁ (le_bot_iff.mp (h' ▸ h))).elim
    · exact fun k hk => mem_stabilizer_iff.mp (h' ▸ hk)
  refine corollary_3_6_vanishing τ hG hN hc hM hT.isTorus (fun hx => ?_) r Φ hΦ
  obtain ⟨x, hx⟩ := hx
  have h₁ : coveringDim (fixedSubMulAction T M) =
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) :=
    ((Homeomorph.refl M).subtype hfM).coveringDim_congr
  rw [h₁]
  refine (hd ⟨x, fun g => (hfM x).mp hx g (Subgroup.mem_top g)⟩).trans_le ?_
  let _ := sphereAction τ.collapseRep
  rw [← coveringDim_compactTarget τ hG hN hc isClosed_univ,
    ← coveringDim_compactTarget τ hG hN hc hT.isTorus.isClosed]
  let v : fixedVec τ.collapseRep (⊤ : Subgroup G) := ⟨(τ.collapse y : WithLp 2 (ℝ × U)), fun g _ =>
    (τ.isEquiv_collapse_comp (Φ := ContinuousMap.const N y) (fun g _ => (hy g).symm) g y).symm⟩
  have hv : v ≠ 0 := fun h => ne_zero_of_mem_unit_sphere (τ.collapse y) (congrArg Subtype.val h)
  have : Nontrivial (fixedVec τ.collapseRep (⊤ : Subgroup G)) := ⟨v, 0, hv⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (finrank_pos (R := ℝ) (M := fixedVec τ.collapseRep (⊤ : Subgroup G))).ne'
  rw [coveringDim_fixedSphere (ρ := τ.collapseRep) (fun _ _ => rfl) hn,
    le_coveringDim_fixedSphere_iff (ρ := τ.collapseRep) fun _ _ => rfl]
  exact hn.ge.trans <| Submodule.finrank_mono fun v hv k _ => hv k (Subgroup.mem_top k)

end SemiFree

/-! ### Corollary 3.8 -/

section Congruence

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG in
/-- A closed subgroup of a compact Lie group between closed subgroups `H` and `K`, whose orbit type
is not strictly between those of `H` and `K`, is equal to `H` or to `K`. -/
theorem eq_or_eq_of_not_between_compact {H K J : Subgroup G} (hH : IsClosed (H : Set G))
    (hJ : IsClosed (J : Set G)) (h₁ : H ≤ J) (h₂ : J ≤ K)
    (h : ¬ (OrbitType.mk H < OrbitType.mk J ∧ OrbitType.mk J < OrbitType.mk K)) :
    J = H ∨ J = K := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have key {A B : Subgroup G} (hA : IsClosed (A : Set G)) (hAB : A ≤ B)
      (he : ¬ OrbitType.mk A < OrbitType.mk B) : A = B := by
    have hle : OrbitType.mk A ≤ OrbitType.mk B := orbitType_mk_mono hAB
    have hge : OrbitType.mk B ≤ OrbitType.mk A := by_contra fun h => he (lt_of_le_not_ge hle h)
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (orbitType_mk_eq_of_le_of_le hA hle hge).symm
    exact (eq_of_le_of_map_conj_eq hA hAB hg).symm
  by_cases h₃ : OrbitType.mk H < OrbitType.mk J
  · exact Or.inr (key hJ h₂ fun h₄ => h ⟨h₃, h₄⟩)
  · exact Or.inl (key hH h₁ h₃).symm

variable {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

omit [TopologicalSpace G] [CompactSpace G] [T2Space M] [CompactSpace M] [ContinuousSMul G M] in
include hρ in
/-- The strict inequality of the dimensions in terms of the fixed vectors. -/
private theorem nat_bound_of_lt {K : Subgroup G}
    (h : coveringDim (fixedSubMulAction K M) < coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    (n : ℕ) (hn : (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K M)) :
    n + 1 < finrank ℝ (fixedVec ρ K) := by
  have h₁ : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) := by
    have h₂ := hn.trans_lt h
    generalize coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) = c at h₂
    induction c with
    | bot => exact (not_lt_bot h₂).elim
    | coe c =>
      have h₃ : (n : ℕ∞) < c := WithBot.coe_lt_coe.mp h₂
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast Order.add_one_le_of_lt h₃)
  exact (le_coveringDim_fixedSphere_iff hρ).mp h₁

variable (hM : IsLocallySmooth G M) {H K L : Subgroup G} (hH : IsClosed (H : Set G))
  (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) [Finite (relativeWeyl K H)]
  (hHK : H ≤ K) (hKL : K ≤ L)

include hG hM hH hf hHK hKL

include hρ in
/-- **Corollary 3.8** (p. 52) for a compact Lie group `G` and maps to the unit sphere `S` of `V`.
Let `H ≤ K ≤ L` be subgroups, where `H` is closed, `W(K, H)` is finite and the orbit type of `K`
belongs to `O_*(M, S)`, such that no orbit type lies strictly between `(H)` and `(K)`, see
`DenseStep`, and such that the degrees on `M^H` and `M^K` are defined. Let the points of `M^H` have
only finitely many isotropy groups; this is the case if the Weyl group of `H` is finite, see
`TopComb.OrbitDegreeCompact.finite_isotropy_fixed`, and if `G` is abelian. Let `dim M^J ≤ dim S^J`
for the isotropy groups `J ≥ H` of the points of `M`. For all normal maps for `K` and `L`

`α(L, H) ≡ α(L, K) α(K, H)` modulo `|W(K, H)|`,

if the orientations are such that `α(K, K) = 1`. For arbitrary orientations `α(K, K) = ± 1` is a
factor on the right side. -/
theorem corollary_3_8_compact
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hb : DenseStep M (sphere (0 : V) 1) H K)
    (X : NormalMap ρ M L) (Y : NormalMap ρ M K) (r : FixedRow ρ M H) (r' : FixedRow ρ M K) :
    alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD Nat.card (relativeWeyl K H)] := by
  have := hG.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  rw [mem_equalDimensionTypes_iff] at hK
  have hone {A B : Subgroup G} (h : A ≤ B) : ∀ h ∈ A, (1 : G)⁻¹ * h * 1 ∈ B :=
    fun g hg => by simpa using h hg
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have key := coeff_mul_coeff_modEq_of_isotropy_compact hG hM hf hKL hK.2.1
    (isPreconnected_of_row r') (inf_le_left : K ⊓ Subgroup.normalizer (H : Set G) ≤ K) inf_le_right
    (le_inf hHK Subgroup.le_normalizer) (Nat.card_pos (α := relativeWeyl K H)).ne' (by
      rcases hb with hb | ⟨hn, hb⟩
      · exact Or.inr fun x h₁ h₂ => eq_or_eq_of_not_between_compact hG hH (hcl x) h₁ h₂ (hb x)
      · refine Or.inl ⟨inf_eq_left.mpr hn, fun x h₁ h₂ => ?_⟩
        by_cases he : coveringDim (fixedSubMulAction (stabilizer G x) M) =
            coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))
        · refine (eq_or_eq_of_not_between_compact hG hH (hcl x) h₁ h₂
            (hb (orbitTypeOf G x) ?_)).imp_right Or.inl
          exact (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, he⟩
        · exact Or.inr (Or.inr (nat_bound_of_lt hρ ((hd x h₁).lt_of_ne he)))) X.model Y.model r r'
    (hone le_rfl) (hone hKL) (hone hHK) (hone (hHK.trans hKL))
  rw [← alpha_eq, ← alpha_eq, ← alpha_eq, ← alpha_eq] at key
  have h := key.mul_left (alpha Y r')
  have hs : alpha Y r' * alpha Y r' = 1 := by
    rcases alpha_self Y r' with h | h <;> rw [h] <;> rfl
  rw [← mul_assoc, hs, one_mul, mul_comm (alpha Y r) (alpha X r')] at h
  exact h

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] in
/-- **Corollary 3.8** (p. 52) for a compact Lie group and a target manifold `N` as in
`corollary_3_6_compact`: the congruence `α(L, H) ≡ α(K, K) α(L, K) α(K, H)` modulo `|W(K, H)|` for
the normal maps for `M` and `N`. -/
theorem corollary_3_8_compact_target {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [MulAction G N] [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup G) y)
    (hN : IsLocallySmooth G N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M N (⊥ : Subgroup G)) (hb : DenseStep M N H K)
    (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K) (r : DegreeRow M N H)
    (r' : DegreeRow M N K) :
    alpha X (r.toFixedRow τ) ≡
      alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ))
        [ZMOD Nat.card (relativeWeyl K H)] := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  rw [equalDimensionTypes_compactTarget τ hG hN hc] at hK
  rw [DenseStep, equalDimensionTypes_compactTarget τ hG hN hc] at hb
  exact corollary_3_8_compact (ρ := τ.collapseRep) hG (fun _ _ => rfl) hM hH hf hHK hKL
    (fun x hx => (hd x hx).trans (coveringDim_compactTarget τ hG hN hc
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).ge) hK hb X Y
    _ _

end Congruence

/-! ### Corollary 3.9 -/

section Equality

variable {G : Type} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hM : IsLocallySmooth G M)

include hG in
/-- The group which is generated by two closed subgroups of a compact abelian Lie group is
closed. -/
theorem isClosed_sup_of_commGroup {J K : Subgroup G} (hJ : IsClosed (J : Set G))
    (hK : IsClosed (K : Set G)) : IsClosed ((J ⊔ K : Subgroup G) : Set G) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  rw [Subgroup.mul_normal]
  exact (hJ.isCompact.mul hK.isCompact).isClosed

include hρ hG hM in
/-- The dimensions in a linear chart, if the dimensions of `M^K` and `S^K` are equal. -/
theorem finrank_fix_add_one_of_coveringDim_eq {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedSubMulAction K M : Set M))
    (h : coveringDim (fixedSubMulAction K M) = coveringDim (fixedSubMulAction K (sphere (0 : V) 1)))
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {a : M}
    (τ : LinearTube M T K a) : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
  rw [coveringDim_fixed_eq_finrank hG hM hK hc τ] at h
  have h₁ := (le_coveringDim_fixedSphere_iff hρ).mp h.le
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h₁)
  rw [coveringDim_fixedSphere hρ hn] at h
  rw [hn]
  exact congrArg Nat.succ (by exact_mod_cast h)

include hρ hG hM in
/-- **Corollary 3.9** (p. 52) for a compact abelian Lie group `G` and maps to the unit sphere `S` of
`V`. Let `K ≤ L` be subgroups whose orbit types belong to `O_*(M, S)`, with connected fixed sets
`M^K` and `M^L`. Let `dim M^J ≤ dim S^J` for the isotropy groups `J` of the points of `M`, and let
each isotropy group in `L` be comparable with `K`, see `ComparableIsotropy`. There are normal maps
for `L` and for `K` such that

`α(L, H) = α(L, K) α(K, H)`

for all subgroups `H ≤ K` such that the degree on `M^H` is defined, if the orientations are such
that `α(K, K) = 1`. For arbitrary orientations `α(K, K) = ± 1` is a factor on the right side. -/
theorem corollary_3_9_compact (hρc : Continuous fun p : G × V => ρ p.1 p.2)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {K L : Subgroup G} (hKL : K ≤ L)
    (hK : OrbitType.mk K ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hcK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hcL : IsPreconnected (fixedSubMulAction L M : Set M))
    (hcmp : ComparableIsotropy M (sphere (0 : V) 1) K L) :
    ∃ (X : NormalMap ρ M L) (Y : NormalMap ρ M K), ∀ H ≤ K, ∀ (r : FixedRow ρ M H)
      (r' : FixedRow ρ M K), alpha X r = alpha Y r' * (alpha X r' * alpha Y r) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_of_isLocallySmooth hG hM
  have := continuousConstSMul_unitSphere hρ
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  rw [mem_equalDimensionTypes_iff] at hK hL
  obtain ⟨-, ⟨a, ha⟩, hL⟩ := hL
  obtain ⟨-, ⟨b, hb⟩, hK⟩ := hK
  have hKc : IsClosed (K : Set G) := hb ▸ hcl b
  have hLc : IsClosed (L : Set G) := ha ▸ hcl a
  have hone {A B : Subgroup G} (h : A ≤ B) : ∀ h ∈ A, (1 : G)⁻¹ * h * 1 ∈ B :=
    fun g hg => by simpa using h hg
  obtain ⟨T, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hLc (x := a) fun k hk =>
    (ha.symm ▸ hk : k ∈ stabilizer G a)
  have hK' := finrank_fix_add_one_of_coveringDim_eq hG hρ hM hKc hcK hK (τ.restrict hKL)
  have hL' := finrank_fix_add_one_of_coveringDim_eq hG hρ hM hLc hcL hL (τ.restrict (le_refl L))
  obtain ⟨D, D', hD⟩ := exists_normalModel_pair hG hρc hLc hKL inferInstance τ hK' hL'
    fun t J hJ => by
      obtain ⟨x, hx⟩ := exists_stabilizer_iff_of_finite
        (finite_isotropy_of_commGroup hG hM ⊥) ha τ t
      obtain rfl : stabilizer G x = J := Subgroup.ext fun g => (hx g).trans (hJ g).symm
      have hle : stabilizer G x ≤ L := fun g hg => ((hx g).mp hg).1
      refine ⟨(le_coveringDim_fixedSphere_iff hρ).mp
        ((finrank_fixAt_le_coveringDim τ hle).trans (hd x)), fun hKx => ?_⟩
      rcases hcmp x hle with h | h | ⟨hc, h⟩
      · exact (hKx h).elim
      · rw [sup_eq_right.mpr h, fixAt_one_eq_fix_restrict τ hKL]
        exact hK'.ge
      · rw [fixAt_one_eq_fix_restrict τ (sup_le hle hKL)]
        rcases Nat.eq_zero_or_pos (finrank ℝ (fixedVec ρ (stabilizer G x ⊔ K))) with h₀ | h₀
        · rw [h₀]
          exact Nat.zero_le _
        · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
          rw [coveringDim_fixedSphere hρ hn, coveringDim_fixed_eq_finrank hG hM
            (isClosed_sup_of_commGroup hG (hcl x) hKc) hc (τ.restrict (sup_le hle hKL))] at h
          rw [hn]
          exact Nat.succ_le_succ (by exact_mod_cast h)
  let X : NormalMap ρ M L := { a := a, T := T, tube := τ.restrict le_rfl, model := D }
  let Y : NormalMap ρ M K := { a := a, T := T, tube := τ.restrict hKL, model := D' }
  refine ⟨X, Y, fun H hHK r r' => ?_⟩
  have key : alpha Y r' * alpha X r = alpha Y r * alpha X r' := by
    rw [alpha_eq Y r' (hone le_rfl), alpha_eq X r (hone (hHK.trans hKL)), alpha_eq Y r (hone hHK),
      alpha_eq X r' (hone hKL)]
    exact hD H r r' (hone le_rfl) (hone hKL) (hone hHK) (hone (hHK.trans hKL))
  have hs : alpha Y r' * alpha Y r' = 1 := by
    rcases alpha_self Y r' with h | h <;> rw [h] <;> rfl
  linear_combination alpha Y r' * key - alpha X r * hs

include hG hM in
omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] in
/-- **Corollary 3.9** (p. 52) for a compact abelian Lie group and a target manifold `N` as in
`corollary_3_6_compact`: under the assumptions of `corollary_3_9_compact` there are normal maps for
`M` and `N` with `α(L, H) = α(K, K) α(L, K) α(K, H)` for all subgroups `H ≤ K` such that the degree
on `M^H` is defined. -/
theorem corollary_3_9_compact_target {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [MulAction G N] [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup G) y)
    (hN : IsLocallySmooth G N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N)) {K L : Subgroup G} (hKL : K ≤ L)
    (hK : OrbitType.mk K ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hcK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hcL : IsPreconnected (fixedSubMulAction L M : Set M)) (hcmp : ComparableIsotropy M N K L) :
    ∃ (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K), ∀ H ≤ K,
      ∀ (r : DegreeRow M N H) (r' : DegreeRow M N K), alpha X (r.toFixedRow τ) =
        alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ)) := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have hKc : IsClosed (K : Set G) := by
    obtain ⟨b, hb⟩ := ((mem_equalDimensionTypes_iff M N).mp hK).2.1
    exact hb ▸ hcl b
  rw [equalDimensionTypes_compactTarget τ hG hN hc] at hK hL
  obtain ⟨X, Y, h⟩ := corollary_3_9_compact (ρ := τ.collapseRep) hG (fun _ _ => rfl) hM
    (continuous_collapseRep τ)
    (fun x => (hd x).trans (coveringDim_compactTarget τ hG hN hc (hcl x)).ge) hKL hK hL hcK hcL
    fun x hx => by
      rw [coveringDim_compactTarget τ hG hN hc (isClosed_sup_of_commGroup hG (hcl x) hKc)]
      exact hcmp x hx
  exact ⟨X, Y, fun H hH r r' => h H hH _ _⟩

end Equality

/-! ### Corollary 3.10 -/

section Chain

/-- The condition of comparability of `ComparableIsotropy` for the isotropy groups which contain
`T`: each isotropy group `J` of `M` with `T ≤ J ≤ L` contains `K` or is contained in `K`, or `M^P`
is connected with `dim N^P ≤ dim M^P` for the group `P` generated by `J` and `K`. -/
def ComparableIsotropyAbove {G : Type*} [Group G] (M N : Type) [TopologicalSpace M]
    [TopologicalSpace N] [MulAction G M] [MulAction G N] (T K L : Subgroup G) : Prop :=
  ∀ x : M, T ≤ stabilizer G x → stabilizer G x ≤ L → K ≤ stabilizer G x ∨ stabilizer G x ≤ K ∨
    IsPreconnected (fixedSubMulAction (stabilizer G x ⊔ K) M : Set M) ∧
      coveringDim (fixedSubMulAction (stabilizer G x ⊔ K) N) ≤
        coveringDim (fixedSubMulAction (stabilizer G x ⊔ K) M)

variable {A : Type} [CommGroup A] {M V : Type} [TopologicalSpace M] [MulAction A M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)] {T : Subgroup A}

/-- The points of the unit sphere of `V^T` which are fixed by the subgroup `L` of `A / T` are the
points of the unit sphere of `V` which are fixed by the preimage of `L`. -/
theorem coveringDim_weylSphere
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (L : Subgroup (WeylGroup T)) :
    letI := sphereAction (weylIsometry T ρ)
    coveringDim (fixedSubMulAction L (sphere (0 : fixedVec ρ T) 1)) =
      coveringDim (fixedSubMulAction (L.comap (weylHom T)) (sphere (0 : V) 1)) := by
  let _ := sphereAction (weylIsometry T ρ)
  have hfix (x : fixedSubMulAction (L.comap (weylHom T)) (sphere (0 : V) 1)) :
      ((x : sphere (0 : V) 1) : V) ∈ fixedVec ρ T := fun g hg => by
    rw [← hρ, x.2 g (Subgroup.mem_comap.mpr (by
      rw [(weylHom_eq_one_iff T).mpr hg]
      exact one_mem L))]
  let e : fixedSubMulAction L (sphere (0 : fixedVec ρ T) 1) ≃ₜ
      fixedSubMulAction (L.comap (weylHom T)) (sphere (0 : V) 1) :=
    { toFun := fun x => ⟨⟨((x.1 : fixedVec ρ T) : V), by
        rw [mem_sphere_zero_iff_norm]
        exact mem_sphere_zero_iff_norm.mp x.1.2⟩, fun g hg => Subtype.ext (by
          rw [hρ]
          exact congrArg (fun v : sphere (0 : fixedVec ρ T) 1 => ((v : fixedVec ρ T) : V))
            (x.2 _ hg))⟩
      invFun := fun x => ⟨⟨⟨x.1, hfix x⟩, by
        rw [mem_sphere_zero_iff_norm]
        exact mem_sphere_zero_iff_norm.mp x.1.2⟩, fun γ hγ => by
          obtain ⟨g, rfl⟩ := weylHom_surjective T γ
          refine Subtype.ext (Subtype.ext ?_)
          exact (hρ g x.1).symm.trans (congrArg Subtype.val (x.2 g hγ))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.coveringDim_congr

variable [TopologicalSpace A] [CompactSpace A] [T2Space M] [CompactSpace M] [ContinuousSMul A M]
  [FiniteDimensional ℝ V]

/-- **Corollary 3.10** (p. 53) for compact abelian Lie groups. Let the compact abelian Lie group `A`
act locally smoothly on the closed manifold `M` and orthogonally on the unit sphere `S` of `V`, and
let `T` be a closed subgroup with finite quotient, for example the maximal torus of `A`. Let
`dim M^J ≤ dim S^J` for the isotropy groups `J ≥ T` of the points of `M`. Let the orbit types in
`O_*(M, S, T)` be those of a chain of subgroups `H 0 > H 1 > … > H n` such that all fixed sets
`M^{H i}` and `S^{H i}` are connected oriented manifolds of the same positive dimension, with
orientations which are concordant with the action of `A`, and let each isotropy group between `T`
and `H 0` be comparable with the groups `H j`, see `ComparableIsotropyAbove`. There are integers
`a 0, …, a (n - 1)`, which do not depend on the maps, such that for any two equivariant maps `Φ` and
`Ψ` from `M` to `S` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is unique modulo `|H l / H (l + 1)|` in the following sense: it is
congruent to `α(H l, H (l + 1))` for each normal map for `H l`, if the orientations are such that
`α(H l, H l) = 1`. For arbitrary orientations `α(H l, H l) = ± 1` is a factor. The proof applies
`corollary_3_10` to the action of the finite group `A / T` on `M^T` and `V^T`. -/
theorem corollary_3_10_compact (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hM : IsLocallySmooth A M) (hT : IsClosed (T : Set A)) [Finite (WeylGroup T)]
    (hd : ∀ x : M, T ≤ stabilizer A x → coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M (sphere (0 : V) 1) T = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyAbove M (sphere (0 : V) 1) T (H j) (H 0))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), ∃ b : Fin (n + 1) → ℤ, ∀ i,
          (r i).deg Φ (isEquiv_of_smul hρ hΦ) - (r i).deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap ρ M (H l.castSucc)),
        a l ≡ alpha X (r l.castSucc) * alpha X (r l.succ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  have := hA.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  have hq := weylHom_surjective T
  have hone {B C : Subgroup A} (h : B ≤ C) : ∀ h ∈ B, (1 : A)⁻¹ * h * 1 ∈ C :=
    fun g hg => by simpa using h hg
  let _ : CommGroup (WeylGroup T) :=
    { (inferInstance : Group (WeylGroup T)) with
      mul_comm := fun x y => by
        obtain ⟨g, rfl⟩ := hq x
        obtain ⟨h, rfl⟩ := hq y
        rw [← map_mul, mul_comm, map_mul] }
  have hloc := isLocallyLinear_weyl hA hM hT
  have : CompactSpace (fixedSubMulAction T M) :=
    isCompact_iff_compactSpace.mp (isClosed_fixedSet T).isCompact
  let _ := sphereAction (weylIsometry T ρ)
  -- the subgroups `H j` and their images
  have hTH (j : Fin (n + 1)) : T ≤ H j := by
    have h₁ : OrbitType.mk (H j) ∈ equalDimensionTypes M (sphere (0 : V) 1) T :=
      hO ▸ mem_range_self j
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.mp ((mem_equalDimensionTypes_iff M _).mp h₁).1
    exact fun t ht => hg ⟨t, ht, by simp⟩
  let L (j : Fin (n + 1)) : Subgroup (WeylGroup T) := (H j).map (weylHom T)
  have hL (j : Fin (n + 1)) : (L j).comap (weylHom T) = H j := comap_map_weylHom T (hTH j)
  have hK (j : Fin (n + 1)) (g : A) : g ∈ H j ↔ g ∈ weylPreimage T (L j) := by
    rw [weylPreimage_eq_comap, hL]
  have hle {B C : Subgroup (WeylGroup T)} :
      B.comap (weylHom T) ≤ C.comap (weylHom T) ↔ B ≤ C :=
    Subgroup.comap_le_comap_of_surjective hq
  -- the dimensions
  have hdM (B : Subgroup (WeylGroup T)) :
      coveringDim (fixedSubMulAction B (fixedSubMulAction T M)) =
        coveringDim (fixedSubMulAction (B.comap (weylHom T)) M) :=
    (weylFix M fun g => by rw [weylPreimage_eq_comap]).coveringDim_congr
  have hTst (x : fixedSubMulAction T M) : T ≤ stabilizer A (x : M) := fun g hg => x.2 g hg
  have hOL : equalDimensionTypes (fixedSubMulAction T M) (sphere (0 : fixedVec ρ T) 1)
      (⊥ : Subgroup (WeylGroup T)) = range fun j => OrbitType.mk (L j) := by
    have := continuousConstSMul_unitSphere (ρ := weylIsometry T ρ) fun _ _ => rfl
    ext B
    obtain ⟨B, rfl⟩ : ∃ B', OrbitType.mk B' = B := ⟨B.out, OrbitType.mk_out B⟩
    have h₁ : OrbitType.mk B ∈ equalDimensionTypes (fixedSubMulAction T M)
        (sphere (0 : fixedVec ρ T) 1) (⊥ : Subgroup (WeylGroup T)) ↔
        OrbitType.mk (B.comap (weylHom T)) ∈ equalDimensionTypes M (sphere (0 : V) 1) T := by
      rw [mem_equalDimensionTypes_iff, mem_equalDimensionTypes_iff, hdM,
        coveringDim_weylSphere hρ]
      have hTB : T ≤ B.comap (weylHom T) := fun g hg => Subgroup.mem_comap.mpr (by
        rw [(weylHom_eq_one_iff T).mpr hg]
        exact one_mem B)
      refine and_congr (iff_of_true (orbitType_mk_mono bot_le) (orbitType_mk_mono hTB))
        (and_congr ⟨?_, ?_⟩ Iff.rfl)
      · rintro ⟨x, rfl⟩
        exact ⟨x, (comap_weylHom_stabilizer x).symm⟩
      · rintro ⟨x, hx⟩
        refine ⟨⟨x, fun g hg => (hx.symm ▸ hTB hg : g ∈ stabilizer A x)⟩, ?_⟩
        exact Subgroup.comap_injective hq ((comap_weylHom_stabilizer _).trans hx)
    rw [h₁, hO]
    refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ (Subgroup.comap_injective hq ((hL j).trans h₂))
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ ((hL j).symm.trans (congrArg _ h₂))
  obtain ⟨a, h₁, h₂⟩ := corollary_3_10 (A := WeylGroup T) (M := fixedSubMulAction T M)
    (V := fixedVec ρ T) (ρ := weylIsometry T ρ) (fun _ _ => rfl) hloc (fun x => by
      rw [hdM, coveringDim_weylSphere hρ, comap_weylHom_stabilizer]
      exact hd x (hTst x)) L
    (fun i j hij => lt_of_le_not_ge (Subgroup.map_mono (hH hij).le) fun h => by
      have h₃ := hle.mpr h
      rw [hL, hL] at h₃
      exact (hH hij).not_ge h₃) hOL
    (fun j x hx => by
      have hx' := hle.mpr hx
      rw [comap_weylHom_stabilizer, hL] at hx'
      have hsup : (stabilizer (WeylGroup T) x ⊔ L j).comap (weylHom T) =
          stabilizer A (x : M) ⊔ H j := by
        rw [← Subgroup.comap_sup_eq _ _ _ hq, comap_weylHom_stabilizer, hL]
      refine (hcmp j x (hTst x) hx').imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_)
      · rwa [← hle, comap_weylHom_stabilizer, hL]
      · rwa [← hle, comap_weylHom_stabilizer, hL]
      · rw [hdM, coveringDim_weylSphere hρ, hsup]
        refine ⟨?_, h.2⟩
        have h₃ := isPreconnected_iff_preconnectedSpace.mp h.1
        let e := (weylFix M (L := stabilizer (WeylGroup T) x ⊔ L j)
          (K := stabilizer A (x : M) ⊔ H j) fun g => by rw [weylPreimage_eq_comap, hsup]).symm
        refine isPreconnected_iff_preconnectedSpace.mpr ⟨?_⟩
        rw [← e.surjective.range_eq]
        exact isPreconnected_range e.continuous)
    (fun i => weylRow (r i) (hK i))
    fun i => weylRow_normalizerConcordant_of_commGroup (r i) (hr i) (hK i)
  refine ⟨a, fun Φ Ψ hΦ hΨ => ?_, fun l X => ?_⟩
  · have hres {Φ : C(M, sphere (0 : V) 1)} (hΦ : IsEquiv ρ Φ) (γ : WeylGroup T)
        (x : fixedSubMulAction T M) : fixedMap T Φ hΦ (γ • x) = γ • fixedMap T Φ hΦ x :=
      Subtype.ext (isEquiv_fixedMap hΦ γ x)
    obtain ⟨b, hb⟩ := h₁ (fixedMap T Φ (isEquiv_of_smul hρ hΦ))
      (fixedMap T Ψ (isEquiv_of_smul hρ hΨ)) (hres _) (hres _)
    refine ⟨b, fun i => ?_⟩
    rw [← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΦ),
      ← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΨ)]
    refine (hb i).trans (Finset.sum_congr rfl fun j _ => ?_)
    have h₃ : (H j).index = (L j).index :=
      (congrArg Subgroup.index (hL j)).symm.trans (Subgroup.index_comap_of_surjective _ hq)
    rw [h₃]
  · obtain ⟨a', χ, D', hD'⟩ := exists_restrict_model (hK l.castSucc) X.model
    let X' : NormalMap (weylIsometry T ρ) (fixedSubMulAction T M) (L l.castSucc) :=
      { a := a', T := X.tube.fixAt T 1, tube := χ, model := D' }
    have hm := (Fin.castSucc_lt_succ (i := l)).le
    have hα (i : Fin (n + 1)) (hi : l.castSucc ≤ i) :
        alpha X' (weylRow (r i) (hK i)) = alpha X (r i) := by
      have h₃ : ∀ γ ∈ L i, (1 : WeylGroup T)⁻¹ * γ * 1 ∈ L l.castSucc := fun γ hγ => by
        rw [inv_one, one_mul, mul_one]
        exact Subgroup.map_mono (hH.antitone hi) hγ
      rw [alpha_eq X' _ h₃, alpha_eq X _ (hone (hH.antitone hi))]
      exact hD' _ _ (hK i) (r i) _ h₃
    have h₃ := h₂ l X'
    rw [hα _ le_rfl, hα _ hm] at h₃
    have h₄ : (H l.succ).relIndex (H l.castSucc) = (L l.succ).relIndex (L l.castSucc) := by
      conv_lhs => rw [← hL l.succ]
      exact Subgroup.relIndex_comap (L l.succ) (weylHom T) (H l.castSucc)
    rw [h₄]
    exact h₃

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MulAction A (sphere (0 : V) 1)]
  [FiniteDimensional ℝ V] in
/-- **Corollary 3.10** (p. 53) for compact abelian Lie groups and a target manifold `N` as in
`corollary_3_6_compact`. Let the compact abelian Lie group `A` act locally smoothly on the closed
manifolds `M` and `N`, let `U` be a linear chart at a fixed point of `A` in `N`, let the fixed sets
in `N` of the isotropy groups be connected, and let `T` be a closed subgroup of `A` with finite
quotient. Let `dim M^J ≤ dim N^J` for the isotropy groups `J ≥ T` of the points of `M`. Let the
orbit types in `O_*(M, N, T)` be those of a chain of subgroups `H 0 > H 1 > … > H n` such that all
fixed sets `M^{H i}` and `N^{H i}` are connected oriented manifolds of the same positive dimension,
with orientations which are concordant with the action of `A`, and let each isotropy group between
`T` and `H 0` be comparable with the groups `H j`, see `ComparableIsotropyAbove`. There are integers
`a 0, …, a (n - 1)`, which do not depend on the maps, such that for any two equivariant maps `Φ` and
`Ψ` from `M` to `N` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is congruent to `α(H l, H l) α(H l, H (l + 1))` modulo
`|H l / H (l + 1)|` for each normal map for `H l`, and `α(H l, H l) = ± 1`. -/
theorem corollary_3_10_compact_target {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [MulAction A N] [ContinuousSMul A N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup A) y)
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) (hN : IsLocallySmooth A N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer A x) N : Set N))
    (hM : IsLocallySmooth A M) (hT : IsClosed (T : Set A)) [Finite (WeylGroup T)]
    (hd : ∀ x : M, T ≤ stabilizer A x → coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) N))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypes M N T = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyAbove M N T (H j) (H 0))
    (r : ∀ i, DegreeRow M N (H i)) (hr : ∀ i, TargetConcordant (r i)) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), ∃ b : Fin (n + 1) → ℤ, ∀ i,
          (r i).deg Φ hΦ - (r i).deg Ψ hΨ =
            ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap τ.collapseRep M (H l.castSucc)),
        a l ≡ alpha X ((r l.castSucc).toFixedRow τ) * alpha X ((r l.succ).toFixedRow τ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  let _ := sphereAction τ.collapseRep
  have := hA.isTopologicalGroup
  have hcl (x : M) : IsClosed (stabilizer A x : Set A) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have hHc (j : Fin (n + 1)) : IsClosed (H j : Set A) := by
    obtain ⟨x, hx⟩ := ((mem_equalDimensionTypes_iff M N).mp (hO ▸ mem_range_self j :
      OrbitType.mk (H j) ∈ equalDimensionTypes M N T)).2.1
    exact hx ▸ hcl x
  rw [equalDimensionTypes_compactTarget τ hA hN hc] at hO
  obtain ⟨a, h₁, h₂⟩ := corollary_3_10_compact (ρ := τ.collapseRep) hA (fun _ _ => rfl) hM hT
    (fun x hx => (hd x hx).trans (coveringDim_compactTarget τ hA hN hc (hcl x)).ge) H hH hO
    (fun j x hT hx => by
      rw [coveringDim_compactTarget τ hA hN hc (isClosed_sup_of_commGroup hA (hcl x) (hHc j))]
      exact hcmp j x hT hx) (fun i => (r i).toFixedRow τ)
    fun i => normalizerConcordant_toFixedRow τ (hr i)
  refine ⟨a, fun Φ Ψ hΦ hΨ => ?_, h₂⟩
  obtain ⟨b, hb⟩ := h₁ (τ.collapse.comp Φ) (τ.collapse.comp Ψ)
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΦ g x))
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΨ g x))
  refine ⟨b, fun i => ?_⟩
  rw [← hb i, (r i).deg_toFixedRow τ hΦ, (r i).deg_toFixedRow τ hΨ]

end Chain

end KushkuleyBalanov
