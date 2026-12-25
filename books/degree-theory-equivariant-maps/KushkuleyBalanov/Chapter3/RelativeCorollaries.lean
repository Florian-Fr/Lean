module

public import KushkuleyBalanov.Chapter3.CompactCorollaries
public import TopComb.EquivariantHopf.ManifoldClassification.CodimensionOne
public import TopComb.Index.OrbitDegreeRelative.ChainModels
public import TopComb.Index.OrbitDegreeRelative.CoefficientCongruence

/-!
# Chapter 3, §§3.1.5 and 3.1.6. The relative forms of Corollaries 3.7 to 3.10

On p. 54 Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, remark
that the results of Section 3.1 can be stated for maps which are equivariantly homotopic over a
closed invariant set `A`, as Theorem 3.2 in Theorem 3.2′. This file contains these forms of
Corollaries 3.7 to 3.10. The conditions on the dimensions, on the isotropy groups and on the orbit
types concern the points outside `A` only.

* `corollary_3_7_a_relative`, `corollary_3_7_b_relative`, `corollary_3_7_d_relative`: semi-free
  actions;
* `corollary_3_8_relative`, `corollary_3_8_relative_target`: the congruence of the coefficients,
  with the orbit types in `O_*(M \ A, N)`;
* `corollary_3_9_relative`, `corollary_3_9_relative_target`: equality for a choice of the normal
  maps;
* `corollary_3_10_relative`, `corollary_3_10_relative_compact`,
  `corollary_3_10_relative_compact_target`: the degrees for abelian groups.

For `A = ∅` the congruence of Corollary 3.8 is stated for all subgroups `H < K < L`, where `H` need
not be normal in `K`, with the orbit types in `O_*(M, N)` only:

* `corollary_3_8_equalDimension`, `corollary_3_8_equalDimension_target` for finite groups;
* `corollary_3_8_compact_equalDimension`, `corollary_3_8_compact_equalDimension_target` for compact
  Lie groups.

## Comparison with the printed statements

* *Corollary 3.7.* In part (a) there is a fixed point of `G` outside `A`. In parts (b) and (d) the
  condition on the dimensions of `M^G` and `N^G` is required if there is a fixed point of `G`
  outside `A`; if `M^G ⊆ A`, there is no condition. Part (c) for two maps is the difference of the
  two equations of `KushkuleyBalanov.corollary_3_7_c`.
* *Corollary 3.8.* The orbit types `(K)` and `(L)` belong to `O_*(M \ A, N)`, and no orbit type in
  this set lies strictly between `(H)` and `(K)`. For compact Lie groups `W(K, H)` is finite, and
  the points of `M^H` have only finitely many isotropy groups, as in
  `KushkuleyBalanov.corollary_3_8_compact`.
* *Corollaries 3.9 and 3.10.* The isotropy groups of the points outside `A` are assumed to be
  comparable with the groups of the chain, see `ComparableIsotropyOff`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree
open TopComb.OrbitDegreeCompact TopComb.OrbitDegreeMaximalRank TauCeti.Lie

namespace KushkuleyBalanov

/-! ### Preparations -/

section Preparations

variable {G : Type} [Group G] {M : Type} [TopologicalSpace M] [MulAction G M] {A : Set M}

/-- For the empty set the orbit types in `O_*(M \ A, N, B)` are those in `O_*(M, N, B)`. -/
theorem equalDimensionTypesOff_empty {N : Type} [TopologicalSpace N] [MulAction G N]
    [ContinuousConstSMul G M] [ContinuousConstSMul G N] (B : Subgroup G) :
    equalDimensionTypesOff M N ∅ B = equalDimensionTypes M N B := by
  refine inter_eq_left.mpr fun L hL => ?_
  rw [← OrbitType.mk_out L, mem_equalDimensionTypes_iff] at hL
  obtain ⟨-, ⟨x, hx⟩, -⟩ := hL
  exact ⟨x, notMem_empty x, (congrArg OrbitType.mk hx).trans (OrbitType.mk_out L)⟩

/-- A group whose orbit type belongs to `O_*(M \ A, N, B)` is the isotropy group of a point outside
the invariant set `A`. -/
theorem exists_notMem_stabilizer_eq {N : Type} [TopologicalSpace N] [MulAction G N]
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {K B : Subgroup G}
    (h : OrbitType.mk K ∈ equalDimensionTypesOff M N A B) : ∃ x ∉ A, stabilizer G x = K := by
  obtain ⟨-, x, hx, h⟩ := h
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp h
  exact ⟨g • x, fun h' => hx (by simpa using hAi g⁻¹ _ h'),
    (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg⟩

/-- The set `O_*(M \ A, N, B)` for a target manifold `N` and for the unit sphere of `ℝ ⊕ U`. -/
theorem equalDimensionTypesOff_target [TopologicalSpace G] [CompactSpace G] [T2Space M]
    [ContinuousSMul G M] {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [MulAction G N] [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {y : N}
    (τ : LinearTube N U (⊤ : Subgroup G) y) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hN : IsLocallySmooth G N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (A : Set M) (B : Subgroup G) :
    letI := sphereAction τ.collapseRep
    equalDimensionTypesOff M N A B =
      equalDimensionTypesOff M (sphere (0 : WithLp 2 (ℝ × U)) 1) A B :=
  congrArg (· ∩ orbitTypeOf G '' Aᶜ) (equalDimensionTypes_compactTarget τ hG hN hc B)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

include hρ in
/-- The strict inequality of the dimensions in terms of the fixed vectors. -/
private theorem natCast_bound_of_lt {K : Subgroup G}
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

include hρ in
/-- For a finite group an equivariant homotopy over `A` relates the maps on `A`. -/
theorem related_of_homotopicOver_of_finite [Finite G] [T2Space M] [CompactSpace M]
    [ContinuousConstSMul G M] (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    {Φ Ψ : C(M, sphere (0 : V) 1)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : EquivariantlyHomotopicOver hAi Φ Ψ) :
    Related ρ A Φ Ψ := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  obtain ⟨F, hF, h₀, h₁⟩ := h
  exact related_of_homotopy (continuous_prod_of_discrete_left.mpr fun g => (ρ g).continuous)
    (isEquiv_of_smul hρ hΦ) (isEquiv_of_smul hρ hΨ) hA hAi F (fun _ _ _ => by rw [hF, hρ]) h₀ h₁

end Preparations

/-! ### Corollary 3.7 -/

section SemiFree

variable {G : Type} [Group G] {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [MulAction G N] {A : Set M}
  (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)

section Finite

variable [Finite G] [ContinuousConstSMul G M] [ContinuousConstSMul G N]
  (hM : IsLocallyLinear G M) (hN : IsLocallyLinear G N)
  (hsf : ∀ x ∉ A, stabilizer G x = ⊥ ∨ stabilizer G x = ⊤)

include hA hM hN hsf

/-- **Corollary 3.7 (a)** (p. 51) in relative form. Let the finite group `G` act locally linearly on
the closed manifolds `M` and `N`, and let `A` be a closed invariant set in `M` such that the action
on `M \ A` is semi-free with a fixed point. Let `M` and `N` be connected oriented manifolds of the
same positive dimension, and let the fixed sets `M^G` and `N^G` be connected oriented manifolds of
the same positive dimension. There is an integer `α`, which does not depend on the maps, such that
`deg Φ - deg Ψ ≡ α (deg(Φ | M^G) - deg(Ψ | M^G))` modulo `|G|` for equivariant maps `Φ` and `Ψ` from
`M` to `N` which are equivariantly homotopic over `A`. If the action on `N` is semi-free, `α` is
prime to `|G|`. -/
theorem corollary_3_7_a_relative (hx : ∃ x ∉ A, stabilizer G x = ⊤)
    (r : DegreeRow M N (⊥ : Subgroup G)) (r' : DegreeRow M N (⊤ : Subgroup G)) :
    ∃ α : ℤ, (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hAi Ψ Φ →
        r.deg Φ hΦ - r.deg Ψ hΨ ≡ α * (r'.deg Φ hΦ - r'.deg Ψ hΨ) [ZMOD Nat.card G]) ∧
      ((∀ y : N, stabilizer G y = ⊥ ∨ stabilizer G y = ⊤) → IsCoprime α (Nat.card G : ℤ)) := by
  obtain ⟨⟨y, hy'⟩⟩ := r'.connectedSpace'.toNonempty
  obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hN.exists_linearTube_top (y := y) fun g =>
    hy' g (Subgroup.mem_top g)
  obtain ⟨x, hxA, hx⟩ := hx
  let _ := sphereAction τ.collapseRep
  let s := r.toFixedRow τ
  let s' := r'.toFixedRow τ
  have hd (z : M) (hz : z ∉ A) : DimLE τ.collapseRep z :=
    (hsf z hz).elim (dimLE_of_row s) (dimLE_of_row s')
  obtain ⟨X, hXx⟩ : ∃ X : NormalMap τ.collapseRep M (⊤ : Subgroup G), X.a = x := by
    obtain ⟨S, _, _, _, χ, hχ⟩ := hM x
    have h₁ : finrank ℝ χ.fix + 1 = finrank ℝ (fixedVec τ.collapseRep (stabilizer G x)) := by
      rw [← finrank_fix_add_one (hx.symm ▸ s') χ]
    obtain ⟨D⟩ := exists_normalModel_of_dimLE hM hA hd hxA χ hχ h₁
    rw [← hx]
    exact ⟨{ a := x, T := S, tube := χ, model := D }, rfl⟩
  refine ⟨s'.orbitCoeff X.model * s.orbitCoeff X.model, fun Φ Ψ hΦ hΨ h => ?_, fun hsf' => ?_⟩
  · have hs {Φ : C(M, N)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (g : G) (x : M) :
        τ.collapse.comp Φ (g • x) = g • τ.collapse.comp Φ x :=
      Subtype.ext (τ.isEquiv_collapse_comp hΦ g x)
    have key := degree_sub_modEq_mul_of_index_dvd hM (τ.isEquiv_collapse_comp hΨ)
      (τ.isEquiv_collapse_comp hΦ) hA hAi
      (related_of_homotopicOver_of_finite (ρ := τ.collapseRep) (fun _ _ => rfl) hA hAi (hs hΨ)
        (hs hΦ) (h.collapse τ)) hd
      (fun z hz hz' => by rw [(hsf z hz).resolve_right hz', Subgroup.index_bot]) X.model s s'
    rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ, r'.deg_toFixedRow τ hΦ,
      r'.deg_toFixedRow τ hΨ] at key
  · have h₁ : IsCoprime (s'.orbitCoeff X.model) (Nat.card G : ℤ) := by
      rw [s'.orbitCoeff_top]
      rcases s'.coeff_self X.model fun _ _ => Subgroup.mem_top _ with h | h
      · rw [h]
        exact isCoprime_one_left
      · rw [h]
        exact isCoprime_one_left.neg_left
    refine h₁.mul_left ?_
    rw [s.orbitCoeff_top]
    refine s.isCoprime_coeff_of_semifree X.model (fun t ht k hk => ?_) (fun v hv g hg => ?_) _
    · let _ : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
      obtain ⟨z, hz, h₂⟩ := exists_notMem_stabilizer_iff hA (hXx.symm ▸ hxA) (Set.toFinite _)
        (bot_le : (⊥ : Subgroup G) ≤ ⊤) (hXx.symm ▸ hx) X.tube (t := t) fun l hl => by
          have hl' : (l : G) = 1 := by
            change (1 : G) * l * 1⁻¹ = 1 at hl
            simpa using hl
          rw [show l = 1 from Subtype.ext hl', map_one]
          rfl
      have h₃ : (k : G) ∈ stabilizer G z := (h₂ k).mpr ⟨k.2, hk⟩
      rcases hsf z hz with h | h
      · rw [h, Subgroup.mem_bot] at h₃
        exact Subtype.ext h₃
      · exact (ht fun l _ => ((h₂ l).mp (h.symm ▸ Subgroup.mem_top _)).2).elim
    · have hτ : τ.IsTube := fun _ _ _ _ => Subgroup.mem_top _
      have h₂ (g : G) : τ.collapseRep g v = v ↔ g ∈ stabilizer G (τ.e v.snd) := by
        rw [hτ.mem_stabilizer_iff]
        refine ⟨fun h => ⟨Subgroup.mem_top g, congrArg (fun w : WithLp 2 (ℝ × T) => w.snd) h⟩, ?_⟩
        rintro ⟨_, h⟩
        exact WithLp.ofLp_injective 2 (Prod.ext rfl h)
      have h₃ := (h₂ g).mp hg
      rcases hsf' (τ.e v.snd) with h | h
      · rwa [h, Subgroup.mem_bot] at h₃
      · exact (hv fun l _ => (h₂ l).mpr (h.symm ▸ Subgroup.mem_top l)).elim

/-- **Corollary 3.7 (b)** (p. 51) in relative form. Let the finite group `G` act locally linearly on
the closed connected oriented manifolds `M` and `N` of the same positive dimension, and let `A` be a
closed invariant set in `M` such that the action on `M \ A` is semi-free. Let `N^G` be non-empty and
connected, and let `M^G ⊆ A` or `dim M^G < dim N^G`. Equivariant maps from `M` to `N` which are
equivariantly homotopic over `A` have the same degree modulo `|G|`. -/
theorem corollary_3_7_b_relative (r : DegreeRow M N (⊥ : Subgroup G))
    (hne : (fixedPoints G N).Nonempty)
    (hc : IsPreconnected (fixedSubMulAction (⊤ : Subgroup G) N : Set N))
    (hd : fixedPoints G M ⊆ A ∨ coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) <
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) N))
    (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : TargetHomotopicOver hAi Φ Ψ) :
    r.deg Φ hΦ ≡ r.deg Ψ hΨ [ZMOD Nat.card G] := by
  have := hM.metrizableSpace
  have := hN.metrizableSpace
  obtain ⟨y, hy⟩ := hne
  obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hN.exists_linearTube_top hy
  let _ := sphereAction τ.collapseRep
  let s := r.toFixedRow τ
  have hlt (z : M) (hzA : z ∉ A) (hz : stabilizer G z = ⊤) :
      coveringDim (fixedSubMulAction (stabilizer G z) M) <
        coveringDim (fixedSubMulAction (stabilizer G z) (sphere (0 : WithLp 2 (ℝ × T)) 1)) := by
    rw [hz, coveringDim_fixedSphere_collapseRep τ hN hc]
    exact hd.resolve_left fun h =>
      hzA (h fun g => (hz.symm ▸ Subgroup.mem_top g : g ∈ stabilizer G z))
  have hs {Φ : C(M, N)} (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x) (g : G) (x : M) :
      τ.collapse.comp Φ (g • x) = g • τ.collapse.comp Φ x :=
    Subtype.ext (τ.isEquiv_collapse_comp hΦ g x)
  have key := degree_modEq_of_index_dvd hM (τ.isEquiv_collapse_comp hΦ)
    (τ.isEquiv_collapse_comp hΨ) hA hAi
    (related_of_homotopicOver_of_finite (ρ := τ.collapseRep) (fun _ _ => rfl) hA hAi (hs hΦ)
      (hs hΨ) (h.collapse τ))
    (fun z hzA => (hsf z hzA).elim (dimLE_of_row s) fun hz =>
      dimLE_of_coveringDim_le (ρ := τ.collapseRep) (fun _ _ => rfl) (hlt z hzA hz).le)
    (fun z hz hz' => by rw [(hsf z hz).resolve_right hz', Subgroup.index_bot])
    (fun z hzA hz he => (hlt z hzA hz).ne
      (coveringDim_eq_of_dimEq (ρ := τ.collapseRep) (fun _ _ => rfl) (hlt z hzA hz).le he)) s
  rwa [r.deg_toFixedRow τ hΦ, r.deg_toFixedRow τ hΨ] at key

end Finite

variable [TopologicalSpace G] [CompactSpace G] [Infinite G] [ContinuousSMul G M]
  [ContinuousSMul G N]

include hA in
/-- **Corollary 3.7 (d)** (p. 52) in relative form. Let the infinite compact Lie group `G` act
locally smoothly on the closed connected oriented manifolds `M` and `N` of the same positive
dimension, semi-freely on `M`. Let `N^G` be non-empty, let the fixed sets in `N` of the isotropy
groups be connected, and let `A` be a closed invariant set in `M` with `M^G ⊆ A` or
`dim M^G < dim N^G`. Equivariant maps from `M` to `N` which are equivariantly homotopic over `A`
have the same degree. -/
theorem corollary_3_7_d_relative (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hN : IsLocallySmooth G N)
    (hsf : ∀ x : M, stabilizer G x = ⊥ ∨ stabilizer G x = ⊤)
    (r : DegreeRow M N (⊥ : Subgroup G)) (hne : (fixedPoints G N).Nonempty)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : fixedPoints G M ⊆ A ∨ coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) <
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) N))
    (Φ Ψ : C(M, N)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : TargetHomotopicOver hAi Φ Ψ) :
    r.deg Φ hΦ = r.deg Ψ hΨ := by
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
  refine corollary_3_6_vanishing_relative τ hG hN hc hM hA hAi hT.isTorus
    (hd.imp (fun h x hx => h fun g => (hfM x).mp hx g (Subgroup.mem_top g)) fun hd => ?_) r Φ Ψ hΦ
    hΨ h
  have h₁ : coveringDim (fixedSubMulAction T M) =
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) :=
    ((Homeomorph.refl M).subtype hfM).coveringDim_congr
  rw [h₁]
  refine hd.trans_le ?_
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

section Compact

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M) {A : Set M} {H K L : Subgroup G}
  (hH : IsClosed (H : Set G))
  (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) [Finite (relativeWeyl K H)]
  (hHK : H ≤ K) (hKL : K ≤ L)

include hG hM hH hf hHK hKL

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hρc : Continuous fun p : G × V => ρ p.1 p.2)

include hρ hρc

/-- **Corollary 3.8** (p. 52) in relative form, for a compact Lie group `G` and maps to the unit
sphere `S` of `V`. Let `A` be a closed invariant set in `M`. Let `H ≤ K ≤ L` be subgroups, where `H`
is closed and `W(K, H)` is finite, such that the orbit types of `K` and `L` belong to
`O_*(M \ A, S)`, and such that no orbit type in this set lies strictly between `(H)` and `(K)`. The
group `H` need not be normal in `K`. Let `M^L` be connected, let the degrees on `M^H` and `M^K` be
defined, and let the points of `M^H` have only finitely many isotropy groups. Let
`dim M^J ≤ dim S^J` for the isotropy groups `J ≥ H` of the points outside `A`. For all normal maps
for `K` and `L`

`α(L, H) ≡ α(L, K) α(K, H)` modulo `|W(K, H)|`,

if the orientations are such that `α(K, K) = 1`. For arbitrary orientations `α(K, K) = ± 1` is a
factor on the right side. -/
theorem corollary_3_8_relative (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : OrbitType.mk K ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap ρ M L) (Y : NormalMap ρ M K) (r : FixedRow ρ M H) (r' : FixedRow ρ M K) :
    alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD Nat.card (relativeWeyl K H)] := by
  have := hG.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  have hone {A B : Subgroup G} (h : A ≤ B) : ∀ h ∈ A, (1 : G)⁻¹ * h * 1 ∈ B :=
    fun g hg => by simpa using h hg
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨k, -, hk⟩ := exists_notMem_stabilizer_eq hAi hK
  have key := coeff_mul_coeff_modEq_of_isotropy_off hG hM hρc hA hf hH hHK hKL
    (Nat.card_pos (α := relativeWeyl K H)).ne' (exists_notMem_stabilizer_eq hAi hL) ⟨k, hk⟩ hc
    (isPreconnected_of_row r') (fun x hx h₁ h₂ => by
      by_cases he : coveringDim (fixedSubMulAction (stabilizer G x) M) =
          coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))
      · refine (eq_or_eq_of_not_between_compact hG hH (hcl x) h₁ h₂
          (hb (orbitTypeOf G x) ⟨?_, x, hx, rfl⟩)).imp_right Or.inl
        exact (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, he⟩
      · exact Or.inr (Or.inr (natCast_bound_of_lt hρ ((hd x hx h₁).lt_of_ne he)))) X.model Y.model
    r r' (hone le_rfl) (hone hKL) (hone hHK) (hone (hHK.trans hKL))
  rw [← alpha_eq, ← alpha_eq, ← alpha_eq, ← alpha_eq] at key
  have h := key.mul_left (alpha Y r')
  have hs : alpha Y r' * alpha Y r' = 1 := by
    rcases alpha_self Y r' with h | h <;> rw [h] <;> rfl
  rw [← mul_assoc, hs, one_mul, mul_comm (alpha Y r) (alpha X r')] at h
  exact h

/-- **Corollary 3.8** (p. 52) for a compact Lie group `G`, with the orbit types in `O_*(M, S)` only.
Let `H ≤ K ≤ L` be subgroups, where `H` is closed and `W(K, H)` is finite, such that the orbit types
of `K` and `L` belong to `O_*(M, S)`, and such that no orbit type in this set lies strictly between
`(H)` and `(K)`. In contrast to `corollary_3_8_compact` the group `H` need not be normal in `K`. Let
the other assumptions be as in `corollary_3_8_relative` for `A = ∅`. Then
`α(L, H) ≡ α(K, K) α(L, K) α(K, H)` modulo `|W(K, H)|` for all normal maps for `K` and `L`. -/
theorem corollary_3_8_compact_equalDimension
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap ρ M L) (Y : NormalMap ρ M K) (r : FixedRow ρ M H) (r' : FixedRow ρ M K) :
    alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD Nat.card (relativeWeyl K H)] := by
  have := continuousConstSMul_unitSphere hρ
  rw [← equalDimensionTypesOff_empty] at hK hL hb
  exact corollary_3_8_relative hG hM hH hf hHK hKL hρ hρc isClosed_empty (fun _ _ h => h.elim)
    (fun x _ => hd x) hK hL hc hb X Y r r'

end Sphere

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [MulAction G N]
  [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup G) y)
  (hN : IsLocallySmooth G N)
  (hcN : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))

include hN hcN

/-- **Corollary 3.8** (p. 52) in relative form for a compact Lie group and a target manifold `N` as
in `corollary_3_6_compact`: under the assumptions of `corollary_3_8_relative` the normal maps for
`M` and `N` satisfy `α(L, H) ≡ α(K, K) α(L, K) α(K, H)` modulo `|W(K, H)|`. -/
theorem corollary_3_8_relative_target (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    (hK : OrbitType.mk K ∈ equalDimensionTypesOff M N A (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypesOff M N A (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypesOff M N A (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K) (r : DegreeRow M N H)
    (r' : DegreeRow M N K) :
    alpha X (r.toFixedRow τ) ≡
      alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ))
        [ZMOD Nat.card (relativeWeyl K H)] := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  rw [equalDimensionTypesOff_target τ hG hN hcN] at hK hL hb
  exact corollary_3_8_relative (ρ := τ.collapseRep) hG hM hH hf hHK hKL (fun _ _ => rfl)
    (continuous_collapseRep τ) hA hAi (fun x hx hxH => (hd x hx hxH).trans
      (coveringDim_compactTarget τ hG hN hcN
        (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))).ge)
    hK hL hc hb X Y _ _

/-- **Corollary 3.8** (p. 52) for a compact Lie group and a target manifold `N` as in
`corollary_3_6_compact`, with the orbit types in `O_*(M, N)` only, see
`corollary_3_8_compact_equalDimension`. The group `H` need not be normal in `K`. -/
theorem corollary_3_8_compact_equalDimension_target
    (hd : ∀ x : M, H ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypes M N (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K) (r : DegreeRow M N H)
    (r' : DegreeRow M N K) :
    alpha X (r.toFixedRow τ) ≡
      alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ))
        [ZMOD Nat.card (relativeWeyl K H)] := by
  rw [← equalDimensionTypesOff_empty] at hK hL hb
  exact corollary_3_8_relative_target hG hM hH hf hHK hKL τ hN hcN isClosed_empty
    (fun _ _ h => h.elim) (fun x _ => hd x) hK hL hc hb X Y r r'

end Compact

section Finite

variable {G : Type} [Group G] [Finite G] {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M] (hM : IsLocallyLinear G M)
  {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L)

include hM hHK hKL

/-- **Corollary 3.8** (p. 52) for a finite group `G` and maps to the unit sphere `S` of `V`, with
the orbit types in `O_*(M, S)` only. Let `H ≤ K ≤ L` be subgroups such that the orbit types of `K`
and `L` belong to `O_*(M, S)`, and such that no orbit type in this set lies strictly between `(H)`
and `(K)`. In contrast to `corollary_3_8` the group `H` need not be normal in `K`. Let the other
assumptions be as in `corollary_3_8`. Then `α(L, H) ≡ α(K, K) α(L, K) α(K, H)` modulo `|W(K, H)|`
for all normal maps for `K` and `L`. -/
theorem corollary_3_8_equalDimension {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
    (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap ρ M L) (Y : NormalMap ρ M K) (r : FixedRow ρ M H) (r' : FixedRow ρ M K) :
    alpha X r ≡ alpha Y r' * (alpha X r' * alpha Y r) [ZMOD Nat.card (relativeWeyl K H)] := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  exact corollary_3_8_compact_equalDimension (isFiniteDimRealLieGroup_of_finite_discrete G)
    hM.isLocallySmooth (isClosed_discrete _) (Set.toFinite _) hHK hKL hρ
    (continuous_prod_of_discrete_left.mpr fun g => (ρ g).continuous) (fun x _ => hd x) hK hL hc hb
    X Y r r'

/-- **Corollary 3.8** (p. 52) for a finite group and a target manifold `N` as in `corollary_3_6`,
with the orbit types in `O_*(M, N)` only, see `corollary_3_8_equalDimension`. The group `H` need not
be normal in `K`. -/
theorem corollary_3_8_equalDimension_target {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [MulAction G N] [ContinuousConstSMul G N] {T : Type} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {y : N}
    (τ : LinearTube N T (⊤ : Subgroup G) y) (hN : IsLocallyLinear G N)
    (hcN : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    (hK : OrbitType.mk K ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypes M N (⊥ : Subgroup G))
    (hc : IsPreconnected (fixedSubMulAction L M : Set M))
    (hb : ∀ J ∈ equalDimensionTypes M N (⊥ : Subgroup G),
      ¬ (OrbitType.mk H < J ∧ J < OrbitType.mk K))
    (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K) (r : DegreeRow M N H)
    (r' : DegreeRow M N K) :
    alpha X (r.toFixedRow τ) ≡
      alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ))
        [ZMOD Nat.card (relativeWeyl K H)] := by
  let _ := sphereAction τ.collapseRep
  rw [equalDimensionTypes_target τ hN hcN] at hK hL hb
  exact corollary_3_8_equalDimension (ρ := τ.collapseRep) hM hHK hKL (fun _ _ => rfl)
    (fun x => (hd x).trans (coveringDim_target τ hN hcN _).ge) hK hL hc hb X Y _ _

end Finite

end Congruence

/-! ### Corollary 3.9 -/

/-- The condition of comparability of `ComparableIsotropyAbove` for the points outside the set `A`:
the isotropy group `J` of each point outside `A` with `T ≤ J ≤ L` contains `K` or is contained in
`K`, or `M^P` is connected with `dim N^P ≤ dim M^P` for the group `P` generated by `J` and `K`. -/
def ComparableIsotropyOff {G : Type*} [Group G] (M N : Type) [TopologicalSpace M]
    [TopologicalSpace N] [MulAction G M] [MulAction G N] (A : Set M) (T K L : Subgroup G) : Prop :=
  ∀ x ∉ A, T ≤ stabilizer G x → stabilizer G x ≤ L → K ≤ stabilizer G x ∨ stabilizer G x ≤ K ∨
    IsPreconnected (fixedSubMulAction (stabilizer G x ⊔ K) M : Set M) ∧
      coveringDim (fixedSubMulAction (stabilizer G x ⊔ K) N) ≤
        coveringDim (fixedSubMulAction (stabilizer G x ⊔ K) M)

section Equality

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG in
/-- The group which is generated by two closed subgroups `J` and `K` of a compact Lie group is
closed, if `J` and `K` are contained in a group in which `K` is normal. -/
theorem isClosed_sup_of_normal {J K L : Subgroup G} (hJ : IsClosed (J : Set G))
    (hK : IsClosed (K : Set G)) (hJL : J ≤ L) (hKL : K ≤ L) (hn : (K.subgroupOf L).Normal) :
    IsClosed ((J ⊔ K : Subgroup G) : Set G) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  rw [Subgroup.coe_mul_of_left_le_normalizer_right J K
    (hJL.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hKL).mp hn))]
  exact (hJ.isCompact.mul hK.isCompact).isClosed

variable {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hM : IsLocallySmooth G M)

include hG hρ hM

/-- The dimension in a linear chart, if `M^K` is connected with `dim S^K ≤ dim M^K`. -/
theorem finrank_le_finrank_fix_add_one {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedSubMulAction K M : Set M))
    (h : coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) ≤ coveringDim (fixedSubMulAction K M))
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {a : M}
    (τ : LinearTube M T K a) : finrank ℝ (fixedVec ρ K) ≤ finrank ℝ τ.fix + 1 := by
  rcases Nat.eq_zero_or_pos (finrank ℝ (fixedVec ρ K)) with h₀ | h₀
  · rw [h₀]
    exact Nat.zero_le _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
    rw [coveringDim_fixedSphere hρ hn, coveringDim_fixed_eq_finrank hG hM hK hc τ] at h
    rw [hn]
    exact Nat.succ_le_succ (by exact_mod_cast h)

/-- The dimensions in a linear chart for `L` at a point outside the closed set `A` for the isotropy
groups of the vectors of the chart, under the condition of comparability. -/
theorem finrank_of_comparableIsotropyOff {A : Set M} (hA : IsClosed A) {T K L : Subgroup G}
    (hf : (stabilizer G '' (fixedSubMulAction T M : Set M)).Finite)
    (hd : ∀ x ∉ A, T ≤ stabilizer G x → coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hTL : T ≤ L) (hKL : K ≤ L) (hKc : IsClosed (K : Set G)) (hn : (K.subgroupOf L).Normal)
    (hcmp : ComparableIsotropyOff M (sphere (0 : V) 1) A T K L) {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {a : M} (haA : a ∉ A)
    (ha : stabilizer G a = L) (τ : LinearTube M S L a)
    (hK : finrank ℝ (τ.restrict hKL).fix + 1 = finrank ℝ (fixedVec ρ K)) {t : S}
    (ht : t ∈ τ.fixAt T 1) {J : Subgroup G}
    (hJ : ∀ g, g ∈ J ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t) :
    finrank ℝ (τ.fixAt J 1) + 1 ≤ finrank ℝ (fixedVec ρ J) ∧ (¬ K ≤ J →
      finrank ℝ (fixedVec ρ (J ⊔ K)) ≤ finrank ℝ (τ.fixAt (J ⊔ K) 1) + 1) := by
  have := hG.isTopologicalGroup
  have := metrizableSpace_of_isLocallySmooth hG hM
  obtain ⟨x, hxA, hx⟩ := exists_notMem_stabilizer_iff hA haA hf hTL ha τ ht
  obtain rfl : stabilizer G x = J := Subgroup.ext fun g => (hx g).trans (hJ g).symm
  have hle : stabilizer G x ≤ L := fun g hg => ((hx g).mp hg).1
  have hTx : T ≤ stabilizer G x := fun g hg => (hx g).mpr ⟨hTL hg, ht ⟨g, hTL hg⟩ (by
    change (1 : G) * g * 1⁻¹ ∈ T
    simpa using hg)⟩
  refine ⟨(le_coveringDim_fixedSphere_iff hρ).mp
    ((finrank_fixAt_le_coveringDim τ hle).trans (hd x hxA hTx)), fun hKx => ?_⟩
  rcases hcmp x hxA hTx hle with h | h | ⟨hc, h⟩
  · exact (hKx h).elim
  · rw [sup_eq_right.mpr h, fixAt_one_eq_fix_restrict τ hKL]
    exact hK.ge
  · rw [fixAt_one_eq_fix_restrict τ (sup_le hle hKL)]
    exact finrank_le_finrank_fix_add_one hG hρ hM (isClosed_sup_of_normal hG
      (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)) hKc hle hKL hn)
      hc h _

/-- **Corollary 3.9** (p. 52) in relative form, for a compact Lie group `G`, for example a finite
group, and maps to the unit sphere `S` of `V`. Let `A` be a closed invariant set in `M`, and let the
points of `M` have only finitely many isotropy groups. Let `K ≤ L` be subgroups whose orbit types
belong to `O_*(M \ A, S)`, with connected fixed sets `M^K` and `M^L`, and let `K` be normal in `L`,
for example let `G` be abelian. Let `dim M^J ≤ dim S^J` for the isotropy groups `J` of the points
outside `A`, and let each of these groups in `L` be comparable with `K`, see
`ComparableIsotropyOff`. There are normal maps for `L` and for `K` such that

`α(L, H) = α(L, K) α(K, H)`

for all subgroups `H ≤ K` such that the degree on `M^H` is defined, if the orientations are such
that `α(K, K) = 1`. For arbitrary orientations `α(K, K) = ± 1` is a factor on the right side. -/
theorem corollary_3_9_relative (hρc : Continuous fun p : G × V => ρ p.1 p.2)
    (hf : (stabilizer G '' (fixedSubMulAction (⊥ : Subgroup G) M : Set M)).Finite) {A : Set M}
    (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {K L : Subgroup G} (hKL : K ≤ L) (hn : (K.subgroupOf L).Normal)
    (hK : OrbitType.mk K ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G))
    (hcK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hcL : IsPreconnected (fixedSubMulAction L M : Set M))
    (hcmp : ComparableIsotropyOff M (sphere (0 : V) 1) A ⊥ K L) :
    ∃ (X : NormalMap ρ M L) (Y : NormalMap ρ M K), ∀ H ≤ K, ∀ (r : FixedRow ρ M H)
      (r' : FixedRow ρ M K), alpha X r = alpha Y r' * (alpha X r' * alpha Y r) := by
  have := hG.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨a, haA, ha⟩ := exists_notMem_stabilizer_eq hAi hL
  obtain ⟨b, -, hb⟩ := exists_notMem_stabilizer_eq hAi hK
  have hKc : IsClosed (K : Set G) := hb ▸ hcl b
  have hLc : IsClosed (L : Set G) := ha ▸ hcl a
  have hone {A B : Subgroup G} (h : A ≤ B) : ∀ h ∈ A, (1 : G)⁻¹ * h * 1 ∈ B :=
    fun g hg => by simpa using h hg
  obtain ⟨T, _, _, _, ⟨τ⟩⟩ := exists_linearTube_of_mem hG hM hLc (x := a) fun k hk =>
    (ha.symm ▸ hk : k ∈ stabilizer G a)
  have hfr {P : Subgroup G} (hP : IsClosed (P : Set G)) (hPL : P ≤ L)
      (hc : IsPreconnected (fixedSubMulAction P M : Set M))
      (hPO : OrbitType.mk P ∈ equalDimensionTypesOff M (sphere (0 : V) 1) A (⊥ : Subgroup G)) :
      finrank ℝ (τ.restrict hPL).fix + 1 = finrank ℝ (fixedVec ρ P) := by
    have h := ((mem_equalDimensionTypes_iff M _).mp hPO.1).2.2
    refine le_antisymm ((le_coveringDim_fixedSphere_iff hρ).mp ?_)
      (finrank_le_finrank_fix_add_one hG hρ hM hP hc h.ge _)
    rw [← h, coveringDim_fixed_eq_finrank hG hM hP hc (τ.restrict hPL)]
  obtain ⟨D, D', hD⟩ := exists_normalModel_pair hG hρc hLc hKL hn τ (hfr hKc hKL hcK hK)
    (hfr hLc le_rfl hcL hL) fun t J hJ =>
      finrank_of_comparableIsotropyOff hG hρ hM hA hf (fun x hx _ => hd x hx) bot_le hKL hKc hn hcmp
        haA ha τ (hfr hKc hKL hcK hK) (fun l hl => by
          have hl' : (l : G) = 1 := by
            change (1 : G) * l * 1⁻¹ = 1 at hl
            simpa using hl
          rw [show l = 1 from Subtype.ext hl', map_one]
          rfl) hJ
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

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MulAction G (sphere (0 : V) 1)] hρ in
/-- **Corollary 3.9** (p. 52) in relative form for a target manifold `N` as in
`corollary_3_6_compact`: under the assumptions of `corollary_3_9_relative` there are normal maps for
`M` and `N` with `α(L, H) = α(K, K) α(L, K) α(K, H)` for all subgroups `H ≤ K` such that the degree
on `M^H` is defined. -/
theorem corollary_3_9_relative_target {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [MulAction G N] [ContinuousSMul G N] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {y : N} (τ : LinearTube N U (⊤ : Subgroup G) y)
    (hN : IsLocallySmooth G N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer G x) N : Set N))
    (hf : (stabilizer G '' (fixedSubMulAction (⊥ : Subgroup G) M : Set M)).Finite) {A : Set M}
    (hA : IsClosed A) (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) N))
    {K L : Subgroup G} (hKL : K ≤ L) (hn : (K.subgroupOf L).Normal)
    (hK : OrbitType.mk K ∈ equalDimensionTypesOff M N A (⊥ : Subgroup G))
    (hL : OrbitType.mk L ∈ equalDimensionTypesOff M N A (⊥ : Subgroup G))
    (hcK : IsPreconnected (fixedSubMulAction K M : Set M))
    (hcL : IsPreconnected (fixedSubMulAction L M : Set M))
    (hcmp : ComparableIsotropyOff M N A ⊥ K L) :
    ∃ (X : NormalMap τ.collapseRep M L) (Y : NormalMap τ.collapseRep M K), ∀ H ≤ K,
      ∀ (r : DegreeRow M N H) (r' : DegreeRow M N K), alpha X (r.toFixedRow τ) =
        alpha Y (r'.toFixedRow τ) * (alpha X (r'.toFixedRow τ) * alpha Y (r.toFixedRow τ)) := by
  let _ := sphereAction τ.collapseRep
  have := hG.isTopologicalGroup
  have hcl (x : M) : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨b, -, hb⟩ := exists_notMem_stabilizer_eq hAi hK
  rw [equalDimensionTypesOff_target τ hG hN hc] at hK hL
  obtain ⟨X, Y, h⟩ := corollary_3_9_relative (ρ := τ.collapseRep) hG (fun _ _ => rfl) hM
    (continuous_collapseRep τ) hf hA hAi
    (fun x hx => (hd x hx).trans (coveringDim_compactTarget τ hG hN hc (hcl x)).ge) hKL hn hK hL
    hcK hcL fun x hx hT hxL => by
      rw [coveringDim_compactTarget τ hG hN hc
        (isClosed_sup_of_normal hG (hcl x) (hb ▸ hcl b) hxL hKL hn)]
      exact hcmp x hx hT hxL
  exact ⟨X, Y, fun H hH r r' => h H hH _ _⟩

end Equality

/-! ### Corollary 3.10 -/

section Chain

/-- **Corollary 3.10** (p. 53) in relative form, for finite groups. Let the finite abelian group `A`
act locally linearly on the closed manifold `M` and orthogonally on the unit sphere `S` of `V`, let
`B` be a closed invariant set in `M`, and let `dim M^J ≤ dim S^J` for the isotropy groups `J` of the
points outside `B`. Let the orbit types in `O_*(M \ B, S)` be those of a chain of subgroups
`H 0 > H 1 > … > H n` such that all fixed sets `M^{H i}` and `S^{H i}` are connected oriented
manifolds of the same positive dimension, with orientations which are concordant with the action of
`A`. Let each isotropy group in `H 0` of a point outside `B` be comparable with the groups `H j`,
see `ComparableIsotropyOff`. There are integers `a 0, …, a (n - 1)`, which do not depend on the
maps, such that for any two equivariant maps `Φ` and `Ψ` from `M` to `S` which are equivariantly
homotopic over `B` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is congruent to `α(H l, H l) α(H l, H (l + 1))` modulo
`|H l / H (l + 1)|` for each normal map for `H l`, and `α(H l, H l) = ± 1`. -/
theorem corollary_3_10_relative {A : Type} [CommGroup A] [Finite A] {M V : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction A M] [ContinuousConstSMul A M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)]
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hM : IsLocallyLinear A M) {B : Set M} (hB : IsClosed B)
    (hBi : ∀ g : A, ∀ x ∈ B, g • x ∈ B)
    (hd : ∀ x ∉ B, coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypesOff M (sphere (0 : V) 1) B (⊥ : Subgroup A) =
      range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyOff M (sphere (0 : V) 1) B ⊥ (H j) (H 0))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), EquivariantlyHomotopicOver hBi Ψ Φ →
        ∃ b : Fin (n + 1) → ℤ, ∀ i,
          (r i).deg Φ (isEquiv_of_smul hρ hΦ) - (r i).deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap ρ M (H l.castSucc)),
        a l ≡ alpha X (r l.castSucc) * alpha X (r l.succ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : ContinuousSMul A M := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  have hA := isFiniteDimRealLieGroup_of_finite_discrete A
  have hMs : IsLocallySmooth A M := hM.isLocallySmooth
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  have hd' (x : M) (hx : x ∉ B) : DimLE ρ x := dimLE_of_coveringDim_le hρ (hd x hx)
  have hone {B C : Subgroup A} (h : B ≤ C) : ∀ h ∈ B, (1 : A)⁻¹ * h * 1 ∈ C :=
    fun g hg => by simpa using h hg
  have hst (j : Fin (n + 1)) : ∃ x ∉ B, stabilizer A x = H j :=
    exists_notMem_stabilizer_eq hBi (hO ▸ mem_range_self j)
  have hle (j : Fin (n + 1)) : H j ≤ H 0 := hH.antitone (Fin.zero_le j)
  have hpre (j : Fin (n + 1)) := isPreconnected_of_row (r j)
  -- the isotropy groups with equal dimensions
  have hdim (x : M) (hx : x ∉ B) (he : coveringDim (fixedSubMulAction (stabilizer A x) M) =
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1))) :
      ∃ j, stabilizer A x = H j := by
    have h₁ : orbitTypeOf A x ∈ equalDimensionTypesOff M (sphere (0 : V) 1) B (⊥ : Subgroup A) :=
      ⟨(mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, he⟩, x, hx, rfl⟩
    rw [hO] at h₁
    obtain ⟨j, hj⟩ := h₁
    exact ⟨j, (orbitType_mk_injective_of_commGroup hj).symm⟩
  -- the normal maps in one chart
  obtain ⟨x, hxB, hx⟩ := hst 0
  obtain ⟨T, _, _, _, τ, -⟩ : ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T)
      (_ : FiniteDimensional ℝ T) (τ : LinearTube M T (H 0) x), τ.IsTube := by
    rw [← hx]
    exact hM x
  have hfr (j : Fin (n + 1)) := finrank_fix_add_one (r j) (τ.restrict (hle j))
  obtain ⟨D, hD⟩ := τ.exists_normalModel_chain_of_vectors H hH.antitone hle (fun _ => inferInstance)
    hfr fun t J hJ => by
      have h (j : Fin (n + 1)) := finrank_of_comparableIsotropyOff hA hρ hMs hB (Set.toFinite _)
        (fun x hx _ => hd x hx) bot_le (hle j) (isClosed_discrete _) inferInstance (hcmp j) hxB hx
        τ (hfr j) (t := t) (fun l hl => by
          have hl' : (l : A) = 1 := by
            change (1 : A) * l * 1⁻¹ = 1 at hl
            simpa using hl
          rw [show l = 1 from Subtype.ext hl', map_one]
          rfl) hJ
      exact ⟨(h 0).1, fun j => (h j).2⟩
  let Y (j : Fin (n + 1)) : NormalMap ρ M (H j) :=
    { a := x, T := T, tube := τ.restrict (hle j), model := D j }
  let c (j i : Fin (n + 1)) : ℤ := alpha (Y j) (r i)
  have hsq (j : Fin (n + 1)) : c j j * c j j = 1 := by
    rcases alpha_self (Y j) (r j) with h | h <;> change alpha _ _ * alpha _ _ = 1 <;> rw [h] <;> rfl
  have hprod {j i : Fin (n + 1)} (hji : j ≤ i) := eq_mul_prod_of_chain c
    (fun j => alpha_self (Y j) (r j)) (fun j i hij => by
      have h₁ := hH.antitone hij
      have h₂ := hH.antitone (Fin.castSucc_lt_succ (i := j)).le
      change alpha (Y _) (r _) * alpha (Y _) (r _) = alpha (Y _) (r _) * alpha (Y _) (r _)
      rw [alpha_eq (Y j.succ) (r j.succ) (hone le_rfl),
        alpha_eq (Y j.castSucc) (r i) (hone (h₁.trans h₂)), alpha_eq (Y j.succ) (r i) (hone h₁),
        alpha_eq (Y j.castSucc) (r j.succ) (hone h₂)]
      exact hD j (r i) (r j.succ) (hone le_rfl) (hone h₂) (hone h₁) (hone (h₁.trans h₂))) hji
  refine ⟨fun l => c l.castSucc l.castSucc * c l.castSucc l.succ, fun Φ Ψ hΦ hΨ hrel => ?_,
    fun l X => ?_⟩
  · obtain ⟨b, hb⟩ := exists_degree_sub_eq_sum_types hM (isEquiv_of_smul hρ hΨ)
      (isEquiv_of_smul hρ hΦ) hB hBi (related_of_homotopicOver_of_finite hρ hB hBi hΨ hΦ hrel) hd'
      (fun j => (Y j).model) hpre fun x hx he => by
        obtain ⟨j, hj⟩ := hdim x hx (coveringDim_eq_of_dimEq hρ (hd x hx) he)
        exact ⟨j, congrArg OrbitType.mk hj⟩
    refine ⟨fun j => b j * c j j, fun i => (hb _ (r i)).trans ?_⟩
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hji
    · have h₁ : fixedCosetSum (Y j) (r i) = alpha (Y j) (r i) * (H j).index := by
        rw [fixedCosetSum_eq_of_range (Y j) (r i) (hr i)
          (range_normalizerCosetMap_of_normal (hH.antitone hji)), card_normalizerCosets,
          Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right]
      have h₂ : alpha (Y j) (r i) = _ := hprod hji
      change b j * fixedCosetSum (Y j) (r i) = _
      rw [h₁, h₂]
      ring
    · rw [(r i).orbitCoeff_eq_zero (Y j).model fun g hg => hji ?_, mul_zero]
      refine hH.le_iff_ge.mp fun h hh => ?_
      simpa using hg h hh
  · obtain ⟨z, hz, hz'⟩ := hst l.castSucc
    have hinf : H l.castSucc ⊓ Subgroup.normalizer (H l.succ : Set A) = H l.castSucc := by
      rw [Subgroup.normalizer_eq_top, inf_top_eq]
    have key := coeff_mul_coeff_modEq_of_isotropy_off hA hMs
      (continuous_prod_of_discrete_left.mpr fun g => (ρ g).continuous) hB (Set.toFinite _)
      (isClosed_discrete (H l.succ : Set A)) (hH.antitone (Fin.castSucc_lt_succ (i := l)).le)
      (le_refl (H l.castSucc)) Subgroup.index_ne_zero_of_finite ⟨z, hz, hz'⟩ ⟨z, hz'⟩ (hpre _)
      (hpre _) (fun x hx h₁ h₂ => ?_) X.model (Y l.castSucc).model (r l.succ) (r l.castSucc)
      (hone le_rfl) (hone le_rfl) (hone (hH.antitone (Fin.castSucc_lt_succ (i := l)).le))
      (hone (hH.antitone (Fin.castSucc_lt_succ (i := l)).le))
    · rw [← alpha_eq, ← alpha_eq, ← alpha_eq, ← alpha_eq, hinf] at key
      have h₃ := (key.mul_left (c l.castSucc l.castSucc * alpha X (r l.castSucc))).symm
      have hs : alpha X (r l.castSucc) * alpha X (r l.castSucc) = 1 := by
        rcases alpha_self X (r l.castSucc) with h | h <;> rw [h] <;> rfl
      convert h₃ using 1
      · change c l.castSucc l.castSucc * c l.castSucc l.succ = c l.castSucc l.castSucc * _ *
          (c l.castSucc l.succ * _)
        linear_combination -(c l.castSucc l.castSucc * c l.castSucc l.succ) * hs
      · change _ = c l.castSucc l.castSucc * _ * (c l.castSucc l.castSucc * _)
        linear_combination -(alpha X (r l.castSucc) * alpha X (r l.succ)) * hsq l.castSucc
    · by_cases he : coveringDim (fixedSubMulAction (stabilizer A x) M) =
          coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1))
      · obtain ⟨j, hj⟩ := hdim x hx he
        rw [hj] at h₁ h₂ ⊢
        have h₃ : j ≤ l.succ := hH.le_iff_ge.mp h₁
        have h₄ : l.castSucc ≤ j := hH.le_iff_ge.mp h₂
        rcases h₄.eq_or_lt with h | h
        · exact Or.inr (Or.inl (congrArg H h).symm)
        · exact Or.inl (congrArg H (le_antisymm h₃ (Fin.castSucc_lt_iff_succ_le.mp h)))
      · exact Or.inr (Or.inr (natCast_bound_of_lt hρ ((hd x hx).lt_of_ne he)))

/-! The action of the Weyl group `A / T` on `M^T` for a compact abelian group `A`. -/

section Weyl

variable {A : Type} [CommGroup A] {T : Subgroup A}

/-- The Weyl group of a subgroup of a commutative group is commutative. -/
@[reducible] def weylCommGroup (T : Subgroup A) : CommGroup (WeylGroup T) :=
  { (inferInstance : Group (WeylGroup T)) with
    mul_comm := fun x y => by
      obtain ⟨g, rfl⟩ := weylHom_surjective T x
      obtain ⟨h, rfl⟩ := weylHom_surjective T y
      rw [← map_mul, mul_comm, map_mul] }

variable {M V : Type} [TopologicalSpace M] [MulAction A M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)]
  (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

/-- The points of `M^T` which are fixed by the subgroup `L` of `A / T` are the points of `M` which
are fixed by the preimage of `L`. -/
theorem coveringDim_weylFix (L : Subgroup (WeylGroup T)) :
    coveringDim (fixedSubMulAction L (fixedSubMulAction T M)) =
      coveringDim (fixedSubMulAction (L.comap (weylHom T)) M) :=
  (weylFix M fun g => by rw [weylPreimage_eq_comap]).coveringDim_congr

include hρ in
/-- The orbit types in `O_*(M^T \ B, S^T)` for the action of `A / T`, for a subset `B` of `M`,
correspond to the orbit types in `O_*(M \ B, S, T)`. -/
theorem mem_equalDimensionTypesOff_weyl [TopologicalSpace A] [ContinuousSMul A M]
    [ContinuousConstSMul (WeylGroup T) (fixedSubMulAction T M)] {B : Set M}
    {L : Subgroup (WeylGroup T)} :
    letI := sphereAction (weylIsometry T ρ)
    OrbitType.mk L ∈ equalDimensionTypesOff (fixedSubMulAction T M)
        (sphere (0 : fixedVec ρ T) 1) (Subtype.val ⁻¹' B) (⊥ : Subgroup (WeylGroup T)) ↔
      OrbitType.mk (L.comap (weylHom T)) ∈
        equalDimensionTypesOff M (sphere (0 : V) 1) B T := by
  let _ := sphereAction (weylIsometry T ρ)
  let _ := weylCommGroup T
  have := continuousConstSMul_unitSphere hρ
  have := continuousConstSMul_unitSphere (ρ := weylIsometry T ρ) fun _ _ => rfl
  have hq := weylHom_surjective T
  have hTL : T ≤ L.comap (weylHom T) := fun g hg => Subgroup.mem_comap.mpr (by
    rw [(weylHom_eq_one_iff T).mpr hg]
    exact one_mem L)
  rw [equalDimensionTypesOff, equalDimensionTypesOff, mem_inter_iff, mem_inter_iff,
    mem_equalDimensionTypes_iff, mem_equalDimensionTypes_iff, coveringDim_weylFix,
    coveringDim_weylSphere hρ]
  constructor
  · rintro ⟨⟨-, -, h₂⟩, x, hx, h₃⟩
    obtain rfl : stabilizer (WeylGroup T) x = L := orbitType_mk_injective_of_commGroup h₃
    exact ⟨⟨orbitType_mk_mono hTL, ⟨x, (comap_weylHom_stabilizer x).symm⟩, h₂⟩, x, hx,
      congrArg OrbitType.mk (comap_weylHom_stabilizer x).symm⟩
  · rintro ⟨⟨-, -, h₂⟩, x, hx, h₃⟩
    have h₄ : stabilizer A x = L.comap (weylHom T) := orbitType_mk_injective_of_commGroup h₃
    let z : fixedSubMulAction T M := ⟨x, fun g hg => (h₄.symm ▸ hTL hg : g ∈ stabilizer A x)⟩
    have h₅ : stabilizer (WeylGroup T) z = L :=
      Subgroup.comap_injective hq ((comap_weylHom_stabilizer z).trans h₄)
    exact ⟨⟨orbitType_mk_mono bot_le, ⟨z, h₅⟩, h₂⟩, z, hx, congrArg OrbitType.mk h₅⟩

include hρ in
/-- The condition of comparability for the action of `A / T` on `M^T`. -/
theorem comparableIsotropyOff_weyl {B : Set M} {K L : Subgroup A} (hK : T ≤ K) (hL : T ≤ L)
    (h : ComparableIsotropyOff M (sphere (0 : V) 1) B T K L) :
    letI := sphereAction (weylIsometry T ρ)
    ComparableIsotropyOff (fixedSubMulAction T M) (sphere (0 : fixedVec ρ T) 1)
      (Subtype.val ⁻¹' B) ⊥ (K.map (weylHom T)) (L.map (weylHom T)) := by
  let _ := sphereAction (weylIsometry T ρ)
  intro x hx _ hxL
  have hq := weylHom_surjective T
  have hle {B C : Subgroup (WeylGroup T)} :
      B.comap (weylHom T) ≤ C.comap (weylHom T) ↔ B ≤ C :=
    Subgroup.comap_le_comap_of_surjective hq
  have hxL' := hle.mpr hxL
  rw [comap_weylHom_stabilizer, comap_map_weylHom T hL] at hxL'
  have hsup : (stabilizer (WeylGroup T) x ⊔ K.map (weylHom T)).comap (weylHom T) =
      stabilizer A (x : M) ⊔ K := by
    rw [← Subgroup.comap_sup_eq _ _ _ hq, comap_weylHom_stabilizer, comap_map_weylHom T hK]
  refine (h x hx (fun g hg => x.2 g hg) hxL').imp (fun h => ?_) (Or.imp (fun h => ?_) fun h => ?_)
  · rwa [← hle, comap_weylHom_stabilizer, comap_map_weylHom T hK]
  · rwa [← hle, comap_weylHom_stabilizer, comap_map_weylHom T hK]
  · rw [coveringDim_weylFix, coveringDim_weylSphere hρ, hsup]
    refine ⟨?_, h.2⟩
    have h₃ := isPreconnected_iff_preconnectedSpace.mp h.1
    let e := (weylFix M (L := stabilizer (WeylGroup T) x ⊔ K.map (weylHom T))
      (K := stabilizer A (x : M) ⊔ K) fun g => by rw [weylPreimage_eq_comap, hsup]).symm
    refine isPreconnected_iff_preconnectedSpace.mpr ⟨?_⟩
    rw [← e.surjective.range_eq]
    exact isPreconnected_range e.continuous

/-- The image of a chain of subgroups which contain `T` in the group `A / T`. -/
theorem strictAnti_map_weylHom {n : ℕ} {H : Fin (n + 1) → Subgroup A} (hH : StrictAnti H)
    (hT : ∀ j, T ≤ H j) : StrictAnti fun j => (H j).map (weylHom T) := fun i j hij =>
  lt_of_le_not_ge (Subgroup.map_mono (hH hij).le) fun h => (hH hij).not_ge (by
    rw [← comap_map_weylHom T (hT i), ← comap_map_weylHom T (hT j)]
    exact Subgroup.comap_mono h)

/-- The index of a subgroup which contains `T` is the index of its image in `A / T`. -/
theorem index_map_weylHom {K : Subgroup A} (h : T ≤ K) :
    (K.map (weylHom T)).index = K.index :=
  (Subgroup.index_comap_of_surjective _ (weylHom_surjective T)).symm.trans
    (congrArg Subgroup.index (comap_map_weylHom T h))

/-- The relative index of subgroups which contain `T` is that of their images in `A / T`. -/
theorem relIndex_map_weylHom {K L : Subgroup A} (h : T ≤ K) :
    (K.map (weylHom T)).relIndex (L.map (weylHom T)) = K.relIndex L :=
  (Subgroup.relIndex_comap (K.map (weylHom T)) (weylHom T) L).symm.trans
    (congrArg (Subgroup.relIndex · L) (comap_map_weylHom T h))

omit [MulAction A (sphere (0 : V) 1)] in
/-- **The coefficients for the action of the Weyl group.** For each normal map for a group `K ≥ T`
there is a normal map for the action of `A / T` on `M^T` with the same coefficients. -/
theorem exists_normalMap_weyl [T2Space M] [CompactSpace M] [ContinuousConstSMul A M]
    [FiniteDimensional ℝ V] [ContinuousConstSMul (WeylGroup T) (fixedSubMulAction T M)]
    [CompactSpace (fixedSubMulAction T M)] {K : Subgroup A} {L : Subgroup (WeylGroup T)}
    (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage T L) (X : NormalMap ρ M K) :
    ∃ X' : NormalMap (weylIsometry T ρ) (fixedSubMulAction T M) L,
      ∀ (J : Subgroup A) (L' : Subgroup (WeylGroup T)) (hJ : ∀ g, g ∈ J ↔ g ∈ weylPreimage T L')
        (r : FixedRow ρ M J), J ≤ K → L' ≤ L → alpha X' (weylRow r hJ) = alpha X r := by
  obtain ⟨a', χ, D', hD'⟩ := exists_restrict_model hK X.model
  refine ⟨{ a := a', T := X.tube.fixAt T 1, tube := χ, model := D' }, fun J L' hJ r hJK hL => ?_⟩
  have h₃ : ∀ γ ∈ L', (1 : WeylGroup T)⁻¹ * γ * 1 ∈ L := fun γ hγ => by simpa using hL hγ
  have h₄ : ∀ γ ∈ J, (1 : A)⁻¹ * γ * 1 ∈ K := fun γ hγ => by simpa using hJK hγ
  rw [alpha_eq _ _ h₃, alpha_eq X _ h₄]
  exact hD' _ _ hJ r _ h₃

end Weyl

section Compact

variable {A : Type} [CommGroup A] [TopologicalSpace A] [CompactSpace A] {M : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction A M] [ContinuousSMul A M]
  {T : Subgroup A} {B : Set M}

/-- **Corollary 3.10** (p. 53) in relative form, for compact abelian Lie groups. Let the compact
abelian Lie group `A` act locally smoothly on the closed manifold `M` and orthogonally on the unit
sphere `S` of `V`, let `T` be a closed subgroup with finite quotient, for example the maximal torus
of `A`, and let `B` be a closed invariant set in `M`. Let `dim M^J ≤ dim S^J` for the isotropy
groups `J ≥ T` of the points outside `B`. Let the orbit types in `O_*(M \ B, S, T)` be those of a
chain of subgroups `H 0 > H 1 > … > H n` such that all fixed sets `M^{H i}` and `S^{H i}` are
connected oriented manifolds of the same positive dimension, with orientations which are concordant
with the action of `A`. Let each isotropy group between `T` and `H 0` of a point outside `B` be
comparable with the groups `H j`, see `ComparableIsotropyOff`. There are integers
`a 0, …, a (n - 1)`, which do not depend on the maps, such that for any two equivariant maps `Φ` and
`Ψ` from `M` to `S` which are equivariantly homotopic over `B` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is congruent to `α(H l, H l) α(H l, H (l + 1))` modulo
`|H l / H (l + 1)|` for each normal map for `H l`, and `α(H l, H l) = ± 1`. -/
theorem corollary_3_10_relative_compact {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ : A →* (V ≃ₗᵢ[ℝ] V)} [MulAction A (sphere (0 : V) 1)]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (hρ : ∀ (g : A) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
    (hM : IsLocallySmooth A M) (hT : IsClosed (T : Set A)) [Finite (WeylGroup T)]
    (hB : IsClosed B) (hBi : ∀ g : A, ∀ x ∈ B, g • x ∈ B)
    (hd : ∀ x ∉ B, T ≤ stabilizer A x → coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) (sphere (0 : V) 1)))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypesOff M (sphere (0 : V) 1) B T = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyOff M (sphere (0 : V) 1) B T (H j) (H 0))
    (r : ∀ i, FixedRow ρ M (H i)) (hr : ∀ i, (r i).NormalizerConcordant) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), EquivariantlyHomotopicOver hBi Ψ Φ →
        ∃ b : Fin (n + 1) → ℤ, ∀ i,
          (r i).deg Φ (isEquiv_of_smul hρ hΦ) - (r i).deg Ψ (isEquiv_of_smul hρ hΨ) =
            ∑ j with j ≤ i, (∏ l : Fin n with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (H j).index) ∧
      ∀ (l : Fin n) (X : NormalMap ρ M (H l.castSucc)),
        a l ≡ alpha X (r l.castSucc) * alpha X (r l.succ)
          [ZMOD (H l.succ).relIndex (H l.castSucc)] := by
  have := hA.isTopologicalGroup
  have := continuousConstSMul_unitSphere hρ
  let _ := weylCommGroup T
  have hloc := isLocallyLinear_weyl hA hM hT
  have : CompactSpace (fixedSubMulAction T M) :=
    isCompact_iff_compactSpace.mp (isClosed_fixedSet T).isCompact
  let _ := sphereAction (weylIsometry T ρ)
  have hTH (j : Fin (n + 1)) : T ≤ H j := by
    have h₁ : OrbitType.mk (H j) ∈ equalDimensionTypesOff M (sphere (0 : V) 1) B T :=
      hO ▸ mem_range_self j
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.mp ((mem_equalDimensionTypes_iff M _).mp h₁.1).1
    exact fun t ht => hg ⟨t, ht, by simp⟩
  have hK (j : Fin (n + 1)) (g : A) : g ∈ H j ↔ g ∈ weylPreimage T ((H j).map (weylHom T)) := by
    rw [weylPreimage_eq_comap, comap_map_weylHom T (hTH j)]
  have hBi' (γ : WeylGroup T) (x : fixedSubMulAction T M)
      (hx : x ∈ (Subtype.val ⁻¹' B : Set (fixedSubMulAction T M))) :
      γ • x ∈ (Subtype.val ⁻¹' B : Set (fixedSubMulAction T M)) := by
    obtain ⟨g, rfl⟩ := weylHom_surjective T γ
    exact hBi g x hx
  have hOL : equalDimensionTypesOff (fixedSubMulAction T M) (sphere (0 : fixedVec ρ T) 1)
      (Subtype.val ⁻¹' B) (⊥ : Subgroup (WeylGroup T)) =
        range fun j => OrbitType.mk ((H j).map (weylHom T)) := by
    ext L
    obtain ⟨L, rfl⟩ : ∃ L', OrbitType.mk L' = L := ⟨L.out, OrbitType.mk_out L⟩
    rw [mem_equalDimensionTypesOff_weyl hρ, hO]
    refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ (Subgroup.comap_injective (weylHom_surjective T)
        ((comap_map_weylHom T (hTH j)).trans h₂))
    · have h₂ := orbitType_mk_injective_of_commGroup h
      exact congrArg _ ((comap_map_weylHom T (hTH j)).symm.trans (congrArg _ h₂))
  obtain ⟨a, h₁, h₂⟩ := corollary_3_10_relative (A := WeylGroup T) (M := fixedSubMulAction T M)
    (V := fixedVec ρ T) (ρ := weylIsometry T ρ) (fun _ _ => rfl) hloc
    (hB.preimage continuous_subtype_val) hBi' (fun x hx => by
      rw [coveringDim_weylFix, coveringDim_weylSphere hρ, comap_weylHom_stabilizer]
      exact hd x hx fun g hg => x.2 g hg) (fun j => (H j).map (weylHom T))
    (strictAnti_map_weylHom hH hTH) hOL
    (fun j => comparableIsotropyOff_weyl hρ (hTH j) (hTH 0) (hcmp j))
    (fun i => weylRow (r i) (hK i))
    fun i => weylRow_normalizerConcordant_of_commGroup (r i) (hr i) (hK i)
  refine ⟨a, fun Φ Ψ hΦ hΨ h => ?_, fun l X => ?_⟩
  · have hres {Φ : C(M, sphere (0 : V) 1)} (hΦ : IsEquiv ρ Φ) (γ : WeylGroup T)
        (x : fixedSubMulAction T M) : fixedMap T Φ hΦ (γ • x) = γ • fixedMap T Φ hΦ x :=
      Subtype.ext (isEquiv_fixedMap hΦ γ x)
    obtain ⟨F, hF, hF₀, hF₁⟩ := h
    have hFT (x : (Subtype.val ⁻¹' B : Set (fixedSubMulAction T M))) (s : unitInterval) :
        (F (⟨x.1.1, x.2⟩, s) : V) ∈ fixedVec ρ T := fun g hg => by
      rw [← hρ, ← hF]
      exact congrArg (fun z : B => (F (z, s) : V)) (Subtype.ext (x.1.2 g hg))
    obtain ⟨b, hb⟩ := h₁ (fixedMap T Φ (isEquiv_of_smul hρ hΦ))
      (fixedMap T Ψ (isEquiv_of_smul hρ hΨ)) (hres _) (hres _)
      ⟨⟨fun p => ⟨⟨F (⟨p.1.1.1, p.1.2⟩, p.2), hFT p.1 p.2⟩,
        mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere (F _))⟩, by fun_prop⟩,
        fun γ x s => by
          obtain ⟨g, rfl⟩ := weylHom_surjective T γ
          refine Subtype.ext (Subtype.ext ?_)
          exact (congrArg Subtype.val (hF g ⟨x.1.1, x.2⟩ s)).trans (hρ g _),
        fun x => Subtype.ext (Subtype.ext
          (congrArg (fun z : sphere (0 : V) 1 => (z : V)) (hF₀ ⟨x.1.1, x.2⟩))),
        fun x => Subtype.ext (Subtype.ext
          (congrArg (fun z : sphere (0 : V) 1 => (z : V)) (hF₁ ⟨x.1.1, x.2⟩)))⟩
    refine ⟨b, fun i => ?_⟩
    rw [← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΦ),
      ← weylRow_deg (r i) (hK i) (isEquiv_of_smul hρ hΨ)]
    refine (hb i).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [index_map_weylHom (hTH j)]
  · obtain ⟨X', hX'⟩ := exists_normalMap_weyl (hK l.castSucc) X
    have hm := hH.antitone (Fin.castSucc_lt_succ (i := l)).le
    have h₃ := h₂ l X'
    rw [hX' _ _ (hK l.castSucc) _ le_rfl le_rfl, hX' _ _ (hK l.succ) _ hm (Subgroup.map_mono hm),
      relIndex_map_weylHom (hTH l.succ)] at h₃
    exact h₃

/-- **Corollary 3.10** (p. 53) in relative form for compact abelian Lie groups, for example finite
abelian groups, and a target manifold `N` as in `corollary_3_6_compact`. Let the assumptions be as
in `corollary_3_10_relative_compact`, with `N` instead of the unit sphere `S`, with a linear chart
`U` at a fixed point of `A` in `N`, and with connected fixed sets in `N` of the isotropy groups.
There are integers `a 0, …, a (n - 1)`, which do not depend on the maps, such that for any two
equivariant maps `Φ` and `Ψ` from `M` to `N` which are equivariantly homotopic over the closed
invariant set `B` there are integers `b 0, …, b n` with

`deg(Φ | M^{H i}) - deg(Ψ | M^{H i}) = ∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

for all `i`. The number `a l` is congruent to `α(H l, H l) α(H l, H (l + 1))` modulo
`|H l / H (l + 1)|` for each normal map for `H l`, and `α(H l, H l) = ± 1`. -/
theorem corollary_3_10_relative_compact_target {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [MulAction A N] [ContinuousSMul A N] {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] {y : N}
    (τ : LinearTube N U (⊤ : Subgroup A) y) (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
    (hN : IsLocallySmooth A N)
    (hc : ∀ x : N, IsPreconnected (fixedSubMulAction (stabilizer A x) N : Set N))
    (hM : IsLocallySmooth A M) (hT : IsClosed (T : Set A)) [Finite (WeylGroup T)]
    (hB : IsClosed B) (hBi : ∀ g : A, ∀ x ∈ B, g • x ∈ B)
    (hd : ∀ x ∉ B, T ≤ stabilizer A x → coveringDim (fixedSubMulAction (stabilizer A x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer A x) N))
    {n : ℕ} (H : Fin (n + 1) → Subgroup A) (hH : StrictAnti H)
    (hO : equalDimensionTypesOff M N B T = range fun j => OrbitType.mk (H j))
    (hcmp : ∀ j, ComparableIsotropyOff M N B T (H j) (H 0))
    (r : ∀ i, DegreeRow M N (H i)) (hr : ∀ i, TargetConcordant (r i)) :
    ∃ a : Fin n → ℤ,
      (∀ (Φ Ψ : C(M, N)) (hΦ : ∀ (g : A) x, Φ (g • x) = g • Φ x)
        (hΨ : ∀ (g : A) x, Ψ (g • x) = g • Ψ x), TargetHomotopicOver hBi Ψ Φ →
        ∃ b : Fin (n + 1) → ℤ, ∀ i,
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
    obtain ⟨x, -, hx⟩ := exists_notMem_stabilizer_eq hBi (hO ▸ mem_range_self j :
      OrbitType.mk (H j) ∈ equalDimensionTypesOff M N B T)
    exact hx ▸ hcl x
  rw [equalDimensionTypesOff_target τ hA hN hc] at hO
  obtain ⟨a, h₁, h₂⟩ := corollary_3_10_relative_compact (ρ := τ.collapseRep) hA (fun _ _ => rfl) hM
    hT hB hBi
    (fun x hx hxT => (hd x hx hxT).trans (coveringDim_compactTarget τ hA hN hc (hcl x)).ge)
    H hH hO (fun j x hx hT hxL => by
      rw [coveringDim_compactTarget τ hA hN hc (isClosed_sup_of_commGroup hA (hcl x) (hHc j))]
      exact hcmp j x hx hT hxL) (fun i => (r i).toFixedRow τ)
    fun i => normalizerConcordant_toFixedRow τ (hr i)
  refine ⟨a, fun Φ Ψ hΦ hΨ h => ?_, h₂⟩
  obtain ⟨b, hb⟩ := h₁ (τ.collapse.comp Φ) (τ.collapse.comp Ψ)
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΦ g x))
    (fun g x => Subtype.ext (τ.isEquiv_collapse_comp hΨ g x)) (h.collapse τ)
  refine ⟨b, fun i => ?_⟩
  rw [← hb i, (r i).deg_toFixedRow τ hΦ, (r i).deg_toFixedRow τ hΨ]

end Compact

end Chain

end KushkuleyBalanov
