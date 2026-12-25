module

public import TopComb.Index.OrbitDegreeCompactCorollaries.FiniteIndexCongruence
public import TopComb.Index.OrbitDegreeCompactCorollaries.GenericVectors
public import TopComb.Index.OrbitDegree.CoefficientTransport

/-!
# Congruences for the coefficients of arbitrary normal models for compact Lie groups

Let a compact Lie group `G` act locally smoothly on the closed manifold `M`, let `H ⊆ K ⊆ L` be
subgroups such that `M^H` has only finitely many isotropy groups, for example let `H` be closed with
a finite Weyl group or let `G` be commutative, and let `K` be an isotropy group with connected fixed
set. If no isotropy group with equal dimensions lies strictly between `H` and `K`,
the coefficients of arbitrary normal models for `L` and for `K` satisfy the congruence of
Corollary 3.8 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(p. 52). For finite groups see `TopComb.OrbitDegree.coeff_mul_coeff_modEq_of_isotropy`.

* `TopComb.OrbitDegreeCompact.finrank_fixAt_le_coveringDim`: the dimension of the fixed vectors of a
  chart and of the fixed sets of the manifold;
* `TopComb.OrbitDegreeCompact.coeff_mul_coeff_modEq_of_isotropy_compact`: the congruence.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-- The vectors of a linear chart for `L` which are fixed by a subgroup `J` of `L`. -/
theorem fixAt_one_eq_fix_restrict {G M T : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] {J L : Subgroup G} {a : M}
    (τ : LinearTube M T L a) (hJL : J ≤ L) : τ.fixAt J 1 = (τ.restrict hJL).fix := by
  refine Submodule.ext fun t => ⟨fun h k _ => h (Subgroup.inclusion hJL k) (by
    change (1 : G) * k * 1⁻¹ ∈ J
    simp), fun h l hl => h ⟨l, ?_⟩ (Subgroup.mem_top _)⟩
  change (1 : G) * l * 1⁻¹ ∈ J at hl
  simpa using hl

/-- The dimension of the vectors of a linear chart for `L` which are fixed by a subgroup `J` of `L`
is at most the dimension of `M^J`. -/
theorem finrank_fixAt_le_coveringDim {G : Type*} [Group G] {M T : Type} [TopologicalSpace M]
    [MetrizableSpace M] [MulAction G M] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {J L : Subgroup G} {a : M} (τ : LinearTube M T L a) (hJL : J ≤ L) :
    ((finrank ℝ (τ.fixAt J 1) : ℕ) : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction J M) := by
  rw [fixAt_one_eq_fix_restrict τ hJL]
  exact (τ.restrict hJL).isLocallyEuclideanAt.le_coveringDim

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

include hG hM

/-- **Congruence of the products of the coefficients of arbitrary normal models** for a compact Lie
group. Let `H ⊆ K ⊆ L`, where there are only finitely many isotropy groups of points of `M^H`, and
where `K` is an isotropy group with connected fixed set, and let `D` and `D'` be normal models for
`L` and for `K`, in charts at arbitrary points. Let `Q` be a subgroup of `K` which contains `H` as a
normal subgroup of finite index. Suppose either that `Q = K` and that each isotropy group of `M`
between `H` and `K` is equal to `H` or to `K`, or has a fixed set of smaller dimension than in the
unit sphere of `V`, or that each isotropy group between `H` and `K` is equal to `H` or to `K`. Then
`α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|Q / H|`. -/
theorem coeff_mul_coeff_modEq_of_isotropy_compact {H K L Q : Subgroup G}
    (hf : (stabilizer G '' (fixedSubMulAction H M : Set M)).Finite) (hKL : K ≤ L)
    (hK' : ∃ x : M, stabilizer G x = K) (hKc : IsPreconnected (fixedSubMulAction K M : Set M))
    (hQK : Q ≤ K) (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (hHQ : H ≤ Q)
    (hi : H.relIndex Q ≠ 0)
    (hb : (Q = K ∧ ∀ x : M, H ≤ stabilizer G x → stabilizer G x ≤ K →
      stabilizer G x = H ∨ stabilizer G x = K ∨ ∀ n : ℕ,
        (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (stabilizer G x) M) →
          n + 1 < finrank ℝ (fixedVec ρ (stabilizer G x))) ∨
      ∀ x : M, H ≤ stabilizer G x → stabilizer G x ≤ K → stabilizer G x = H ∨ stabilizer G x = K)
    {T T' : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T'] {a b : M}
    {τ : LinearTube M T L a} {τ' : LinearTube M T' K b} (D : NormalModel τ ρ)
    (D' : NormalModel τ' ρ) (r : FixedRow ρ M H) (r' : FixedRow ρ M K)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) :
    r'.coeff D' hK * r.coeff D hg' ≡ r.coeff D' hg * r'.coeff D hL
      [ZMOD (H.relIndex Q : ℤ)] := by
  have := hG.isTopologicalGroup
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  have hHK := hHQ.trans hQK
  obtain ⟨y, hy⟩ := hK'
  have hKcl : IsClosed (K : Set G) := by
    rw [← hy]
    exact TauCeti.isClosed_stabilizer (x := y) (continuous_id.smul continuous_const)
  -- the quotient `Q / H`
  have : (H.subgroupOf Q).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hHQ).mpr hQ
  have : (H.subgroupOf Q).FiniteIndex := ⟨hi⟩
  obtain ⟨D₂, ε, hε, h₂⟩ := exists_normalModel_of_isConnected hKc
    (fun z hz => exists_linearTube_of_mem hG hM hKcl hz) D' (τ.restrict hKL)
  obtain ⟨u, hu⟩ := exists_chart_isotropy_eq hG hM hf hHK hKc hy τ hKL
  have key := coeff_mul_coeff_modEq_of_finiteIndex r hKL r' D D₂ hK hL hg hg' hQK hQ hHQ
    fun t ht htK J hHJ hJQ hJ => by
      obtain ⟨v, hv⟩ := exists_chart_isotropy_inter hf hHK hKL τ hu ht
      have h₃ : H ≤ stabilizer G (τ.e v) := fun h hh => (hv h).mpr
        ⟨hHK hh, hKL (hHK hh), ht _ (by
          change (1 : G) * h * 1⁻¹ ∈ H
          simpa using hh)⟩
      have h₄ : stabilizer G (τ.e v) ≤ K := fun g hg => ((hv g).mp hg).1
      have h₅ : stabilizer G (τ.e v) ≠ K := fun h => by
        obtain ⟨k, hk, hk'⟩ := htK
        obtain ⟨-, _, h₆⟩ := (hv k).mp (h.symm ▸ hk)
        exact hk' h₆
      have h₆ (h : stabilizer G (τ.e v) = H) : J = H := by
        refine le_antisymm (fun g hg => ?_) hHJ
        rw [← h, hv]
        exact ⟨hQK (hJQ hg), hKL (hQK (hJQ hg)), (hJ g (hJQ hg)).mp hg⟩
      rcases hb with ⟨rfl, hb⟩ | hb
      · rcases hb _ h₃ h₄ with h | h | h
        · exact Or.inl (h₆ h)
        · exact (h₅ h).elim
        · have h₇ : stabilizer G (τ.e v) = J := by
            ext g
            rw [hv]
            constructor
            · rintro ⟨hg, _, h₈⟩
              exact (hJ g hg).mpr h₈
            · exact fun hg => ⟨hJQ hg, hKL (hJQ hg), (hJ g (hJQ hg)).mp hg⟩
          rw [h₇] at h
          exact Or.inr (h _ (finrank_fixAt_le_coveringDim τ (hJQ.trans hKL)))
      · exact Or.inl (h₆ ((hb _ h₃ h₄).resolve_right h₅))
  rw [h₂, h₂] at key
  have hs : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  convert key.mul_left ε using 1
  · linear_combination -(r'.coeff D' hK * r.coeff D hg') * hs
  · linear_combination -(r.coeff D' hg * r'.coeff D hL) * hs

end TopComb.OrbitDegreeCompact
