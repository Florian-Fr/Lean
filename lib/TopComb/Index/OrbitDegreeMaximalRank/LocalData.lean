module

public import TopComb.Index.OrbitDegreeMaximalRank.RestrictedDegree

/-!
# The local data for the degrees on the fixed sets of maximal rank

Let a compact Lie group `G` act on `M` by a locally smooth action, and let `T` be a closed subgroup
with finite Weyl group, for example a maximal torus. This module provides the local data at the
points `a` of `M^T` for the degrees of admissible maps on all fixed sets `M^H` with `H ≥ T`: charts
in which the isotropy groups of the points of `M^T` are contained in the isotropy group `K` of `a`,
and the coefficients in terms of a normal model for `K` at an arbitrary point of `M^K`.

* `TopComb.OrbitDegreeMaximalRank.exists_isFixedTube`: the charts;
* `TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_lt`: the local data for unequal dimensions;
* `TopComb.OrbitDegreeMaximalRank.hasLocalChange_of_model`: the local data for a normal model.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction Filter

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact

/-! ### The charts -/

section Chart

/-- The restriction of a linear chart to a ball, with the ball identified with the space. -/
def shrinkTube {G : Type*} [Group G] {M S : Type*} [TopologicalSpace M] [MulAction G M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] {K : Subgroup G} {a : M}
    (τ : LinearTube M S K a) {δ : ℝ} (hδ : 0 < δ) : LinearTube M S K a where
  rep := τ.rep
  e := τ.e.comp (shrink S δ)
  isOpenEmbedding := τ.isOpenEmbedding.comp (isOpenEmbedding_shrink hδ)
  apply_zero := (congrArg τ.e shrink_zero).trans τ.apply_zero
  apply_smul k t := by
    have h : shrink S δ (τ.rep k t) = τ.rep k (shrink S δ t) := by
      rw [shrink_apply, shrink_apply, (τ.rep k).map_smul, LinearIsometryEquiv.norm_map]
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h, τ.apply_smul]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M S : Type} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  (hM : IsLocallySmooth G M) {T : Subgroup G} (hT : IsClosed (T : Set G))
  [Finite (NormalizerQuotient T)]

include hG hM hT

/-- Near a point `a` of `M^T` the isotropy groups of the points of `M^T` are contained in the
isotropy group of `a`. -/
theorem eventually_stabilizer_le (a : fixedSubMulAction T M) :
    ∀ᶠ x in 𝓝 (a : M), x ∈ fixedSubMulAction T M → stabilizer G x ≤ stabilizer G (a : M) := by
  have := hG.isTopologicalGroup
  let K := stabilizer G (a : M)
  have : IsClosed (K : Set G) :=
    TauCeti.isClosed_stabilizer (x := (a : M)) (continuous_id.smul continuous_const)
  let F := {q : G ⧸ K | ∀ h ∈ T, h • q = q}
  have hF : F.Finite := finite_fixedCosets hG hT this
  let q₀ : G ⧸ K := ((1 : G) : G ⧸ K)
  have hU : {u : G | (u : G ⧸ K) ∉ F \ {q₀}} ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨Y, hY⟩ := hM (a : M)
  obtain ⟨O, hO, hOU⟩ := hY.1.exists_nhds_conj_le hU
  filter_upwards [hO] with x hxO hx
  obtain ⟨u, hu, hle⟩ := hOU x hxO
  have h₁ : (u : G ⧸ K) = q₀ := by
    by_contra h
    refine hu ⟨fun h hh => ?_, h⟩
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
    exact hle ⟨h, hx h hh, by simp [mul_assoc]⟩
  have h₂ : u ∈ K := by simpa using QuotientGroup.eq.mp h₁.symm
  intro g hg
  have h₃ : u⁻¹ * g * u ∈ K := hle ⟨g, hg, by simp⟩
  have h₄ : u * (u⁻¹ * g * u) * u⁻¹ ∈ K := mul_mem (mul_mem h₂ h₃) (inv_mem h₂)
  have h₅ : u * (u⁻¹ * g * u) * u⁻¹ = g := by group
  rwa [h₅] at h₄

/-- Near a point `a` of `M^T`, only the elements of the isotropy group of `a` among those of the
normalizer of `T` take a point of `M^T` to a point of `M^T`. -/
theorem exists_nhds_normalizer_mem (a : fixedSubMulAction T M) :
    ∃ O ∈ 𝓝 (a : M), ∀ n ∈ Subgroup.normalizer (T : Set G), ∀ x ∈ O, ∀ y ∈ O,
      x ∈ fixedSubMulAction T M → y ∈ fixedSubMulAction T M → n • x = y →
        n ∈ stabilizer G (a : M) := by
  obtain ⟨S, _, _, _, χ, hχ⟩ := isLocallyLinear_weyl hG hM hT a
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp χ.isOpenEmbedding.isOpen_range
  refine ⟨O, hO.mem_nhds ?_, fun n hn x hx y hy hxT hyT h => ?_⟩
  · exact hOe.ge ⟨0, χ.apply_zero⟩
  · obtain ⟨t, ht⟩ : (⟨x, hxT⟩ : fixedSubMulAction T M) ∈ range χ.e := hOe.le hx
    obtain ⟨t', ht'⟩ : (⟨y, hyT⟩ : fixedSubMulAction T M) ∈ range χ.e := hOe.le hy
    have h₁ := hχ (((⟨n, hn⟩ : Subgroup.normalizer (T : Set G)) : NormalizerQuotient T)) t t' (by
      rw [ht, ht']
      exact Subtype.ext h)
    exact congrArg Subtype.val h₁

/-- **Charts with isotropy groups in that of the centre.** A linear chart for the isotropy group of
a point `a` of `M^T`, restricted to a small ball, satisfies `IsFixedTube`. -/
theorem exists_isFixedTube [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {a : fixedSubMulAction T M} (τ : LinearTube M S (stabilizer G (a : M)) (a : M)) :
    ∃ τ' : LinearTube M S (stabilizer G (a : M)) (a : M), IsFixedTube τ' := by
  obtain ⟨O, hO, hOn⟩ := exists_nhds_normalizer_mem hG hM hT a
  have h₀ : Tendsto τ.e (𝓝 0) (𝓝 (a : M)) := by
    have h := τ.e.continuous.tendsto 0
    rwa [τ.apply_zero] at h
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff_ball.mp
    (h₀.eventually ((eventually_stabilizer_le hG hM hT a).and hO))
  have h (t : S) := hδO (shrink S δ t) (mem_ball_zero_iff.mpr (norm_shrink_lt hδ t))
  exact ⟨shrinkTube τ hδ, fun n hn t t' ht ht' => hOn n hn _ (h t).2 _ (h t').2 ht ht',
    fun t ht => (h t).1 ht⟩

end Chart

/-! ### The local data -/

section Data

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The groups `H ≥ T` with the data for the degree on `M^H`. -/
abbrev RowsAbove (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (M : Type) [TopologicalSpace M] [T2Space M] [MulAction G M]
    (T : Subgroup G) :=
  {p : Σ H : Subgroup G, FixedRow ρ M H // T ≤ p.1}

/-- The degrees of an admissible map on the fixed sets of the groups `H ≥ T`. -/
def rowsDeg (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (T : Subgroup G) (p : RowsAbove ρ M T)
    (ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) : ℤ :=
  rowDeg p.1.2 p.2 ψ hψ

variable [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Subgroup G}

/-- A sign which is common to all coefficients is a factor of the sum over the fixed cosets. -/
theorem fixedCosetCoeff_eq_mul {H K : Subgroup G} (r : FixedRow ρ M H) {S S' : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [FiniteDimensional ℝ S'] {a b : M}
    {τ : LinearTube M S K a} {τ' : LinearTube M S' K b} {D : NormalModel τ ρ}
    {D' : NormalModel τ' ρ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K), r.coeff D' hg = ε * r.coeff D hg) :
    fixedCosetCoeff r D' = ε * fixedCosetCoeff r D := by
  rw [fixedCosetCoeff, fixedCosetCoeff, finsum_congr fun q => h _ q.2]
  rcases hε with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_mul, one_mul, finsum_neg_distrib]

variable (hf : (stabilizer G '' (fixedSubMulAction T M : Set M)).Finite)
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [i : FiniteDimensional ℝ S]
  {a : fixedSubMulAction T M}

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] i in
include hf in
/-- The points of the chart on the stratum of the centre. -/
theorem isotropyDepth_le_iff_mem {τ : LinearTube M S (stabilizer G (a : M)) (a : M)}
    [ContinuousConstSMul G M] (hτ : IsFixedTube τ) (t : τ.fixAt T 1) :
    isotropyDepth T a ≤ isotropyDepth T ((fixedTube τ).e t) ↔ t ∈ fixDirections τ := by
  rw [isotropyDepth_le_iff hf (hτ.le t ((mem_fixAt_one τ).mp t.2)), mem_fixDirections,
    mem_fix_iff_smul]
  exact Iff.rfl

omit [CompactSpace M] [FiniteDimensional ℝ V] in
include hf in
/-- **The local data for unequal dimensions.** -/
theorem hasLocalChange_of_lt {τ : LinearTube M S (stabilizer G (a : M)) (a : M)}
    (hτ : IsFixedTube τ)
    (h : finrank ℝ τ.fix + 1 < finrank ℝ (fixedVec ρ (stabilizer G (a : M)))) :
    HasLocalChange (weylIsometry T ρ) (isotropyVec ρ T) (isotropyDepth T) (rowsDeg ρ T) a 0 :=
  ⟨τ.fixAt T 1, inferInstance, inferInstance, inferInstance, fixedTube τ, fixDirections τ,
    hτ.isTube, hτ.directions, isotropyDepth_le_iff_mem hf hτ, Or.inl ⟨by
      rwa [finrank_isotropyVec, (fixEquiv τ).toLinearEquiv.finrank_eq], rfl⟩⟩

variable [TopologicalSpace G] [CompactSpace G]

/-- **The local data for a normal model.** Let `K` be the isotropy group of the point `a` of `M^T`,
and let a normal model `D` for `K` at some point of the connected set `M^K` be given. The numbers
`κ` are the sums of the coefficients of `D` over the points of `G / K` which are fixed by `H`. -/
theorem hasLocalChange_of_model [ContinuousSMul G M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hT : IsClosed (T : Set G)) [Finite (NormalizerQuotient T)]
    {K : Subgroup G} (haK : stabilizer G (a : M) = K)
    (hn : ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ K) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = g)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {a₀ : M} {τ₀ : LinearTube M S K a₀}
    (D₀ : NormalModel τ₀ ρ) :
    HasLocalChange (weylIsometry T ρ) (isotropyVec ρ T) (isotropyDepth T) (rowsDeg ρ T) a
      fun p => fixedCosetCoeff p.1.2 D₀ := by
  subst haK
  have := hG.isTopologicalGroup
  have hKc : IsClosed (stabilizer G (a : M) : Set G) :=
    TauCeti.isClosed_stabilizer (x := (a : M)) (continuous_id.smul continuous_const)
  obtain ⟨S', _, _, _, ⟨τ₁⟩⟩ := exists_linearTube_of_mem hG hM hKc (x := (a : M)) fun k hk => hk
  obtain ⟨τ, hτ⟩ := exists_isFixedTube hG hM hT τ₁
  obtain ⟨D, ε, hε, hD⟩ := exists_normalModel_of_isConnected hK
    (fun x hx => exists_linearTube_of_mem hG hM hKc hx) D₀ τ
  refine ⟨τ.fixAt T 1, inferInstance, inferInstance, inferInstance, fixedTube τ, fixDirections τ,
    hτ.isTube, hτ.directions, isotropyDepth_le_iff_mem (finite_isotropy_fixed hG hM hT) hτ,
    Or.inr ⟨fixedModel hτ D, fun b hb => ?_⟩⟩
  obtain ⟨c, hc⟩ := exists_rowDeg_sub_eq_mul hτ D (finite_fixedCosets hG hT hKc) hn b hb
  refine ⟨c * ε, fun ψ ψ' hψ hψ' h p => (hc ψ ψ' hψ hψ' h p.1.1 p.2 p.1.2).trans ?_⟩
  rw [fixedCosetCoeff_eq_mul p.1.2 hε fun g hg => hD p.1.1 g p.1.2 hg, mul_assoc]

end Data

end TopComb.OrbitDegreeMaximalRank
