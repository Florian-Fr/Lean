module

public import TopComb.TransformationGroups.LieRank
public import TopComb.TransformationGroups.ReductionPrincipal
public import TopComb.TransformationGroups.LinearOrbitSpace
public import TopComb.TransformationGroups.FreeActionBundle
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite

/-!
# Fixed points of a maximal torus near a point

Local facts behind Theorem IV.5.3 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972, p. 194): the dimension of the fixed set of a maximal torus near a
point `x`, read off from a linear slice at `x`. The group `G` is a compact Lie group
(`TopologicalGroup.IsFiniteDimRealLieGroup G`) acting on `X`; dimensions are covering dimensions
and `lieRank` is the rank.

* `coveringDim_quotient_add_le_of_isSlice`: if `S ≅ ℝᵐ` is a slice at `x` and `X` is locally
  Euclidean of dimension `n` at `x`, then `dim G/G_x + m ≤ n`;
* `IsSlice.exists_isOpen_inter_fixedPoints_subset`: if a maximal torus `T` of `G` fixes `x`, the
  fixed points of `T` near `x` lie in the slice `S` (the fixed points of `T` on `G(x)` are the
  finitely many points of `N(T)(x)`);
* `coveringDim_inter_fixedPoints_le`: in a linear slice `S ≅ ℝᵐ` on which `G_x` acts by `ρ`,
  `dim (S ∩ X^T) ≤ dim (ℝᵐ)^{ρ(T)}`;
* `add_le_of_isLinearSlice`: the reduction of the inequality of Theorem IV.5.3 to the
  representation of `G_x` on a linear slice, via the principal isotropy groups of the slice
  (Theorem IV.3.2) and `dim G/H = dim G/G_x + dim G_x/H`;
* `finrank_orthogonalFixed_pos`: for a linear action on `ℝᵐ` and a slice at a point `x ≠ 0`, the
  representation of `G_x` on the slice has nonzero fixed vectors (the radial direction);
* `finrank_orthogonalFixed_comp_subtype`, `isPrincipalIsotropy_orthogonalFixedComplRep_iff`:
  splitting off the fixed vectors of a representation does not change the isotropy groups.
-/

@[expose] public section

open Set MulAction Topology TopologicalSpace TauCeti.Lie Module Pointwise

open scoped Manifold ContDiff

namespace TopComb

section SliceDimension

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **The dimension of a slice.** Let `S ≅ ℝᵐ` be a slice at `x` in a metrizable `G`-space `X`
which is locally Euclidean of dimension `n` at `x`. Then `dim G/G_x + m ≤ n`: a local section
`σ` of `G → G/G_x` gives an injective map `(u, s) ↦ σ(u) s` from an open set of
`G/G_x × S` to `X`. -/
theorem coveringDim_quotient_add_le_of_isSlice [MetrizableSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X} {S : Set X} (hS : IsSlice G x S)
    {m : ℕ} (e : S ≃ₜ EuclideanSpace ℝ (Fin m)) {n : ℕ} (hx : IsLocallyEuclideanAt x n) :
    coveringDim (G ⧸ stabilizer G x) + m ≤ n := by
  have := hG.isTopologicalGroup
  set K := stabilizer G x
  have hKc : IsClosed (K : Set G) := isClosed_stabilizer_of_continuousSMul x
  obtain ⟨c, hcK, hc⟩ := exists_coveringDim_quotient_eq hG hKc
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨U, hU, h1U, σ, hσ, hσq⟩ :=
    exists_localSection_of_lieGroup (𝓡 d) K hKc ((1 : G) : G ⧸ K)
  obtain ⟨φq, hφq, ⟨a₀, ha₀⟩, hφqU⟩ := (hc ((1 : G) : G ⧸ K)).exists_subset (hU.mem_nhds h1U)
  obtain ⟨φ, hφ, hx_mem⟩ := hx
  let u : EuclideanSpace ℝ (Fin c) → U := fun a => ⟨φq a, hφqU ⟨a, rfl⟩⟩
  have hu : Continuous u := hφq.continuous.subtype_mk _
  let F : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m) → X :=
    fun p => σ (u p.1) • (e.symm p.2 : X)
  have hF : Continuous F := (hσ.comp (hu.comp continuous_fst)).smul
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd))
  have hFi : Function.Injective F := by
    rintro ⟨a, v⟩ ⟨a', v'⟩ h
    change σ (u a) • (e.symm v : X) = σ (u a') • (e.symm v' : X) at h
    have h' : ((σ (u a'))⁻¹ * σ (u a)) • (e.symm v : X) = e.symm v' := by
      rw [mul_smul, h, inv_smul_smul]
    have hk := hS.mem_stabilizer (e.symm v).2 (h' ▸ (e.symm v').2)
    have hq : ((σ (u a) : G) : G ⧸ K) = ((σ (u a') : G) : G ⧸ K) := by
      rw [QuotientGroup.eq]
      have := K.inv_mem hk
      rwa [mul_inv_rev, inv_inv] at this
    rw [hσq, hσq] at hq
    have ha : a = a' := hφq.injective hq
    subst ha
    have hv : e.symm v = e.symm v' := Subtype.ext (smul_left_cancel _ h)
    exact Prod.ext rfl (e.symm.injective hv)
  set z₀ : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin m) := (a₀, e ⟨x, hS.mem⟩)
  have hFz : F z₀ ∈ range φ := by
    have hσ1 : σ (u a₀) ∈ K := by
      have := hσq (u a₀)
      rw [show ((u a₀ : U) : G ⧸ K) = ((1 : G) : G ⧸ K) from ha₀] at this
      simpa using QuotientGroup.eq.1 this
    change σ (u a₀) • ((e.symm (e ⟨x, hS.mem⟩) : S) : X) ∈ range φ
    rw [e.symm_apply_apply]
    rw [show σ (u a₀) • x = x from hσ1]
    exact hx_mem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hφ.isOpen_range.preimage hF) z₀ hFz
  have hloc : IsLocallyEuclideanAt z₀ (c + m) := by
    have := isLocallyEuclideanAt_finiteDimensional z₀
    rwa [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
  have h1 := le_coveringDim_of_injOn (isCompact_closedBall z₀ (r / 2)) Metric.isOpen_ball
    Metric.ball_subset_closedBall hF hFi.injOn (Metric.mem_ball_self (half_pos hr)) hloc
    (T := range φ) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hball (Metric.ball_subset_ball (half_le_self hr.le) hp))
  rw [coveringDim_range_of_isOpenEmbedding hφ] at h1
  rw [hcK]
  exact_mod_cast h1

end SliceDimension

section FixedPoints

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

omit [TopologicalSpace X] [ContinuousSMul G X] in
/-- If a maximal torus `T` fixes `x`, the orbit `N(T)(x)` of its normalizer is finite: `T` has
finite index in `N(T)`. -/
theorem finite_range_normalizer_smul (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {T : Subgroup G} (hT : IsMaximalTorus T) {x : X} (hx : ∀ t ∈ T, t • x = x) :
    (range fun n : Subgroup.normalizer (T : Set G) => (n : G) • x).Finite := by
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have := hT.finite_normalizerQuotient (𝓡 d)
  refine (finite_range fun q : T.normalizerQuotient =>
    ((q.out : Subgroup.normalizer (T : Set G)) : G) • x).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨(n : T.normalizerQuotient), ?_⟩
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (T.subgroupOf (Subgroup.normalizer (T : Set G))) n
  change ((((n : T.normalizerQuotient)).out : Subgroup.normalizer (T : Set G)) : G) • x = _
  rw [ht, Subgroup.coe_mul, mul_smul]
  change (n : G) • (((t : Subgroup.normalizer (T : Set G)) : G) • x) = (n : G) • x
  rw [hx ((t : Subgroup.normalizer (T : Set G)) : G) t.2]

/-- **Fixed points of a maximal torus near a point lie in the slice.** Let `S` be a slice at `x`
and let the maximal torus `T` of `G` fix `x`. Then some neighborhood `U` of `x` has
`U ∩ X^T ⊆ S`. Indeed, the retraction `f : G(S) → G(x)` maps `X^T` into `G(x)^T = N(T)(x)`,
a finite set (Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem IV.5.3,
p. 194). -/
theorem IsSlice.exists_isOpen_inter_fixedPoints_subset [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X} {S : Set X} (hS : IsSlice G x S)
    {T : Subgroup G} (hT : IsMaximalTorus T) (hTx : T ≤ stabilizer G x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ fixedPoints T X ⊆ S := by
  have := hG.isTopologicalGroup
  have hTx' : IsMaximalTorusOf (stabilizer G x) T :=
    (isMaximalTorusOf_of_isMaximalTorus hG (isClosed_stabilizer_of_continuousSMul x) hT hTx).1
  set F := (range fun n : Subgroup.normalizer (T : Set G) => (n : G) • x) \ {x}
  have hFc : IsClosed F :=
    ((finite_range_normalizer_smul hG hT fun t ht => hTx ht).subset sdiff_subset).isClosed
  obtain ⟨f, hfeq, hforb, hfS⟩ := hS.exists_retraction
  have hsat : IsOpen (saturation G S : Set X) := by
    rw [coe_saturation]
    exact ((isSlice_iff hS.mem).1 hS).2.1
  have hxs : x ∈ saturation G S := subset_saturation S hS.mem
  refine ⟨Subtype.val '' ((fun y => ((f y : orbit G x) : X)) ⁻¹' Fᶜ),
    hsat.isOpenMap_subtype_val _ (hFc.isOpen_compl.preimage
      (continuous_subtype_val.comp f.continuous)), ⟨⟨x, hxs⟩, ?_, rfl⟩, ?_⟩
  · change ((f ⟨x, hxs⟩ : orbit G x) : X) ∈ Fᶜ
    rw [hforb ⟨x, hxs⟩ (mem_orbit_self x)]
    exact fun h => h.2 rfl
  · rintro _ ⟨⟨y, hy, rfl⟩, hyT⟩
    have hfix : ∀ t ∈ T, t • ((f y : orbit G x) : X) = f y := fun t ht => by
      have h1 := hfeq t y
      have h2 : t • y = y := Subtype.ext (hyT ⟨t, ht⟩)
      rw [h2] at h1
      exact (congrArg Subtype.val h1).symm
    obtain ⟨g, hg⟩ := (f y).2
    change g • x = f y at hg
    obtain ⟨n, hn, hnx⟩ := exists_normalizer_smul_eq hG hTx' (g := g) fun t ht => by
      rw [hg]
      exact hfix t ht
    have hfx : ((f y : orbit G x) : X) = x := by
      by_contra hne
      exact hy ⟨⟨⟨n, hn⟩, hnx.trans hg⟩, hne⟩
    exact (hfS y).1 (Subtype.ext hfx)

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] in
/-- **Fixed points of a torus in a linear slice.** In a linear slice `S ≅ ℝᵐ` at `x` on which
`G_x` acts by `ρ`, the fixed points in `S` of a subgroup `T ≤ G_x` have dimension at most
`dim (ℝᵐ)^{ρ(T)}`. -/
theorem coveringDim_inter_fixedPoints_le {x : X} {S : Set X} {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X))
    (T : Subgroup (stabilizer G x)) :
    coveringDim ↥(S ∩ fixedPoints (T.map (stabilizer G x).subtype) X) ≤
      finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) := by
  set V := orthogonalFixed (ρ.comp T.subtype)
  let j : ↥(S ∩ fixedPoints (T.map (stabilizer G x).subtype) X) → V := fun y =>
    ⟨e ⟨y, y.2.1⟩, mem_orthogonalFixed.2 fun h =>
      (orthogonalOp_apply_eq_iff he (T.subtype h) ⟨y, y.2.1⟩).2 (y.2.2 ⟨_, ⟨h, h.2, rfl⟩⟩)⟩
  have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
    (e.isEmbedding.comp (IsEmbedding.inclusion inter_subset_left))
  have : Nonempty V := ⟨0⟩
  refine hj.coveringDim_le.trans (le_of_eq ?_)
  exact coveringDim_eq_of_forall_isLocallyEuclideanAt isLocallyEuclideanAt_finiteDimensional

end FixedPoints

/-- **Lower bound for a linear subspace near a point.** If `U` is an open set of a
finite-dimensional real normed space `E` meeting the subspace `V`, then `dim V ≤ dim (U ∩ V)`. -/
theorem natCast_finrank_le_coveringDim_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {U : Set E} (hU : IsOpen U) {x : E} (hxU : x ∈ U)
    (hxV : x ∈ V) : (finrank ℝ V : WithBot ℕ∞) ≤ coveringDim ↥(U ∩ (V : Set E)) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (hU.preimage continuous_subtype_val) (⟨x, hxV⟩ : V) hxU
  exact le_coveringDim_of_injOn (isCompact_closedBall _ (r / 2)) Metric.isOpen_ball
    Metric.ball_subset_closedBall continuous_subtype_val Subtype.val_injective.injOn
    (Metric.mem_ball_self (half_pos hr)) (isLocallyEuclideanAt_finiteDimensional _) (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hball (Metric.ball_subset_ball (half_le_self hr.le) hv), v.2⟩)

section Reduction

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Reduction to a linear slice** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem IV.5.3, p. 194). Let a compact Lie group `G` act locally smoothly on a metrizable
space `X` with `X/G` connected and principal isotropy group `H`, `d = dim G/H`. Let `X` be locally
Euclidean of dimension `n` at `x`, and let `S ≅ ℝᵐ` be a linear slice at `x` with representation
`ρ` of `G_x`. If `k + d' + r ≤ m + rank H'` for every principal isotropy group `H'` of `G_x` on
`ℝᵐ` with `d' = dim G_x/H'`, then `k + d + r ≤ n + rank H`. -/
theorem add_le_of_isLinearSlice [MetrizableSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) {x : X} {n : ℕ} (hxn : IsLocallyEuclideanAt x n)
    {S : Set X} (hS : IsSlice G x S) {m : ℕ}
    {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ} (hρ : Continuous ρ)
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X)) {k r : ℕ}
    (hP : letI := orthogonalMulAction ρ
      ∀ H' : Subgroup (stabilizer G x),
        IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H' →
        ∀ d' : ℕ, coveringDim (stabilizer G x ⧸ H') = d' → k + d' + r ≤ m + lieRank H') :
    k + d + r ≤ n + lieRank H := by
  let _ := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have hKc : IsClosed (stabilizer G x : Set G) := isClosed_stabilizer_of_continuousSMul x
  have : CompactSpace (stabilizer G x) := compactSpace_stabilizer x
  have hK := isFiniteDimRealLieGroup_stabilizer hG x
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨H', hH', -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  have hH'' := isPrincipalIsotropy_map_subtype_of_isLinearSlice ρ e hG hX hS hρ he H' hH'
  have hmk := hH.mk_eq hH''
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hmk
  have hrank : lieRank H = lieRank H' := by
    rw [← lieRank_map_conj hG H a, ha, lieRank_map_subtype]
  have hsum := coveringDim_quotient_eq_add hG hH''.isClosed hKc (Subgroup.map_subtype_le H')
  rw [subgroupOf_map_subtype_self, ← coveringDim_quotient_eq_of_mk_eq hmk, hd] at hsum
  obtain ⟨c, hc, -⟩ := exists_coveringDim_quotient_eq hG hKc
  obtain ⟨d', hd', -⟩ := exists_coveringDim_quotient_eq hK hH'.isClosed
  have h1 := hP H' hH' d' hd'
  have h2 := coveringDim_quotient_add_le_of_isSlice hG hS e hxn
  rw [hc] at h2
  have h2' : c + m ≤ n := by exact_mod_cast h2
  rw [hc, hd'] at hsum
  have h3 : d = c + d' := by exact_mod_cast hsum
  omega

end Reduction

section Linear

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **The radial direction of a slice.** For an orthogonal action of a compact group `K` on
`ℝᵐ`, a slice `S ≅ ℝᵐ'` at a point `x ≠ 0` with representation `ρ'` of `K_x` has a nonzero
vector fixed by `ρ'`. Otherwise every point `c x` near `x` lies in `K(x)`, since
`K_{c x} = K_x` and the points of `S` with isotropy group `K_x` are fixed by `ρ'`; but `K(x)`
lies in the sphere of radius `‖x‖`. -/
theorem finrank_orthogonalFixed_pos (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    ∀ (x : EuclideanSpace ℝ (Fin m)), x ≠ 0 → ∀ (S : Set (EuclideanSpace ℝ (Fin m)))
      (hS : IsSlice K x S) (m' : ℕ) (ρ' : stabilizer K x →* Matrix.orthogonalGroup (Fin m') ℝ)
      (e : S ≃ₜ EuclideanSpace ℝ (Fin m')),
      (∀ (h : stabilizer K x) (v : EuclideanSpace ℝ (Fin m')),
        ((e.symm (orthogonalOp ρ' h v) : S) : EuclideanSpace ℝ (Fin m)) =
          (h : K) • (e.symm v : EuclideanSpace ℝ (Fin m))) →
      e ⟨x, hS.mem⟩ = 0 → 0 < finrank ℝ (orthogonalFixed ρ') := by
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  intro x hx0 S hS m' ρ' e he hex
  by_contra hfin
  have hbot : orthogonalFixed ρ' = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hsat : IsOpen ((univ : Set K) • S) := ((isSlice_iff hS.mem).1 hS).2.1
  have hcont : Continuous fun c : ℝ => c • x := continuous_id.smul continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hsat.preimage hcont) 1
    (by simpa using subset_saturation S hS.mem)
  set c : ℝ := 1 + δ / 2 with hcdef
  have hc0 : 0 < c := by positivity
  have hc : c • x ∈ (univ : Set K) • S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, hcdef, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith)
  obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hc
  set s := g⁻¹ • (c • x)
  have hstab : stabilizer K (c • x) = stabilizer K x := by
    ext k
    simp only [mem_stabilizer_iff, orthogonalMulAction_smul, map_smul]
    exact ⟨fun h => smul_right_injective _ hc0.ne' h, fun h => by rw [h]⟩
  have hle : stabilizer K s ≤ stabilizer K x := fun k hk =>
    hS.mem_stabilizer hg (by rw [mem_stabilizer_iff.1 hk]; exact hg)
  have hmap : (stabilizer K x).map (MulAut.conj g⁻¹).toMonoidHom = stabilizer K s := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, hstab]
  have heq := eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul s) hle hmap
  have hfix : e ⟨s, hg⟩ ∈ orthogonalFixed ρ' := mem_orthogonalFixed.2 fun h =>
    (orthogonalOp_apply_eq_iff he h ⟨s, hg⟩).2 (by
      have : (h : K) ∈ stabilizer K s := heq ▸ h.2
      exact this)
  rw [hbot, Submodule.mem_bot, ← hex] at hfix
  have hsx : s = x := congrArg Subtype.val (e.injective hfix)
  have h1 : ‖s‖ = c * ‖x‖ := by
    change ‖orthogonalOp ρ g⁻¹ (c • x)‖ = _
    rw [norm_orthogonalOp_apply, norm_smul, Real.norm_of_nonneg hc0.le]
  rw [hsx] at h1
  have hx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have : c = 1 := by nlinarith
  linarith

omit [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K] in
/-- Splitting off the fixed vectors does not change the isotropy groups. -/
theorem stabilizer_orthogonalFixedSplit
    (p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)))
    (w : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)))) :
    letI := orthogonalMulAction ρ
    letI := orthogonalMulAction (orthogonalFixedComplRep ρ)
    stabilizer K (orthogonalFixedSplit ρ (p, w)) = stabilizer K p := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  ext k
  simp only [mem_stabilizer_iff, orthogonalMulAction_smul]
  rw [orthogonalOp_orthogonalFixedSplit]
  constructor
  · intro h
    exact congrArg Prod.fst ((orthogonalFixedSplit ρ).injective h)
  · intro h
    rw [h]

omit [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K] in
/-- If every isotropy group of `X` is one of `Y` and conversely, a principal isotropy group of `X`
is one of `Y`. -/
theorem IsPrincipalIsotropy.of_stabilizer {X Y : Type*} [MulAction K X] [MulAction K Y]
    (hXY : ∀ x : X, ∃ y : Y, stabilizer K y = stabilizer K x)
    (hYX : ∀ y : Y, ∃ x : X, stabilizer K x = stabilizer K y) {H : Subgroup K}
    (hH : IsPrincipalIsotropy K X H) : IsPrincipalIsotropy K Y H := by
  obtain ⟨⟨x, hx⟩, h2⟩ := hH
  obtain ⟨y, hy⟩ := hXY x
  refine ⟨⟨y, hy.trans hx⟩, fun y' => ?_⟩
  obtain ⟨x', hx'⟩ := hYX y'
  rw [← hx']
  exact h2 x'

omit [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K] in
/-- **Principal isotropy groups after splitting off the fixed vectors.** -/
theorem isPrincipalIsotropy_orthogonalFixedComplRep_iff (H : Subgroup K) :
    letI := orthogonalMulAction ρ
    letI := orthogonalMulAction (orthogonalFixedComplRep ρ)
    IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin m)) H ↔
      IsPrincipalIsotropy K (EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ))) H := by
  let _ := orthogonalMulAction ρ
  let _ := orthogonalMulAction (orthogonalFixedComplRep ρ)
  have h1 : ∀ v : EuclideanSpace ℝ (Fin m), ∃ p : EuclideanSpace ℝ
      (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)), stabilizer K p = stabilizer K v := fun v => by
    refine ⟨((orthogonalFixedSplit ρ).symm v).1, ?_⟩
    conv_rhs => rw [← (orthogonalFixedSplit ρ).apply_symm_apply v]
    exact (stabilizer_orthogonalFixedSplit ρ _ _).symm
  have h2 : ∀ p : EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ)ᗮ)),
      ∃ v : EuclideanSpace ℝ (Fin m), stabilizer K v = stabilizer K p := fun p =>
    ⟨orthogonalFixedSplit ρ (p, 0), stabilizer_orthogonalFixedSplit ρ p 0⟩
  exact ⟨IsPrincipalIsotropy.of_stabilizer h1 h2, IsPrincipalIsotropy.of_stabilizer h2 h1⟩

omit [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K] in
/-- **Fixed vectors after splitting off the fixed vectors.** For a subgroup `T`, the fixed vectors
of `T` in `ℝᵐ` are those of `T` in the complement `W` of `(ℝᵐ)^K`, plus `(ℝᵐ)^K`. -/
theorem finrank_orthogonalFixed_comp_subtype (T : Subgroup K) :
    finrank ℝ (orthogonalFixed (ρ.comp T.subtype)) =
      finrank ℝ (orthogonalFixed ((orthogonalFixedComplRep ρ).comp T.subtype)) +
        finrank ℝ (orthogonalFixed ρ) := by
  set W := orthogonalFixed ((orthogonalFixedComplRep ρ).comp T.subtype)
  have hmap : orthogonalFixed (ρ.comp T.subtype) =
      (W.prod ⊤).map (orthogonalFixedSplit ρ).toLinearEquiv.toLinearMap := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨(orthogonalFixedSplit ρ).symm v, ⟨mem_orthogonalFixed.2 fun t => ?_, trivial⟩,
        (orthogonalFixedSplit ρ).apply_symm_apply v⟩
      have h := mem_orthogonalFixed.1 hv t
      rw [← (orthogonalFixedSplit ρ).apply_symm_apply v] at h
      change orthogonalOp ρ (t : K) _ = _ at h
      rw [orthogonalOp_orthogonalFixedSplit] at h
      exact congrArg Prod.fst ((orthogonalFixedSplit ρ).injective h)
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      refine mem_orthogonalFixed.2 fun t => ?_
      change orthogonalOp ρ (t : K) (orthogonalFixedSplit ρ p) = orthogonalFixedSplit ρ p
      rw [orthogonalOp_orthogonalFixedSplit]
      have := mem_orthogonalFixed.1 hp t
      change orthogonalOp (orthogonalFixedComplRep ρ) (t : K) p.1 = p.1 at this
      rw [this]
  rw [hmap, LinearEquiv.finrank_map_eq, (Submodule.prodEquiv W ⊤).finrank_eq,
    Module.finrank_prod, finrank_top, finrank_euclideanSpace_fin]

end Linear

end TopComb
