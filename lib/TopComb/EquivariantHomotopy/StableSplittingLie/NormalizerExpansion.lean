module

public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres
public import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactExtension
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# The expansion of a representation sphere at a point with isotropy group `NH`

Let `H` be a closed subgroup of a compact Lie group `G` and let `v` be a vector of a representation
`B` whose isotropy group is the normalizer `N` of `H`.

* `TopComb.exists_ball_stabilizer_le_normalizer`: the vectors near `v` which are fixed by `H` have
  isotropy groups in `N`.
* `TopComb.exists_normalizerExpansion`: there is an `N`-equivariant pointed homotopy `ρ_s` of
  self-maps of `S^B` with `ρ_0 = id` such that `ρ_1(b) ≠ ∞` and `b ∈ B^H` imply `G_b ≤ N`. It is
  `ρ_s(v + w) = v + w / (1 - s q(w))`, with the value `∞` if the denominator is not positive, where
  `q` is a multiple of an invariant norm.

The homotopy is used in the proof of the splitting theorem of T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, II.(7.7): suspension with `S^B` makes `W`-equivariant homotopies on the `H`-fixed
points constant outside of the points with isotropy group in `N`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint Filter

namespace TopComb

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {H : Subgroup G}

/-- Let `v` be a point with isotropy group `N = NH` in a completely regular Hausdorff `G`-space, for
a closed subgroup `H` of the compact Lie group `G`. The points near `v` which are fixed by `H` have
isotropy groups in `N`. -/
theorem eventually_stabilizer_le_normalizer (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] {v : X}
    (hv : ∀ g : G, g • v = v ↔ g ∈ Subgroup.normalizer (H : Set G)) :
    ∀ᶠ b in 𝓝 v, H ≤ MulAction.stabilizer G b →
      MulAction.stabilizer G b ≤ Subgroup.normalizer (H : Set G) := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG v
  obtain ⟨O, hO, h1, hON⟩ := exists_open_mem_normalizer hG hH
  filter_upwards [(hS.isOpen_smul hO).mem_nhds (Set.mem_smul.2 ⟨1, h1, v, hS.mem, one_smul _ _⟩)]
    with b hb hHb
  obtain ⟨g, hg, s, hs, rfl⟩ := Set.mem_smul.1 hb
  have h2 : ∀ k : G, k • g • s = g • s → g⁻¹ * k * g ∈ Subgroup.normalizer (H : Set G) :=
    fun k hk ↦ (hv _).1 (hS.mem_stabilizer hs (by
      rw [mul_smul, mul_smul, hk, inv_smul_smul]
      exact hs))
  have h3 : g ∈ Subgroup.normalizer (H : Set G) := hON g hg fun k ↦ by
    refine (QuotientGroup.eq.2 ?_).symm
    have h4 := h2 k (hHb k.2)
    rwa [mul_assoc] at h4
  intro k hk
  have h4 := mul_mem (mul_mem h3 (h2 k hk)) (inv_mem h3)
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h4

section Expansion

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The homotopy `(s, w) ↦ w / (1 - s q(w))` of self-maps of `S^B`, with value `∞` where the
denominator is not positive. -/
def radialExpand (q : B → ℝ) (p : I × OnePoint B) : OnePoint B :=
  p.2.elim ∞ fun w ↦ fracPoint (1 - p.1 * q w) w

omit [FiniteDimensional ℝ B] in
/-- The radial expansion at the finite points. -/
theorem radialExpand_coe (q : B → ℝ) (s : I) (w : B) :
    radialExpand q (s, (w : OnePoint B)) = fracPoint (1 - s * q w) w := rfl

omit [FiniteDimensional ℝ B] in
/-- The radial expansion fixes `∞`. -/
theorem radialExpand_infty (q : B → ℝ) (s : I) : radialExpand q (s, ∞) = ∞ := rfl

/-- The radial expansion with a continuous nonnegative function `q`, `q 0 = 0`, is continuous. -/
theorem continuous_radialExpand {q : B → ℝ} (hq : Continuous q) (h0 : q 0 = 0)
    (hq0 : ∀ w, 0 ≤ q w) : Continuous (radialExpand q) := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ ↦ ?_
  cases x with
  | infty =>
    refine tendsto_infty_of_norm fun R ↦ ?_
    have hU : IsOpen (((↑) : B → OnePoint B) '' Metric.closedBall (0 : B) R)ᶜ :=
      OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [(hU.preimage (continuous_snd (X := I))).mem_nhds
      (show (s, (∞ : OnePoint B)) ∈ _ from OnePoint.infty_notMem_image_coe)] with ⟨s, x⟩ hx w hw
    cases x with
    | infty => exact absurd hw (OnePoint.infty_ne_coe w)
    | coe u =>
      have h2 : R < ‖u‖ := not_le.1 fun h ↦ hx ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [radialExpand_coe] at hw
      by_cases hd : 0 < 1 - s * q u
      · rw [fracPoint_of_pos hd] at hw
        obtain rfl := OnePoint.coe_injective hw
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
        refine h2.trans_le (le_mul_of_one_le_left (norm_nonneg u) ((one_le_inv₀ hd).2 ?_))
        exact sub_le_self _ (mul_nonneg s.2.1 (hq0 u))
      · rw [fracPoint_of_nonpos (not_lt.1 hd)] at hw
        exact absurd hw (OnePoint.infty_ne_coe w)
  | coe u =>
    have he : IsOpenEmbedding (Prod.map id (↑) : I × B → I × OnePoint B) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (s, u))).1 ?_
    refine (continuous_fracPoint (d := fun p : I × B ↦ 1 - p.1 * q p.2) (v := Prod.snd)
      (by fun_prop) continuous_snd fun p hp h ↦ ?_).continuousAt
    rw [h, h0, mul_zero] at hp
    linarith

variable [DistribMulAction G B] [SMulCommClass G ℝ B] [ContinuousSMul G B]

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] [SMulCommClass G ℝ B] in
/-- The norm `a ↦ sup_g ‖g a‖` is continuous. -/
theorem continuous_supNorm : Continuous (InvariantlyNormed.supNorm G (A := B)) := by
  have h := IsCompact.continuous_sSup (K := (univ : Set G)) (f := fun (b : B) (g : G) ↦ ‖g • b‖)
    isCompact_univ (by fun_prop)
  simp only [image_univ] at h
  exact h

/-- **The expansion at a point with isotropy group `N = NH`.** Let `v` be a vector of the
representation `B` with isotropy group `N`. There is a pointed `N`-equivariant homotopy `ρ` of
self-maps of `S^B` with `ρ_0 = id` such that `G_b ≤ N` for the vectors `b` fixed by `H` with
`ρ_1(b) ≠ ∞`. -/
theorem exists_normalizerExpansion (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {v : B}
    (hv : ∀ g : G, g • v = v ↔ g ∈ Subgroup.normalizer (H : Set G)) :
    ∃ ρ : C(I × OnePoint B, OnePoint B), (∀ x, ρ (0, x) = x) ∧ (∀ s, ρ (s, ∞) = ∞) ∧
      (∀ s, ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, ρ (s, n • x) = n • ρ (s, x)) ∧
      ∀ x, H ≤ MulAction.stabilizer G x → ρ (1, x) ≠ ∞ →
        MulAction.stabilizer G x ≤ Subgroup.normalizer (H : Set G) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_stabilizer_le_normalizer hG hH hv)
  have hb : HasBoundedOrbits G B := hasBoundedOrbits_of_compactSpace G B
  let q : B → ℝ := fun w ↦ InvariantlyNormed.supNorm G w / ε
  have hq0 : ∀ w, 0 ≤ q w := fun w ↦ div_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) hε.le
  have hq : q 0 = 0 := by
    change InvariantlyNormed.supNorm G (0 : B) / ε = 0
    rw [(InvariantlyNormed.supNorm_eq_zero_iff hb 0).2 rfl, zero_div]
  have hqG : ∀ (g : G) w, q (g • w) = q w := fun g w ↦
    congrArg (· / ε) (InvariantlyNormed.supNorm_smul g w)
  have hR := continuous_radialExpand (continuous_supNorm.div_const ε) hq hq0
  let τ : OnePoint B ≃ₜ OnePoint B := (Homeomorph.addLeft v).onePointCongr
  have hτ : ∀ x : B, τ x = ((v + x : B) : OnePoint B) := fun _ ↦ rfl
  have hτ' : ∀ x : B, τ.symm x = ((-v + x : B) : OnePoint B) := fun _ ↦ rfl
  have hτi : τ ∞ = ∞ := rfl
  have hτi' : τ.symm ∞ = ∞ := rfl
  have hτn : ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, τ (n • x) = n • τ x := fun n hn x ↦ by
    cases x with
    | infty => exact hτi.trans (congrArg (n • ·) hτi).symm
    | coe x =>
      have h1 : v + n • x = n • (v + x) := by rw [smul_add, (hv n).2 hn]
      exact congrArg _ h1
  refine ⟨⟨fun p ↦ τ (radialExpand q (p.1, τ.symm p.2)), τ.continuous.comp (hR.comp
    (continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd)))⟩, fun x ↦ ?_, fun s ↦ ?_,
    fun s n hn x ↦ ?_, fun x hx hx1 ↦ ?_⟩
  · change τ (radialExpand q (0, τ.symm x)) = x
    refine (congrArg τ ?_).trans (τ.apply_symm_apply x)
    cases τ.symm x with
    | infty => rfl
    | coe w => rw [radialExpand_coe, Set.Icc.coe_zero, zero_mul, sub_zero, fracPoint_one]
  · rfl
  · change τ (radialExpand q (s, τ.symm (n • x))) = n • τ (radialExpand q (s, τ.symm x))
    rw [← hτn n hn]
    have h1 : τ.symm (n • x) = n • τ.symm x :=
      τ.injective ((τ.apply_symm_apply _).trans (by rw [hτn n hn, τ.apply_symm_apply]))
    rw [h1]
    refine congrArg τ ?_
    cases τ.symm x with
    | infty => rfl
    | coe w =>
      refine Eq.trans ?_ (fracPoint_smul n (1 - s * q w) w)
      rw [← hqG n w]
      rfl
  · cases x with
    | infty => exact absurd rfl hx1
    | coe b =>
      have hst : MulAction.stabilizer G ((b : B) : OnePoint B) = MulAction.stabilizer G b :=
        Subgroup.ext fun g ↦ OnePoint.coe_injective.eq_iff
      rw [hst] at hx ⊢
      refine hball ?_ hx
      by_contra h
      refine hx1 ?_
      change τ (fracPoint (1 - ((1 : I) : ℝ) * q (-v + b)) (-v + b)) = ∞
      refine (congrArg τ (fracPoint_of_nonpos ?_ _)).trans hτi
      rw [Set.Icc.coe_one, one_mul, sub_nonpos, one_le_div hε]
      have h2 : ‖(1 : G) • (-v + b)‖ ≤ InvariantlyNormed.supNorm G (-v + b) :=
        le_ciSup (hb (-v + b)) (1 : G)
      rw [one_smul, neg_add_eq_sub, ← dist_eq_norm] at h2
      exact (not_lt.1 h).trans (by rwa [neg_add_eq_sub])

end Expansion

end TopComb
