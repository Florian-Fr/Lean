module

public import TopComb.TransformationGroups.NonprincipalTube.EulerField
public import TauCeti.Analysis.ODE.InitialCondition
public import TauCeti.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Cut-offs of the normalized gradient field and their flows

Let `Y = fixedBase` be the set of the points of `N` fixed by the subgroup `H`, and let `f` be the
product of the squared displacements by the elements outside `H`. Then `f` vanishes at a point of
`Y` exactly if the isotropy group is larger than `H`. If the gradient estimate holds on
`{0 < f ≤ c₁}` (`IsRegularNear`, `exists_isRegularNear`), the normalized gradient field agrees on
`{ε ≤ f ≤ c₁}` with a smooth field with compact support that is equivariant for the normalizer of
`H` (`exists_cutoffField`). Its flow preserves `N` and `Y`, and on `{ε ≤ f ≤ c₁}` the function `f`
grows exponentially along the flow lines (`CutoffField.flow_spec`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric
open scoped ContDiff RealInnerProductSpace NNReal

namespace TopComb.NonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (ρ : G →* (V ≃L[ℝ] V)) (R : V → V) (H : Subgroup G) (J : Finset G)

/-- The points of `N` fixed by the subgroup `H`. -/
def fixedBase (N : Set V) : Set V := {y ∈ N | ∀ k ∈ H, ρ k y = y}

/-- The estimate for the gradient holds on `Y` where the product is positive and at most `c₁`. -/
structure IsRegularNear (N : Set V) (c₁ c : ℝ) : Prop where
  pos : 0 < c₁
  const_pos : 0 < c
  bound : ∀ y ∈ fixedBase ρ H N, 0 < displacementProd ρ R J y → displacementProd ρ R J y ≤ c₁ →
    c * (leastDisp ρ R J y)⁻¹ ≤ ‖logForm ρ R J y‖

/-- A smooth equivariant field with compact support that is a multiple with a factor in `[0,1]`
of the normalized gradient field, and equal to it on `Y` where `ε ≤ f ≤ c₁`. -/
structure CutoffField (N W : Set V) (c₁ ε : ℝ) where
  /-- The field. -/
  toFun : V → V
  /-- The factor of the normalized gradient field. -/
  factor : V → ℝ
  /-- A Lipschitz constant of the field. -/
  lip : ℝ≥0
  lipschitz : LipschitzWith lip toFun
  contDiff : ContDiff ℝ ∞ toFun
  eq_smul : ∀ z, toFun z = factor z • eulerField ρ R J z
  factor_mem : ∀ z, factor z ∈ Icc (0 : ℝ) 1
  mem_of_factor_ne_zero : ∀ z, factor z ≠ 0 → z ∈ regularSet ρ R J W
  factor_eq_one : ∀ y ∈ fixedBase ρ H N, ε ≤ displacementProd ρ R J y →
    displacementProd ρ R J y ≤ c₁ → factor y = 1
  map_smul : ∀ n ∈ Subgroup.normalizer (H : Set G), ∀ z, toFun (ρ n z) = ρ n (toFun z)

variable {ρ R H J} {N W : Set V}

omit [FiniteDimensional ℝ V] in
theorem mem_iff_conj_mem (hJ : ∀ g, g ∈ J ↔ g ∉ H) {n : G}
    (hn : n ∈ Subgroup.normalizer (H : Set G)) (g : G) :
    g ∈ J ↔ n * g * n⁻¹ ∈ J := by
  rw [hJ, hJ, Subgroup.mem_normalizer_iff.mp hn g]

omit [FiniteDimensional ℝ V] in
theorem smul_mem_fixedBase (h : InvariantRetraction ρ N W R) {n : G}
    (hn : n ∈ Subgroup.normalizer (H : Set G)) {y : V} (hy : y ∈ fixedBase ρ H N) :
    ρ n y ∈ fixedBase ρ H N := by
  refine ⟨h.smul_mem_base n hy.1, fun k hk => ?_⟩
  have h1 : n⁻¹ * k * n ∈ H := by
    have h2 := (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * k * n)).mpr
    refine h2 ?_
    rwa [show n * (n⁻¹ * k * n) * n⁻¹ = k by group]
  have h3 : ρ k (ρ n y) = ρ n (ρ (n⁻¹ * k * n) y) := by
    change (ρ k * ρ n) y = (ρ n * ρ (n⁻¹ * k * n)) y
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [h3, hy.2 _ h1]

omit [FiniteDimensional ℝ V] in
theorem isClosed_fixedBase (hN : IsClosed N) : IsClosed (fixedBase ρ H N) := by
  have h1 : fixedBase ρ H N = N ∩ ⋂ k ∈ H, {y | ρ k y = y} := by
    ext y
    simp [fixedBase]
  rw [h1]
  exact hN.inter (isClosed_biInter fun k _ => isClosed_eq (ρ k).continuous continuous_id)

omit [FiniteDimensional ℝ V] in
theorem mem_regularSet (h : InvariantRetraction ρ N W R) {c₁ c : ℝ}
    (hc : IsRegularNear ρ R H J N c₁ c) {y : V} (hy : y ∈ fixedBase ρ H N)
    (h0 : 0 < displacementProd ρ R J y) (h1 : displacementProd ρ R J y ≤ c₁) :
    y ∈ regularSet ρ R J W := by
  refine ⟨⟨h.subset hy.1, h0⟩, norm_pos_iff.mp (lt_of_lt_of_le ?_ (hc.bound y hy h0 h1))⟩
  exact mul_pos hc.const_pos (inv_pos.mpr (leastDisp_pos ρ R J
    ((displacementProd_pos_iff ρ R J y).mp h0)))

/-- The gradient estimate holds on all sufficiently small levels. -/
theorem exists_isRegularNear [Finite G] (h : InvariantRetraction ρ N W R) :
    ∃ c₁ c : ℝ, IsRegularNear ρ R H J N c₁ c := by
  obtain ⟨a₀, ha₀, c, hc, hb⟩ := h.exists_le_norm_logForm H J
  refine ⟨a₀ ^ (2 * J.card + 2), c, pow_pos ha₀ _, hc, fun y hy h0 h1 => hb y hy.1 hy.2 h0 ?_⟩
  exact le_of_pow_le_pow_left₀ (by omega) ha₀.le ((leastDisp_pow_le ρ R J y).trans h1)

/-- **Existence of the cut-off fields.** -/
theorem exists_cutoffField [Finite G] (h : InvariantRetraction ρ N W R)
    (hJ : ∀ g, g ∈ J ↔ g ∉ H) {c₁ c : ℝ} (hc : IsRegularNear ρ R H J N c₁ c) {ε : ℝ}
    (hε : 0 < ε) : Nonempty (CutoffField ρ R H J N W c₁ ε) := by
  classical
  let P := Subgroup.normalizer (H : Set G)
  let _ := Fintype.ofFinite P
  have hP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  let f := displacementProd ρ R J
  let Ω := regularSet ρ R J W
  have hΩ : IsOpen Ω := h.isOpen_regularSet
  let S : Set V := fixedBase ρ H N ∩ f ⁻¹' Icc ε c₁
  have hfc : ContinuousOn f (fixedBase ρ H N) :=
    h.contDiffOn_displacementProd.continuousOn.mono fun y hy => h.subset hy.1
  have hScl : IsClosed S :=
    hfc.preimage_isClosed_of_isClosed (isClosed_fixedBase h.isCompact.isClosed) isClosed_Icc
  have hS : IsCompact S := h.isCompact.of_isClosed_subset hScl fun y hy => hy.1.1
  have hSΩ : S ⊆ Ω := fun y hy => mem_regularSet h hc hy.1 (hε.trans_le hy.2.1) hy.2.2
  -- invariance of the open set and of the compact set
  have hinv : ∀ n ∈ P, ∀ z ∈ W, f (ρ n z) = f z := fun n hn z hz =>
    h.displacementProd_conj (mem_iff_conj_mem hJ hn) hz
  have hWinv : ∀ (n : G) z, ρ n z ∈ W → z ∈ W := fun n z hz => by
    have h1 := h.smul_mem n⁻¹ _ hz
    have h2 : ρ n⁻¹ (ρ n z) = z := by
      change (ρ n⁻¹ * ρ n) z = z
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [h2] at h1
  have hΩinv : ∀ n ∈ P, ∀ z, ρ n z ∈ Ω → z ∈ Ω := by
    intro n hn z hz
    have hzW := hWinv n z hz.1.1
    refine ⟨⟨hzW, ?_⟩, fun h0 => hz.2 ?_⟩
    · have := hz.1.2
      rwa [show displacementProd ρ R J (ρ n z) = _ from hinv n hn z hzW] at this
    · ext v
      obtain ⟨w, rfl⟩ := (ρ n).surjective v
      rw [h.logForm_conj (mem_iff_conj_mem hJ hn) hzW, h0]
      rfl
  obtain ⟨U, hU, hSU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure hS hΩ hSΩ
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU hScl hSU
  let β : V → ℝ := fun z => (Fintype.card P : ℝ)⁻¹ * ∑ n : P, χ (ρ n z)
  let K : Set V := ⋃ n : P, ρ n ⁻¹' closure U
  have hK : IsCompact K := by
    refine isCompact_iUnion fun n => ?_
    exact (ρ (n : G)).toHomeomorph.isClosedEmbedding.isCompact_preimage hUc
  have hKΩ : K ⊆ Ω := by
    intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact hΩinv n n.2 z (hUΩ hn)
  have hβK : ∀ z ∉ K, β z = 0 := by
    intro z hz
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => ?_)
    by_contra h0
    refine hz (mem_iUnion.mpr ⟨n, subset_closure ?_⟩)
    rw [← hχs]
    exact h0
  have hβ : ContDiff ℝ ∞ β := contDiff_const.mul (ContDiff.sum fun n _ =>
    hχ.comp (ρ (n : G)).contDiff)
  let v : V → V := fun z => β z • eulerField ρ R J z
  have hvK : ∀ z ∉ K, v z = 0 := fun z hz => by
    simp only [v, hβK z hz, zero_smul]
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ K
    · exact hβ.contDiffAt.smul (h.contDiffOn_eulerField.contDiffAt (hΩ.mem_nhds (hKΩ hz)))
    · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw using hvK w hw
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hK hvK)
    hv (by simp)
  have hβinv : ∀ n ∈ P, ∀ z, β (ρ n z) = β z := by
    intro n hn z
    simp only [β]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (⟨n, hn⟩ : P)) _ _ fun m => ?_
    rw [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul]
    rfl
  have hβΩ : ∀ z, β z ≠ 0 → z ∈ Ω := fun z hz => hKΩ (by
    by_contra h0
    exact hz (hβK z h0))
  refine ⟨⟨v, β, L, hL, hv, fun _ => rfl, fun z => ?_, hβΩ, fun y hy h1 h2 => ?_, ?_⟩⟩
  · have h1 : ∀ n : P, χ (ρ n z) ∈ Icc (0 : ℝ) 1 := fun n => hχr (mem_range_self _)
    refine ⟨mul_nonneg (inv_nonneg.mpr hP.le) (Finset.sum_nonneg fun n _ => (h1 n).1), ?_⟩
    rw [inv_mul_le_iff₀ hP, mul_one]
    exact (Finset.sum_le_card_nsmul _ _ 1 fun n _ => (h1 n).2).trans_eq (by simp)
  · have h3 : ∀ n : P, χ (ρ n y) = 1 := fun n => (hχ1 _).mp
      ⟨smul_mem_fixedBase h n.2 hy, by
        change f (ρ n y) ∈ Icc ε c₁
        rw [hinv n n.2 y (h.subset hy.1)]
        exact ⟨h1, h2⟩⟩
    simp only [β, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hP.ne'
  · intro n hn z
    simp only [v]
    rw [hβinv n hn, map_smul]
    by_cases hz : z ∈ W
    · rw [h.eulerField_conj (mem_iff_conj_mem hJ hn) hz]
    · have h0 : β z = 0 := by
        by_contra h0
        exact hz (hβΩ z h0).1.1
      rw [h0, zero_smul, zero_smul]

namespace CutoffField

variable {c₁ ε : ℝ} (v : CutoffField ρ R H J N W c₁ ε)

/-- The flow of a cut-off field. -/
def flow (z : V) (s : ℝ) : V := ODE.globalSolution v.toFun v.lipschitz z s

theorem flow_zero (z : V) : v.flow z 0 = z := ODE.globalSolution_zero _ _ _

theorem hasDerivAt_flow (z : V) (s : ℝ) : HasDerivAt (v.flow z) (v.toFun (v.flow z s)) s :=
  ODE.hasDerivAt_globalSolution _ _ _ _

theorem contDiff_flow : ContDiff ℝ ∞ (fun p : V × ℝ => v.flow p.1 p.2) :=
  ODE.contDiff_globalSolution (n := ⊤) v.toFun v.lipschitz (by simpa using v.contDiff)

theorem flow_smul {n : G} (hn : n ∈ Subgroup.normalizer (H : Set G)) (z : V) (s : ℝ) :
    v.flow (ρ n z) s = ρ n (v.flow z s) := by
  have h1 : ∀ t, HasDerivAt (fun t => ρ n (v.flow z t)) (v.toFun (ρ n (v.flow z t))) t :=
    fun t => by
      rw [v.map_smul n hn]
      exact (ρ n).hasFDerivAt.comp_hasDerivAt t (v.hasDerivAt_flow z t)
  have h2 := congrFun (ODE.eq_globalSolution v.toFun v.lipschitz h1) s
  rw [v.flow_zero] at h2
  exact h2.symm

theorem fderiv_toFun (h : InvariantRetraction ρ N W R) {y : V} (hy : y ∈ N) :
    fderiv ℝ R y (v.toFun y) = v.toFun y := by
  rw [v.eq_smul, _root_.map_smul, h.fderiv_eulerField hy]

/-- The flow preserves the submanifold `N`, since the field is tangent to it. -/
theorem flow_mem (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ N) (s : ℝ) :
    v.flow z s ∈ N := by
  have hcont : Continuous (v.flow z) :=
    continuous_iff_continuousAt.mpr fun t => (v.hasDerivAt_flow z t).continuousAt
  have hcl : IsClosed (v.flow z ⁻¹' N) := h.isCompact.isClosed.preimage hcont
  have hop : IsOpen (v.flow z ⁻¹' N) := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    set p := v.flow z t₀ with hp
    have hpN : p ∈ N := ht₀
    have hpW := h.subset hpN
    -- the normal part of the field is Lipschitz near `p` and vanishes on `N`
    let w : V → V := fun y => v.toFun y - fderiv ℝ R y (v.toFun y)
    have hw : ContDiffAt ℝ 1 w p := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ R) p :=
        ((h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).contDiffAt
          (h.isOpen.mem_nhds hpW)).of_le (by simp)
      have h2 : ContDiffAt ℝ 1 v.toFun p := v.contDiff.contDiffAt.of_le (by simp)
      exact h2.sub (h1.clm_apply h2)
    have hw0 : ∀ y ∈ N, w y = 0 := fun y hy => sub_eq_zero.mpr (v.fderiv_toFun h hy).symm
    obtain ⟨K, t, ht, hK⟩ := hw.exists_lipschitzOnWith
    have hR : ContinuousAt R p := (h.differentiableAt hpW).continuousAt
    have hRt : R ⁻¹' t ∈ 𝓝 p := hR.preimage_mem_nhds (by rwa [h.fixed p hpN])
    have h1 : v.flow z ⁻¹' (t ∩ R ⁻¹' t ∩ W) ∈ 𝓝 t₀ :=
      hcont.continuousAt.preimage_mem_nhds
        (inter_mem (inter_mem ht hRt) (h.isOpen.mem_nhds hpW))
    obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.mp h1
    let e : ℝ → V := fun r => v.flow z r - R (v.flow z r)
    have hsub : Icc (t₀ - η / 2) (t₀ + η / 2) ⊆ ball t₀ η := fun r hr => by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : ∀ r ∈ Icc (t₀ - η / 2) (t₀ + η / 2), HasDerivWithinAt e (w (v.flow z r))
        (Icc (t₀ - η / 2) (t₀ + η / 2)) r := by
      intro r hr
      have h3 := hηt (hsub hr)
      have h4 := v.hasDerivAt_flow z r
      exact (h4.sub ((h.differentiableAt h3.2).hasFDerivAt.comp_hasDerivAt r h4)).hasDerivWithinAt
    have h3 : ∀ r ∈ Icc (t₀ - η / 2) (t₀ + η / 2), ‖w (v.flow z r)‖ ≤ K * ‖e r‖ := by
      intro r hr
      have h4 := hηt (hsub hr)
      have h5 := hK.norm_sub_le h4.1.1 h4.1.2
      rwa [hw0 _ (h.mapsTo h4.2), sub_zero] at h5
    have h4 := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc h2 h3
      (c := t₀) ⟨by linarith, by linarith⟩ (by
        change p - R p = 0
        rw [h.fixed p hpN, sub_self])
    filter_upwards [Icc_mem_nhds (show t₀ - η / 2 < t₀ by linarith)
      (show t₀ < t₀ + η / 2 by linarith)] with r hr
    have h5 := h4 r hr
    have h6 := h.mapsTo (hηt (hsub hr)).2
    rwa [← sub_eq_zero.mp h5] at h6
  have huniv := (show IsClopen (v.flow z ⁻¹' N) from ⟨hcl, hop⟩).eq_univ
    ⟨0, by rwa [mem_preimage, v.flow_zero]⟩
  exact huniv.symm.subset (mem_univ s)

/-- The flow preserves the fixed points of `H`. -/
theorem flow_mem_fixedBase (h : InvariantRetraction ρ N W R) {z : V}
    (hz : z ∈ fixedBase ρ H N) (s : ℝ) : v.flow z s ∈ fixedBase ρ H N :=
  ⟨v.flow_mem h hz.1 s, fun k hk => by
    rw [← v.flow_smul (Subgroup.le_normalizer hk), hz.2 k hk]⟩

/-- The derivative of the product along the flow lines. -/
theorem hasDerivAt_displacementProd (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ N)
    (s : ℝ) : HasDerivAt (fun s => displacementProd ρ R J (v.flow z s))
      (v.factor (v.flow z s) * displacementProd ρ R J (v.flow z s)) s := by
  set y := v.flow z s with hy
  have hyN : y ∈ N := v.flow_mem h hz s
  have h1 := ((h.contDiffOn_displacementProd (J := J)).contDiffAt
    (h.isOpen.mem_nhds (h.subset hyN))).differentiableAt (by simp)
  refine (h1.hasFDerivAt.comp_hasDerivAt s (v.hasDerivAt_flow z s)).congr_deriv ?_
  rw [← hy, v.eq_smul, _root_.map_smul, smul_eq_mul]
  by_cases h0 : v.factor y = 0
  · rw [h0, zero_mul, zero_mul]
  · have h2 := v.mem_of_factor_ne_zero y h0
    rw [(h.hasFDerivAt_displacementProd h2.1).fderiv, _root_.smul_apply,
      h.logForm_eulerField hyN h2.2, smul_eq_mul, mul_one]

theorem monotone_displacementProd (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ N) :
    Monotone fun s => displacementProd ρ R J (v.flow z s) :=
  monotone_of_hasDerivAt_nonneg (fun s => v.hasDerivAt_displacementProd h hz s) fun _ =>
    mul_nonneg (v.factor_mem _).1 (displacementProd_nonneg ρ R J _)

theorem antitone_displacementProd_mul_exp (h : InvariantRetraction ρ N W R) {z : V}
    (hz : z ∈ N) :
    Antitone fun s => displacementProd ρ R J (v.flow z s) * Real.exp (-s) := by
  refine antitone_of_hasDerivAt_nonpos (fun s => (v.hasDerivAt_displacementProd h hz s).mul
    (hasDerivAt_neg s).exp) fun s => ?_
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (v.factor_mem (v.flow z s)).2)
    (displacementProd_nonneg ρ R J (v.flow z s))) (Real.exp_pos (-s)).le
  change _ ≤ (0 : ℝ)
  nlinarith

/-- **Flow lines at positive levels.** As long as the values stay in `[ε, c₁]` the curve is a flow
line of the normalized gradient field in `Y`, and the product grows exponentially. -/
theorem flow_spec (h : InvariantRetraction ρ N W R) {z : V} (hz : z ∈ fixedBase ρ H N) {s : ℝ}
    (h1 : ε ≤ displacementProd ρ R J z) (h2 : displacementProd ρ R J z ≤ c₁)
    (h3 : ε ≤ displacementProd ρ R J z * Real.exp s)
    (h4 : displacementProd ρ R J z * Real.exp s ≤ c₁) :
    ∀ r ∈ uIcc 0 s, displacementProd ρ R J (v.flow z r) = displacementProd ρ R J z * Real.exp r ∧
      v.toFun (v.flow z r) = eulerField ρ R J (v.flow z r) := by
  set f := displacementProd ρ R J with hf
  have h0 : 0 ≤ f z := displacementProd_nonneg ρ R J z
  have hm := v.monotone_displacementProd h hz.1
  have ha := v.antitone_displacementProd_mul_exp h hz.1
  have hexp : ∀ r : ℝ, Real.exp (-r) * Real.exp r = 1 := fun r => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrange : ∀ r ∈ uIcc 0 s, f (v.flow z r) ∈ Icc ε c₁ := by
    intro r hr
    rcases le_total 0 s with hs | hs
    · rw [uIcc_of_le hs] at hr
      have h5 := hm hr.1
      have h6 := ha hr.1
      simp only [v.flow_zero, neg_zero, Real.exp_zero, mul_one] at h5 h6
      refine ⟨h1.trans h5, ?_⟩
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos r).le
      rw [mul_assoc, hexp, mul_one] at h7
      exact h7.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2) h0).trans h4)
    · rw [uIcc_of_ge hs] at hr
      have h5 := hm hr.2
      have h6 := ha hr.2
      simp only [v.flow_zero, neg_zero, Real.exp_zero, mul_one] at h5 h6
      refine ⟨?_, h5.trans h2⟩
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos r).le
      rw [mul_assoc, hexp, mul_one] at h7
      exact (h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.1) h0)).trans h7
  have hone : ∀ r ∈ uIcc 0 s, v.factor (v.flow z r) = 1 := fun r hr =>
    v.factor_eq_one _ (v.flow_mem_fixedBase h hz r) (hrange r hr).1 (hrange r hr).2
  intro r hr
  refine ⟨?_, by rw [v.eq_smul, hone r hr, one_smul]⟩
  have hder : ∀ t ∈ uIcc 0 s, HasDerivWithinAt (fun s => f (v.flow z s) * Real.exp (-s)) 0
      (uIcc 0 s) t := by
    intro t ht
    refine (((v.hasDerivAt_displacementProd h hz.1 t).mul
      (hasDerivAt_neg t).exp).congr_deriv ?_).hasDerivWithinAt
    rw [hone t ht]
    ring
  have h5 := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (C := 0) (fun _ _ => norm_zero.le) left_mem_uIcc hr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, v.flow_zero, neg_zero, Real.exp_zero,
    mul_one] at h5
  rw [← h5, mul_assoc, hexp, mul_one]

end CutoffField

end TopComb.NonprincipalTube
