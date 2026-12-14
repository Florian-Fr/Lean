module

public import Drawable.RollingDisk
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # Regions bounded by curves with rolling disks

The trace of a Jordan loop is an `O`-arc, so by the Jordan curve theorem its interior region is
the bounded component of the complement of the trace, open, with the trace as its frontier.

For a `C¹` Jordan loop parametrized by arc length with the rolling-disk property of Lemma 4.1 of
arXiv:2004.01049, the unit disks centered at `γ s + σ n s` lie, near `γ s`, in the interior region
and those centered at `γ s - σ n s` outside its closure, for one sign `σ` independent of `s`.
Near a point `x = γ s₀` of the trace the disks for parameters `s` near `s₀` describe both
regions; this gives the local drawability of the interior region and of its closure, with open
and with closed unit disks, as in the proof of Theorem 4.2 of arXiv:2004.01049.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace Drawable

variable {γ : ℝ → P}

/-! ### Periodic curves and Jordan loops -/

/-- Reducing the parameter modulo the period does not change the point. -/
theorem periodic_toIcoMod {L : ℝ} (hL : 0 < L) (hper : Function.Periodic γ L) (a t : ℝ) :
    γ (toIcoMod hL a t) = γ t := by
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
  exact hper.int_mul _ t

/-- Two parameters of a Jordan loop with the same point differ by a multiple of the period. -/
theorem exists_eq_add_of_injOn {L : ℝ} (hL : 0 < L) (hper : Function.Periodic γ L)
    (hinj : InjOn γ (Ico 0 L)) {a b : ℝ} (hab : γ a = γ b) : ∃ k : ℤ, b = a + k * L := by
  have ha := toIcoMod_mem_Ico hL 0 a
  have hb := toIcoMod_mem_Ico hL 0 b
  rw [zero_add] at ha hb
  have := hinj ha hb (by rw [periodic_toIcoMod hL hper, periodic_toIcoMod hL hper, hab])
  refine ⟨toIcoDiv hL 0 b - toIcoDiv hL 0 a, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zsmul_eq_mul] at this
  push_cast
  linarith

/-- The trace of a Jordan loop is homeomorphic to a circle. -/
theorem IsJordanLoop.isOArc (hγ : IsJordanLoop γ) :
    PaperLib.GraphMinor.Surface.IsOArc (range γ) := by
  obtain ⟨hc, L, hL, hper, hinj⟩ := hγ
  have : Fact (0 < L) := ⟨hL⟩
  let f : AddCircle L → range γ := fun x => ⟨hper.lift x, by
    induction x using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, (hper.lift_coe t).symm⟩⟩
  have hfc : Continuous f := (hc.quotient_liftOn' _).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with
    | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
    have : γ a = γ b := by simpa [f] using congrArg Subtype.val hxy
    obtain ⟨k, hk⟩ := exists_eq_add_of_injOn hL hper hinj this
    rw [hk, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  have hfs : Function.Surjective f := by
    rintro ⟨_, t, rfl⟩
    exact ⟨t, Subtype.ext (hper.lift_coe t)⟩
  let e := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  exact ⟨(AddCircle.homeomorphCircle'.symm.trans
    (AddCircle.homeomorphAddCircle (2 * Real.pi) L (by positivity) hL.ne')).trans e⟩

/-- The trace of a Jordan loop is compact. -/
theorem IsJordanLoop.isCompact_range (hγ : IsJordanLoop γ) : IsCompact (range γ) := by
  obtain ⟨φ⟩ := hγ.isOArc
  have : CompactSpace (range γ) := φ.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The trace of a Jordan loop is closed. -/
theorem IsJordanLoop.isClosed_range (hγ : IsJordanLoop γ) : IsClosed (range γ) :=
  hγ.isCompact_range.isClosed

/-- The Jordan curve theorem for a Jordan loop: the interior region and an unbounded set split the
complement of the trace. -/
theorem IsJordanLoop.exists_isJordanSplit (hγ : IsJordanLoop γ) :
    ∃ B, PaperLib.GraphMinor.Surface.IsJordanSplit (range γ) (interiorRegion γ) B ∧
      Bornology.IsBounded (interiorRegion γ) ∧ ¬ Bornology.IsBounded B := by
  obtain ⟨A, B, hsplit, hA, hB⟩ := PaperLib.GraphMinor.Surface.jordan_plane hγ.isOArc
  have hcomp := hsplit.2.1
  have hmem : ∀ x, x ∉ range γ →
      connectedComponentIn (range γ)ᶜ x = A ∨ connectedComponentIn (range γ)ᶜ x = B := by
    intro x hx
    have : connectedComponentIn (univ \ range γ) x ∈
        PaperLib.GraphMinor.Surface.componentsIn (univ \ range γ) := ⟨x, ⟨trivial, hx⟩, rfl⟩
    rw [hcomp] at this
    simpa [compl_eq_univ_sdiff] using this
  have hAmem : A ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ range γ) := by
    rw [hcomp]; exact Or.inl rfl
  obtain ⟨a, ha, rfl⟩ := hAmem
  have hAeq : interiorRegion γ = connectedComponentIn (univ \ range γ) a := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rcases hmem x hx with h | h
      · rw [← h, compl_eq_univ_sdiff]
        exact mem_connectedComponentIn ⟨trivial, hx⟩
      · exact absurd (h ▸ hxb) hB
    · intro hx
      have hxF := connectedComponentIn_subset _ _ hx
      refine ⟨hxF.2, ?_⟩
      rwa [compl_eq_univ_sdiff, ← connectedComponentIn_eq hx]
  rw [hAeq]
  exact ⟨B, hsplit, hA, hB⟩

/-- The interior region of a Jordan loop is open. -/
theorem IsJordanLoop.isOpen_interiorRegion (hγ : IsJordanLoop γ) :
    IsOpen (interiorRegion γ) := by
  obtain ⟨B, hsplit, -, -⟩ := hγ.exists_isJordanSplit
  have hAmem : interiorRegion γ ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ range γ) := by
    rw [hsplit.2.1]; exact Or.inl rfl
  obtain ⟨a, -, ha⟩ := hAmem
  rw [← ha, ← compl_eq_univ_sdiff]
  exact hγ.isClosed_range.isOpen_compl.connectedComponentIn

/-- The frontier of the interior region of a Jordan loop is its trace. -/
theorem IsJordanLoop.frontier_interiorRegion (hγ : IsJordanLoop γ) :
    frontier (interiorRegion γ) = range γ := by
  obtain ⟨B, hsplit, -, -⟩ := hγ.exists_isJordanSplit
  exact hsplit.2.2.1

/-- The closure of the interior region of a Jordan loop adds the trace. -/
theorem IsJordanLoop.closure_interiorRegion (hγ : IsJordanLoop γ) :
    closure (interiorRegion γ) = interiorRegion γ ∪ range γ := by
  rw [closure_eq_interior_union_frontier, hγ.isOpen_interiorRegion.interior_eq,
    hγ.frontier_interiorRegion]

/-- Off the trace of a Jordan loop lies a set, disjoint from the interior region, whose closure
contains the trace. -/
theorem IsJordanLoop.exists_exterior (hγ : IsJordanLoop γ) :
    ∃ B : Set P, B ⊆ (range γ)ᶜ ∧ Disjoint B (interiorRegion γ) ∧ range γ ⊆ closure B := by
  obtain ⟨B, ⟨hne, hcomp, -, hfr⟩, -, -⟩ := hγ.exists_isJordanSplit
  have hBmem : B ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ range γ) := by
    rw [hcomp]; exact Or.inr rfl
  have hAmem : interiorRegion γ ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ range γ) := by
    rw [hcomp]; exact Or.inl rfl
  obtain ⟨b, -, rfl⟩ := hBmem
  obtain ⟨a, -, ha⟩ := hAmem
  refine ⟨connectedComponentIn (univ \ range γ) b,
    fun x hx => (connectedComponentIn_subset (univ \ range γ) b hx).2, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxB hxA
    rw [← ha] at hxA hne
    exact hne (by rw [connectedComponentIn_eq hxA, connectedComponentIn_eq hxB])
  · calc range γ = frontier (connectedComponentIn (univ \ range γ) b) := hfr.symm
      _ ⊆ _ := frontier_subset_closure

/-! ### Unit normals and closest points -/

/-- The rotation by a right angle is continuous. -/
theorem continuous_perp : Continuous perp := by
  unfold perp pt
  fun_prop

/-- The unit normal of a `C¹` curve is continuous. -/
theorem continuous_nrm (hC1 : ContDiff ℝ 1 γ) : Continuous (nrm γ) :=
  continuous_perp.comp (hC1.continuous_deriv le_rfl)

/-- Distances along a line through `p` in a unit direction `u`. -/
theorem dist_add_smul_add_smul (p u : P) (hu : ‖u‖ = 1) (a b : ℝ) :
    dist (p + a • u) (p + b • u) = |a - b| := by
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]

/-- A curve parametrized by arc length is `1`-Lipschitz. -/
theorem dist_le_of_norm_deriv (hC1 : ContDiff ℝ 1 γ) (hunit : ∀ s, ‖deriv γ s‖ = 1) (s t : ℝ) :
    dist (γ s) (γ t) ≤ |s - t| := by
  have hL : LipschitzWith 1 γ := lipschitzWith_of_nnNorm_deriv_le
    (hC1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, hunit]; simp
  simpa [Real.dist_eq] using hL.dist_le_mul s t

/-- A vector orthogonal to a unit vector `e` is a multiple of `perp e`. -/
theorem eq_smul_perp_of_inner_eq_zero {e v : P} (he : ‖e‖ = 1) (h : inner ℝ v e = 0) :
    v = inner ℝ v (perp e) • perp e := by
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  have hin : ∀ w : P, inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
    intro w
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hin] at h
  rw [hin]
  ext i
  fin_cases i
  · simp only [perp_zero, perp_one, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(v 0)) * he' + e 0 * h
  · simp only [perp_zero, perp_one, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(v 1)) * he' + e 1 * h

/-- A closest point of a differentiable curve to `y` sees `y` along the normal. -/
theorem eq_add_smul_nrm_of_closest (hdiff : Differentiable ℝ γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) {y : P} {t : ℝ} (h : ∀ u, dist y (γ t) ≤ dist y (γ u)) :
    y = γ t + inner ℝ (y - γ t) (nrm γ t) • nrm γ t := by
  have hd : HasDerivAt (fun u => ‖y - γ u‖ ^ 2) (2 * inner ℝ (y - γ t) (-deriv γ t)) t :=
    ((hasDerivAt_const t y).sub (hdiff t).hasDerivAt).norm_sq.congr_deriv (by simp)
  have hmin : IsLocalMin (fun u => ‖y - γ u‖ ^ 2) t := by
    refine Filter.Eventually.of_forall fun u => ?_
    have := h u
    rw [dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h0 := hmin.hasDerivAt_eq_zero hd
  rw [inner_neg_right] at h0
  have h1 : inner ℝ (y - γ t) (deriv γ t) = 0 := by linarith
  have := eq_smul_perp_of_inner_eq_zero (hunit t) h1
  rw [nrm, ← this]
  abel

/-- A Jordan loop has a closest point to every point. -/
theorem IsJordanLoop.exists_closest (hγ : IsJordanLoop γ) (y : P) :
    ∃ t, ∀ u, dist y (γ t) ≤ dist y (γ u) := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hγ.isCompact_range.exists_isMinOn (range_nonempty γ)
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨t, fun u => ht ⟨u, rfl⟩⟩

/-- Points of a Jordan loop near `γ s₀` have parameters near `s₀`, up to the period. -/
theorem IsJordanLoop.exists_localize (hγ : IsJordanLoop γ) (s₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ t, dist (γ t) (γ s₀) < ρ → ∃ t', |t' - s₀| < δ ∧ γ t' = γ t := by
  obtain ⟨hc, L, hL, hper, hinj⟩ := hγ
  set K := Icc (s₀ - L / 2) (s₀ + L / 2) ∩ {t | δ ≤ |t - s₀|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hnot : γ s₀ ∉ γ '' K := by
    rintro ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩, hu⟩
    obtain ⟨k, hk⟩ := exists_eq_add_of_injOn hL hper hinj hu
    simp only [mem_ofPred_eq] at hu3
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hk0
      nlinarith
    · simp only [Int.cast_zero, zero_mul, add_zero] at hk
      rw [hk, sub_self, abs_zero] at hu3
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hK.image hc).isClosed.isOpen_compl _ hnot
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  set t' := toIcoMod hL (s₀ - L / 2) t
  have ht' := toIcoMod_mem_Ico hL (s₀ - L / 2) t
  have hγt' : γ t' = γ t := periodic_toIcoMod hL hper _ t
  refine ⟨t', ?_, hγt'⟩
  by_contra hfar
  push Not at hfar
  refine hball (by rwa [mem_ball, hγt']) ⟨t', ⟨⟨ht'.1, by linarith [ht'.2]⟩, hfar⟩, rfl⟩

/-! ### The local picture near a point of the trace -/

/-- Near `x = γ s₀`, the unit disks centered at `γ s ± n s` for `s` near `s₀` miss the trace,
the trace consists of points `γ t` with `t` near `s₀`, and every other point lies in one of these
disks. -/
theorem exists_local_geometry (hγ : IsJordanLoop γ) (hC1 : ContDiff ℝ 1 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hR : HasRollingDisks γ) (s₀ : ℝ) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∃ δ > 0, δ ≤ ρ / 2 ∧ ∃ r > 0, r ≤ ρ ∧
      (∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ s, |s - s₀| < δ →
        ball (γ s + τ • nrm γ s) 1 ∩ ball (γ s₀) ρ ⊆ (range γ)ᶜ) ∧
      (∀ y ∈ ball (γ s₀) r, y ∈ range γ → ∃ t, |t - s₀| < δ ∧ y = γ t) ∧
      (∀ y ∈ ball (γ s₀) r, y ∉ range γ → ∃ t, |t - s₀| < δ ∧ ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        dist y (γ t + τ • nrm γ t) < 1) := by
  obtain ⟨ε, hε, hroll⟩ := hR
  obtain ⟨ρ₁, hρ₁, hloc₁⟩ := hγ.exists_localize s₀ (half_pos hε)
  set ρ := min ρ₁ 1
  have hρ : 0 < ρ := lt_min hρ₁ one_pos
  set δ := min (ε / 2) (ρ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hρ)
  obtain ⟨ρ₂, hρ₂, hloc₂⟩ := hγ.exists_localize s₀ hδ
  set r := min (ρ₂ / 2) ρ
  have hr : 0 < r := lt_min (half_pos hρ₂) hρ
  have hrρ : r ≤ ρ := min_le_right _ _
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  refine ⟨ρ, hρ, hρ1, δ, hδ, min_le_right _ _, r, hr, hrρ, ?_, ?_, ?_⟩
  · rintro τ hτ s hs z ⟨hz1, hz2⟩ ⟨t, rfl⟩
    have : dist (γ t) (γ s₀) < ρ₁ := lt_of_lt_of_le hz2 (min_le_left _ _)
    obtain ⟨t', ht', hγt'⟩ := hloc₁ t this
    rw [← hγt'] at hz1
    have hs' : |s - s₀| < ε / 2 := lt_of_lt_of_le hs (min_le_left _ _)
    by_cases hts : t' = s
    · subst hts
      rw [mem_ball, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_nrm (hunit _)]
        at hz1
      rcases hτ with rfl | rfl <;> norm_num at hz1
    · have h1 : 0 < |t' - s| := abs_pos.2 (sub_ne_zero.2 hts)
      have h2 : |t' - s| < ε := by
        calc |t' - s| = |(t' - s₀) - (s - s₀)| := by ring_nf
          _ ≤ |t' - s₀| + |s - s₀| := abs_sub _ _
          _ < ε / 2 + ε / 2 := add_lt_add ht' hs'
          _ = ε := by ring
      obtain ⟨hp, hm⟩ := hroll s t' h1 h2
      rw [mem_ball] at hz1
      rcases hτ with rfl | rfl
      · rw [one_smul] at hz1; linarith
      · rw [neg_one_smul, ← sub_eq_add_neg] at hz1; linarith
  · rintro y hy ⟨t, rfl⟩
    obtain ⟨t', ht', hγt'⟩ :=
      hloc₂ t (lt_of_lt_of_le hy (le_trans (min_le_left _ _) (by linarith)))
    exact ⟨t', ht', hγt'.symm⟩
  · intro y hy hyF
    obtain ⟨t, ht⟩ := hγ.exists_closest y
    have hyx : dist y (γ s₀) < r := hy
    have hty : dist y (γ t) < r := lt_of_le_of_lt (ht s₀) hyx
    have htx : dist (γ t) (γ s₀) < ρ₂ := by
      calc dist (γ t) (γ s₀) ≤ dist (γ t) y + dist y (γ s₀) := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm]; exact add_lt_add hty hyx
        _ ≤ ρ₂ := by linarith [min_le_left (ρ₂ / 2) ρ]
    obtain ⟨t', ht', hγt'⟩ := hloc₂ t htx
    have hclose : ∀ u, dist y (γ t') ≤ dist y (γ u) := by rw [hγt']; exact ht
    have hdec := eq_add_smul_nrm_of_closest (hC1.differentiable one_ne_zero) hunit hclose
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, y = γ t' + μ • nrm γ t' := ⟨_, hdec⟩
    have hdist : ∀ a b : ℝ, dist (γ t' + a • nrm γ t') (γ t' + b • nrm γ t') = |a - b| :=
      dist_add_smul_add_smul _ _ (norm_nrm (hunit t'))
    have hμr : |μ| < r := by
      have h0 := hdist μ 0
      rw [zero_smul, add_zero, sub_zero, ← hμ, hγt'] at h0
      rw [← h0]; exact hty
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hyF ⟨t', by rw [hμ, zero_smul, add_zero]⟩
    refine ⟨t', ht', ?_⟩
    rw [hμ]
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hdist, abs_lt]
      rw [abs_of_neg hneg] at hμr
      constructor <;> linarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hdist, abs_lt]
      rw [abs_of_pos hpos] at hμr
      constructor <;> linarith

/-- Points at distance `l < ρ / 2` from `γ s` along `±n s` lie in the corresponding disk near
`γ s₀`. -/
theorem mem_ball_inter_ball (hC1 : ContDiff ℝ 1 γ) (hunit : ∀ s, ‖deriv γ s‖ = 1)
    {s₀ ρ δ : ℝ} (hρ1 : ρ ≤ 1) (hδρ : δ ≤ ρ / 2) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {s l : ℝ}
    (hs : |s - s₀| < δ) (hl0 : 0 < l) (hl : l < ρ / 2) :
    γ s + (τ * l) • nrm γ s ∈ ball (γ s + τ • nrm γ s) 1 ∩ ball (γ s₀) ρ := by
  have hτl : |τ * l| = l := by
    rcases hτ with rfl | rfl <;> simp [abs_of_pos hl0]
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_add_smul_add_smul _ _ (norm_nrm (hunit s))]
    rcases hτ with rfl | rfl
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · rw [mem_ball]
    calc dist (γ s + (τ * l) • nrm γ s) (γ s₀)
        ≤ dist (γ s + (τ * l) • nrm γ s) (γ s) + dist (γ s) (γ s₀) := dist_triangle _ _ _
      _ ≤ l + |s - s₀| := by
          gcongr
          · rw [dist_self_add_left, norm_smul, norm_nrm (hunit _), Real.norm_eq_abs, hτl, mul_one]
          · exact dist_le_of_norm_deriv hC1 hunit s s₀
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := by ring

/-- Near `x = γ s₀`, the disks on one side of the curve lie in the interior region and those on
the other side miss it. -/
theorem exists_local_side (hγ : IsJordanLoop γ) (hC1 : ContDiff ℝ 1 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hR : HasRollingDisks γ) (s₀ : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ρ > 0, ρ ≤ 1 ∧ ∃ δ > 0, δ ≤ ρ / 2 ∧ ∃ r > 0, r ≤ ρ ∧
      (∀ s, |s - s₀| < δ → ball (γ s + σ • nrm γ s) 1 ∩ ball (γ s₀) ρ ⊆ interiorRegion γ) ∧
      (∀ s, |s - s₀| < δ →
        Disjoint (ball (γ s + (-σ) • nrm γ s) 1 ∩ ball (γ s₀) ρ) (interiorRegion γ)) ∧
      (∀ y ∈ ball (γ s₀) r, y ∈ range γ → ∃ t, |t - s₀| < δ ∧ y = γ t) ∧
      (∀ y ∈ ball (γ s₀) r, y ∉ range γ → ∃ t, |t - s₀| < δ ∧
        (dist y (γ t + σ • nrm γ t) < 1 ∨ dist y (γ t + (-σ) • nrm γ t) < 1)) := by
  obtain ⟨ρ, hρ, hρ1, δ, hδ, hδρ, r, hr, hrρ, hG1, hG2, hG3⟩ :=
    exists_local_geometry hγ hC1 hunit hR s₀
  set A := interiorRegion γ with hAdef
  set p : ℝ → P := fun τ => γ s₀ + (τ * (ρ / 4)) • nrm γ s₀ with hpdef
  have hpF : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → p τ ∉ range γ := fun τ hτ =>
    hG1 τ hτ s₀ (by simpa using hδ)
      (mem_ball_inter_ball hC1 hunit hρ1 hδρ hτ (by simpa using hδ) (by positivity)
        (by linarith))
  have hcomp : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ s, |s - s₀| < δ →
      ball (γ s + τ • nrm γ s) 1 ∩ ball (γ s₀) ρ ⊆ connectedComponentIn (range γ)ᶜ (p τ) := by
    intro τ hτ s hs
    set S := (fun q : ℝ × ℝ => γ q.1 + (τ * q.2) • nrm γ q.1) ''
      (Ioo (s₀ - δ) (s₀ + δ) ×ˢ Ioo 0 (ρ / 2)) with hSdef
    have hcont : Continuous (fun q : ℝ × ℝ => γ q.1 + (τ * q.2) • nrm γ q.1) :=
      (hC1.continuous.comp continuous_fst).add
        ((continuous_const.mul continuous_snd).smul ((continuous_nrm hC1).comp continuous_fst))
    have hSpre : IsPreconnected S :=
      ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ hcont.continuousOn
    have hmemS : ∀ s', |s' - s₀| < δ → ∀ l, 0 < l → l < ρ / 2 →
        γ s' + (τ * l) • nrm γ s' ∈ S := by
      intro s' hs' l hl0 hl
      rw [abs_lt] at hs'
      exact ⟨(s', l), ⟨⟨by linarith, by linarith⟩, ⟨hl0, hl⟩⟩, rfl⟩
    have hSF : S ⊆ (range γ)ᶜ := by
      rintro _ ⟨⟨s', l⟩, ⟨⟨hs1, hs2⟩, ⟨hl0, hl⟩⟩, rfl⟩
      have hs' : |s' - s₀| < δ := by rw [abs_lt]; constructor <;> linarith
      exact hG1 τ hτ s' hs' (mem_ball_inter_ball hC1 hunit hρ1 hδρ hτ hs' hl0 hl)
    have hpS : p τ ∈ S := hmemS s₀ (by simpa using hδ) _ (by positivity) (by linarith)
    have hpre : IsPreconnected (ball (γ s + τ • nrm γ s) 1 ∩ ball (γ s₀) ρ) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hq := mem_ball_inter_ball hC1 hunit hρ1 hδρ hτ hs (l := ρ / 4) (by positivity)
      (by linarith)
    have hU := IsPreconnected.union _ hq (hmemS s hs _ (by positivity) (by linarith)) hpre hSpre
    exact subset_union_left.trans
      (hU.subset_connectedComponentIn (Or.inr hpS) (union_subset (hG1 τ hτ s hs) hSF))
  have hiff : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ s, |s - s₀| < δ →
      ∀ z ∈ ball (γ s + τ • nrm γ s) 1 ∩ ball (γ s₀) ρ, (z ∈ A ↔ p τ ∈ A) := by
    intro τ hτ s hs z hz
    have hz' := hcomp τ hτ s hs hz
    have hzF : z ∉ range γ := connectedComponentIn_subset _ _ hz'
    rw [hAdef]
    simp only [interiorRegion, mem_ofPred_eq]
    rw [← connectedComponentIn_eq hz']
    exact ⟨fun h => ⟨hpF τ hτ, h.2⟩, fun h => ⟨hzF, h.2⟩⟩
  have hall : ∀ y ∈ ball (γ s₀) r, y ∉ range γ →
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ (y ∈ A ↔ p τ ∈ A) := by
    intro y hy hyF
    obtain ⟨t, ht, τ, hτ, hyt⟩ := hG3 y hy hyF
    exact ⟨τ, hτ, hiff τ hτ t ht y ⟨hyt, lt_of_lt_of_le hy hrρ⟩⟩
  have hx : γ s₀ ∈ range γ := ⟨s₀, rfl⟩
  have hnotboth : ¬ (p 1 ∈ A ∧ p (-1) ∈ A) := by
    rintro ⟨h1, h2⟩
    obtain ⟨B, hBF, hBA, hFB⟩ := hγ.exists_exterior
    obtain ⟨b, hb, hxb⟩ := Metric.mem_closure_iff.1 (hFB hx) r hr
    have hbF := hBF hb
    obtain ⟨τ, hτ, hiffb⟩ := hall b (by rw [mem_ball, dist_comm]; exact hxb) hbF
    have hbA : b ∈ A := by rcases hτ with rfl | rfl <;> [exact hiffb.2 h1; exact hiffb.2 h2]
    exact Set.disjoint_left.1 hBA hb hbA
  have hnotnone : ¬ (p 1 ∉ A ∧ p (-1) ∉ A) := by
    rintro ⟨h1, h2⟩
    have hxA : γ s₀ ∈ closure A := by
      rw [hAdef, hγ.closure_interiorRegion]; exact Or.inr hx
    obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.1 hxA r hr
    obtain ⟨τ, hτ, hiffa⟩ := hall a (by rw [mem_ball, dist_comm]; exact hxa) ha.1
    rcases hτ with rfl | rfl <;> [exact h1 (hiffa.1 ha); exact h2 (hiffa.1 ha)]
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → p σ ∈ A → p (-σ) ∉ A →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ρ > 0, ρ ≤ 1 ∧ ∃ δ > 0, δ ≤ ρ / 2 ∧ ∃ r > 0, r ≤ ρ ∧
      (∀ s, |s - s₀| < δ → ball (γ s + σ • nrm γ s) 1 ∩ ball (γ s₀) ρ ⊆ A) ∧
      (∀ s, |s - s₀| < δ → Disjoint (ball (γ s + (-σ) • nrm γ s) 1 ∩ ball (γ s₀) ρ) A) ∧
      (∀ y ∈ ball (γ s₀) r, y ∈ range γ → ∃ t, |t - s₀| < δ ∧ y = γ t) ∧
      (∀ y ∈ ball (γ s₀) r, y ∉ range γ → ∃ t, |t - s₀| < δ ∧
        (dist y (γ t + σ • nrm γ t) < 1 ∨ dist y (γ t + (-σ) • nrm γ t) < 1)) := by
    intro σ hσ hpσ hpσ'
    have hσ' : -σ = 1 ∨ -σ = -1 := by
      rcases hσ with rfl | rfl <;> norm_num
    refine ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, hδρ, r, hr, hrρ, ?_, ?_, hG2, ?_⟩
    · intro s hs z hz
      exact (hiff σ hσ s hs z hz).2 hpσ
    · intro s hs
      rw [Set.disjoint_left]
      intro z hz hzA
      exact hpσ' ((hiff (-σ) hσ' s hs z hz).1 hzA)
    · intro y hy hyF
      obtain ⟨t, ht, τ, hτ, hyt⟩ := hG3 y hy hyF
      refine ⟨t, ht, ?_⟩
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp_all
  by_cases h1 : p 1 ∈ A
  · have h2 : p (-1) ∉ A := fun h2 => hnotboth ⟨h1, h2⟩
    exact key 1 (Or.inl rfl) h1 h2
  · have h2 : p (-1) ∈ A := by
      by_contra h2
      exact hnotnone ⟨h1, h2⟩
    exact key (-1) (Or.inr rfl) h2 (by rwa [neg_neg])

/-! ### The two sides -/

/-- Near every parameter `s₀`, one side `σ n` of the curve points into the interior region and the
other side out of its closure, uniformly for nearby parameters. -/
theorem exists_local_side_uniform (hγ : IsJordanLoop γ) (hC1 : ContDiff ℝ 1 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hR : HasRollingDisks γ) (s₀ : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ η > 0, ∀ s, |s - s₀| < η → ∀ l, 0 < l → l < η →
      γ s + (σ * l) • nrm γ s ∈ interiorRegion γ ∧
        γ s - (σ * l) • nrm γ s ∉ closure (interiorRegion γ) := by
  obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, hδρ, r, hr, hrρ, hS1, hS2, -, -⟩ :=
    exists_local_side hγ hC1 hunit hR s₀
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ, δ, hδ, fun s hs l hl0 hl => ⟨?_, ?_⟩⟩
  · exact hS1 s hs (mem_ball_inter_ball hC1 hunit hρ1 hδρ hσ hs hl0 (by linarith))
  · have hmem := mem_ball_inter_ball hC1 hunit hρ1 hδρ hσ' hs hl0 (l := l) (by linarith)
    have e : γ s - (σ * l) • nrm γ s = γ s + (-σ * l) • nrm γ s := by
      rw [neg_mul, neg_smul, sub_eq_add_neg]
    rw [e]
    have hd := (hS2 s hs).closure_right (isOpen_ball.inter isOpen_ball)
    exact Set.disjoint_left.1 hd hmem

/-- One side of the curve is the interior region and the other the exterior, uniformly. -/
theorem exists_side {γ : ℝ → P} (hγ : IsJordanLoop γ) (hC1 : ContDiff ℝ 1 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hR : HasRollingDisks γ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      γ s + (σ * l) • nrm γ s ∈ interiorRegion γ ∧
        γ s - (σ * l) • nrm γ s ∉ closure (interiorRegion γ) := by
  set Q : ℝ → ℝ → Prop := fun σ s₀ => ∃ η > 0, ∀ s, |s - s₀| < η → ∀ l, 0 < l → l < η →
      γ s + (σ * l) • nrm γ s ∈ interiorRegion γ ∧
        γ s - (σ * l) • nrm γ s ∉ closure (interiorRegion γ) with hQ
  have hex : ∀ s₀, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Q σ s₀ :=
    exists_local_side_uniform hγ hC1 hunit hR
  have huniq : ∀ s₀, Q 1 s₀ → ¬ Q (-1) s₀ := by
    rintro s₀ ⟨η, hη, h⟩ ⟨η', hη', h'⟩
    set l := min η η' / 2
    have hldef : l = min η η' / 2 := rfl
    have hm : 0 < min η η' := lt_min hη hη'
    have hl0 : 0 < l := by positivity
    have hl : l < η := by have := min_le_left η η'; linarith
    have hl' : l < η' := by have := min_le_right η η'; linarith
    have h1 := (h s₀ (by simpa using hη) l hl0 hl).1
    have h2 := (h' s₀ (by simpa using hη') l hl0 hl').2
    rw [neg_mul, neg_smul, sub_neg_eq_add] at h2
    exact h2 (subset_closure h1)
  have hopen : ∀ σ, IsOpen {s₀ | Q σ s₀} := by
    intro σ
    rw [Metric.isOpen_iff]
    rintro s₀ ⟨η, hη, h⟩
    refine ⟨η / 2, half_pos hη, fun s₁ hs₁ => ⟨η / 2, half_pos hη, fun s hs l hl0 hl => ?_⟩⟩
    rw [mem_ball, Real.dist_eq] at hs₁
    refine h s ?_ l hl0 (by linarith)
    calc |s - s₀| = |(s - s₁) + (s₁ - s₀)| := by ring_nf
      _ ≤ |s - s₁| + |s₁ - s₀| := abs_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hs hs₁
      _ = η := by ring
  have hcompl : {s₀ | Q 1 s₀}ᶜ = {s₀ | Q (-1) s₀} := by
    ext s₀
    simp only [mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨σ, hσ, hQσ⟩ := hex s₀
      rcases hσ with rfl | rfl
      · exact absurd hQσ h
      · exact hQσ
    · exact fun h h1 => huniq s₀ h1 h
  have hclopen : IsClopen {s₀ | Q 1 s₀} :=
    ⟨by rw [← isOpen_compl_iff, hcompl]; exact hopen (-1), hopen 1⟩
  have hall : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, Q σ s := by
    rcases isClopen_iff.1 hclopen with h | h
    · refine ⟨-1, Or.inr rfl, fun s => ?_⟩
      have : s ∈ {s₀ | Q 1 s₀}ᶜ := by rw [h]; exact notMem_empty s
      rwa [hcompl] at this
    · exact ⟨1, Or.inl rfl, fun s => by
        have : s ∈ {s₀ | Q 1 s₀} := by rw [h]; trivial
        exact this⟩
  obtain ⟨σ, hσ, hQσ⟩ := hall
  refine ⟨σ, hσ, fun s => ?_⟩
  obtain ⟨η, hη, h⟩ := hQσ s
  filter_upwards [Ioo_mem_nhdsGT hη] with l hl
  exact h s (by simpa using hη) l hl.1 hl.2

/-! ### Local drawability -/

/-- One drawing step. -/
theorem drawableWith_op (op : Set P → Set P) (W : Set P) : DrawableWith op (op W) :=
  ⟨1, le_rfl, fun _ => W, stageWith_one _ _⟩

/-- One drawing step followed by one erasing step. -/
theorem drawableWith_op_diff (op : Set P → Set P) (W₀ W₁ : Set P) :
    DrawableWith op (op W₀ \ op W₁) :=
  ⟨2, by norm_num, fun k => if k = 0 then W₀ else W₁, by simp [stageWith]⟩

/-- Away from the trace, the interior region and its closure agree near each point with the
plane or with the empty set. -/
theorem exists_nhds_of_notMem_range (hγ : IsJordanLoop γ) (op : Set P → Set P)
    (hempty : op ∅ = ∅) (huniv : op univ = univ) {S : Set P} (hAS : interiorRegion γ ⊆ S)
    (hSA : S ⊆ closure (interiorRegion γ)) {x : P} (hx : x ∉ range γ) :
    ∃ U ∈ 𝓝 x, ∃ D, DrawableWith op D ∧ U ∩ S = U ∩ D := by
  by_cases hxA : x ∈ interiorRegion γ
  · refine ⟨interiorRegion γ, hγ.isOpen_interiorRegion.mem_nhds hxA, univ,
      huniv ▸ drawableWith_op op univ, ?_⟩
    rw [inter_univ, inter_eq_left.2 hAS]
  · have hxc : x ∉ closure (interiorRegion γ) := by
      rw [hγ.closure_interiorRegion]
      rintro (h | h) <;> contradiction
    refine ⟨(closure (interiorRegion γ))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxc, ∅,
      hempty ▸ drawableWith_op op ∅, ?_⟩
    rw [inter_empty, ← disjoint_iff_inter_eq_empty, disjoint_compl_left_iff_subset]
    exact hSA

/-- A point of a closed unit disk inside an open ball is in the closure of the part of the open
unit disk inside the ball. -/
theorem mem_closure_ball_inter_ball {c x y : P} {ρ : ℝ} (hy : y ∈ ball x ρ)
    (hc : dist y c ≤ 1) : y ∈ closure (ball c 1 ∩ ball x ρ) := by
  have := isOpen_ball.inter_closure ⟨hy, by rw [closure_ball c one_ne_zero]; exact hc⟩
  rwa [inter_comm] at this

/-- Regions bounded by a Jordan loop with rolling disks are locally drawable with open and with
closed unit disks, as in Theorem 4.2 of arXiv:2004.01049: near a point `γ s₀` of the trace, the
closed region is the union of the closed unit disks centered at `γ s + σ n s`, `s` near `s₀`, and
the plane minus the open unit disks centered at `γ s - σ n s`; the open region is the union of the
open disks centered at `γ s + σ n s`, and the plane minus the closed disks centered at
`γ s - σ n s`. -/
theorem locallyDrawable_of_hasRollingDisks {γ : ℝ → P} (hγ : IsJordanLoop γ)
    (hC1 : ContDiff ℝ 1 γ) (hunit : ∀ s, ‖deriv γ s‖ = 1) (hR : HasRollingDisks γ) :
    LocallyDrawable (interiorRegion γ) ∧ LocallyDrawableLe (interiorRegion γ) ∧
      LocallyDrawable (closure (interiorRegion γ)) ∧
        LocallyDrawableLe (closure (interiorRegion γ)) := by
  set A := interiorRegion γ with hAdef
  have hAo : IsOpen A := hγ.isOpen_interiorRegion
  have hcl : closure A = A ∪ range γ := hγ.closure_interiorRegion
  have hAF : ∀ y ∈ A, y ∉ range γ := fun y hy => hy.1
  -- the local data at a point of the trace
  have hloc : ∀ s₀ : ℝ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ρ > 0, ρ ≤ 1 ∧ ∃ δ > 0, ∃ r > 0,
      r ≤ ρ ∧
      (∀ s, |s - s₀| < δ → ball (γ s + σ • nrm γ s) 1 ∩ ball (γ s₀) ρ ⊆ A) ∧
      (∀ s, |s - s₀| < δ → Disjoint (ball (γ s + (-σ) • nrm γ s) 1 ∩ ball (γ s₀) ρ) A) ∧
      (∀ y ∈ ball (γ s₀) r, y ∈ range γ → ∃ t, |t - s₀| < δ ∧ y = γ t) ∧
      (∀ y ∈ ball (γ s₀) r, y ∉ range γ → ∃ t, |t - s₀| < δ ∧
        (dist y (γ t + σ • nrm γ t) < 1 ∨ dist y (γ t + (-σ) • nrm γ t) < 1)) := by
    intro s₀
    obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, -, r, hr, hrρ, h⟩ := exists_local_side hγ hC1 hunit hR s₀
    exact ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, r, hr, hrρ, h⟩
  have hdist1 : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → ∀ t, dist (γ t) (γ t + τ • nrm γ t) = 1 := by
    intro τ hτ t
    rw [dist_self_add_right, norm_smul, norm_nrm (hunit _), mul_one]
    rcases hτ with rfl | rfl <;> simp
  have hmemU : ∀ {x y : P} {r : ℝ}, r ≤ 1 → y ∈ ball x r → y ∈ ball x 1 :=
    fun hr hy => ball_subset_ball hr hy
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  -- open region, open disks
  · by_cases hx : x ∈ range γ
    swap
    · exact exists_nhds_of_notMem_range hγ N N_empty N_univ le_rfl subset_closure hx
    obtain ⟨s₀, rfl⟩ := hx
    obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, r, hr, hrρ, hS1, hS2, hG2, hG3⟩ := hloc s₀
    refine ⟨ball (γ s₀) r, ball_mem_nhds _ hr,
      N ((fun s => γ s + σ • nrm γ s) '' {s | |s - s₀| < δ}), drawableWith_op _ _, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_N, exists_mem_image, mem_ofPred_eq, and_congr_right_iff]
    intro hy
    constructor
    · intro hyA
      obtain ⟨t, ht, h | h⟩ := hG3 y hy (hAF y hyA)
      · exact ⟨t, ht, h⟩
      · exact absurd hyA (Set.disjoint_left.1 (hS2 t ht) ⟨h, ball_subset_ball hrρ hy⟩)
    · rintro ⟨s, hs, h⟩
      exact hS1 s hs ⟨h, ball_subset_ball hrρ hy⟩
  -- open region, closed disks
  · by_cases hx : x ∈ range γ
    swap
    · exact exists_nhds_of_notMem_range hγ Nle Nle_empty Nle_univ le_rfl subset_closure hx
    obtain ⟨s₀, rfl⟩ := hx
    obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, r, hr, hrρ, hS1, hS2, hG2, hG3⟩ := hloc s₀
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨ball (γ s₀) r, ball_mem_nhds _ hr,
      Nle {γ s₀} \ Nle ((fun s => γ s + (-σ) • nrm γ s) '' {s | |s - s₀| < δ}),
      drawableWith_op_diff _ _ _, ?_⟩
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_Nle, mem_singleton_iff, exists_eq_left,
      exists_mem_image, mem_ofPred_eq, and_congr_right_iff, not_exists, not_and, not_le]
    intro hy
    have hy1 : dist y (γ s₀) ≤ 1 := (hmemU (hrρ.trans hρ1) hy).le
    constructor
    · intro hyA
      refine ⟨hy1, fun s hs => ?_⟩
      by_contra hle
      push Not at hle
      have hcl' := mem_closure_ball_inter_ball (ball_subset_ball hrρ hy) hle
      exact Set.disjoint_left.1 ((hS2 s hs).closure_left hAo) hcl' hyA
    · rintro ⟨-, hfar⟩
      by_cases hyF : y ∈ range γ
      · obtain ⟨t, ht, rfl⟩ := hG2 y hy hyF
        have := hfar t ht
        rw [hdist1 _ hσ' t] at this
        exact absurd this (lt_irrefl 1)
      · obtain ⟨t, ht, h | h⟩ := hG3 y hy hyF
        · exact hS1 t ht ⟨h, ball_subset_ball hrρ hy⟩
        · exact absurd (hfar t ht) (not_lt.2 h.le)
  -- closed region, open disks
  · by_cases hx : x ∈ range γ
    swap
    · exact exists_nhds_of_notMem_range hγ N N_empty N_univ subset_closure le_rfl hx
    obtain ⟨s₀, rfl⟩ := hx
    obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, r, hr, hrρ, hS1, hS2, hG2, hG3⟩ := hloc s₀
    refine ⟨ball (γ s₀) r, ball_mem_nhds _ hr,
      N {γ s₀} \ N ((fun s => γ s + (-σ) • nrm γ s) '' {s | |s - s₀| < δ}),
      drawableWith_op_diff _ _ _, ?_⟩
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_N, mem_singleton_iff, exists_eq_left,
      exists_mem_image, mem_ofPred_eq, and_congr_right_iff, not_exists, not_and, not_lt]
    intro hy
    have hy1 : dist y (γ s₀) < 1 := hmemU (hrρ.trans hρ1) hy
    constructor
    · intro hyA
      refine ⟨hy1, fun s hs => ?_⟩
      by_contra hlt
      push Not at hlt
      have hd := (hS2 s hs).closure_right (isOpen_ball.inter isOpen_ball)
      exact Set.disjoint_left.1 hd ⟨hlt, ball_subset_ball hrρ hy⟩ hyA
    · rintro ⟨-, hfar⟩
      by_cases hyF : y ∈ range γ
      · rw [hcl]; exact Or.inr hyF
      · obtain ⟨t, ht, h | h⟩ := hG3 y hy hyF
        · exact subset_closure (hS1 t ht ⟨h, ball_subset_ball hrρ hy⟩)
        · exact absurd (hfar t ht) (not_le.2 h)
  -- closed region, closed disks
  · by_cases hx : x ∈ range γ
    swap
    · exact exists_nhds_of_notMem_range hγ Nle Nle_empty Nle_univ subset_closure le_rfl hx
    obtain ⟨s₀, rfl⟩ := hx
    obtain ⟨σ, hσ, ρ, hρ, hρ1, δ, hδ, r, hr, hrρ, hS1, hS2, hG2, hG3⟩ := hloc s₀
    refine ⟨ball (γ s₀) r, ball_mem_nhds _ hr,
      Nle ((fun s => γ s + σ • nrm γ s) '' {s | |s - s₀| < δ}), drawableWith_op _ _, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_Nle, exists_mem_image, mem_ofPred_eq, and_congr_right_iff]
    intro hy
    constructor
    · intro hyA
      rw [hcl] at hyA
      rcases hyA with hyA | hyF
      · obtain ⟨t, ht, h | h⟩ := hG3 y hy (hAF y hyA)
        · exact ⟨t, ht, h.le⟩
        · exact absurd hyA (Set.disjoint_left.1 (hS2 t ht) ⟨h, ball_subset_ball hrρ hy⟩)
      · obtain ⟨t, ht, rfl⟩ := hG2 y hy hyF
        exact ⟨t, ht, (hdist1 σ hσ t).le⟩
    · rintro ⟨s, hs, h⟩
      exact closure_mono (hS1 s hs) (mem_closure_ball_inter_ball (ball_subset_ball hrρ hy) h)

end Drawable
