module

public import Drawable.Curve
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Order.Monotone.Union
public import Mathlib.Topology.Order.Compact

/-! # The rolling-disk property

Lemma 4.1 of arXiv:2004.01049: along a curve parametrized by arc length with signed curvature of
absolute value below one, the two unit circles tangent to the curve at `γ s₀`, centered at
`γ s₀ ± n s₀`, meet the curve near `s₀` only at `γ s₀`, with a neighbourhood size independent of
`s₀`. The proof studies `f t = ‖γ t - c‖ ^ 2` for a center `c = γ s₀ ± n s₀`: its derivative
`2 ⟪γ' t, γ t - c⟫` vanishes at `s₀` and has derivative `2 + 2 ⟪γ'' t, γ t - c⟫`, which is
positive near `s₀` because `‖γ''‖ = |k| < 1`. The same argument allows finitely many parameters
where the curve is only `C¹`, which covers concatenations of segments and circular arcs of
radius greater than one.
-/

@[expose] public section

noncomputable section

open Set Metric Topology

namespace Drawable

theorem inner_coordinates (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem inner_self_perp (e : P) : inner ℝ e (perp e) = 0 := by
  rw [inner_coordinates]
  simp only [perp_zero, perp_one]
  ring

/-- A vector orthogonal to a unit vector `e` in the plane is a multiple of `perp e`. -/
theorem norm_eq_abs_inner_perp {e v : P} (he : ‖e‖ = 1) (hv : inner ℝ v e = 0) :
    ‖v‖ = |inner ℝ v (perp e)| := by
  have he' : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    simpa [he] using (norm_sq_coordinates e).symm
  rw [inner_coordinates] at hv
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, norm_sq_coordinates, inner_coordinates]
  simp only [perp_zero, perp_one]
  calc
    _ = ((v 0) ^ 2 + (v 1) ^ 2) * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [he', mul_one]
    _ = (-(v 0 * e 1) + v 1 * e 0) ^ 2 + (v 0 * e 0 + v 1 * e 1) ^ 2 := by ring
    _ = _ := by rw [hv]; ring

theorem norm_nrm {γ : ℝ → P} {s : ℝ} (h : ‖deriv γ s‖ = 1) : ‖nrm γ s‖ = 1 := by
  rw [nrm, norm_perp, h]

/-- A continuous function on a closed interval whose derivative is positive off a finite set is
strictly increasing. -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {g g' : ℝ → ℝ} {J : Set ℝ} (hJ : J.Finite)
    {u v : ℝ} (hg : ContinuousOn g (Icc u v))
    (hd : ∀ x ∈ Ioo u v, x ∉ J → HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Ioo u v, x ∉ J → 0 < g' x) : StrictMonoOn g (Icc u v) := by
  induction J, hJ using Set.Finite.induction_on generalizing u v with
  | empty =>
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u v) hg (f' := g') ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact (hd x hx (notMem_empty x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hpos x hx (notMem_empty x)
  | @insert p J _ _ ih =>
    by_cases hp : p ∈ Ioo u v
    · have h₁ : StrictMonoOn g (Icc u p) := by
        refine ih (hg.mono (Icc_subset_Icc_right hp.2.le)) ?_ ?_
        · intro x hx hxJ
          refine hd x ⟨hx.1, hx.2.trans hp.2⟩ ?_
          rintro (rfl | h)
          · exact lt_irrefl _ hx.2
          · exact hxJ h
        · intro x hx hxJ
          refine hpos x ⟨hx.1, hx.2.trans hp.2⟩ ?_
          rintro (rfl | h)
          · exact lt_irrefl _ hx.2
          · exact hxJ h
      have h₂ : StrictMonoOn g (Icc p v) := by
        refine ih (hg.mono (Icc_subset_Icc_left hp.1.le)) ?_ ?_
        · intro x hx hxJ
          refine hd x ⟨hp.1.trans hx.1, hx.2⟩ ?_
          rintro (rfl | h)
          · exact lt_irrefl _ hx.1
          · exact hxJ h
        · intro x hx hxJ
          refine hpos x ⟨hp.1.trans hx.1, hx.2⟩ ?_
          rintro (rfl | h)
          · exact lt_irrefl _ hx.1
          · exact hxJ h
      have := h₁.union h₂ (isGreatest_Icc hp.1.le) (isLeast_Icc hp.2.le)
      rwa [Icc_union_Icc_eq_Icc hp.1.le hp.2.le] at this
    · refine ih hg ?_ ?_
      · intro x hx hxJ
        refine hd x hx ?_
        rintro (rfl | h)
        · exact hp hx
        · exact hxJ h
      · intro x hx hxJ
        refine hpos x hx ?_
        rintro (rfl | h)
        · exact hp hx
        · exact hxJ h

/-- Along a unit-speed curve that is twice differentiable at an interior point of an interval
of unit speed, the acceleration is orthogonal to the velocity and its length is the absolute
value of the signed curvature. -/
theorem norm_deriv_deriv_eq_abs_curv {γ : ℝ → P} {U : Set ℝ} (hU : IsOpen U)
    (hunit : ∀ t ∈ U, ‖deriv γ t‖ = 1) {t : ℝ} (ht : t ∈ U)
    (h2 : DifferentiableAt ℝ (deriv γ) t) :
    inner ℝ (deriv (deriv γ) t) (deriv γ t) = 0 ∧ ‖deriv (deriv γ) t‖ = |curv γ t| := by
  have hd := h2.hasDerivAt
  have h₁ := hd.inner ℝ hd
  have hconst : (fun x => inner ℝ (deriv γ x) (deriv γ x)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hU.mem_nhds ht] with x hx
    rw [real_inner_self_eq_norm_sq, hunit x hx, one_pow]
  have h₀ : HasDerivAt (fun x => inner ℝ (deriv γ x) (deriv γ x)) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst
  have heq := h₁.unique h₀
  rw [real_inner_comm (deriv γ t)] at heq
  have horth : inner ℝ (deriv (deriv γ) t) (deriv γ t) = 0 := by
    rw [real_inner_comm]; linarith
  exact ⟨horth, norm_eq_abs_inner_perp (hunit t ht) horth⟩

/-- The core of Lemma 4.1 of arXiv:2004.01049. On an interval `[u, v]` where a curve is `C¹`
with unit speed and, off finitely many parameters, twice differentiable with
`|k| ≤ κ₀`, where `κ₀ (1 + (v - u)) < 1`, a unit circle tangent to the curve at `γ s` contains
no other point `γ t` of the interval in its closed disk. -/
theorem one_lt_dist_of_abs_curv_le {γ : ℝ → P} {J : Set ℝ} (hJ : J.Finite) {u v s κ₀ : ℝ}
    {c : P} (hs : s ∈ Icc u v) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ * (1 + (v - u)) < 1)
    (hd : ∀ t ∈ Icc u v, DifferentiableAt ℝ γ t) (hc : ContinuousOn (deriv γ) (Icc u v))
    (hunit : ∀ t ∈ Icc u v, ‖deriv γ t‖ = 1)
    (h2 : ∀ t ∈ Ioo u v, t ∉ J → DifferentiableAt ℝ (deriv γ) t ∧ |curv γ t| ≤ κ₀)
    (hcs : ‖γ s - c‖ = 1) (hcs' : inner ℝ (deriv γ s) (γ s - c) = 0) :
    ∀ t ∈ Icc u v, t ≠ s → 1 < dist (γ t) c := by
  -- distance bound from unit speed
  have hlip : ∀ t ∈ Icc u v, ‖γ t - c‖ ≤ 1 + (v - u) := by
    intro t ht
    have h := (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le hd
      (fun x hx => (hunit x hx).le) hs ht
    have hts : ‖t - s‖ ≤ v - u := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    calc ‖γ t - c‖ = ‖(γ t - γ s) + (γ s - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖γ t - γ s‖ + ‖γ s - c‖ := norm_add_le _ _
      _ ≤ 1 + (v - u) := by rw [hcs]; nlinarith
  -- the half derivative of `‖γ - c‖ ^ 2`
  set g : ℝ → ℝ := fun x => inner ℝ (deriv γ x) (γ x - c) with hg_def
  have hgc : ContinuousOn g (Icc u v) := by
    refine hc.inner ?_
    exact (fun x hx => (hd x hx).continuousAt.continuousWithinAt.sub continuousWithinAt_const)
  have hgmono : StrictMonoOn g (Icc u v) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos hJ hgc
      (g' := fun x => inner ℝ (deriv γ x) (deriv γ x) + inner ℝ (deriv (deriv γ) x) (γ x - c))
      ?_ ?_
    · intro x hx hxJ
      exact (h2 x hx hxJ).1.hasDerivAt.inner ℝ
        ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt.sub_const c)
    · intro x hx hxJ
      obtain ⟨hdx, hkx⟩ := h2 x hx hxJ
      have hn := (norm_deriv_deriv_eq_abs_curv isOpen_Ioo
        (fun y hy => hunit y (Ioo_subset_Icc_self hy)) hx hdx).2
      have hxI := Ioo_subset_Icc_self hx
      rw [real_inner_self_eq_norm_sq, hunit x hxI]
      have hb := abs_real_inner_le_norm (deriv (deriv γ) x) (γ x - c)
      rw [hn] at hb
      have h3 := hlip x hxI
      have : |curv γ x| * ‖γ x - c‖ ≤ κ₀ * (1 + (v - u)) :=
        mul_le_mul hkx h3 (norm_nonneg _) hκ₀
      have := (abs_le.1 hb).1
      nlinarith
  have hgs : g s = 0 := hcs'
  -- `‖γ - c‖ ^ 2`
  set h : ℝ → ℝ := fun x => inner ℝ (γ x - c) (γ x - c) with hh_def
  have hderiv : ∀ x ∈ Icc u v, HasDerivAt h (2 * g x) x := by
    intro x hx
    have hγx := (hd x hx).hasDerivAt.sub_const c
    have := hγx.inner ℝ hγx
    convert this using 1
    simp only [hg_def]
    rw [real_inner_comm (γ x - c)]
    ring
  have hhc : ContinuousOn h (Icc u v) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hhs : h s = 1 := by
    simp only [hh_def, real_inner_self_eq_norm_sq, hcs, one_pow]
  have hdist : ∀ t, dist (γ t) c ^ 2 = h t := by
    intro t
    simp only [hh_def, real_inner_self_eq_norm_sq, dist_eq_norm]
  intro t ht hts
  have key : 1 < h t := by
    rcases lt_or_gt_of_ne hts with hlt | hlt
    · -- `h` decreases on `[u, s]`
      have hanti : StrictMonoOn (fun x => -h x) (Icc u s) := by
        refine strictMonoOn_Icc_of_hasDerivAt_pos finite_empty
          ((hhc.mono (Icc_subset_Icc_right hs.2)).neg) (g' := fun x => -(2 * g x)) ?_ ?_
        · intro x hx _
          exact (hderiv x ⟨hx.1.le, hx.2.le.trans hs.2⟩).neg
        · intro x hx _
          have := hgmono ⟨hx.1.le, hx.2.le.trans hs.2⟩ hs hx.2
          rw [hgs] at this
          linarith
      have := hanti ⟨ht.1, hlt.le⟩ ⟨hs.1, le_rfl⟩ hlt
      simp only at this
      linarith
    · have hmono : StrictMonoOn h (Icc s v) := by
        refine strictMonoOn_Icc_of_hasDerivAt_pos finite_empty
          (hhc.mono (Icc_subset_Icc_left hs.1)) (g' := fun x => 2 * g x) ?_ ?_
        · intro x hx _
          exact hderiv x ⟨hs.1.trans hx.1.le, hx.2.le⟩
        · intro x hx _
          have := hgmono hs ⟨hs.1.trans hx.1.le, hx.2.le⟩ hx.1
          rw [hgs] at this
          linarith
      have := hmono ⟨le_rfl, hs.2⟩ ⟨hlt.le, ht.2⟩ hlt
      linarith
  rw [← hdist] at key
  nlinarith [dist_nonneg (x := γ t) (y := c)]

/-- The two centers `γ s ± n s` lie at distance one from `γ s` in the normal direction. -/
theorem rolling_centers {γ : ℝ → P} {s : ℝ} (h : ‖deriv γ s‖ = 1) :
    (‖γ s - (γ s + nrm γ s)‖ = 1 ∧ inner ℝ (deriv γ s) (γ s - (γ s + nrm γ s)) = 0) ∧
      (‖γ s - (γ s - nrm γ s)‖ = 1 ∧ inner ℝ (deriv γ s) (γ s - (γ s - nrm γ s)) = 0) := by
  have h₁ : γ s - (γ s + nrm γ s) = -nrm γ s := by abel
  have h₂ : γ s - (γ s - nrm γ s) = nrm γ s := by abel
  rw [h₁, h₂, norm_neg, inner_neg_right, norm_nrm h, nrm, inner_self_perp, neg_zero]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The rolling-disk property on `[u, v]` around `s`, from the core estimate applied to both
centers. -/
theorem rolling_of_abs_curv_le {γ : ℝ → P} {J : Set ℝ} (hJ : J.Finite) {u v s κ₀ : ℝ}
    (hs : s ∈ Icc u v) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ * (1 + (v - u)) < 1)
    (hd : ∀ t ∈ Icc u v, DifferentiableAt ℝ γ t) (hc : ContinuousOn (deriv γ) (Icc u v))
    (hunit : ∀ t ∈ Icc u v, ‖deriv γ t‖ = 1)
    (h2 : ∀ t ∈ Ioo u v, t ∉ J → DifferentiableAt ℝ (deriv γ) t ∧ |curv γ t| ≤ κ₀)
    {t : ℝ} (ht : t ∈ Icc u v) (hts : t ≠ s) :
    1 < dist (γ t) (γ s + nrm γ s) ∧ 1 < dist (γ t) (γ s - nrm γ s) := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := rolling_centers (hunit s hs)
  exact ⟨one_lt_dist_of_abs_curv_le hJ hs hκ₀ hκ hd hc hunit h2 h₁ h₁' t ht hts,
    one_lt_dist_of_abs_curv_le hJ hs hκ₀ hκ hd hc hunit h2 h₂ h₂' t ht hts⟩

/-- Lemma 4.1 of arXiv:2004.01049. Let `γ` be a `C²` curve parametrized by arc length on a
compact interval `[a, b]` with signed curvature of absolute value less than one. Then there is
`ε > 0`, independent of `s₀`, such that the unit circles centered at `γ s₀ ± n s₀`, which touch
the curve at `γ s₀`, enclose in their closed disks no point `γ s` with `0 < |s - s₀| < ε`. -/
theorem lemma_4_1 {γ : ℝ → P} {a b : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ s ∈ Icc a b, ‖deriv γ s‖ = 1) (hκ : ∀ s ∈ Icc a b, |curv γ s| < 1) :
    ∃ ε > 0, ∀ s₀ ∈ Icc a b, ∀ s ∈ Icc a b, 0 < |s - s₀| → |s - s₀| < ε →
      1 < dist (γ s) (γ s₀ + nrm γ s₀) ∧ 1 < dist (γ s) (γ s₀ - nrm γ s₀) := by
  rcases (Icc a b).eq_empty_or_nonempty with hI | hI
  · exact ⟨1, one_pos, fun s₀ hs₀ => by simp [hI] at hs₀⟩
  have hdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv (n := 1)).1 hγ |>.2.2
  have hdd : Differentiable ℝ (deriv γ) := hγ1.differentiable one_ne_zero
  have hcurv : Continuous (curv γ) := by
    have hn : Continuous (nrm γ) := by
      unfold nrm perp pt
      fun_prop
    exact (hγ1.continuous_deriv le_rfl).inner hn
  obtain ⟨s', hs'I, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hI (f := fun s => |curv γ s|) hcurv.abs.continuousOn
  have hκ₁ : |curv γ s'| < 1 := hκ s' hs'I
  set κ₀ := |curv γ s'| with hκ₀_def
  have hκ₀ : 0 ≤ κ₀ := abs_nonneg _
  refine ⟨(1 - κ₀) / 2, by linarith, ?_⟩
  intro s₀ hs₀ s hs hpos hlt
  set u := max a (s₀ - (1 - κ₀) / 2) with hu
  set v := min b (s₀ + (1 - κ₀) / 2) with hv
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hs₀' : s₀ ∈ Icc u v :=
    ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  rw [abs_lt] at hlt
  have hs' : s ∈ Icc u v :=
    ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have hvu : v - u ≤ 1 - κ₀ := by
    have := min_le_right b (s₀ + (1 - κ₀) / 2)
    have := le_max_right a (s₀ - (1 - κ₀) / 2)
    linarith
  have hκ' : κ₀ * (1 + (v - u)) < 1 := by nlinarith
  have hne : s ≠ s₀ := sub_ne_zero.1 (abs_pos.1 hpos)
  refine rolling_of_abs_curv_le finite_empty hs₀' hκ₀ hκ' (fun t _ => hdiff t)
    hdc.continuousOn (fun t ht => hunit t (hsub ht)) ?_ hs' hne
  intro t ht _
  exact ⟨hdd t, isMaxOn_iff.1 hmax t (hsub (Ioo_subset_Icc_self ht))⟩

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → P} {L : ℝ} (h : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have hf : (fun y => f (y + L)) = f := funext h
  rw [← deriv_comp_add_const, hf]

/-- A periodic `C²` curve parametrized by arc length with signed curvature of absolute value
less than one has the rolling-disk property of Lemma 4.1 of arXiv:2004.01049 for all
parameters. -/
theorem hasRollingDisks_of_contDiff {γ : ℝ → P} {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic γ L) (hγ : ContDiff ℝ 2 γ) (hunit : ∀ s, ‖deriv γ s‖ = 1)
    (hκ : ∀ s, |curv γ s| < 1) : HasRollingDisks γ := by
  obtain ⟨ε, hε, hR⟩ := lemma_4_1 (a := -1) (b := L + 1) hγ (fun s _ => hunit s)
    (fun s _ => hκ s)
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  intro s t hpos hlt
  set n := toIcoDiv hL 0 s
  have hs' := toIcoMod_mem_Ico hL 0 s
  rw [← self_sub_toIcoDiv_zsmul, zero_add] at hs'
  have hlt' := (abs_lt.1 (hlt.trans_le (min_le_right _ _)))
  have hsub : t - n • L - (s - n • L) = t - s := by abel
  have key := hR (s - n • L) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (t - n • L)
    ⟨by linarith [hs'.1, hlt'.1], by linarith [hs'.2, hlt'.2]⟩ (by rwa [hsub])
    (by rw [hsub]; exact hlt.trans_le (min_le_left _ _))
  have hn : nrm γ (s - n • L) = nrm γ s := by
    simp only [nrm, (periodic_deriv hper).sub_zsmul_eq]
  rwa [hn, hper.sub_zsmul_eq, hper.sub_zsmul_eq] at key

/-- A `C¹` curve parametrized by arc length that is a concatenation of segments and circular arcs
of radius at least `r > 1` has the rolling-disk property of Lemma 4.1 of arXiv:2004.01049 for
all parameters, junctions included. -/
theorem hasRollingDisks_of_piecewise {γ : ℝ → P} {r : ℝ} (hr : 1 < r) (hγ : ContDiff ℝ 1 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (hP : IsPiecewiseArcsAndSegments γ r) :
    HasRollingDisks γ := by
  obtain ⟨J, hJ, hJ2⟩ := hP
  refine ⟨(r - 1) / 4, by linarith, ?_⟩
  intro s t hpos hlt
  have hlt' := abs_lt.1 hlt
  have hκ : 1 / r * (1 + (s + (r - 1) / 4 - (s - (r - 1) / 4))) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  refine rolling_of_abs_curv_le (J := J ∩ Icc (s - (r - 1) / 4) (s + (r - 1) / 4))
    (hJ _ _) ⟨by linarith, by linarith⟩ (by positivity) hκ
    (fun x _ => hγ.differentiable one_ne_zero x) (hγ.continuous_deriv le_rfl).continuousOn
    (fun x _ => hunit x) ?_ ⟨by linarith, by linarith⟩ (sub_ne_zero.1 (abs_pos.1 hpos))
  intro x hx hxJ
  have hxJ' : x ∉ J := fun h => hxJ ⟨h, Ioo_subset_Icc_self hx⟩
  obtain ⟨hC2, -, hk⟩ := hJ2 x hxJ'
  exact ⟨(hC2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero, hk⟩

end Drawable
