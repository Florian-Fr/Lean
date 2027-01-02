import SphericalRips.RipsLawBand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The balancing exponential tilt

Manuscript, proof of Theorem `thm:join` and Section `sec:initial`. For a labeled tuple
`x : ι → ℝ^m` and nonnegative weights `q`, the *exponential tilt* by `w ∈ ℝ^m` is
`(T_w q)ᵢ = qᵢ e^{⟪w, xᵢ⟫} / Z(w)`, `Z(w) = ∑ⱼ qⱼ e^{⟪w, xⱼ⟫}` (`tiltVec`). It has the same
support as `q`. We call `q` *tiltable* (`IsTiltable`) if `q ≥ 0` and its support contains a
positive basis of `x`; in the band this holds for every positive dependence
(`isTiltable_of_isBal`).

* `exists_balancing`, `balancing_unique`: for tiltable `q` there is exactly one `w` for which
  `T_w q` is balanced; it minimizes `Z` (coercivity of `Z`, the manuscript's strict convexity
  argument is replaced by the monotonicity of `a ↦ a (e^a - 1)`).
* `balW x q` is this `w`, and `balTilt x q = T_{balW} q` is the *balancing tilt*:
  - `balTilt_isBal`: it is balanced;
  - `balTilt_pos_iff`, `balTilt_eq_zero_iff`: it has the same support as `q`;
  - `balTilt_eq_self`: it fixes balanced laws;
  - `balTilt_comp_equiv`, `balW_comp_equiv`: it commutes with relabelings (`S_N`-equivariance);
  - `continuousOn_balW`, `continuousOn_balTilt`: it is continuous in the tuple and the weights
    jointly, on the set of tiltable pairs (uniform coercivity near a positive basis,
    `IsPosBasis.eventually_ball`);
  - `balW_tiltVec`, `balTilt_tiltVec`, `tiltVec_tiltVec`: the tilt group law, used for the
    homeomorphism `Z_r × ℝ^d ≅ U` of Theorem `thm:join`.
-/

noncomputable section

open Finset Filter Topology Real
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-! ## The tilt -/

/-- The partition function `Z(w) = ∑ᵢ qᵢ e^{⟪w, xᵢ⟫}`. -/
def tiltZ (x : ι → Eu m) (q : ι → ℝ) (w : Eu m) : ℝ := ∑ i, q i * exp ⟪w, x i⟫

/-- The exponential tilt `T_w q`. -/
def tiltVec (x : ι → Eu m) (q : ι → ℝ) (w : Eu m) : ι → ℝ :=
  fun i => q i * exp ⟪w, x i⟫ / tiltZ x q w

/-- `q` is *tiltable* for `x`: nonnegative, with a positive basis of `x` in its support. -/
def IsTiltable (x : ι → Eu m) (q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∃ B, IsPosBasis x B ∧ ∀ i ∈ B, 0 < q i

variable {x : ι → Eu m} {q : ι → ℝ}

theorem tiltZ_zero (x : ι → Eu m) (q : ι → ℝ) : tiltZ x q 0 = ∑ i, q i := by
  simp [tiltZ]

omit [Fintype ι] in
theorem IsTiltable.exists_pos (h : IsTiltable x q) : ∃ i, 0 < q i := by
  obtain ⟨-, B, hB, hpos⟩ := h
  obtain ⟨i, hi⟩ : B.Nonempty := card_pos.mp (by rw [hB.card]; omega)
  exact ⟨i, hpos i hi⟩

theorem tiltZ_pos (h : IsTiltable x q) (w : Eu m) : 0 < tiltZ x q w := by
  obtain ⟨i, hi⟩ := h.exists_pos
  refine lt_of_lt_of_le (mul_pos hi (exp_pos ⟪w, x i⟫)) ?_
  exact single_le_sum (f := fun j => q j * exp ⟪w, x j⟫)
    (fun j _ => mul_nonneg (h.1 j) (exp_pos _).le) (mem_univ i)

theorem tiltVec_nonneg (h : IsTiltable x q) (w : Eu m) (i : ι) : 0 ≤ tiltVec x q w i :=
  div_nonneg (mul_nonneg (h.1 i) (exp_pos _).le) (tiltZ_pos h w).le

theorem sum_tiltVec (h : IsTiltable x q) (w : Eu m) : ∑ i, tiltVec x q w i = 1 := by
  simp only [tiltVec, ← sum_div]
  exact div_self (tiltZ_pos h w).ne'

theorem tiltVec_pos_iff (h : IsTiltable x q) (w : Eu m) (i : ι) :
    0 < tiltVec x q w i ↔ 0 < q i := by
  rw [tiltVec, div_pos_iff_of_pos_right (tiltZ_pos h w)]
  exact ⟨fun h' => pos_of_mul_pos_left h' (exp_pos _).le, fun h' => mul_pos h' (exp_pos _)⟩

theorem tiltVec_eq_zero_iff (h : IsTiltable x q) (w : Eu m) (i : ι) :
    tiltVec x q w i = 0 ↔ q i = 0 := by
  rw [tiltVec, div_eq_zero_iff, mul_eq_zero]
  simp [(exp_pos _).ne', (tiltZ_pos h w).ne']

theorem tiltVec_zero (hq : ∑ i, q i = 1) : tiltVec x q 0 = q := by
  funext i; simp [tiltVec, tiltZ, hq]

/-- The mean of `T_w q` vanishes iff the unnormalized mean does. -/
theorem sum_tiltVec_smul_eq_zero_iff (h : IsTiltable x q) (w : Eu m) :
    ∑ i, tiltVec x q w i • x i = 0 ↔ ∑ i, (q i * exp ⟪w, x i⟫) • x i = 0 := by
  have hZ := (tiltZ_pos h w).ne'
  have : ∑ i, tiltVec x q w i • x i = (tiltZ x q w)⁻¹ • ∑ i, (q i * exp ⟪w, x i⟫) • x i := by
    rw [smul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [tiltVec, smul_smul, div_eq_inv_mul]
  rw [this, smul_eq_zero]
  simp [hZ]

/-! ## Coercivity and existence -/

omit [Fintype ι] in
/-- A ball around `0` inside the hull of `x '' B` gives a uniform lower bound for the largest
inner product with the points of `B`. -/
theorem exists_inner_ge_of_ball {B : Finset ι} (hB : B.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball (0 : Eu m) ε ⊆ convexHull ℝ (x '' (B : Set ι))) (v : Eu m) :
    ∃ i ∈ B, ε / 2 * ‖v‖ ≤ ⟪v, x i⟫ := by
  classical
  obtain ⟨i, hiB, hmax⟩ := exists_max_image B (fun j => ⟪v, x j⟫) hB
  refine ⟨i, hiB, ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set y : Eu m := (ε / 2 / ‖v‖) • v with hy
  have hyb : y ∈ Metric.ball (0 : Eu m) ε := by
    rw [mem_ball_zero_iff, hy, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hvn.ne']
    linarith
  obtain ⟨w, hw0, hwo, hw1, hwx⟩ := convexHull_image_subset B (hball hyb)
  have hvy : ⟪v, y⟫ = ε / 2 * ‖v‖ := by
    rw [hy, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have : ⟪v, y⟫ ≤ ⟪v, x i⟫ := by
    rw [← hwx, inner_sum]
    calc ∑ j ∈ B, ⟪v, w j • x j⟫ = ∑ j ∈ B, w j * ⟪v, x j⟫ := by
          simp [real_inner_smul_right]
      _ ≤ ∑ j ∈ B, w j * ⟪v, x i⟫ :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hw0 j)
      _ = ⟪v, x i⟫ := by rw [← sum_mul, hw1, one_mul]
  linarith

/-- **Coercivity of the partition function**: a bound on `Z(w)` bounds `‖w‖`. -/
theorem norm_le_of_tiltZ_le {B : Finset ι} (hB : B.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball (0 : Eu m) ε ⊆ convexHull ℝ (x '' (B : Set ι))) (hq : ∀ i, 0 ≤ q i)
    {a : ℝ} (ha : 0 < a) (hqa : ∀ i ∈ B, a ≤ q i) {M : ℝ} {w : Eu m} (hw : tiltZ x q w ≤ M) :
    ‖w‖ ≤ 2 / ε * log (M / a) := by
  obtain ⟨i, hiB, hi⟩ := exists_inner_ge_of_ball hB hε hball w
  have h1 : a * exp (ε / 2 * ‖w‖) ≤ M := by
    calc a * exp (ε / 2 * ‖w‖) ≤ q i * exp ⟪w, x i⟫ :=
          mul_le_mul (hqa i hiB) (exp_le_exp.mpr hi) (exp_pos _).le (hq i)
      _ ≤ tiltZ x q w := single_le_sum (f := fun j => q j * exp ⟪w, x j⟫)
          (fun j _ => mul_nonneg (hq j) (exp_pos _).le) (mem_univ i)
      _ ≤ M := hw
  have hM : 0 < M / a := div_pos (lt_of_lt_of_le (by positivity) h1) ha
  have h2 : ε / 2 * ‖w‖ ≤ log (M / a) := by
    rw [le_log_iff_exp_le hM, le_div_iff₀ ha, mul_comm]; exact h1
  calc ‖w‖ = 2 / ε * (ε / 2 * ‖w‖) := by field_simp
    _ ≤ 2 / ε * log (M / a) := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem continuous_tiltZ (x : ι → Eu m) (q : ι → ℝ) : Continuous (tiltZ x q) := by
  unfold tiltZ; fun_prop

/-- The first-order condition at a minimum of the partition function. -/
theorem sum_smul_eq_zero_of_isMin {w : Eu m} (hmin : ∀ w', tiltZ x q w ≤ tiltZ x q w') :
    ∑ i, (q i * exp ⟪w, x i⟫) • x i = 0 := by
  have hv : ∀ v : Eu m, ⟪v, ∑ i, (q i * exp ⟪w, x i⟫) • x i⟫ = 0 := by
    intro v
    set g : ℝ → ℝ := fun s => ∑ i, q i * exp (⟪w, x i⟫ + s * ⟪v, x i⟫) with hg
    have hgz : ∀ s, g s = tiltZ x q (w + s • v) := by
      intro s; simp [hg, tiltZ, inner_add_left, real_inner_smul_left]
    have hd : HasDerivAt g (∑ i, q i * (exp (⟪w, x i⟫ + 0 * ⟪v, x i⟫) * (1 * ⟪v, x i⟫))) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact ((((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, x i⟫).const_add ⟪w, x i⟫).exp).const_mul _
    have hloc : IsLocalMin g 0 := Eventually.of_forall fun s => by
      rw [hgz, hgz, zero_smul, add_zero]; exact hmin _
    have h0 := hloc.hasDerivAt_eq_zero hd
    rw [inner_sum]
    simp only [zero_mul, add_zero, one_mul] at h0
    rw [← h0]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm]; ring
  have := hv (∑ i, (q i * exp ⟪w, x i⟫) • x i)
  exact inner_self_eq_zero.mp this

/-- **Existence of the balancing tilt**: for tiltable `q`, the partition function has a global
minimum, at which the tilt is balanced. -/
theorem exists_balancing (h : IsTiltable x q) :
    ∃ w, (∑ i, tiltVec x q w i • x i = 0) ∧ ∀ w', tiltZ x q w ≤ tiltZ x q w' := by
  classical
  obtain ⟨hq0, B, hB, hpos⟩ := h
  have hBne : B.Nonempty := card_pos.mp (by rw [hB.card]; omega)
  obtain ⟨ε, hε, hball⟩ := hB.exists_ball
  obtain ⟨j, hjB, hjmin⟩ := exists_min_image B q hBne
  set a := q j
  have ha : 0 < a := hpos j hjB
  set M := tiltZ x q 0
  set R := 2 / ε * log (M / a)
  have hK : IsCompact (Metric.closedBall (0 : Eu m) R) := isCompact_closedBall _ _
  have hM : a ≤ M := by
    simp only [M, tiltZ_zero]
    exact single_le_sum (fun i _ => hq0 i) (mem_univ j)
  have hR : 0 ≤ R := mul_nonneg (by positivity) (log_nonneg ((one_le_div ha).mpr hM))
  obtain ⟨w, hwK, hwmin⟩ := hK.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩
    (continuous_tiltZ x q).continuousOn
  have hglob : ∀ w', tiltZ x q w ≤ tiltZ x q w' := by
    intro w'
    by_contra hlt
    push Not at hlt
    have h0 : tiltZ x q w ≤ M := hwmin (Metric.mem_closedBall_self hR)
    have hw' : ‖w'‖ ≤ R := norm_le_of_tiltZ_le hBne hε hball hq0 ha (fun i hi => hjmin i hi)
      (hlt.le.trans h0)
    exact absurd (hwmin (mem_closedBall_zero_iff.mpr hw')) (not_le.mpr hlt)
  refine ⟨w, ?_, hglob⟩
  rw [sum_tiltVec_smul_eq_zero_iff ⟨hq0, B, hB, hpos⟩]
  exact sum_smul_eq_zero_of_isMin hglob

/-! ## Uniqueness -/

theorem mul_exp_sub_one_nonneg (a : ℝ) : 0 ≤ a * (exp a - 1) := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha (by linarith [add_one_le_exp a])
  · exact mul_nonneg_of_nonpos_of_nonpos ha (by linarith [exp_le_one_iff.mpr ha])

theorem eq_zero_of_mul_exp_sub_one {a : ℝ} (h : a * (exp a - 1) = 0) : a = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact exp_eq_one_iff a |>.mp (by linarith)

/-- **Uniqueness of the balancing tilt.** -/
theorem balancing_unique (h : IsTiltable x q) {w₁ w₂ : Eu m}
    (h₁ : ∑ i, tiltVec x q w₁ i • x i = 0) (h₂ : ∑ i, tiltVec x q w₂ i • x i = 0) :
    w₁ = w₂ := by
  classical
  rw [sum_tiltVec_smul_eq_zero_iff h] at h₁ h₂
  set v := w₂ - w₁
  set β : ι → ℝ := fun i => q i * exp ⟪w₁, x i⟫
  set a : ι → ℝ := fun i => ⟪v, x i⟫
  have e2 : ∀ i, q i * exp ⟪w₂, x i⟫ = β i * exp (a i) := by
    intro i
    simp only [β, a, v, inner_sub_left, mul_assoc, ← exp_add]
    ring_nf
  have s1 : ∑ i, β i * a i = 0 := by
    have := congrArg (fun z => ⟪v, z⟫) h₁
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
    rw [← this]
  have s2 : ∑ i, β i * exp (a i) * a i = 0 := by
    have := congrArg (fun z => ⟪v, z⟫) h₂
    simp only [inner_sum, real_inner_smul_right, inner_zero_right, e2] at this
    rw [← this]
  have hsum : ∑ i, β i * (a i * (exp (a i) - 1)) = 0 := by
    have : ∀ i, β i * (a i * (exp (a i) - 1)) = β i * exp (a i) * a i - β i * a i := by
      intro i; ring
    simp only [this, sum_sub_distrib, s1, s2, sub_zero]
  have hβ : ∀ i, 0 ≤ β i := fun i => mul_nonneg (h.1 i) (exp_pos _).le
  have hterm := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hβ i) (mul_exp_sub_one_nonneg (a i))).mp hsum
  obtain ⟨-, B, hB, hpos⟩ := h
  have hBne : B.Nonempty := card_pos.mp (by rw [hB.card]; omega)
  obtain ⟨ε, hε, hball⟩ := hB.exists_ball
  have haB : ∀ i ∈ B, a i = 0 := by
    intro i hi
    have hβi : 0 < β i := mul_pos (hpos i hi) (exp_pos _)
    have := hterm i (mem_univ i)
    exact eq_zero_of_mul_exp_sub_one ((mul_eq_zero.mp this).resolve_left hβi.ne')
  obtain ⟨i, hiB, hi⟩ := exists_inner_ge_of_ball hBne hε hball v
  have : ε / 2 * ‖v‖ ≤ 0 := by have := haB i hiB; simp only [a] at this; linarith
  have hv : ‖v‖ = 0 := le_antisymm (by
    by_contra hpos'; push Not at hpos'
    have : 0 < ε / 2 * ‖v‖ := by positivity
    linarith) (norm_nonneg v)
  have : w₂ - w₁ = 0 := norm_eq_zero.mp hv
  exact (sub_eq_zero.mp this).symm

/-! ## The balancing tilt -/

open Classical in
/-- The balancing parameter `w_q`: the unique `w` for which `T_w q` is balanced (`0` if `q` is not
tiltable). -/
def balW (x : ι → Eu m) (q : ι → ℝ) : Eu m :=
  if h : IsTiltable x q then (exists_balancing h).choose else 0

open Classical in
/-- **The balancing exponential tilt** `T_{w_q} q` (manuscript, proof of Theorem `thm:join`; `q`
itself if `q` is not tiltable). -/
def balTilt (x : ι → Eu m) (q : ι → ℝ) : ι → ℝ :=
  if IsTiltable x q then tiltVec x q (balW x q) else q

theorem balW_spec (h : IsTiltable x q) :
    (∑ i, tiltVec x q (balW x q) i • x i = 0) ∧
      ∀ w', tiltZ x q (balW x q) ≤ tiltZ x q w' := by
  simp only [balW, h, ↓reduceDIte]; exact (exists_balancing h).choose_spec

theorem balTilt_of_isTiltable (h : IsTiltable x q) : balTilt x q = tiltVec x q (balW x q) := by
  simp only [balTilt, h, ↓reduceIte]

/-- Any balancing parameter is `balW`. -/
theorem eq_balW (h : IsTiltable x q) {w : Eu m} (hw : ∑ i, tiltVec x q w i • x i = 0) :
    w = balW x q := balancing_unique h hw (balW_spec h).1

/-- The balancing tilt is a balanced probability vector. -/
theorem balTilt_isBal (h : IsTiltable x q) : IsBal x univ (balTilt x q) := by
  rw [balTilt_of_isTiltable h]
  exact ⟨tiltVec_nonneg h _, fun i hi => absurd (mem_univ i) hi, sum_tiltVec h _,
    (balW_spec h).1⟩

/-- The balancing tilt has the same support as `q`. -/
theorem balTilt_pos_iff (h : IsTiltable x q) (i : ι) : 0 < balTilt x q i ↔ 0 < q i := by
  rw [balTilt_of_isTiltable h]; exact tiltVec_pos_iff h _ i

theorem balTilt_eq_zero_iff (h : IsTiltable x q) (i : ι) : balTilt x q i = 0 ↔ q i = 0 := by
  rw [balTilt_of_isTiltable h]; exact tiltVec_eq_zero_iff h _ i

/-- A balanced law has balancing parameter `0`. -/
theorem balW_eq_zero (h : IsTiltable x q) (hq : IsBal x univ q) : balW x q = 0 := by
  refine (eq_balW h ?_).symm
  rw [tiltVec_zero hq.2.2.1]; exact hq.2.2.2

/-- **The balancing tilt fixes balanced laws.** -/
theorem balTilt_eq_self (h : IsTiltable x q) (hq : IsBal x univ q) : balTilt x q = q := by
  rw [balTilt_of_isTiltable h, balW_eq_zero h hq, tiltVec_zero hq.2.2.1]

/-- In the band every positive dependence is tiltable. -/
theorem isTiltable_of_isBal [DecidableEq ι] (hN : NoSmall x univ) {p : ι → ℝ}
    (hp : IsBal x univ p) : IsTiltable x p := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset ι), 0 < p i := by
    by_contra hc; push Not at hc
    have := sum_nonpos hc; rw [hp.2.2.1] at this; linarith
  obtain ⟨v, hv, hvs, -⟩ := exists_vert_pos hN hp hi
  refine ⟨hp.1, spt univ v, isPosBasis_spt_of_isVert hN hv, fun j hj => ?_⟩
  exact hp.pos_of_mem (hvs hj)

/-! ## The tilt group law -/

theorem tiltZ_tiltVec (v w : Eu m) :
    tiltZ x (tiltVec x q v) w = tiltZ x q (v + w) / tiltZ x q v := by
  simp only [tiltZ, tiltVec, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_add_left, exp_add]; ring

theorem tiltVec_tiltVec (h : IsTiltable x q) (v w : Eu m) :
    tiltVec x (tiltVec x q v) w = tiltVec x q (v + w) := by
  funext i
  have hZ := (tiltZ_pos h v).ne'
  have hZ' := (tiltZ_pos h (v + w)).ne'
  rw [tiltVec, tiltZ_tiltVec, tiltVec, tiltVec, inner_add_left, exp_add]
  field_simp

theorem IsTiltable.tiltVec (h : IsTiltable x q) (v : Eu m) : IsTiltable x (tiltVec x q v) := by
  obtain ⟨hq0, B, hB, hpos⟩ := h
  exact ⟨tiltVec_nonneg ⟨hq0, B, hB, hpos⟩ v, B, hB, fun i hi =>
    (tiltVec_pos_iff ⟨hq0, B, hB, hpos⟩ v i).mpr (hpos i hi)⟩

/-- Tilting changes the balancing parameter by the tilt. -/
theorem balW_tiltVec (h : IsTiltable x q) (v : Eu m) :
    balW x (tiltVec x q v) = balW x q - v := by
  refine (eq_balW (h.tiltVec v) ?_).symm
  rw [tiltVec_tiltVec h, add_sub_cancel]; exact (balW_spec h).1

/-- Tilting does not change the balancing tilt. -/
theorem balTilt_tiltVec (h : IsTiltable x q) (v : Eu m) :
    balTilt x (tiltVec x q v) = balTilt x q := by
  rw [balTilt_of_isTiltable (h.tiltVec v), balTilt_of_isTiltable h, balW_tiltVec h,
    tiltVec_tiltVec h, add_sub_cancel]

/-- The tilt of a balanced law `ν` by `v` has balancing parameter `-v` and balancing tilt `ν`
(the inverse of the tilt map `(ν, v) ↦ T_v ν` of Theorem `thm:join`). -/
theorem balW_tiltVec_of_isBal (h : IsTiltable x q) (hq : IsBal x univ q) (v : Eu m) :
    balW x (tiltVec x q v) = -v := by
  rw [balW_tiltVec h, balW_eq_zero h hq, zero_sub]

theorem balTilt_tiltVec_of_isBal (h : IsTiltable x q) (hq : IsBal x univ q) (v : Eu m) :
    balTilt x (tiltVec x q v) = q := by
  rw [balTilt_tiltVec h, balTilt_eq_self h hq]

/-- The balancing tilt is the tilt of `q` by its balancing parameter. -/
theorem tiltVec_balW (h : IsTiltable x q) : tiltVec x q (balW x q) = balTilt x q :=
  (balTilt_of_isTiltable h).symm

/-! ## Equivariance -/

section Equivariance

variable {κ : Type*} [Fintype κ]

theorem tiltZ_comp_equiv (σ : κ ≃ ι) (w : Eu m) : tiltZ (x ∘ σ) (q ∘ σ) w = tiltZ x q w := by
  simp only [tiltZ, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => q i * exp ⟪w, x i⟫)

theorem tiltVec_comp_equiv (σ : κ ≃ ι) (w : Eu m) :
    tiltVec (x ∘ σ) (q ∘ σ) w = tiltVec x q w ∘ σ := by
  funext k; simp [tiltVec, tiltZ_comp_equiv]

omit [Fintype ι] [Fintype κ] in
theorem IsPosBasis.comp_equiv {B : Finset ι} (hB : IsPosBasis x B) (σ : κ ≃ ι) :
    IsPosBasis (x ∘ σ) (B.map σ.symm.toEmbedding) := by
  obtain ⟨hc, hdep, p, hp, hpos⟩ := hB
  have hmem : ∀ k, k ∈ B.map σ.symm.toEmbedding ↔ σ k ∈ B := by
    intro k; simp [Finset.mem_map_equiv]
  have hsum : ∀ f : ι → ℝ, ∑ k ∈ B.map σ.symm.toEmbedding, f (σ k) = ∑ i ∈ B, f i := by
    intro f; rw [sum_map]; simp
  have hsumv : ∀ f : ι → Eu m,
      ∑ k ∈ B.map σ.symm.toEmbedding, f (σ k) = ∑ i ∈ B, f i := by
    intro f; rw [sum_map]; simp
  refine ⟨by rw [card_map, hc], ?_, p ∘ σ, ⟨fun k => hp.1 _, fun k hk => hp.2.1 _
    ((hmem k).not.mp hk), ?_, ?_⟩, fun k hk => hpos _ ((hmem k).mp hk)⟩
  · rw [eq_bot_iff]
    rintro δ ⟨hout, h1, h2⟩
    have hδ : δ ∘ σ.symm ∈ depSub x B := by
      refine ⟨fun i hi => hout _ ?_, ?_, ?_⟩
      · rw [hmem]; simpa using hi
      · have := hsum (fun i => δ (σ.symm i))
        simp only [Equiv.symm_apply_apply] at this
        change ∑ i ∈ B, δ (σ.symm i) = 0
        rw [← this]; exact h1
      · have := hsumv (fun i => δ (σ.symm i) • x i)
        simp only [Equiv.symm_apply_apply] at this
        change ∑ i ∈ B, δ (σ.symm i) • x i = 0
        rw [← this]; exact h2
    rw [hdep, Submodule.mem_bot] at hδ
    rw [Submodule.mem_bot]
    funext k
    have := congrFun hδ (σ k)
    simpa using this
  · rw [← hp.2.2.1, ← hsum p]; rfl
  · rw [← hp.2.2.2, ← hsumv (fun i => p i • x i)]; rfl

omit [Fintype ι] [Fintype κ] in
theorem IsTiltable.comp_equiv (h : IsTiltable x q) (σ : κ ≃ ι) :
    IsTiltable (x ∘ σ) (q ∘ σ) := by
  obtain ⟨hq0, B, hB, hpos⟩ := h
  refine ⟨fun k => hq0 _, _, hB.comp_equiv σ, fun k hk => hpos _ ?_⟩
  simpa [Finset.mem_map_equiv] using hk

omit [Fintype ι] [Fintype κ] in
theorem isTiltable_comp_equiv_iff (σ : κ ≃ ι) :
    IsTiltable (x ∘ σ) (q ∘ σ) ↔ IsTiltable x q := by
  refine ⟨fun h => ?_, fun h => h.comp_equiv σ⟩
  have := h.comp_equiv σ.symm
  simpa [Function.comp_def] using this

/-- **Equivariance of the balancing parameter** under relabelings. -/
theorem balW_comp_equiv (σ : κ ≃ ι) : balW (x ∘ σ) (q ∘ σ) = balW x q := by
  by_cases h : IsTiltable x q
  · have h' := h.comp_equiv σ
    refine (eq_balW h' ?_).symm
    rw [tiltVec_comp_equiv]
    have := (balW_spec h).1
    rw [← this]
    exact Equiv.sum_comp σ (fun i => tiltVec x q (balW x q) i • x i)
  · have h' : ¬ IsTiltable (x ∘ σ) (q ∘ σ) := (isTiltable_comp_equiv_iff σ).not.mpr h
    simp [balW, h, h']

/-- **Equivariance of the balancing tilt** under relabelings (`S_N`-equivariance for
`κ = ι = Fin N`). -/
theorem balTilt_comp_equiv (σ : κ ≃ ι) : balTilt (x ∘ σ) (q ∘ σ) = balTilt x q ∘ σ := by
  by_cases h : IsTiltable x q
  · rw [balTilt_of_isTiltable (h.comp_equiv σ), balTilt_of_isTiltable h, balW_comp_equiv,
      tiltVec_comp_equiv]
  · have h' : ¬ IsTiltable (x ∘ σ) (q ∘ σ) := (isTiltable_comp_equiv_iff σ).not.mpr h
    simp only [balTilt, h, h', ↓reduceIte]

end Equivariance

/-! ## Continuity -/

/-- The set of tiltable pairs. -/
def tiltableSet (m : ℕ) (ι : Type*) [Fintype ι] : Set ((ι → Eu m) × (ι → ℝ)) :=
  {z | IsTiltable z.1 z.2}

theorem continuous_tiltZ₂ :
    Continuous fun z : ((ι → Eu m) × (ι → ℝ)) × Eu m => tiltZ z.1.1 z.1.2 z.2 := by
  unfold tiltZ; fun_prop

/-- **Continuity of the balancing parameter** in the tuple and the weights jointly. -/
theorem continuousOn_balW :
    ContinuousOn (fun z : (ι → Eu m) × (ι → ℝ) => balW z.1 z.2) (tiltableSet m ι) := by
  classical
  rintro ⟨x₀, q₀⟩ hz₀
  obtain ⟨hq0, B, hB, hpos⟩ := hz₀
  have hBne : B.Nonempty := card_pos.mp (by rw [hB.card]; omega)
  obtain ⟨ε, hε, hev⟩ := hB.eventually_ball
  obtain ⟨j, hjB, hjmin⟩ := exists_min_image B q₀ hBne
  set a := q₀ j / 2
  have ha : 0 < a := by have := hpos j hjB; positivity
  set M := ∑ i, q₀ i + 1
  set R := 2 / ε * log (M / a)
  -- eventually, the positive basis persists with a uniform ball, masses on `B` stay `≥ a`,
  -- and the total mass stays `≤ M`
  have hevx : ∀ᶠ z in 𝓝 (x₀, q₀), IsPosBasis z.1 B ∧
      Metric.ball (0 : Eu m) ε ⊆ convexHull ℝ (z.1 '' (B : Set ι)) :=
    continuous_fst.continuousAt.eventually hev
  have hevq : ∀ᶠ z in 𝓝 (x₀, q₀), (∀ i ∈ B, a ≤ z.2 i) ∧ ∑ i, z.2 i ≤ M := by
    refine (eventually_all_finset B |>.mpr fun i hi => ?_).and ?_
    · have h2 : a < q₀ i := by
        have := hjmin i hi; have := hpos i hi; simp only [a]; linarith
      exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds h2) |>.mono fun _ h => h.le
    · have hc : Continuous fun z : (ι → Eu m) × (ι → ℝ) => ∑ i, z.2 i := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (show ∑ i, q₀ i < M by
        simp only [M]; linarith))).mono fun _ h => h.le
  have hbound : ∀ᶠ z in 𝓝[tiltableSet m ι] (x₀, q₀),
      balW z.1 z.2 ∈ Metric.closedBall (0 : Eu m) R := by
    filter_upwards [nhdsWithin_le_nhds hevx, nhdsWithin_le_nhds hevq, self_mem_nhdsWithin]
      with z hzx hzq hzT
    rw [mem_closedBall_zero_iff]
    refine norm_le_of_tiltZ_le hBne hε hzx.2 hzT.1 ha hzq.1 ?_
    calc tiltZ z.1 z.2 (balW z.1 z.2) ≤ tiltZ z.1 z.2 0 := (balW_spec hzT).2 0
      _ = ∑ i, z.2 i := tiltZ_zero _ _
      _ ≤ M := hzq.2
  have hT₀ : IsTiltable x₀ q₀ := ⟨hq0, B, hB, hpos⟩
  refine (isCompact_closedBall (0 : Eu m) R).tendsto_nhds_of_unique_mapClusterPt hbound ?_
  intro w _ hw
  -- a cluster value balances `(x₀, q₀)`
  set H : ((ι → Eu m) × (ι → ℝ)) × Eu m → Eu m :=
    fun p => ∑ i, (p.1.2 i * exp ⟪p.2, p.1.1 i⟫) • p.1.1 i with hH
  have hHc : Continuous H := by simp only [hH]; fun_prop
  have hHw : H ((x₀, q₀), w) = 0 := by
    by_contra hne
    have hU : {p | H p ≠ 0} ∈ 𝓝 ((x₀, q₀), w) :=
      (isOpen_ne_fun hHc continuous_const).mem_nhds hne
    rw [nhds_prod_eq] at hU
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hU
    have hfreq := (mapClusterPt_iff_frequently.mp hw) V hV
    have hU' : ∀ᶠ z in 𝓝[tiltableSet m ι] (x₀, q₀), z ∈ U := nhdsWithin_le_nhds hU
    have hev' : ∀ᶠ z in 𝓝[tiltableSet m ι] (x₀, q₀), z ∈ U ∧ z ∈ tiltableSet m ι :=
      hU'.and self_mem_nhdsWithin
    obtain ⟨z, hzV, hzU, hzT⟩ := (hfreq.and_eventually hev').exists
    have := hUV (Set.mk_mem_prod hzU hzV)
    apply this
    have hb := (balW_spec hzT).1
    rw [sum_tiltVec_smul_eq_zero_iff hzT] at hb
    exact hb
  refine eq_balW hT₀ ?_
  rw [sum_tiltVec_smul_eq_zero_iff hT₀]
  exact hHw

/-- **Continuity of the balancing tilt** in the tuple and the weights jointly. -/
theorem continuousOn_balTilt :
    ContinuousOn (fun z : (ι → Eu m) × (ι → ℝ) => balTilt z.1 z.2) (tiltableSet m ι) := by
  have heq : Set.EqOn (fun z : (ι → Eu m) × (ι → ℝ) => balTilt z.1 z.2)
      (fun z => tiltVec z.1 z.2 (balW z.1 z.2)) (tiltableSet m ι) :=
    fun z hz => balTilt_of_isTiltable hz
  refine ContinuousOn.congr ?_ heq
  intro z hz
  have hW := continuousOn_balW z hz
  have hF : ContinuousAt (fun p : ((ι → Eu m) × (ι → ℝ)) × Eu m => tiltVec p.1.1 p.1.2 p.2)
      (z, balW z.1 z.2) := by
    refine continuousAt_pi.mpr fun i => ?_
    have hZ0 : tiltZ z.1 z.2 (balW z.1 z.2) ≠ 0 := (tiltZ_pos hz _).ne'
    have hnum : Continuous fun p : ((ι → Eu m) × (ι → ℝ)) × Eu m =>
        p.1.2 i * exp ⟪p.2, p.1.1 i⟫ := by fun_prop
    exact ContinuousAt.div (f := fun p : ((ι → Eu m) × (ι → ℝ)) × Eu m =>
        p.1.2 i * exp ⟪p.2, p.1.1 i⟫) (g := fun p => tiltZ p.1.1 p.1.2 p.2)
      hnum.continuousAt continuous_tiltZ₂.continuousAt hZ0
  exact ContinuousAt.comp_continuousWithinAt (x := z)
    (f := fun y : (ι → Eu m) × (ι → ℝ) => (y, balW y.1 y.2)) hF
    (continuousWithinAt_id.prodMk hW)

end SphericalRips.Law
