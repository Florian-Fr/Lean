import SphericalRips.RipsSpecPolar
import SphericalRips.RipsFinal

/-!
# The equality case of the cardinality theorem for every odd `p` (Theorem `thm:cardinal`)

Manuscript, Theorem `thm:cardinal`: "It has `p + 1` points exactly when it is congruent to the
regular `p`-gon pyramid." The cases `p = 3, 5` are `cardinal_eq_three` and
`cardinal_eq_five_s2`. Here the case `p ≥ 7` is proved from the named proposition
`HasPolarTiling` (Katz's count and (MW4), results of other authors, and the tiling by the polar
triangles, a step of the manuscript's own proof; all three follow from Katz's tiling lemma,
`hasPolarTiling_of_katzTiling`), following the manuscript:

* the area bound forces `a = a_p` and every gap to be `2π/p` or `π - π/p`;
* some point `x` has at least four tight neighbours, hence at most one long gap;
* with no long gap the tight neighbours of `x` form a regular `p`-gon and `S` is the pyramid
  (`congr_pyramid_of_gram`);
* one long gap is impossible: the tight neighbours of an inner ring point `m` other than `x` are
  forced to the missing ring positions (`sinusoid_tight`, the manuscript's sinusoid argument,
  done algebraically), so `x` would have `p` tight neighbours.

Main results: `cardinal_eq_of_tiling` (`p ≥ 7`), `cardinal_eq_pyramid` (every odd `p ≥ 3`), and
`stressedSupport_congr_pyramid` for stressed supports of stationary configurations.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The sinusoid argument -/

section Sinusoid

variable {p : ℕ}

theorem cos_two_pi_div (p : ℕ) : cos (2 * π / p) = 2 * cos (π / p) ^ 2 - 1 := by
  rw [show 2 * π / p = 2 * (π / p) by ring, cos_two_mul]

theorem sin_two_pi_div (p : ℕ) : sin (2 * π / p) = 2 * sin (π / p) * cos (π / p) := by
  rw [show 2 * π / p = 2 * (π / p) by ring, sin_two_mul]

/-- The algebraic core of the sinusoid argument. -/
theorem sinusoid_key {a c σ s t Y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hcs : c ^ 2 + σ ^ 2 = 1)
    (ha' : a = c / (1 + c)) (hs2 : s ^ 2 = 1 - a ^ 2)
    (hsY : s ^ 2 * Y ^ 2 = s ^ 2 * (t * (2 - t)) - a ^ 2 * t ^ 2)
    (hsq : (s * (2 * σ * c) * Y) ^ 2 ≤ (a * (2 - 2 * c ^ 2) * t) ^ 2) :
    (1 + 2 * c) * (t * (2 - t)) ≤ t ^ 2 := by
  have h1c : 0 < 1 + c := by linarith
  have hs2' : s ^ 2 = (1 + 2 * c) / (1 + c) ^ 2 := by rw [hs2, ha']; field_simp; ring
  have hK : 0 < 4 * c ^ 2 * (1 - c ^ 2) / (1 + c) ^ 2 := by
    apply div_pos _ (by positivity)
    rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring]
    exact mul_pos (by positivity) (mul_pos (by linarith) h1c)
  have l : (s * (2 * σ * c) * Y) ^ 2 =
      4 * c ^ 2 * (1 - c ^ 2) / (1 + c) ^ 2 *
        ((1 + 2 * c) * (t * (2 - t)) - c ^ 2 * t ^ 2) := by
    have e : (s * (2 * σ * c) * Y) ^ 2 = 4 * σ ^ 2 * c ^ 2 * (s ^ 2 * Y ^ 2) := by ring
    rw [e, hsY, hs2', ha', show σ ^ 2 = 1 - c ^ 2 by linarith]
    field_simp
  have r : (a * (2 - 2 * c ^ 2) * t) ^ 2 =
      4 * c ^ 2 * (1 - c ^ 2) / (1 + c) ^ 2 * ((1 - c ^ 2) * t ^ 2) := by
    rw [ha']; field_simp; ring
  rw [l, r] at hsq
  have := le_of_mul_le_mul_left hsq hK
  linarith

/-- The sinusoid argument in coordinates: `X, Y` are the coordinates of the horizontal part of
`w` in the frame rotated by `β`. -/
theorem sinusoid_real {a c σ s β w0 w1 w2 X Y : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hcs : c ^ 2 + σ ^ 2 = 1) (hac : a * (1 + c) = c) (hs0 : 0 < s) (hs2 : s ^ 2 = 1 - a ^ 2)
    (hX : X = cos β * w0 + sin β * w1) (hY : Y = -sin β * w0 + cos β * w1)
    (hn : 1 = w0 ^ 2 + w1 ^ 2 + w2 ^ 2) (ht : s * X - a * w2 = -a) (hz : -a ≤ w2)
    (h1 : -a ≤ s * ((2 * c ^ 2 - 1) * X + 2 * σ * c * Y) - a * w2)
    (h2 : -a ≤ s * ((2 * c ^ 2 - 1) * X - 2 * σ * c * Y) - a * w2) :
    (w0 = 0 ∧ w1 = 0 ∧ w2 = 1) ∨
      (w2 = -a ∧ X = -(s * c) ∧ (Y = s * σ ∨ Y = -(s * σ))) := by
  have hXY : X ^ 2 + Y ^ 2 = w0 ^ 2 + w1 ^ 2 := by
    rw [hX, hY]; linear_combination (w0 ^ 2 + w1 ^ 2) * (sin_sq_add_cos_sq β)
  set t := 1 - w2 with htdef
  have hX' : s * X = -a * t := by rw [htdef]; linarith
  have ht0 : 0 ≤ t := by rw [htdef]; nlinarith [sq_nonneg w0, sq_nonneg w1]
  have ht1 : t ≤ 1 + a := by rw [htdef]; linarith
  have hz0 : (2 * c ^ 2 - 1) * (s * X + a * t) = 0 := by rw [hX']; ring
  have hY1 : s * (2 * σ * c) * Y ≤ a * (2 - 2 * c ^ 2) * t := by
    have id : a * (2 - 2 * c ^ 2) * t - s * (2 * σ * c) * Y =
        (s * ((2 * c ^ 2 - 1) * X - 2 * σ * c * Y) - a * w2 + a) -
          (2 * c ^ 2 - 1) * (s * X + a * t) := by rw [htdef]; ring
    linarith
  have hY2 : -(s * (2 * σ * c) * Y) ≤ a * (2 - 2 * c ^ 2) * t := by
    have id : a * (2 - 2 * c ^ 2) * t + s * (2 * σ * c) * Y =
        (s * ((2 * c ^ 2 - 1) * X + 2 * σ * c * Y) - a * w2 + a) -
          (2 * c ^ 2 - 1) * (s * X + a * t) := by rw [htdef]; ring
    linarith
  have hsq : (s * (2 * σ * c) * Y) ^ 2 ≤ (a * (2 - 2 * c ^ 2) * t) ^ 2 :=
    sq_le_sq' (by linarith) hY1
  have hXY' : X ^ 2 + Y ^ 2 = t * (2 - t) := by rw [hXY, htdef]; linear_combination -hn
  have hX2 : s ^ 2 * X ^ 2 = a ^ 2 * t ^ 2 := by
    have e := congrArg (· ^ 2) hX'; linear_combination e
  have hsY : s ^ 2 * Y ^ 2 = s ^ 2 * (t * (2 - t)) - a ^ 2 * t ^ 2 := by
    linear_combination s ^ 2 * hXY' - hX2
  have h1c : 0 < 1 + c := by linarith
  have ha' : a = c / (1 + c) := by rw [eq_div_iff h1c.ne']; exact hac
  have hkey : (1 + 2 * c) * (t * (2 - t)) ≤ t ^ 2 :=
    sinusoid_key hc0 hc1 hcs ha' hs2 hsY hsq
  rcases eq_or_lt_of_le ht0 with ht0' | ht0'
  · left
    have h2' : w2 = 1 := by have := ht0'; rw [htdef] at this; linarith
    have hw01 : w0 ^ 2 + w1 ^ 2 = 0 := by rw [h2'] at hn; linarith
    have q0 := sq_nonneg w0
    have q1 := sq_nonneg w1
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith),
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith), h2'⟩
  · right
    have htt : t = 1 + a := by
      have h' : t * ((1 + 2 * c) * (2 - t)) ≤ t * t := by linarith
      have : (1 + 2 * c) * (2 - t) ≤ t := le_of_mul_le_mul_left h' ht0'
      have hge : 1 + a ≤ t := by
        rw [ha', show 1 + c / (1 + c) = (1 + 2 * c) / (1 + c) by field_simp; ring,
          div_le_iff₀ h1c]
        linarith
      linarith
    have hw2' : w2 = -a := by rw [htdef] at htt; linarith
    have hsc : s ^ 2 * c = a * (1 + a) := by rw [hs2]; linear_combination (-(1 + a)) * hac
    have hXv : X = -(s * c) := by
      have : s * X = s * (-(s * c)) := by rw [hX', htt]; linear_combination hsc
      exact mul_left_cancel₀ hs0.ne' this
    have hY2' : Y ^ 2 = (s * σ) ^ 2 := by
      have hxy : X ^ 2 + Y ^ 2 = 1 - a ^ 2 := by rw [hXY]; rw [hw2'] at hn; linarith
      rw [hXv] at hxy; linear_combination hxy - s ^ 2 * hcs - hs2
    exact ⟨hw2', hXv, sq_eq_sq_iff_eq_or_eq_neg.mp hY2'⟩

theorem eu3_ext {v w : Eu 3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem zN_apply0 : zN 0 = 0 := rfl
@[simp] theorem zN_apply1 : zN 1 = 0 := rfl
@[simp] theorem zN_apply2 : zN 2 = 1 := rfl
@[simp] theorem ringPt_apply0 (a θ : ℝ) : ringPt a θ 0 = √(1 - a ^ 2) * cos θ := rfl
@[simp] theorem ringPt_apply1 (a θ : ℝ) : ringPt a θ 1 = √(1 - a ^ 2) * sin θ := rfl
@[simp] theorem ringPt_apply2 (a θ : ℝ) : ringPt a θ 2 = -a := rfl

/-- **The sinusoid argument** (proof of Theorem `thm:cardinal`, case of two long angles): at
`a = a_p`, a unit vector tight to the ring point of azimuth `β` and compatible with the north
pole and with the ring points of azimuths `β ± 2π/p` is the north pole or one of the ring points
of azimuths `β ± (π - π/p)`. -/
theorem sinusoid_tight (hp3 : 2 < p) {β : ℝ} {w : Eu 3} (hw : ‖w‖ = 1)
    (ht : ⟪w, ringPt (aP p) β⟫ = -aP p) (hz : -aP p ≤ ⟪w, zN⟫)
    (h1 : -aP p ≤ ⟪w, ringPt (aP p) (β + 2 * π / p)⟫)
    (h2 : -aP p ≤ ⟪w, ringPt (aP p) (β - 2 * π / p)⟫) :
    w = zN ∨ w = ringPt (aP p) (β + (π - π / p)) ∨ w = ringPt (aP p) (β - (π - π / p)) := by
  have hc0 : 0 < cos (π / p) := cos_pi_div_pos hp3
  have hc1 : cos (π / p) < 1 := cos_pi_div_lt_one hp3
  have hcs : cos (π / p) ^ 2 + sin (π / p) ^ 2 = 1 := cos_sq_add_sin_sq _
  have ha0 : 0 < aP p := aP_pos hp3
  have ha1 : aP p < 1 / 2 := aP_lt_half hp3
  have hs0 : 0 < √(1 - aP p ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : √(1 - aP p ^ 2) ^ 2 = 1 - aP p ^ 2 := sqrt_one_sub_sq_sq (by nlinarith)
  have hn := norm_sq_eu3 w
  rw [hw, one_pow] at hn
  have e0 : ⟪w, ringPt (aP p) β⟫ =
      √(1 - aP p ^ 2) * (cos β * w 0 + sin β * w 1) - aP p * w 2 := by
    rw [ringPt, inner_eu3]; ring
  have e1 : ⟪w, ringPt (aP p) (β + 2 * π / p)⟫ = √(1 - aP p ^ 2) *
      ((2 * cos (π / p) ^ 2 - 1) * (cos β * w 0 + sin β * w 1) +
        2 * sin (π / p) * cos (π / p) * (-sin β * w 0 + cos β * w 1)) - aP p * w 2 := by
    rw [ringPt, inner_eu3, cos_add, sin_add, cos_two_pi_div, sin_two_pi_div]; ring
  have e2 : ⟪w, ringPt (aP p) (β - 2 * π / p)⟫ = √(1 - aP p ^ 2) *
      ((2 * cos (π / p) ^ 2 - 1) * (cos β * w 0 + sin β * w 1) -
        2 * sin (π / p) * cos (π / p) * (-sin β * w 0 + cos β * w 1)) - aP p * w 2 := by
    rw [ringPt, inner_eu3, cos_sub, sin_sub, cos_two_pi_div, sin_two_pi_div]; ring
  have ez : ⟪w, zN⟫ = w 2 := by rw [zN, inner_eu3]; ring
  rw [e0] at ht; rw [e1] at h1; rw [e2] at h2; rw [ez] at hz
  have hw0 : w 0 = cos β * (cos β * w 0 + sin β * w 1) - sin β * (-sin β * w 0 + cos β * w 1) :=
    by linear_combination (-(w 0)) * (sin_sq_add_cos_sq β)
  have hw1 : w 1 = sin β * (cos β * w 0 + sin β * w 1) + cos β * (-sin β * w 0 + cos β * w 1) :=
    by linear_combination (-(w 1)) * (sin_sq_add_cos_sq β)
  rcases sinusoid_real hc0 hc1 hcs (aP_rel hp3) hs0 hs2 rfl rfl hn ht hz h1 h2 with
    ⟨q0, q1, q2⟩ | ⟨q2, hXv, hYv | hYv⟩
  · left; exact eu3_ext (by simp [q0]) (by simp [q1]) (by simp [q2])
  · right; left
    refine eu3_ext ?_ ?_ (by simp [q2])
    · rw [hw0, hXv, hYv, ringPt_apply0, cos_add, cos_pi_sub, sin_pi_sub]; ring
    · rw [hw1, hXv, hYv, ringPt_apply1, sin_add, cos_pi_sub, sin_pi_sub]; ring
  · right; right
    refine eu3_ext ?_ ?_ (by simp [q2])
    · rw [hw0, hXv, hYv, ringPt_apply0, cos_sub, cos_pi_sub, sin_pi_sub]; ring
    · rw [hw1, hXv, hYv, ringPt_apply1, sin_sub, cos_pi_sub, sin_pi_sub]; ring

end Sinusoid

/-! ## Regular rings of tight neighbours -/

namespace PolarRep

variable {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x)

/-- If all gaps except possibly the `i₀`-th equal `φ`, the tight neighbours of `x` start at the
azimuth `θN (i₀ + 1)` and follow each other at azimuth steps `φ`. -/
theorem ring_of_gaps (hk : 0 < R.k) {φ : ℝ} (i0 : Fin R.k) (hg : ∀ i, i ≠ i0 → R.gap i = φ) :
    ∀ n : ℕ, n < R.k → R.L.symm (ringPt a (R.θN (i0 + 1) + n * φ)) ∈ tightNbrs S a x := by
  have hstep : ∀ n : ℕ, n < R.k → R.θN (i0 + 1 + n) = R.θN (i0 + 1) + n * φ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := R.θN_succ_sub hk (i0 + 1 + n)
      have hne : (⟨(i0 + 1 + n) % R.k, Nat.mod_lt _ hk⟩ : Fin R.k) ≠ i0 := by
        intro e
        have e' : (i0 + 1 + n) % R.k = i0 := congrArg Fin.val e
        have hd := Nat.mod_add_div (i0 + 1 + n) R.k
        rw [e'] at hd
        rcases Nat.eq_zero_or_pos ((i0 + 1 + n) / R.k) with hq | hq
        · rw [hq] at hd; omega
        · have : R.k ≤ R.k * ((i0 + 1 + n) / R.k) := Nat.le_mul_of_pos_right _ hq
          omega
      rw [hg _ hne] at h1
      rw [show (i0 : ℕ) + 1 + (n + 1) = i0 + 1 + n + 1 by ring, ih (by omega)] at *
      push_cast; linarith
  intro n hn
  rw [← hstep n hn]; exact R.mem_tightNbrs_θN hk _

end PolarRep

/-- Two configurations with the Gram matrix of the regular `p`-gon pyramid: an apex `x` and
`p` points `y i` at azimuth steps `2π/p` on its tight circle at `a_p`, filling a set of `p + 1`
points, form a set congruent to the regular `p`-gon pyramid. -/
theorem congr_pyramid_of_gram {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} (hcard : S.card = p + 1)
    {x : Eu 3} (hx : x ∈ S) (hxn : ‖x‖ = 1) (y : Fin p → Eu 3) (hy : ∀ i, y i ∈ S)
    (hxy : ∀ i, ⟪x, y i⟫ = -aP p)
    (hyy : ∀ i j : Fin p, ⟪y i, y j⟫ =
      aP p ^ 2 + (1 - aP p ^ 2) * cos (2 * π * ((i : ℝ) - j) / p)) :
    ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i := by
  classical
  set f : Option (Fin p) → Eu 3 := fun o => o.elim x y with hf
  have hG : ∀ o o', ⟪pyramid p o, pyramid p o'⟫ = ⟪f o, f o'⟫ := by
    rintro (_ | i) (_ | j)
    · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, pyramid_unit hp3]
      simp [hf, hxn]
    · simp only [pyramid, inner_lift_none_some, hf, Option.elim]; rw [hxy]
    · simp only [pyramid, inner_lift_some_none, hf, Option.elim]; rw [real_inner_comm, hxy]
    · simp only [pyramid, hf, Option.elim]
      rw [inner_lift_some_some (poly p) (aP_sq_le_one hp3), poly, poly, inner_polyZ, hyy]
      push_cast; ring
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq (pyramid p) f hG
  have hfinj : Function.Injective f := by
    intro o o' e
    apply pyramid_injective hp3
    apply L.injective; rw [hL, hL, e]
  have hfS : ∀ o, f o ∈ S := by rintro (_ | i); exacts [hx, hy i]
  set g : Option (Fin p) → S := fun o => ⟨f o, hfS o⟩
  have hginj : Function.Injective g := fun o o' e => hfinj (congrArg Subtype.val e)
  have hgbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hginj, ?_⟩
    simp [hcard]
  exact ⟨Equiv.ofBijective g hgbij, L, fun o => by simp [g, hL]⟩

/-! ## The equality case -/

/-- **First step of the equality case, for the actual gaps**: with `q = p + 1` points at
`a ≤ a_p`, `a = a_p` and every gap is `2π/p` or `π - π/p`; the tight degrees sum to `4p`. -/
theorem tiling_extremal (hT : HasPolarTiling) {p : ℕ} (hp3 : 2 < p) {S : Finset (Eu 3)} {a : ℝ}
    (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a) (hcard : S.card = p + 1)
    (R : (x : S) → PolarRep S a x) :
    a = aP p ∧ (∀ x i, (R x).gap i = 2 * π / p ∨ (R x).gap i = π - π / p) ∧
      ∑ x : S, (R x).k = 4 * p := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have ha12 : a < 1 / 2 := ha.trans_lt (aP_lt_half hp3)
  have ha0 : 0 < a := by linarith
  have ha2 : a ^ 2 < 1 := by nlinarith
  obtain ⟨hK, hMW, hA⟩ := hT S a h13 ha12 hS
  have hb : ∀ x : S, ∀ i, 2 * π / p ≤ (R x).gap i ∧ (R x).gap i ≤ π - π / p :=
    fun x i => (R x).gap_bounds hS x.2 hp3 ha0 ha hMW i
  have hge : ∀ x : S, ∀ i, π / p ≤ triArea a ((R x).gap i) :=
    fun x i => triArea_ge hp3 ha0 ha (hb x i).1 (hb x i).2
  have hsumk : ∑ x : S, (R x).k = 4 * p := by
    have : ∑ x : S, (R x).k = ∑ x ∈ S, (tightNbrs S a x).card := by
      rw [← Finset.sum_coe_sort S]; exact sum_congr rfl fun x _ => (R x).k_eq ha2
    rw [this, hK, hcard]; omega
  have hzero : ∑ x : S, ∑ i, (triArea a ((R x).gap i) - π / p) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hA R, ← sum_mul, ← Nat.cast_sum, hsumk]; push_cast; field_simp; ring
  have hnn : ∀ x : S, 0 ≤ ∑ i, (triArea a ((R x).gap i) - π / p) :=
    fun x => sum_nonneg fun i _ => sub_nonneg.mpr (hge x i)
  have heq : ∀ x : S, ∀ i, triArea a ((R x).gap i) = π / p := by
    intro x i
    have h1 := (sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hzero x (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hge x i))).mp h1 i
      (mem_univ _)
    linarith
  obtain ⟨x0, hx0⟩ : ∃ x : S, 0 < (R x).k := by
    by_contra h; push Not at h
    have : ∑ x : S, (R x).k = 0 := sum_eq_zero fun x _ => by have := h x; omega
    omega
  have haeq : a = aP p := by
    by_contra hne
    have hlt := lt_of_le_of_ne ha hne
    have := triArea_gt_of_lt hp3 ha0 hlt (hb x0 ⟨0, hx0⟩).1 (hb x0 ⟨0, hx0⟩).2
    rw [heq] at this; exact lt_irrefl _ this
  refine ⟨haeq, fun x i => ?_, hsumk⟩
  by_contra hne; push Not at hne
  have := triArea_gt_of_mem_Ioo hp3 ha0 ha (lt_of_le_of_ne (hb x i).1 (Ne.symm hne.1))
    (lt_of_le_of_ne (hb x i).2 hne.2)
  rw [heq] at this; exact lt_irrefl _ this

theorem inner_symm_right (L : Eu 3 ≃ₗᵢ[ℝ] Eu 3) (u v : Eu 3) : ⟪u, L.symm v⟫ = ⟪L u, v⟫ := by
  rw [← L.inner_map_map, L.apply_symm_apply]

/-- The gaps at a point with at least four tight neighbours, all equal to `2π/p` or
`π - π/p` (`p ≥ 7`): either all are `2π/p` and there are `p` of them, or exactly one is long and
there are `(p + 3)/2` of them. -/
theorem PolarRep.long_gap_count {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x)
    {p : ℕ} (hp7 : 7 ≤ p) (hk4 : 4 ≤ R.k)
    (hg : ∀ i, R.gap i = 2 * π / p ∨ R.gap i = π - π / p) :
    ((∀ i, R.gap i = 2 * π / p) ∧ R.k = p) ∨
      ∃ i0, (∀ i, i ≠ i0 → R.gap i = 2 * π / p) ∧ 2 * R.k = p + 3 := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set J := univ.filter (fun i => R.gap i = π - π / p) with hJ
  have hsum := R.gap_sum (by omega)
  rw [← sum_filter_add_sum_filter_not univ (fun i => R.gap i = π - π / p)] at hsum
  have e1 : ∑ i ∈ J, R.gap i = J.card * (π - π / p) := by
    rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul]
  have e2 : ∑ i ∈ univ.filter (fun i => ¬ R.gap i = π - π / p), R.gap i =
      (univ.filter (fun i => ¬ R.gap i = π - π / p)).card * (2 * π / p) := by
    rw [sum_congr rfl fun i hi => ((hg i).resolve_right (mem_filter.mp hi).2), sum_const,
      nsmul_eq_mul]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin R.k)))
    (fun i => R.gap i = π - π / p)
  rw [card_univ, Fintype.card_fin] at hc
  rw [← hJ, e1, e2] at hsum
  have hcR : ((univ.filter (fun i => ¬ R.gap i = π - π / p)).card : ℝ) = R.k - J.card := by
    have h' := congrArg (fun n : ℕ => (n : ℝ)) hc
    simp only [Nat.cast_add] at h'
    rw [← hJ] at h'; linarith
  rw [hcR] at hsum
  have hr : (J.card : ℝ) * (p - 3) + 2 * R.k = 2 * p := by
    field_simp at hsum; nlinarith [pi_pos]
  have hn : J.card * (p - 3) + 2 * R.k = 2 * p := by
    have : ((p - 3 : ℕ) : ℝ) = p - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← this] at hr; exact_mod_cast hr
  have hJ1 : J.card ≤ 1 := by
    by_contra h; push Not at h
    have : 2 * (p - 3) ≤ J.card * (p - 3) := Nat.mul_le_mul_right _ h
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ1 with h0 | h1
  · left
    refine ⟨fun i => (hg i).resolve_right fun e => ?_, by rw [h0] at hn; omega⟩
    have : i ∈ J := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [card_eq_zero.mp h0] at this; exact absurd this (notMem_empty _)
  · right
    obtain ⟨i0, hi0⟩ := card_eq_one.mp h1
    refine ⟨i0, fun i hi => (hg i).resolve_right fun e => hi ?_, by rw [h1] at hn; omega⟩
    have : i ∈ J := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [hi0] at this; exact mem_singleton.mp this

theorem cos_two_pi_div_pos {p : ℕ} (hp : 4 < p) : 0 < cos (2 * π / p) := by
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp
  apply cos_pos_of_mem_Ioo; constructor
  · have : 0 < 2 * π / p := by positivity
    linarith [pi_pos]
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]

/-- The ring positions `L⁻¹ (ringPt a (θs + m φ))`, `m ∈ ℤ`. -/
def ringSeq (L : Eu 3 ≃ₗᵢ[ℝ] Eu 3) (a θs φ : ℝ) (m : ℤ) : Eu 3 := L.symm (ringPt a (θs + m * φ))

section RingSeq

variable (L : Eu 3 ≃ₗᵢ[ℝ] Eu 3) {a θs φ : ℝ}

theorem ringSeq_per {p : ℕ} (hp : 0 < p) (hφ : φ = 2 * π / p) (m : ℤ) :
    ringSeq L a θs φ (m + p) = ringSeq L a θs φ m := by
  unfold ringSeq
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have : θs + ((m + p : ℤ) : ℝ) * φ = (θs + m * φ) + 2 * π * ((1 : ℕ) : ℝ) := by
    push_cast; rw [hφ]; field_simp; ring
  rw [this, ringPt_add_two_pi]

theorem inner_ringSeq (ha : a ^ 2 ≤ 1) (m m' : ℤ) :
    ⟪ringSeq L a θs φ m, ringSeq L a θs φ m'⟫ = a ^ 2 + (1 - a ^ 2) * cos ((m - m') * φ) := by
  unfold ringSeq
  rw [LinearIsometryEquiv.inner_map_map, inner_ringPt ha]; congr 3; ring

theorem norm_ringSeq (ha : a ^ 2 ≤ 1) (m : ℤ) : ‖ringSeq L a θs φ m‖ = 1 := by
  unfold ringSeq; rw [LinearIsometryEquiv.norm_map, norm_ringPt ha]

theorem inner_apex_ringSeq {x : Eu 3} (hL : L x = zN) (m : ℤ) :
    ⟪x, ringSeq L a θs φ m⟫ = -a := by
  unfold ringSeq; rw [inner_symm_right, hL, inner_zN_ringPt]

theorem inner_map_ringSeq (w : Eu 3) (m : ℤ) :
    ⟪L w, ringPt a (θs + m * φ)⟫ = ⟪w, ringSeq L a θs φ m⟫ := by
  unfold ringSeq; rw [inner_symm_right]

theorem ringSeq_inj {p : ℕ} (hp : 0 < p) (hφ : φ = 2 * π / p) (ha : a ^ 2 < 1) {n n' : ℕ}
    (hn : n < p) (hn' : n' < p) (e : ringSeq L a θs φ n = ringSeq L a θs φ n') : n = n' := by
  unfold ringSeq at e
  have e' := L.symm.injective e
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hφ0 : 0 < φ := by rw [hφ]; positivity
  have hφp : φ * p = 2 * π := by rw [hφ]; field_simp
  have hlt : ∀ u v : ℕ, u < p → v < p →
      θs + ((u : ℤ) : ℝ) * φ - (θs + ((v : ℤ) : ℝ) * φ) < 2 * π := by
    intro u v hu hv
    have h1 : (u : ℝ) < p := by exact_mod_cast hu
    have h2 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have : ((u : ℤ) : ℝ) - ((v : ℤ) : ℝ) < p := by push_cast; linarith
    nlinarith
  have := ringPt_inj ha e' (hlt n n' hn hn') (hlt n' n hn' hn)
  have h2 : ((n : ℤ) : ℝ) = ((n' : ℤ) : ℝ) :=
    mul_right_cancel₀ hφ0.ne' (show ((n : ℤ) : ℝ) * φ = ((n' : ℤ) : ℝ) * φ by linarith)
  exact_mod_cast h2

end RingSeq

/-- **The sinusoid step**: at `a = a_p`, `p = 2ℓ + 1`, if the ring positions `j - 1, j, j + 1`
around the apex `x` are points of `S`, then so are the positions `j ± ℓ`. -/
theorem ringSeq_step {p ℓ : ℕ} (hℓ : p = 2 * ℓ + 1) (hp7 : 7 ≤ p) {S : Finset (Eu 3)}
    (hS : IsStressedSet S (aP p)) {x : Eu 3} (hx : x ∈ S) (L : Eu 3 ≃ₗᵢ[ℝ] Eu 3)
    (hL : L x = zN) {θs φ : ℝ} (hφ : φ = 2 * π / p) (j : ℤ)
    (hj : ringSeq L (aP p) θs φ j ∈ S) (hj1 : ringSeq L (aP p) θs φ (j + 1) ∈ S)
    (hj2 : ringSeq L (aP p) θs φ (j - 1) ∈ S) :
    ringSeq L (aP p) θs φ (j + ℓ) ∈ S ∧ ringSeq L (aP p) θs φ (j - ℓ) ∈ S := by
  classical
  have hp3 : 2 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have ha0 : 0 < aP p := aP_pos hp3
  have ha12 : aP p < 1 / 2 := aP_lt_half hp3
  have ha2 : aP p ^ 2 < 1 := by nlinarith
  have hℓφ : (ℓ : ℝ) * φ = π - π / p := by
    rw [hφ, hℓ]; push_cast; field_simp; ring
  have hcφ : 0 < cos φ := by rw [hφ]; exact cos_two_pi_div_pos (by omega)
  have hnext : ∀ m : ℤ, -aP p < ⟪ringSeq L (aP p) θs φ m, ringSeq L (aP p) θs φ (m + 1)⟫ ∧
      -aP p < ⟪ringSeq L (aP p) θs φ m, ringSeq L (aP p) θs φ (m - 1)⟫ := by
    intro m
    rw [inner_ringSeq L ha2.le, inner_ringSeq L ha2.le]
    have e1 : ((m : ℝ) - ((m + 1 : ℤ) : ℝ)) * φ = -φ := by push_cast; ring
    have e2 : ((m : ℝ) - ((m - 1 : ℤ) : ℝ)) * φ = φ := by push_cast; ring
    rw [e1, e2, cos_neg]
    have : 0 < 1 - aP p ^ 2 := by linarith
    constructor <;> nlinarith [mul_pos this hcφ]
  have hk3 : aP p * (((3 : ℕ) : ℝ) - 1) < 1 := by push_cast; linarith
  have hdeg := hS.tight_degree ha0 hk3 hj
  set T := S.filter (fun u => u ≠ ringSeq L (aP p) θs φ j ∧
    ⟪ringSeq L (aP p) θs φ j, u⟫ = -aP p) with hT
  have hsub : T.erase x ⊆ {ringSeq L (aP p) θs φ (j + ℓ), ringSeq L (aP p) θs φ (j - ℓ)} := by
    intro w hw
    obtain ⟨hwx, hwT⟩ := mem_erase.mp hw
    obtain ⟨hwS, -, hmw⟩ := mem_filter.mp hwT
    have hwn : ‖w‖ = 1 := hS.2.1 w hwS
    have h0 : ⟪L w, ringPt (aP p) (θs + (j : ℝ) * φ)⟫ = -aP p := by
      rw [inner_map_ringSeq, real_inner_comm]; exact hmw
    have hz : -aP p ≤ ⟪L w, zN⟫ := by
      rw [← hL, LinearIsometryEquiv.inner_map_map]; exact hS.2.2.1 w hwS x hx hwx
    have hp1 : -aP p ≤ ⟪L w, ringPt (aP p) (θs + (j : ℝ) * φ + 2 * π / p)⟫ := by
      have e : θs + (j : ℝ) * φ + 2 * π / p = θs + ((j + 1 : ℤ) : ℝ) * φ := by
        rw [hφ]; push_cast; ring
      rw [e, inner_map_ringSeq]
      refine hS.2.2.1 w hwS _ hj1 fun e' => ?_
      have := (hnext j).1; rw [← e'] at this; linarith
    have hm1 : -aP p ≤ ⟪L w, ringPt (aP p) (θs + (j : ℝ) * φ - 2 * π / p)⟫ := by
      have e : θs + (j : ℝ) * φ - 2 * π / p = θs + ((j - 1 : ℤ) : ℝ) * φ := by
        rw [hφ]; push_cast; ring
      rw [e, inner_map_ringSeq]
      refine hS.2.2.1 w hwS _ hj2 fun e' => ?_
      have := (hnext j).2; rw [← e'] at this; linarith
    rcases sinusoid_tight hp3 (by rw [LinearIsometryEquiv.norm_map]; exact hwn) h0 hz hp1 hm1
      with h | h | h
    · exfalso; apply hwx; apply L.injective; rw [h, hL]
    · rw [mem_insert]; left
      have e : θs + (j : ℝ) * φ + (π - π / p) = θs + ((j + ℓ : ℤ) : ℝ) * φ := by
        push_cast; rw [← hℓφ]; ring
      rw [e] at h; unfold ringSeq; rw [← h, LinearIsometryEquiv.symm_apply_apply]
    · rw [mem_insert, mem_singleton]; right
      have e : θs + (j : ℝ) * φ - (π - π / p) = θs + ((j - ℓ : ℤ) : ℝ) * φ := by
        push_cast; rw [← hℓφ]; ring
      rw [e] at h; unfold ringSeq; rw [← h, LinearIsometryEquiv.symm_apply_apply]
  have hcard2 : 2 ≤ (T.erase x).card := by
    have := pred_card_le_card_erase (s := T) (a := x); omega
  have hA : ringSeq L (aP p) θs φ (j + ℓ) ∈ T.erase x := by
    by_contra hA
    have : T.erase x ⊆ {ringSeq L (aP p) θs φ (j - ℓ)} := fun w hw => by
      rcases mem_insert.mp (hsub hw) with h | h
      · exact absurd (h ▸ hw) hA
      · exact h
    have := card_le_card this; rw [card_singleton] at this; omega
  have hB : ringSeq L (aP p) θs φ (j - ℓ) ∈ T.erase x := by
    by_contra hB
    have : T.erase x ⊆ {ringSeq L (aP p) θs φ (j + ℓ)} := fun w hw => by
      rcases mem_insert.mp (hsub hw) with h | h
      · exact mem_singleton.mpr h
      · exact absurd (mem_singleton.mp h ▸ hw) hB
    have := card_le_card this; rw [card_singleton] at this; omega
  exact ⟨(mem_filter.mp (mem_erase.mp hA).2).1, (mem_filter.mp (mem_erase.mp hB).2).1⟩

/-- **One long gap is impossible** (manuscript, proof of Theorem `thm:cardinal`, second case):
at `a = a_p`, `p = 2ℓ + 1 ≥ 7`, if the tight neighbours of `x` are `ℓ + 2` consecutive vertices
of a regular `p`-gon on its tight circle, then the inner ring points force all the other vertices
into `S`, so `x` would have `p` tight neighbours. -/
theorem no_one_long_gap {p : ℕ} (hp : Odd p) (hp7 : 7 ≤ p) {S : Finset (Eu 3)}
    (hS : IsStressedSet S (aP p)) {x : Eu 3} (hx : x ∈ S) (R : PolarRep S (aP p) x)
    {θs : ℝ} (hk : 2 * R.k = p + 3)
    (hmem : ∀ n : ℕ, n < R.k →
      ringSeq R.L (aP p) θs (2 * π / p) n ∈ tightNbrs S (aP p) x) : False := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hp
  have hp3 : 2 < p := by omega
  have ha2 : aP p ^ 2 < 1 := by nlinarith [aP_pos hp3, aP_lt_half hp3]
  have hrrS : ∀ n : ℕ, n < R.k → ringSeq R.L (aP p) θs (2 * π / p) n ∈ S :=
    fun n hn => (mem_tightNbrs.mp (hmem n hn)).1
  have hstep := ringSeq_step hℓ hp7 hS hx R.L R.hL (θs := θs) rfl
  have hall : ∀ n : ℕ, n < p → ringSeq R.L (aP p) θs (2 * π / p) n ∈ tightNbrs S (aP p) x := by
    intro n hn
    have hS' : ringSeq R.L (aP p) θs (2 * π / p) n ∈ S := by
      by_cases h1 : n < R.k
      · exact hrrS n h1
      · have hj : ∀ j : ℕ, 2 ≤ j → j + 1 ≤ ℓ → _ := fun j h2 h3 => hstep j
          (hrrS j (by omega)) (by have := hrrS (j + 1) (by omega); push_cast at this; exact this)
          (by have := hrrS (j - 1) (by omega)
              rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega] at this; exact this)
        by_cases h2 : n + 1 < p
        · have := (hj (n - ℓ) (by omega) (by omega)).1
          rwa [show ((n - ℓ : ℕ) : ℤ) + ℓ = n by omega] at this
        · have := (hj (ℓ - 1) (by omega) (by omega)).2
          rw [show ((ℓ - 1 : ℕ) : ℤ) - ℓ = (n : ℤ) - p by omega,
            ← ringSeq_per R.L (by omega : 0 < p) rfl] at this
          simpa using this
    refine mem_tightNbrs.mpr ⟨hS', fun e => ?_, inner_apex_ringSeq R.L R.hL _⟩
    have := inner_apex_ringSeq (a := aP p) (θs := θs) (φ := 2 * π / p) R.L R.hL n
    rw [e, real_inner_self_eq_norm_sq, hS.2.1 x hx] at this
    linarith [aP_pos hp3]
  have hinj : Set.InjOn (fun n : ℕ => ringSeq R.L (aP p) θs (2 * π / p) n)
      (range p : Finset ℕ) := by
    intro n hn n' hn' e
    simp only [coe_range, Set.mem_Iio] at hn hn'
    exact ringSeq_inj R.L (by omega) rfl ha2 hn hn' e
  have hsubN : (range p).image (fun n : ℕ => ringSeq R.L (aP p) θs (2 * π / p) n) ⊆
      tightNbrs S (aP p) x := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    exact hall n (mem_range.mp hn)
  have hc := card_le_card hsubN
  rw [card_image_of_injOn hinj, card_range, ← R.k_eq ha2] at hc
  omega

/-- **Theorem `thm:cardinal`, equality case, `p ≥ 7`**, given the named proposition
`HasPolarTiling`: a positively stressed set of `p + 1` points on `S²` at `1/3 ≤ a ≤ a_p` has
`a = a_p` and is congruent to the regular `p`-gon pyramid. -/
theorem cardinal_eq_of_tiling (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp7 : 7 ≤ p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i := by
  classical
  have hp3 : 2 < p := by omega
  have ha2 : a ^ 2 < 1 := by nlinarith [aP_lt_half hp3]
  obtain ⟨R⟩ := hS.exists_polarReps ha2
  obtain ⟨haeq, hg, hsumk⟩ := tiling_extremal hT hp3 h13 ha hS hcard R
  subst haeq
  refine ⟨rfl, ?_⟩
  obtain ⟨x, hk4⟩ : ∃ x : S, 4 ≤ (R x).k := by
    by_contra h; push Not at h
    have : ∑ x : S, (R x).k ≤ ∑ _x : S, 3 := sum_le_sum fun x _ => by have := h x; omega
    rw [sum_const, card_univ, Fintype.card_coe, hcard, smul_eq_mul] at this
    omega
  have hk0 : 0 < (R x).k := by omega
  have bridge : ∀ (i0 : Fin (R x).k), (∀ i, i ≠ i0 → (R x).gap i = 2 * π / p) →
      ∀ n : ℕ, n < (R x).k → ringSeq (R x).L (aP p) ((R x).θN (i0 + 1)) (2 * π / p) n ∈
        tightNbrs S (aP p) x := by
    intro i0 hg0 n hn
    have := (R x).ring_of_gaps hk0 i0 hg0 n hn
    unfold ringSeq; push_cast; exact this
  rcases (R x).long_gap_count hp7 hk4 (hg x) with ⟨hall, hkp⟩ | ⟨i0, hg0, hk⟩
  · have hmem := bridge ⟨0, hk0⟩ (fun i _ => hall i)
    set θs := (R x).θN ((⟨0, hk0⟩ : Fin (R x).k) + 1)
    have ha2' : aP p ^ 2 ≤ 1 := aP_sq_le_one hp3
    refine congr_pyramid_of_gram hp3 hcard x.2 (hS.2.1 _ x.2)
      (fun n => ringSeq (R x).L (aP p) θs (2 * π / p) (n : ℕ))
      (fun n => (mem_tightNbrs.mp (hmem n (by omega))).1)
      (fun n => inner_apex_ringSeq _ (R x).hL _) (fun i j => ?_)
    rw [inner_ringSeq _ ha2']; congr 3; push_cast; ring
  · exact (no_one_long_gap hp hp7 hS x.2 (R x) hk (bridge i0 hg0)).elim

/-- **Theorem `thm:cardinal`, equality case, every odd `p ≥ 3`**: a positively stressed set of
`p + 1` points on `S²` at `1/3 ≤ a ≤ a_p` (diameter in `[ζ₂, r_p]`) has `a = a_p` and is
congruent to the regular `p`-gon pyramid. For `p = 3, 5` this is unconditional
(`cardinal_eq_three`, `cardinal_eq_five_s2`); for `p ≥ 7` it uses the named
proposition `HasPolarTiling`. -/
theorem cardinal_eq_pyramid (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p)
    {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 ≤ a) (ha : a ≤ aP p) (hS : IsStressedSet S a)
    (hcard : S.card = p + 1) :
    a = aP p ∧ ∃ e : Option (Fin p) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid p i) = e i := by
  obtain ⟨m, hm⟩ := hp
  rcases (by omega : p = 3 ∨ p = 5 ∨ 7 ≤ p) with h | h | h
  · subst h
    exact cardinal_eq_three (by linarith) (ha.trans_lt (aP_lt_half (by norm_num))) hS hcard
  · subst h; exact cardinal_eq_five_s2 h13 ha hS hcard
  · exact cardinal_eq_of_tiling hT ⟨m, hm⟩ h h13 ha hS hcard

/-- **Theorem `thm:cardinal`, equality case, for stationary configurations**: the stressed
support of a stationary configuration on `S²` of diameter `D ∈ [ζ₂, r_p]` with `p + 1` points
forces `D = r_p` and is congruent to the regular `p`-gon pyramid (given `HasPolarTiling`). -/
theorem stressedSupport_congr_pyramid (hT : HasPolarTiling) {p : ℕ} (hp : Odd p) (hp3 : 2 < p)
    {ι : Type*} [Fintype ι] (x : ι → Eu 3) (hx : IsUnit x) {D : ℝ} (h1 : zeta 2 ≤ D)
    (h2 : D ≤ rP p) (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w)
    (hw0 : w ≠ 0) (hcard : (stressedSupport x w).card = p + 1) :
    D = rP p ∧ ∃ e : Option (Fin p) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ i, L (pyramid p i) = e i := by
  have hD0 : 0 ≤ D := (zeta_pos 2).le.trans h1
  have hDπ : D ≤ π := h2.trans (rP_lt_pi hp3).le
  have hz : cos (zeta 2) = -1 / 3 := by
    rw [zeta, cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h13 : 1 / 3 ≤ -cos D := by
    have := cos_le_cos_of_nonneg_of_le_pi (zeta_pos 2).le hDπ h1; linarith
  have ha : -cos D ≤ aP p := by
    have := cos_le_cos_of_nonneg_of_le_pi hD0 (rP_lt_pi hp3).le h2
    rw [cos_rP hp3] at this; linarith
  have hS := isStressedSet_stressedSupport x hx (by linarith) hb hw hw0
  obtain ⟨hae, e, L, hL⟩ := cardinal_eq_pyramid hT hp hp3 h13 ha hS hcard
  refine ⟨?_, e, L, hL⟩
  have : cos D = cos (rP p) := by rw [cos_rP hp3]; linarith
  exact injOn_cos ⟨hD0, hDπ⟩ ⟨(rP_pos hp3).le, (rP_lt_pi hp3).le⟩ this

end SphericalRips
