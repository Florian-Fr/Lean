module

public import TopComb.Convex.ConcaveTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The first two moments of a nonnegative concave function

We prove the case of exponents one and two of Berwald's inequality for a
continuous concave function on a compact convex set, normalized to have maximum
one. Its superlevel volumes have concave n-th root. Compare them with the
volumes of slices of a cone of the same mass and base, using a single crossing
to compare first moments. This is the estimate used for the upper correlation
bound of Chan and Pak.
-/

@[expose] public section
noncomputable section
namespace TopComb
open MeasureTheory Set

namespace ConeComparison

variable {n : ℕ} {b : ℝ} {G : ℝ → ℝ}

private def cone (D b : ℝ) (n : ℕ) (t : ℝ) := D * (1 - b⁻¹ * t)^n

private theorem cone_integral (D : ℝ) (hb : 0 < b) (n : ℕ) :
    (∫ t in (0:ℝ)..b, cone D b n t) = D*b/(n+1 : ℝ) := by
  unfold cone
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun t => t ^ n) (inv_ne_zero hb.ne'),
    integral_pow, inv_mul_cancel₀ hb.ne', mul_zero, sub_zero, sub_self, one_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, inv_inv, smul_eq_mul]
  ring

private theorem cone_moment (D : ℝ) (hb : 0 < b) (n : ℕ) :
    (∫ t in (0:ℝ)..b, t * cone D b n t) = D*b^2/((n+1 : ℝ)*(n+2 : ℝ)) := by
  have h (t : ℝ) : t * cone D b n t = b * (cone D b n t - cone D b (n+1) t) := by
    unfold cone
    rw [pow_succ]
    generalize (1-b⁻¹*t)^n = p
    field_simp
    ring
  have hi (k : ℕ) : IntervalIntegrable (cone D b k) volume 0 b :=
    Continuous.intervalIntegrable (by unfold cone; fun_prop) _ _
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi n) (hi _),
    cone_integral _ hb, cone_integral _ hb]
  push_cast
  field_simp
  ring

private theorem cone_nonneg (hD : 0 ≤ G 0) (hb : 0 < b) (n : ℕ) {t : ℝ} (ht : t ≤ b) :
    0 ≤ cone (G 0) b n t :=
  mul_nonneg hD (pow_nonneg (sub_nonneg.mpr ((inv_mul_le_iff₀ hb).mpr (by simpa using ht))) _)

/-- The part of the graph at or above the comparison cone is an initial interval. -/
private theorem initial (hn : n ≠ 0) (hg : ∀ t, 0 ≤ G t)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) fun t => G t ^ (n : ℝ)⁻¹)
    (hb : 1 ≤ b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (he : cone (G 0) b n s ≤ G s)
    {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : cone (G 0) b n t ≤ G t := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rcases hs.1.eq_or_lt with h | h
  · rwa [hts.antisymm (h.ge.trans ht)]
  let a := t/s
  have ha : 0 ≤ a := div_nonneg ht h.le
  have ha' : a ≤ 1 := (div_le_one h).mpr hts
  have has : a*s = t := div_mul_cancel₀ _ h.ne'
  have hcomp (u : ℝ) (hu : u ≤ b) :
      0 ≤ (G 0) ^ (n:ℝ)⁻¹ * (1-b⁻¹*u) :=
    mul_nonneg (Real.rpow_nonneg (hg 0) _)
      (sub_nonneg.mpr ((inv_mul_le_iff₀ hb').mpr (by simpa using hu)))
  have hs' : (G 0) ^ (n:ℝ)⁻¹ * (1-b⁻¹*s) ≤ G s ^ (n:ℝ)⁻¹ := by
    apply (pow_le_pow_iff_left₀ (hcomp _ (hs.2.trans hb)) (Real.rpow_nonneg (hg s) _) hn).mp
    rw [mul_pow, Real.rpow_inv_natCast_pow (hg _) hn, Real.rpow_inv_natCast_pow (hg _) hn]
    exact he
  have hh := hc.2 (left_mem_Icc.mpr zero_le_one) hs (sub_nonneg.mpr ha') ha
    (sub_add_cancel 1 a)
  simp only [smul_eq_mul, mul_zero, zero_add, has] at hh
  have ht' : G 0 ^ (n:ℝ)⁻¹ * (1-b⁻¹*t) ≤ G t ^ (n:ℝ)⁻¹ := by
    refine le_trans ?_ ((add_le_add_right (mul_le_mul_of_nonneg_left hs' ha) _).trans hh)
    rw [← has]
    exact le_of_eq (by ring)
  have hp := pow_le_pow_left₀ (hcomp t (hts.trans (hs.2.trans hb))) ht' n
  rw [mul_pow, Real.rpow_inv_natCast_pow (hg _) hn, Real.rpow_inv_natCast_pow (hg _) hn] at hp
  exact hp

private theorem lower_mass (hn : n ≠ 0) (hg : ∀ t, 0 ≤ G t) (ha : Antitone G)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) fun t => G t ^ (n : ℝ)⁻¹) :
    G 0 / (n+1 : ℝ) ≤ ∫ t in (0:ℝ)..1, G t := by
  have he : cone (G 0) 1 n 1 ≤ G 1 := by
    simpa [cone, zero_pow hn] using hg 1
  have h := cone_integral (G 0) zero_lt_one n
  rw [mul_one] at h
  rw [← h]
  exact intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by unfold cone; fun_prop) _ _) ha.intervalIntegrable
    fun _ ht => initial hn hg hc le_rfl (right_mem_Icc.mpr zero_le_one) he ht.1 ht.2

private theorem crossing (hn : n ≠ 0) (hg : ∀ t, 0 ≤ G t)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) fun t => G t ^ (n : ℝ)⁻¹)
    (hsupp : ∀ t, 1 < t → G t = 0) (hb : 1 ≤ b) :
    ∃ c : ℝ, ∀ t ∈ Icc (0:ℝ) b,
      (t-c)*G t ≤ (t-c)*cone (G 0) b n t := by
  let S := {s ∈ Icc (0:ℝ) 1 | cone (G 0) b n s ≤ G s}
  have hS : S.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [cone]⟩
  have hbd : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
  refine ⟨sSup S, ?_⟩
  intro t ht
  rcases lt_trichotomy (G t) (cone (G 0) b n t) with h|h|h
  · have hc' : sSup S ≤ t := by
      refine csSup_le hS ?_
      intro s hs
      by_contra! hts
      exact h.not_ge (initial hn hg hc hb hs.1 hs.2 ht.1 hts.le)
    exact mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hc')
  · exact le_of_eq (congrArg ((t-sSup S) * ·) h)
  · have ht' : t ≤ 1 := by
      by_contra! hh
      rw [hsupp t hh] at h
      exact h.not_ge (cone_nonneg (hg 0) (zero_lt_one.trans_le hb) n ht.2)
    exact mul_le_mul_of_nonpos_left h.le
      (sub_nonpos.mpr (le_csSup hbd (show t ∈ S from ⟨⟨ht.1,ht'⟩,h.le⟩)))

private theorem compare (hn : n ≠ 0) (hg : ∀ t, 0 ≤ G t) (ha : Antitone G)
    (hc : ConcaveOn ℝ (Icc (0:ℝ) 1) fun t => G t ^ (n : ℝ)⁻¹)
    (hsupp : ∀ t, 1 < t → G t = 0) (hb : 1 ≤ b)
    (hm : (∫ t in (0:ℝ)..b, G t) = G 0 * b / (n+1 : ℝ)) :
    (∫ t in (0:ℝ)..b, t * G t) ≤ G 0 * b^2 / ((n+1 : ℝ)*(n+2 : ℝ)) := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨c,hc'⟩ := crossing hn hg hc hsupp hb
  have hi : IntervalIntegrable G volume 0 b := ha.intervalIntegrable
  have hj : IntervalIntegrable (cone (G 0) b n) volume 0 b :=
    Continuous.intervalIntegrable (by unfold cone; fun_prop) _ _
  have hi' : ContinuousOn (fun t : ℝ => t-c) (uIcc (0:ℝ) b) := by fun_prop
  have h := intervalIntegral.integral_mono_on hb'.le (hi.continuousOn_mul hi')
    (hj.continuousOn_mul hi') hc'
  have shift (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 b) :
      (∫ t in (0:ℝ)..b, (t-c)*F t) =
      (∫ t in (0:ℝ)..b, t*F t) - c * ∫ t in (0:ℝ)..b, F t := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hF.continuousOn_mul (g := fun t => t) continuousOn_id)
      (hF.continuousOn_mul (g := fun _ => c) continuousOn_const), intervalIntegral.integral_const_mul]
  rw [shift _ hi, shift _ hj, hm, cone_integral _ hb', cone_moment _ hb'] at h
  exact (sub_le_sub_iff_right _).mp h

end ConeComparison

open ConeComparison in
/-- **Berwald's inequality for the first two moments.** On a compact convex set of
positive volume in dimension n, a continuous nonnegative concave function of maximum
one has second moment at most 2(n+1)/(n+2) times the square of its mean. -/
theorem concave_moment {ι : Type*} [Fintype ι] [Nonempty ι] {K : Set (ι → ℝ)}
    (_hK : Convex ℝ K) (hKc : IsCompact K) (hv : 0 < volume.real K) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hc : ConcaveOn ℝ K f) (hf0 : ∀ x ∈ K, 0 ≤ f x)
    (hf1 : ∀ x ∈ K, f x ≤ 1) (he : ∃ x ∈ K, f x = 1) :
    0 < (∫ x in K, f x) ∧ ((Fintype.card ι : ℝ)+2) * volume.real K * (∫ x in K, (f x)^2) ≤
      2 * ((Fintype.card ι : ℝ)+1) * (∫ x in K, f x)^2 := by
  let n := Fintype.card ι
  let G := concaveTail K f
  let I := ∫ x in K, f x
  have hg := concaveTail_nonneg K f
  have ha := concaveTail_antitone hKc f
  have hc' := concaveOn_concaveTail_rpow hKc hc hf.continuousOn he
  have hD : G 0 = volume.real K := concaveTail_zero hf0
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hmin : volume.real K / (n+1 : ℝ) ≤ I := by
    have h := lower_mass hn hg ha hc'
    rw [intervalIntegral.integral_of_le zero_le_one, integral_concaveTail hKc hf.continuousOn
      hf0 hf1 le_rfl, concaveTail_zero hf0] at h
    exact h
  refine ⟨lt_of_lt_of_le (by positivity) hmin, ?_⟩
  let b := I * (n+1 : ℝ) / volume.real K
  have hb : 1 ≤ b := (one_le_div hv).mpr ((div_le_iff₀ (by positivity)).mp hmin)
  have hb' := zero_lt_one.trans_le hb
  have hm : (∫ t in (0:ℝ)..b, G t) = G 0 * b / (n+1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hb'.le, hD]
    refine (integral_concaveTail hKc hf.continuousOn hf0 hf1 hb).trans ?_
    change I = _
    unfold b
    field_simp
  have h := ConeComparison.compare hn hg ha hc'
    (fun _ ht => concaveTail_eq_zero_of_one_lt hf1 ht) hb hm
  rw [intervalIntegral.integral_of_le hb'.le, concaveTail_zero hf0] at h
  rw [← two_mul_integral_mul_concaveTail hKc hf.continuousOn hf0 hf1 hb]
  change ((n:ℝ)+2)*volume.real K * _ ≤ 2*((n:ℝ)+1)*I^2
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (by positivity)) (le_of_eq ?_)
  unfold b
  field_simp

end TopComb
