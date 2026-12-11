module

public import TopComb.Unknot.VertexMove
public import TopComb.Unknot.GaugeChart
public import TopComb.Unknot.CollarPush
public import TopComb.MW.LML.AssemblyData

@[expose] public section

/-!
# Local PL translations and linear changes inside a cube

Truncate the components of an affine displacement by a tent function which vanishes
outside the cube. A displacement with Lipschitz constant less than one gives a PL
automorphism by the contraction principle. It equals the original affine displacement
on a neighborhood of the origin and fixes the entire boundary.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Filter Topology TopComb.UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {n : ℕ}

private def margin (r : ℝ) (x : V n) := max 0 (r * (1-‖x‖))

private def clipped (r : ℝ) (a : V n) (B : V n →L[ℝ] V n) (x : V n) : V n := fun i =>
  max (-margin r x) (min (margin r x) (a i + B x i))

private theorem abs_max_sub_max {a b c d L : ℝ} (h : |a-c| ≤ L) (h' : |b-d| ≤ L) :
    |max a b - max c d| ≤ L := by rw [abs_le] at *; grind

private theorem abs_min_sub_min {a b c d L : ℝ} (h : |a-c| ≤ L) (h' : |b-d| ≤ L) :
    |min a b - min c d| ≤ L := by rw [abs_le] at *; grind

private theorem margin_lip {r : ℝ} (hr : 0 ≤ r) (x y : V n) :
    |margin r x - margin r y| ≤ r * ‖x-y‖ := by
  apply abs_max_sub_max
  · simpa using mul_nonneg hr (norm_nonneg (x-y))
  · rw [← mul_sub, abs_mul, abs_of_nonneg hr, show (1-‖x‖)-(1-‖y‖) = -(‖x‖-‖y‖) by ring, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hr

private theorem clipped_lip {r : ℝ} (a : V n) (B : V n →L[ℝ] V n) (hr : ‖B‖ ≤ r) :
    VertexMove.LipOn r (clipped r a B) univ := by
  intro x _ y _
  have hr' := (norm_nonneg B).trans hr
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr' (norm_nonneg (x-y)))).2
  intro i
  change |max (-margin r x) _ - max (-margin r y) _| ≤ _
  apply abs_max_sub_max
  · simpa only [neg_sub_neg, abs_sub_comm] using margin_lip hr' x y
  · apply abs_min_sub_min (margin_lip hr' x y)
    rw [add_sub_add_left_eq_sub]
    calc
      |B x i - B y i| ≤ ‖B x - B y‖ := norm_le_pi_norm (B x - B y) i
      _ ≤ r * ‖x-y‖ := by rw [← B.map_sub]; exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

private theorem clipped_pl (r : ℝ) (a : V n) (B : V n →L[ℝ] V n) : TauCeti.IsPLOn (clipped r a B) univ := by
  have hm : TauCeti.IsPLOn (margin (n := n) r) univ := isPLOn_max (isPLOn_const' 0 _)
    (isPLOn_const_mul (isPLOn_add (isPLOn_const' 1 _) (isPLOn_neg (isPLOn_norm _))) r)
  apply isPLOn_pi
  intro i
  exact isPLOn_max (isPLOn_neg hm) (isPLOn_min hm (isPLOn_add (isPLOn_const' (a i) _)
    (isPLOn_continuousAffineMap ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => ℝ) i).comp B).toContinuousAffineMap _)))

private theorem clipped_off {r : ℝ} (a : V n) (B : V n →L[ℝ] V n) (hr : 0 ≤ r)
    {x : V n} (hx : 1 ≤ ‖x‖) : clipped r a B x = 0 := by
  have hm : margin r x = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.2 hx))
  ext i
  change max (-margin r x) (min (margin r x) _) = 0
  rw [hm, neg_zero, max_eq_left (min_le_left _ _)]

private theorem clipped_germ {r : ℝ} (a : V n) (B : V n →L[ℝ] V n) (hr : ‖a‖ < r) :
    clipped r a B =ᶠ[𝓝 0] fun x => a+B x := by
  have hm : Continuous (margin (n := n) r) := continuous_const.max
    (continuous_const.mul (continuous_const.sub continuous_norm))
  have ho := isOpen_lt ((continuous_const.add B.continuous).norm : Continuous (fun x => ‖a + B x‖)) hm
  have h0 : (0 : V n) ∈ {x | ‖a + B x‖ < margin r x} := by
    simpa only [mem_ofPred_eq, map_zero, add_zero, margin, norm_zero, sub_zero, mul_one,
      max_eq_right ((norm_nonneg a).trans hr.le)] using hr
  filter_upwards [ho.mem_nhds h0] with x hx
  ext i
  have hv := (norm_le_pi_norm (a+B x) i).trans hx.le
  have hp : |a i + B x i| ≤ margin r x := hv
  change max (-margin r x) (min (margin r x) (a i + B x i)) = a i + B x i
  rw [min_eq_right (abs_le.1 hp).2, max_eq_right (abs_le.1 hp).1]

/-- A translation and a linear perturbation of the identity are realized simultaneously
near the center. The resulting map is a global PL bijection equal to the identity on
and outside the cube. -/
theorem exists_supported_affineGerm (a : V n) (B : V n →L[ℝ] V n)
    (ha : ‖a‖ < 1) (hB : ‖B‖ < 1) :
    ∃ F : V n → V n, TauCeti.IsPLOn F univ ∧ Function.Bijective F ∧
      (∀ x, 1 ≤ ‖x‖ → F x = x) ∧ F =ᶠ[𝓝 0] fun x => x + (a + B x) := by
  let r := (1 + max ‖a‖ ‖B‖)/2
  have hm := max_lt ha hB
  have hra : ‖a‖ < r := by dsimp [r]; linarith [le_max_left ‖a‖ ‖B‖]
  have hrB : ‖B‖ ≤ r := by dsimp [r]; linarith [le_max_right ‖a‖ ‖B‖]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := (norm_nonneg B).trans hrB
  let G := clipped r a B
  have hG := clipped_lip a B hrB
  let L := ContinuousLinearMap.fst ℝ (V n) (V n) + ContinuousLinearMap.snd ℝ (V n) (V n)
  have hpl : TauCeti.IsPLOn (fun x => x + G x) univ :=
    (isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp
      ((isPLOn_id _).prodMk (clipped_pl r a B)) (mapsTo_univ _ _)
  refine ⟨fun x => x + G x, hpl, ⟨?_, ?_⟩,
    fun x hx => by change x + G x = x; rw [show G x = 0 from clipped_off a B hr0 hx, add_zero], ?_⟩
  · intro x y h
    have he : x-y = G y-G x := by abel_nf at h ⊢; linear_combination h
    by_contra hxy
    have hn := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hle := hG y trivial x trivial
    rw [← he, norm_sub_rev y x] at hle
    nlinarith
  · intro y
    exact VertexMove.exists_add_eq hr0 hr1 hG y
  · filter_upwards [clipped_germ a B hra] with x hx
    exact congrArg (x+·) hx

end TopComb.MW.LinearFrame.LML
