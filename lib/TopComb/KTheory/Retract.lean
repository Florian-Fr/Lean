module

public import TopComb.KTheory.Homotopy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Retraction of near-projections onto projections

A self-adjoint matrix `a` with `‖a² - a‖ ≤ 1/8` (operator norm) has no spectrum in `(1/4, 3/4)`,
and the spectral projection of `a` for `(1/2, ∞)`, defined by the continuous functional calculus,
is a projection at distance at most `1/4` from `a`. It depends continuously on `a` as long as
`‖a² - a‖ ≤ 1/8`, so continuous families of near-projections retract onto continuous families of
projections. In particular, two families of projections with `‖P x - Q x‖ ≤ 1/2` for all `x` are
homotopic: the segment `(1 - t) P + t Q` consists of near-projections.

The norm on matrices is the operator norm (`Matrix.Norms.L2Operator`).

* `TopComb.KTheory.specProj`: the spectral projection for `(1/2, ∞)`;
* `TopComb.KTheory.spectrum_subset_gapSet`: the spectral gap of a near-projection;
* `TopComb.KTheory.norm_specProj_sub_le`: `‖specProj a - a‖ ≤ 1/4`;
* `TopComb.KTheory.Proj.ofNear`: the retraction of a continuous family of near-projections;
* `TopComb.KTheory.Proj.homotopic_of_norm_sub_le`: uniformly close families of projections are
  homotopic.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- The set `[-1/2, 1/4] ∪ [3/4, 3/2]`, which contains the spectrum of every self-adjoint matrix
`a` with `‖a² - a‖ ≤ 1/8`. -/
def gapSet : Set ℝ := Icc (-1 / 2) (1 / 4) ∪ Icc (3 / 4) (3 / 2)

theorem isCompact_gapSet : IsCompact gapSet := isCompact_Icc.union isCompact_Icc

/-- The indicator function of `(1/2, ∞)`. -/
def stepHalf (t : ℝ) : ℝ := if t ≤ 1 / 2 then 0 else 1

theorem continuousOn_stepHalf : ContinuousOn stepHalf gapSet := by
  have hc : Continuous fun t : ℝ => max 0 (min 1 (2 * t - 1 / 2)) := by fun_prop
  refine hc.continuousOn.congr fun t ht => ?_
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : t ≤ 1 / 2 := by linarith
    have h4 : 2 * t - 1 / 2 ≤ 0 := by linarith
    show (if t ≤ 1 / 2 then (0 : ℝ) else 1) = max 0 (min 1 (2 * t - 1 / 2))
    simp only [h3, ↓reduceIte, max_eq_left (min_le_of_right_le h4)]
  · have h3 : ¬ t ≤ 1 / 2 := by linarith
    have h4 : 1 ≤ 2 * t - 1 / 2 := by linarith
    show (if t ≤ 1 / 2 then (0 : ℝ) else 1) = max 0 (min 1 (2 * t - 1 / 2))
    simp only [h3, ↓reduceIte, min_eq_left h4, max_eq_right zero_le_one]

theorem stepHalf_mul_self (t : ℝ) : stepHalf t * stepHalf t = stepHalf t := by
  unfold stepHalf; split_ifs <;> simp

/-- The spectral projection of a matrix for `(1/2, ∞)`: `cfc` of the indicator of `(1/2, ∞)`
(zero if the matrix is not self-adjoint). -/
def specProj (a : Mat N) : Mat N := cfc stepHalf a

theorem continuousOn_spectrum (f : ℝ → ℝ) (a : Mat N) : ContinuousOn f (spectrum ℝ a) :=
  (Matrix.finite_real_spectrum (A := a)).continuousOn f

theorem specProj_mul_self (a : Mat N) : specProj a * specProj a = specProj a := by
  unfold specProj
  by_cases ha : IsSelfAdjoint a
  · rw [← cfc_mul stepHalf stepHalf a (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
    exact cfc_congr fun t _ => stepHalf_mul_self t
  · simp [cfc_apply_of_not_predicate a ha]

theorem isSelfAdjoint_specProj (a : Mat N) : IsSelfAdjoint (specProj a) :=
  cfc_predicate stepHalf a

theorem conjTranspose_specProj (a : Mat N) : (specProj a)ᴴ = specProj a :=
  isSelfAdjoint_specProj a

/-- Real spectral values are bounded by the operator norm. -/
theorem abs_le_norm_of_mem_spectrum {a : Mat N} {t : ℝ} (ht : t ∈ spectrum ℝ a) : |t| ≤ ‖a‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [spectrum.of_subsingleton] at ht
    exact ht.elim
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have := spectrum.norm_le_norm_of_mem ht
    rwa [Real.norm_eq_abs] at this

theorem sq_sub_mem_spectrum {a : Mat N} (ha : IsSelfAdjoint a) {t : ℝ} (ht : t ∈ spectrum ℝ a) :
    t * t - t ∈ spectrum ℝ (a * a - a) := by
  have h : a * a - a = cfc (fun s : ℝ => s * s - s) a := by
    rw [cfc_sub (fun s : ℝ => s * s) (fun s : ℝ => s) a (continuousOn_spectrum _ _)
      (continuousOn_spectrum _ _), cfc_mul (fun s : ℝ => s) (fun s : ℝ => s) a
      (continuousOn_spectrum _ _) (continuousOn_spectrum _ _), cfc_id' ℝ a]
  rw [h, cfc_map_spectrum (fun s : ℝ => s * s - s) a ha (continuousOn_spectrum _ _)]
  exact ⟨t, ht, rfl⟩

theorem abs_sq_sub_le {a : Mat N} (ha : IsSelfAdjoint a) {t : ℝ} (ht : t ∈ spectrum ℝ a) :
    |t * t - t| ≤ ‖a * a - a‖ :=
  abs_le_norm_of_mem_spectrum (sq_sub_mem_spectrum ha ht)

/-- The spectral gap of a near-projection. -/
theorem spectrum_subset_gapSet {a : Mat N} (ha : IsSelfAdjoint a) (h : ‖a * a - a‖ ≤ 1 / 8) :
    spectrum ℝ a ⊆ gapSet := by
  intro t ht
  have h2 := (abs_sq_sub_le ha ht).trans h
  rw [abs_le] at h2
  obtain ⟨h3, h4⟩ := h2
  by_cases ht2 : t ≤ 1 / 2
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

/-- The spectrum of a projection lies in `{0, 1}`. -/
theorem eq_zero_or_eq_one_of_mem_spectrum {p : Mat N} (hp : p * p = p) (hsa : pᴴ = p) {t : ℝ}
    (ht : t ∈ spectrum ℝ p) : t = 0 ∨ t = 1 := by
  have h := abs_sq_sub_le (a := p) hsa ht
  rw [hp, sub_self, norm_zero] at h
  have h' : t * (t - 1) = 0 := by
    have := abs_nonpos_iff.mp h
    linarith
  rcases mul_eq_zero.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The spectral projection of a projection is the projection itself. -/
theorem specProj_eq_self {p : Mat N} (hp : p * p = p) (hsa : pᴴ = p) : specProj p = p := by
  have hsa' : IsSelfAdjoint p := hsa
  unfold specProj
  calc cfc stepHalf p = cfc (fun t : ℝ => t) p := by
        refine cfc_congr fun t ht => ?_
        rcases eq_zero_or_eq_one_of_mem_spectrum hp hsa ht with rfl | rfl <;> norm_num [stepHalf]
    _ = p := cfc_id' ℝ p

/-- A near-projection is at distance at most `1/4` from its spectral projection. -/
theorem norm_specProj_sub_le {a : Mat N} (ha : IsSelfAdjoint a) (h : ‖a * a - a‖ ≤ 1 / 8) :
    ‖specProj a - a‖ ≤ 1 / 4 := by
  have : specProj a - a = cfc (fun t : ℝ => stepHalf t - t) a := by
    rw [cfc_sub stepHalf (fun t : ℝ => t) a (continuousOn_spectrum _ _)
      (continuousOn_spectrum _ _), cfc_id' ℝ a]
    rfl
  rw [this]
  refine norm_cfc_le (by norm_num) fun t ht => ?_
  have h2 := (abs_sq_sub_le ha ht).trans h
  rw [abs_le] at h2
  obtain ⟨h3, h4⟩ := h2
  rw [Real.norm_eq_abs, abs_le]
  unfold stepHalf
  split_ifs with ht2
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- The spectral projections of a continuous family of near-projections form a continuous
family. -/
theorem continuous_specProj {Y : Type*} [TopologicalSpace Y] {a : Y → Mat N} (hc : Continuous a)
    (hsa : ∀ y, (a y)ᴴ = a y) (h : ∀ y, ‖a y * a y - a y‖ ≤ 1 / 8) :
    Continuous fun y => specProj (a y) :=
  Continuous.cfc' isCompact_gapSet stepHalf hc (fun y => spectrum_subset_gapSet (hsa y) (h y))
    continuousOn_stepHalf hsa

namespace Proj

variable {X : Type*} [TopologicalSpace X]

/-- The retraction of a continuous family of near-projections (`aᴴ = a`, `‖a² - a‖ ≤ 1/8`) onto
a continuous family of projections: the spectral projections for `(1/2, ∞)`. -/
def ofNear (a : C(X, Mat N)) (hsa : ∀ x, (a x)ᴴ = a x) (h : ∀ x, ‖a x * a x - a x‖ ≤ 1 / 8) :
    Proj X N :=
  ⟨⟨fun x => specProj (a x), continuous_specProj a.continuous hsa h⟩,
    fun _ => specProj_mul_self _, fun _ => conjTranspose_specProj _⟩

theorem ofNear_apply (a : C(X, Mat N)) (hsa : ∀ x, (a x)ᴴ = a x)
    (h : ∀ x, ‖a x * a x - a x‖ ≤ 1 / 8) (x : X) : ofNear a hsa h x = specProj (a x) := rfl

theorem norm_ofNear_sub_le (a : C(X, Mat N)) (hsa : ∀ x, (a x)ᴴ = a x)
    (h : ∀ x, ‖a x * a x - a x‖ ≤ 1 / 8) (x : X) : ‖ofNear a hsa h x - a x‖ ≤ 1 / 4 :=
  norm_specProj_sub_le (hsa x) (h x)

/-- The retraction fixes families of projections. -/
theorem ofNear_apply_eq {a : C(X, Mat N)} (hsa : ∀ x, (a x)ᴴ = a x)
    (h : ∀ x, ‖a x * a x - a x‖ ≤ 1 / 8) {x : X} (hx : a x * a x = a x) :
    ofNear a hsa h x = a x :=
  specProj_eq_self hx (hsa x)

/-- The norm of a projection is at most `1`. -/
theorem norm_apply_le_one (P : Proj X N) (x : X) : ‖P x‖ ≤ 1 := by
  have h : ‖P x‖ * ‖P x‖ = ‖P x‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, P.conjTranspose_eq, P.mul_self]
  rcases eq_or_ne ‖P x‖ 0 with h0 | h0
  · rw [h0]; exact zero_le_one
  · exact (mul_left_cancel₀ h0 (h.trans (mul_one _).symm)).le

/-- The segment between two projections consists of near-projections:
`a² - a = (t² - t) (Q - P)²` for `a = P + t (Q - P)`. -/
theorem segment_sq_sub {p q : Mat N} (hp : p * p = p) (hq : q * q = q) (t : ℂ) :
    (p + t • (q - p)) * (p + t • (q - p)) - (p + t • (q - p)) =
      (t * t - t) • ((q - p) * (q - p)) := by
  set d := q - p
  have hq' : q = p + d := by simp [d]
  have hd : p * d + d * p = d - d * d := by
    have := hq
    rw [hq'] at this
    simp only [add_mul, mul_add, hp] at this
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    abel
  have e : (p + t • d) * (p + t • d) - (p + t • d) =
      t • (p * d + d * p) + (t * t) • (d * d) - t • d := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hp, smul_add]
    abel
  rw [e, hd]
  simp only [smul_sub, sub_smul]
  abel

/-- Two continuous families of projections with `‖P x - Q x‖ ≤ 1/2` everywhere are homotopic,
through the retraction of the segment `(1 - t) P + t Q`. -/
theorem homotopic_of_norm_sub_le {P Q : Proj X N} (h : ∀ x, ‖P x - Q x‖ ≤ 1 / 2) :
    P.Homotopic Q := by
  let a : C(unitInterval × X, Mat N) :=
    ⟨fun y => P y.2 + ((y.1 : ℝ) : ℂ) • (Q y.2 - P y.2), by fun_prop⟩
  have hsa : ∀ y, (a y)ᴴ = a y := fun y => by
    simp [a, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, P.conjTranspose_eq,
      Q.conjTranspose_eq]
  have hnear : ∀ y, ‖a y * a y - a y‖ ≤ 1 / 8 := fun y => by
    have e := segment_sq_sub (P.mul_self y.2) (Q.mul_self y.2) ((y.1 : ℝ) : ℂ)
    simp only [a, ContinuousMap.coe_mk]
    rw [e, norm_smul]
    have ht0 : (0 : ℝ) ≤ y.1 := y.1.2.1
    have ht1 : (y.1 : ℝ) ≤ 1 := y.1.2.2
    have h1 : ‖((y.1 : ℝ) : ℂ) * ((y.1 : ℝ) : ℂ) - ((y.1 : ℝ) : ℂ)‖ ≤ 1 / 4 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> nlinarith [sq_nonneg ((y.1 : ℝ) - 1 / 2)]
    have h2 : ‖(Q y.2 - P y.2) * (Q y.2 - P y.2)‖ ≤ 1 / 4 := by
      have hd : ‖Q y.2 - P y.2‖ ≤ 1 / 2 := by rw [norm_sub_rev]; exact h y.2
      calc _ ≤ ‖Q y.2 - P y.2‖ * ‖Q y.2 - P y.2‖ := norm_mul_le _ _
        _ ≤ 1 / 2 * (1 / 2) := by gcongr
        _ = 1 / 4 := by norm_num
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨ofNear a hsa hnear, fun x => ?_, fun x => ?_⟩
  · rw [ofNear_apply_eq hsa hnear] <;> simp [a, P.mul_self]
  · rw [ofNear_apply_eq hsa hnear] <;> simp [a, Q.mul_self]

end Proj

end TopComb.KTheory
