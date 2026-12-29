module

public import TopComb.AdaptiveMeasurements.Sphere
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Indistinguishability and reconstruction error

The algorithm returns the same output on equal measurement transcripts. A pair of inputs with
the same transcript therefore forces an error at least half the distance between their targets.
Applied to antipodal inputs, adaptive Borsuk–Ulam gives the lower bound in Corollary 2 of
M. Ullrich, arXiv:2610.33781. Supremal errors take values in `ℝ≥0∞`, so arbitrary reconstruction
maps, including those of infinite worst-case error, are included.
-/

noncomputable section
open Set Metric
open scoped ENNReal

namespace TopComb.AdaptiveMeasurements

/-- The supremal error of an arbitrary algorithm `A` on `F`, with target map `S`. -/
def worstError {X Y : Type*} [NormedAddCommGroup Y] (S : X → Y) (F : Set X) (A : X → Y) :
    ℝ≥0∞ := ⨆ x : F, ENNReal.ofReal ‖S x - A x‖

/-- The triangle-inequality estimate underlying indistinguishability lower bounds. -/
theorem norm_sub_le_two_max {Y : Type*} [NormedAddCommGroup Y] (p q a : Y) :
    ‖p - q‖ ≤ 2 * max ‖p - a‖ ‖q - a‖ := by
  have h := norm_add_le (p - a) (a - q)
  have he : (p - a) + (a - q) = p - q := by abel
  rw [he, norm_sub_rev a q] at h
  have h₁ := le_max_left ‖p - a‖ ‖q - a‖
  have h₂ := le_max_right ‖p - a‖ ‖q - a‖
  linarith

/-- Equal algorithm values force error at least half the distance of the targets. -/
theorem ofReal_half_dist_le_worstError {X Y : Type*} [NormedAddCommGroup Y]
    (S : X → Y) (F : Set X) (A : X → Y) {x y : X} (hx : x ∈ F) (hy : y ∈ F)
    (hA : A x = A y) : ENNReal.ofReal (‖S x - S y‖ / 2) ≤ worstError S F A := by
  have h := norm_sub_le_two_max (S x) (S y) (A x)
  rw [hA] at h
  have he : ‖S x - S y‖ / 2 ≤ max ‖S x - A x‖ ‖S y - A y‖ := by rw [hA]; linarith
  rcases le_total ‖S x - A x‖ ‖S y - A y‖ with hxy | hyx
  · rw [max_eq_right hxy] at he
    exact (ENNReal.ofReal_le_ofReal he).trans (le_iSup_of_le ⟨y, hy⟩ le_rfl)
  · rw [max_eq_left hyx] at he
    exact (ENNReal.ofReal_le_ofReal he).trans (le_iSup_of_le ⟨x, hx⟩ le_rfl)

/-- At least one of two antipodal inputs has reconstruction error at least its radius. -/
theorem exists_error_ge_radius {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : Set E)
    (N : AdaptiveMeasurements F n) (Φ : (Fin n → ℝ) → E) {R : ℝ} (hR : 0 < R)
    (hF : sphere (0 : E) R ⊆ F) (hd : 2 ^ n ≤ Module.finrank ℝ E) :
    ∃ x : F, R ≤ ‖(x : E) - Φ (N.eval x)‖ := by
  obtain ⟨x, hx, he⟩ := N.exists_antipodal_eq_norm_sphere F hR hF hd
  let xp : F := ⟨x, hF hx⟩
  let xm : F := ⟨-x, hF (by simpa using hx)⟩
  have h := norm_sub_le_two_max x (-x) (Φ (N.eval xp))
  have hnorm : ‖x - -x‖ = 2 * R := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
      mem_sphere_zero_iff_norm.mp hx]
  rw [hnorm] at h
  have he' : Φ (N.eval xp) = Φ (N.eval xm) := congrArg Φ he
  by_cases hp : R ≤ ‖x - Φ (N.eval xp)‖
  · exact ⟨xp, hp⟩
  · refine ⟨xm, ?_⟩
    rw [he'] at h
    have hp' : ‖x - Φ (N.eval xm)‖ < R := by rw [← he']; exact lt_of_not_ge hp
    rcases le_total ‖x - Φ (N.eval xm)‖ ‖-x - Φ (N.eval xm)‖ with hxy | hyx
    · rw [max_eq_right hxy] at h
      change R ≤ ‖-x - Φ (N.eval xm)‖
      linarith
    · rw [max_eq_left hyx] at h
      linarith

/-- **Corollary 2, lower bound.** Any uniform error smaller than the radius requires
at least `ceil(log₂(m+1))` adaptive measurements. -/
theorem clog_dimension_le_of_error_lt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : Set E)
    (N : AdaptiveMeasurements F n) (Φ : (Fin n → ℝ) → E) {R ε : ℝ}
    (hR : 0 < R) (hε : ε < R) (hF : sphere (0 : E) R ⊆ F)
    (herr : ∀ x : F, ‖(x : E) - Φ (N.eval x)‖ ≤ ε) :
    Nat.clog 2 (Module.finrank ℝ E + 1) ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  by_contra! hn
  obtain ⟨x, hx⟩ := N.exists_error_ge_radius F Φ hR hF (by omega)
  exact (hε.trans_le (hx.trans (herr x))).false

end TopComb.AdaptiveMeasurements
