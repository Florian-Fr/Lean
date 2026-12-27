module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Chapter 15: The spaces `ℓ_p`

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.1, p. 357.
-/

public section

open scoped ENNReal

namespace LecturesOnDiscreteGeometry

/-- **The spaces `ℓ_p^d` and `ℓ_∞^d`** (p. 357). The space `ℓ_p^d` is `ℝ^d` with the norm
`(∑ |x_i|^p)^(1/p)`, for `1 ≤ p < ∞`; the space `ℓ_∞^d` has the norm `max |x_i|`, stated here by its
upper bounds; and for `p = 2` the norm is the Euclidean one. -/
theorem page_357_finite_dimensional (d : ℕ) :
    (∀ p : ℝ, 1 ≤ p → ∀ x : PiLp (ENNReal.ofReal p) fun _ : Fin d => ℝ,
      ‖x‖ = (∑ i, |x i| ^ p) ^ (1 / p)) ∧
      (∀ (x : PiLp ∞ fun _ : Fin d => ℝ) (r : ℝ), 0 ≤ r → (‖x‖ ≤ r ↔ ∀ i, |x i| ≤ r)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = √(∑ i, x i ^ 2) := by
  refine ⟨fun p hp x => ?_, fun x r hr => ?_, fun x => ?_⟩
  · have h : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
    rw [PiLp.norm_eq_sum (by rw [h]; linarith), h]
    rfl
  · rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hr]
    rfl
  · simp [EuclideanSpace.norm_eq]

/-- **The space `ℓ_p`** (p. 357), for `1 ≤ p < ∞`. It consists of the sequences `x` of real numbers
for which `∑ |x_i|^p` converges, with the norm `(∑ |x_i|^p)^(1/p)`. -/
theorem page_357_sequence_space {p : ℝ} (hp : 1 ≤ p) :
    (∀ x : ℕ → ℝ, Memℓp x (ENNReal.ofReal p) ↔ Summable fun i => |x i| ^ p) ∧
      ∀ x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p), ‖x‖ = (∑' i, |x i| ^ p) ^ (1 / p) := by
  have h : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have h0 : 0 < (ENNReal.ofReal p).toReal := by rw [h]; linarith
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [memℓp_gen_iff h0, h]
    rfl
  · rw [lp.norm_eq_tsum_rpow h0, h]
    rfl

/-- **`ℓ_p^d` embeds isometrically into `ℓ_p`** (p. 357), for `1 ≤ p < ∞`: a vector is sent to the
sequence that continues it with zeros. -/
theorem page_357_embedding {p : ℝ} (hp : 1 ≤ p) (d : ℕ) :
    ∃ f : PiLp (ENNReal.ofReal p) (fun _ : Fin d => ℝ) → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p),
      (∀ x i, f x i = if h : i < d then x ⟨i, h⟩ else 0) ∧ ∀ x y, ‖f x - f y‖ = ‖x - y‖ := by
  have h : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have h0 : 0 < p := by linarith
  have hz : ∀ (x : PiLp (ENNReal.ofReal p) fun _ : Fin d => ℝ), ∀ i ∉ Finset.range d,
      |(if h : i < d then x ⟨i, h⟩ else 0 : ℝ)| ^ p = 0 := fun x i hi => by
    rw [dite_eq_right (by simpa using hi), abs_zero, Real.zero_rpow h0.ne']
  let f : PiLp (ENNReal.ofReal p) (fun _ : Fin d => ℝ) → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
    fun x => ⟨fun i => if h : i < d then x ⟨i, h⟩ else 0,
      ((page_357_sequence_space hp).1 _).2 (summable_of_ne_finset_zero (hz x))⟩
  have hf : ∀ x i, f x i = if h : i < d then x ⟨i, h⟩ else 0 := fun _ _ => rfl
  refine ⟨f, hf, fun x y => ?_⟩
  have hs : f x - f y = f (x - y) := by
    ext i
    rw [lp.coeFn_sub, Pi.sub_apply, hf, hf, hf]
    by_cases hi : i < d <;> simp [hi]
  rw [hs, (page_357_sequence_space hp).2,
    (page_357_finite_dimensional d).1 p hp]
  simp only [hf]
  rw [tsum_eq_sum (hz (x - y)), Finset.sum_range]
  simp

end LecturesOnDiscreteGeometry
