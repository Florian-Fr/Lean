module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Hitting samples for finite measures

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FiniteMeasureCover.lean`.
-/

noncomputable section

namespace TopComb.Covering

open MeasureTheory Set

/-- If each member of a finite family occupies at least a fraction `p` of `B`,
some sample of `n` points in `B` hits every member as soon as the union
bound for missing a member is strictly less than one. -/
theorem exists_hitting_sample {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [SigmaFinite μ] {B : Set X} (hB : μ B ≠ ⊤) (hpos : 0 < μ.real B)
    (A : ι → Set X) (hsub : ∀ j, A j ⊆ B) (hmeas : ∀ j, MeasurableSet (A j))
    {p : ℝ} (hmass : ∀ j, p * μ.real B ≤ μ.real (A j)) (n : ℕ)
    (hmiss : (Fintype.card ι : ℝ) * (1 - p) ^ n < 1) :
    ∃ f : Fin n → X, (∀ i, f i ∈ B) ∧ ∀ j, ∃ i, f i ∈ A j := by
  classical
  let ν := Measure.pi fun _ : Fin n => μ
  let box (D : Set X) : Set (Fin n → X) := univ.pi fun _ => D
  have box_mass (D : Set X) : ν.real (box D) = μ.real D ^ n := by
    simp [ν, box, measureReal_def, Measure.pi_pi]
  by_contra! h
  have cover : box B = ⋃ j, box (B \ A j) := by
    ext f
    constructor
    · intro hf
      have hmem : ∀ i, f i ∈ B := fun i => hf i (mem_univ i)
      obtain ⟨j, hj⟩ := h f hmem
      exact mem_iUnion.mpr ⟨j, fun i _ => ⟨hmem i, hj i⟩⟩
    · intro hf
      obtain ⟨j, hj⟩ := mem_iUnion.mp hf
      exact fun i hi => (hj i hi).1
  have miss (j : ι) : μ.real (B \ A j) ≤ (1 - p) * μ.real B := by
    rw [measureReal_sdiff (hsub j) (hmeas j) hB]
    linarith [hmass j]
  have total : μ.real B ^ n ≤ (Fintype.card ι : ℝ) * (1 - p) ^ n * μ.real B ^ n := calc
    _ = ν.real (box B) := (box_mass B).symm
    _ = ν.real (⋃ j, box (B \ A j)) := congrArg ν.real cover
    _ ≤ ∑ j, ν.real (box (B \ A j)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : ι, ((1 - p) * μ.real B) ^ n := by
      apply Finset.sum_le_sum
      intro j _
      rw [box_mass]
      exact pow_le_pow_left₀ measureReal_nonneg (miss j) n
    _ = _ := by simp [mul_pow, mul_assoc]
  exact (not_lt_of_ge total) (by simpa using mul_lt_mul_of_pos_right hmiss (pow_pos hpos n))

/-- A sufficient sample size in terms of the natural logarithm of twice the family size. -/
theorem missing_bound {N n : ℕ} {p : ℝ} (hN : 0 < N) (hp : p ≤ 1)
    (hn : Real.log (2 * N) ≤ p * n) : (N : ℝ) * (1 - p) ^ n < 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have h₁ : (1 - p) ^ n ≤ Real.exp (-(p * n)) := by
    rw [show -(p * (n : ℝ)) = (n : ℝ) * (-p) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith [Real.add_one_le_exp (-p)]) n
  have h₂ := Real.exp_le_exp.mpr (neg_le_neg hn)
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h₂
  calc
    _ ≤ (N : ℝ) * (2 * N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hN'.le
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

end TopComb.Covering
