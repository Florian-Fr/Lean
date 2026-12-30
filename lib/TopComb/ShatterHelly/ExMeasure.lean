module

public import TopComb.ShatterHelly.ExDefs
public import TopComb.Piercing.PQFractionalHelly
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Weights on points from a fractional Helly property

Let `P` be a class of finite families of sets that contains, with a family, every family of copies
of its members, and suppose that the families of `P` have the fractional Helly property of order `d`
with constant `c`. Let `A` be a family of `P` of nonempty sets such that among any `p ≥ d + 1` of
its members some `d + 1` intersect, and put `p' = d (p - 1) + 1`. Then there are finitely supported
probability weights on the points for which every member of `A` has weight at least
`c / p'.choose (d + 1)`. This is the argument of N. Alon and D. J. Kleitman, with linear programming
duality in the form of the value of a finite matrix game.

## Main results

* `TopComb.ShatterHelly.hasFractionalHelly_range`: the fractional Helly property of the members of
  `A` in the sense of `TopComb.Piercing.HasFractionalHelly`.
* `TopComb.ShatterHelly.exists_weights_of_hasFractionalHellyConst`: the weights.
* `TopComb.ShatterHelly.exists_measure_of_hasFractionalHellyConst`: the same as a probability
  measure with finite support.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory TopComb.Piercing

namespace TopComb.ShatterHelly

variable {X : Type*} {P : (n : ℕ) → (Fin n → Set X) → Prop}

/-- The class `P` contains, with a family, every family of copies of its members. -/
def CopyStable (P : (n : ℕ) → (Fin n → Set X) → Prop) : Prop :=
  ∀ (n n' : ℕ) (A : Fin n → Set X) (φ : Fin n' → Fin n), P n A → P n' (A ∘ φ)

/-- The number of intersecting `(d + 1)`-element subfamilies, counted as in
`TopComb.Piercing.HasFractionalHelly`. -/
theorem ncard_eq_intersectingCount {n : ℕ} (A : Fin n → Set X) (d : ℕ) :
    {s : Finset (Fin n) | #s = d + 1 ∧ (⋂ i ∈ s, A i).Nonempty}.ncard =
      intersectingCount A d := by
  classical
  rw [intersectingCount, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [inter]

/-- **The fractional Helly property of the members.** If `P` is closed under copies and has the
fractional Helly property of order `d` with constant `c`, and `C ≥ 1`, then the set of members of a
family of `P` has the fractional Helly property `FH(d + 1, 1 / C, c / C)`. -/
theorem hasFractionalHelly_range (hP : CopyStable P) {d : ℕ} {c C : ℝ}
    (hFH : HasFractionalHellyConst P d 0 c) (hC : 1 ≤ C) {n : ℕ} {A : Fin n → Set X}
    (hA : P n A) : HasFractionalHelly (Set.range A) (d + 1) (1 / C) (c / C) := by
  classical
  intro N U hU hN hcount
  choose φ hφ using hU
  have hUA : U = A ∘ φ := funext fun i => (hφ i).symm
  subst hUA
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨S, ⟨x, hx⟩, hS⟩ := hFH N (A ∘ φ) (hP n N A φ hA) hN (Nat.zero_le _) (1 / C)
    (by positivity) ((div_le_one hC0).2 hC) (by rw [← ncard_eq_intersectingCount]; exact hcount)
  refine ⟨x, ?_⟩
  have hsub : (S : Set (Fin N)) ⊆ {i | x ∈ (A ∘ φ) i} := fun i hi => mem_inter.1 hx i hi
  calc c / C * N = c * (1 / C) * N := by ring
    _ ≤ S.card := hS
    _ = (S : Set (Fin N)).ncard := by exact_mod_cast (Set.ncard_coe_finset S).symm
    _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub

/-- **Weights on points (fractional transversal).** Let `P` be closed under copies of members and
have the fractional Helly property of order `d` with constant `c ≥ 0`. Let `A` be a family of `P` of
nonempty sets such that among any `p ≥ d + 1` members some `d + 1` have a common point. Then there
are nonnegative weights on finitely many points, of total weight `1`, for which every `A i` contains
points of total weight at least `c / C(d (p - 1) + 1, d + 1)`. -/
theorem exists_weights_of_hasFractionalHellyConst [Nonempty X] (hP : CopyStable P) {d p : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (hFH : HasFractionalHellyConst P d 0 c) {n : ℕ} {A : Fin n → Set X}
    (hA : P n A) (hne : ∀ i, (A i).Nonempty) (hp : d + 1 ≤ p) (hpq : HasPQProperty p (d + 1) A) :
    ∃ w : X →₀ ℝ, 0 ≤ w ∧ mass w Set.univ = 1 ∧
      ∀ i, c / ((d * (p - 1) + 1).choose (d + 1) : ℝ) ≤ mass w (A i) := by
  have hpos : 0 < (d * (p - 1) + 1).choose (d + 1) := by
    refine Nat.choose_pos ?_
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · have : d * 1 ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
      omega
  have hC : (1 : ℝ) ≤ (d * (p - 1) + 1).choose (d + 1) := by exact_mod_cast hpos
  have hF := hasFractionalHelly_range hP hFH hC hA
  rw [show d * (p - 1) + 1 = (d + 1 - 1) * (p - 1) + 1 by simp] at hF
  refine exists_forall_le_mass fun y hy => ?_
  have h := hF.exists_forall_le_load (by omega) hp (div_nonneg hc (by positivity))
    (fun i => ⟨i, rfl⟩) hne hpq hy
  simpa using h

/-- The probability measure with finite support given by finitely supported weights. -/
def weightsMeasure [MeasurableSpace X] (w : X →₀ ℝ) : Measure X :=
  ∑ x ∈ w.support, ENNReal.ofReal (w x) • Measure.dirac x

theorem weightsMeasure_apply [MeasurableSpace X] [MeasurableSingletonClass X] {w : X →₀ ℝ}
    (hw : 0 ≤ w) (s : Set X) : weightsMeasure w s = ENNReal.ofReal (mass w s) := by
  classical
  rw [weightsMeasure, FunLike.coe_sum, Finset.sum_apply, mass, Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun x _ => by split_ifs; exacts [hw x, le_rfl]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

/-- **A probability measure with finite support.** Under the hypotheses of
`exists_weights_of_hasFractionalHellyConst` there is a probability measure on `X`, a finite
combination of point masses, for which every member of `A` has measure at least
`c / C(d (p - 1) + 1, d + 1)`. -/
theorem exists_measure_of_hasFractionalHellyConst [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (hP : CopyStable P) {d p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hFH : HasFractionalHellyConst P d 0 c) {n : ℕ} {A : Fin n → Set X} (hA : P n A)
    (hne : ∀ i, (A i).Nonempty) (hp : d + 1 ≤ p) (hpq : HasPQProperty p (d + 1) A) :
    ∃ (s : Finset X) (μ : Measure X), IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
      ∀ i, ENNReal.ofReal (c / ((d * (p - 1) + 1).choose (d + 1) : ℝ)) ≤ μ (A i) := by
  obtain ⟨w, hw, h1, hA'⟩ := exists_weights_of_hasFractionalHellyConst hP hc hFH hA hne hp hpq
  refine ⟨w.support, weightsMeasure w, ⟨?_⟩, ?_, fun i => ?_⟩
  · rw [weightsMeasure_apply hw, h1, ENNReal.ofReal_one]
  · classical
    rw [weightsMeasure_apply hw, mass]
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finsupp.mem_support_iff, not_not,
      ENNReal.ofReal_eq_zero]
    exact (Finset.sum_eq_zero fun x hx => (Finset.mem_filter.1 hx).2).le
  · rw [weightsMeasure_apply hw]
    exact ENNReal.ofReal_le_ofReal (hA' i)

end TopComb.ShatterHelly
