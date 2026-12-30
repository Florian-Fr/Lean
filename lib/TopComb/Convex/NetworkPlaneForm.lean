module

public import TopComb.Convex.LocalHyperbolicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quadratic form of a two-dimensional network face

Two null vectors let us impose two linear conditions without changing the
form. A sum over pairs of facets then bounds the form on the kernel of a
third coordinate, leaving at most one positive direction.
-/

@[expose] public section
noncomputable section
open Finset

namespace TopComb.Network.Plane

variable {E : Type*} {s : Finset E} {M : E → E → ℝ} {a b : E → ℝ} {e i j : E}

/-- Write minus twice the quadratic form as a sum of weighted squares.
Pairs contributing a negative weight can be discarded if both coordinates
vanish there. -/
theorem form_nonpos (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (ha : ∀ i ∈ s, mv s M a i = 0) (x : E → ℝ)
    (hz : ∀ i ∈ s, a i = 0 → x i = 0)
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → M i j * a i * a j < 0 → x i = 0 ∧ x j = 0) :
    q s M x x ≤ 0 := by
  let u i := x i / a i
  have hu (i : E) (hi : i ∈ s) : x i = u i * a i := by
    by_cases h : a i = 0
    · rw [hz i hi h, h, mul_zero]
    exact (div_mul_cancel₀ _ h).symm
  let D (i j : E) := u i ^ 2 * a i * (M i j * a j) - x i * (M i j * x j)
  have hs : (∑ i ∈ s, ∑ j ∈ s, D i j) = -q s M x x := by
    rw [q, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [D, sum_sub_distrib, ← mul_sum]
    change u i ^ 2 * a i * mv s M a i - _ = _
    rw [ha i hi, mul_zero, zero_sub]
    rfl
  have hp : 0 ≤ (∑ i ∈ s, ∑ j ∈ s, (D i j + D j i)) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    have he : D i j + D j i = M i j * a i * a j * (u i - u j)^2 := by
      unfold D
      rw [hsym j hj i hi, hu i hi, hu j hj]
      ring
    rw [he]
    by_cases hij : i = j
    · simp [hij]
    rcases le_or_gt 0 (M i j * a i * a j) with h|h
    · exact mul_nonneg h (sq_nonneg _)
    obtain ⟨hi', hj'⟩ := hn i hi j hj hij h
    simp [u, hi', hj']
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f := fun i j => D j i), hs] at hp
  linarith

private theorem annihilates (ha : ∀ i ∈ s, mv s M a i = 0) (x : E → ℝ) :
    q s M x a = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [ha i hi, mul_zero]

private theorem cut (ha : ∀ i ∈ s, mv s M a i = 0)
    (hb : ∀ i ∈ s, mv s M b i = 0)
    (hae : a e = 0) (hbe : b e = 1) (hi : i = e ∨ a i ≠ 0) (x : E → ℝ) :
    ∃ u, u e = 0 ∧ u i = 0 ∧ ∀ y, q s M y u = q s M y x := by
  let z := x + (-x e) • b
  have he : z e = 0 := by simp [z, hbe]
  have hz (y : E → ℝ) : q s M y z = q s M y x := by
    unfold z
    rw [q_add_right, q_smul_right, annihilates hb, mul_zero, add_zero]
  rcases hi with rfl|hi
  · exact ⟨z, he, he, hz⟩
  refine ⟨z + (-(z i) / a i) • a, ?_, ?_, fun y => ?_⟩
  · simp [hae, he]
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi, add_neg_cancel]
  · rw [q_add_right, q_smul_right, annihilates ha, mul_zero, add_zero, hz]


/-- A nonpositive restriction to the three indicated coordinates, two of
which can be set to zero by null vectors, gives the hyperbolicity inequality. -/
theorem form_hyperbolic (hsym : ∀ i ∈ s, ∀ j ∈ s, M i j = M j i)
    (ha : ∀ i ∈ s, mv s M a i = 0) (hb : ∀ i ∈ s, mv s M b i = 0)
    (hae : a e = 0) (hbe : b e = 1) (hi : i = e ∨ a i ≠ 0)
    (hc : ∀ z, z e = 0 → z i = 0 → z j = 0 → q s M z z ≤ 0)
    (x y : E → ℝ) (hy : 0 < q s M y y) :
    q s M x x * q s M y y ≤ q s M x y ^ 2 := by
  obtain ⟨u, hue, hui, hu⟩ := cut ha hb hae hbe hi x
  obtain ⟨v, hve, hvi, hv⟩ := cut ha hb hae hbe hi y
  have hu' : q s M u u = q s M x x := by rw [hu, q_comm hsym u x, hu]
  have hv' : q s M v v = q s M y y := by rw [hv, q_comm hsym v y, hv]
  have huv : q s M u v = q s M x y := by rw [hv, q_comm hsym u y, hu, q_comm hsym y x]
  have hvj : v j ≠ 0 := by
    intro hz
    have hh := hc v hve hvi hz
    rw [hv'] at hh
    exact hy.not_ge hh
  have hz := hc ((v j) • u + (-(u j)) • v)
    (by simp [hue, hve]) (by simp [hui, hvi]) (by simp; ring)
  rw [q_add_left, q_add_right, q_add_right] at hz
  simp only [q_smul_left, q_smul_right, q_comm hsym v u, hu', hv', huv] at hz
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hvj)
  linarith only [mul_nonpos_of_nonpos_of_nonneg hz hy.le,
    sq_nonneg (v j * q s M x y - u j * q s M y y)]

end TopComb.Network.Plane
