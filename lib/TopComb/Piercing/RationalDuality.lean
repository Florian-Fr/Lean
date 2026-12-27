module

public import Mathlib.Data.Rat.Cast.Order
public import TopComb.Convex.LinearProgrammingDuality
public import TopComb.Piercing.Duality

/-!
# Rational fractional transversals and fractional matchings

Let `U i`, `i ∈ ι`, be a finite family of nonempty subsets of an arbitrary set `X`. The fractional
transversals and the fractional matchings are the feasible points of two dual linear programs with
the coefficients `0` and `1`. The duality theorem over the field of the rational numbers gives an
optimal fractional transversal and an optimal fractional matching with rational weights.

* `TopComb.Piercing.exists_rat_isFractionalTransversal_isFractionalMatching`: a fractional
  transversal and a fractional matching with rational weights and the same total weight.
* `TopComb.Piercing.exists_rat_optimal`: they are optimal, and `τ* = ν*` is a rational number.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 10.1.1.
-/

@[expose] public section

open Finset Matrix

namespace TopComb.Piercing

variable {ι X : Type*} [Fintype ι] {U : ι → Set X}

/-- For a finite family of nonempty sets there are a fractional transversal and a fractional
matching with rational weights and the same total weight. -/
theorem exists_rat_isFractionalTransversal_isFractionalMatching (hU : ∀ i, (U i).Nonempty) :
    ∃ (w : X →₀ ℚ) (y : ι → ℚ),
      IsFractionalTransversal U (w.mapRange (Rat.cast : ℚ → ℝ) Rat.cast_zero) ∧
      IsFractionalMatching U (fun i => (y i : ℝ)) ∧
      mass (w.mapRange (Rat.cast : ℚ → ℝ) Rat.cast_zero) Set.univ = ((∑ i, y i : ℚ) : ℝ) := by
  classical
  -- one point for every subfamily that occurs as the family of sets that contain a point
  let t : X → Finset ι := fun x => {i | x ∈ U i}
  let κ := Set.range t
  have : Fintype κ := Fintype.ofFinite κ
  let r : κ → X := fun k => k.2.choose
  have hr (k : κ) : t (r k) = k.1 := k.2.choose_spec
  have hrU (x : X) (i : ι) : r ⟨t x, x, rfl⟩ ∈ U i ↔ x ∈ U i := by
    simpa [t] using Finset.ext_iff.1 (hr ⟨t x, x, rfl⟩) i
  let A : Matrix ι κ ℚ := Matrix.of fun i k => if r k ∈ U i then 1 else 0
  obtain ⟨a, ha, y, hy, h⟩ := LinearProgram.exists_dotProduct_eq (A := A) (b := 1) (c := 1)
    ⟨1, zero_le_one, fun i => by
      obtain ⟨x, hx⟩ := hU i
      simp only [mulVec, dotProduct, A, of_apply, Pi.one_apply, mul_one]
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if r k ∈ U i then (1 : ℚ) else 0)
        (fun k _ => by split_ifs <;> simp) (mem_univ ⟨t x, x, rfl⟩))
      rw [ite_eq_left ((hrU x i).2 hx)]⟩
    ⟨0, le_rfl, by simp⟩
  let w : X →₀ ℚ := ∑ k, Finsupp.single (r k) (a k)
  have hw : w.mapRange (Rat.cast : ℚ → ℝ) Rat.cast_zero =
      ∑ k, Finsupp.single (r k) (a k : ℝ) := by
    ext x
    simp only [w, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Rat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨w, y, ⟨?_, fun i => ?_⟩, ⟨fun i => ?_, fun x => ?_⟩, ?_⟩
  · rw [hw]
    exact sum_nonneg fun k _ => Finsupp.single_nonneg.2 (Rat.cast_nonneg.2 (ha.1 k))
  · have h1 := ha.2 i
    simp only [mulVec, dotProduct, A, of_apply, Pi.one_apply, ite_mul, one_mul, zero_mul,
      ← sum_filter] at h1
    rw [hw, mass_sum_single]
    exact_mod_cast h1
  · exact Rat.cast_nonneg.2 (hy.1 i)
  · have h1 := hy.2 ⟨t x, x, rfl⟩
    simp only [vecMul, dotProduct, A, of_apply, Pi.one_apply, mul_ite, mul_one, mul_zero, hrU,
      ← sum_filter] at h1
    rw [load]
    exact_mod_cast h1
  · rw [hw, mass_sum_single, filter_true_of_mem fun _ _ => Set.mem_univ _]
    simp only [one_dotProduct, dotProduct_one] at h
    exact_mod_cast h

/-- **Rational optimal solutions** (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 10.1.1).
For a finite family of nonempty sets the common value of the fractional transversal number and of
the fractional matching number is a rational number, and it is the total weight of a fractional
transversal and of a fractional matching with rational weights. -/
theorem exists_rat_optimal (hU : ∀ i, (U i).Nonempty) :
    ∃ v : ℚ, fractionalTransversalNumber U = v ∧ fractionalMatchingNumber U = v ∧
      (∃ w : X →₀ ℚ, IsFractionalTransversal U (w.mapRange (Rat.cast : ℚ → ℝ) Rat.cast_zero) ∧
        ∑ x ∈ w.support, w x = v) ∧
      ∃ y : ι → ℚ, IsFractionalMatching U (fun i => (y i : ℝ)) ∧ ∑ i, y i = v := by
  classical
  obtain ⟨w, y, hw, hy, h⟩ := exists_rat_isFractionalTransversal_isFractionalMatching hU
  have h1 : fractionalTransversalNumber U = ((∑ i, y i : ℚ) : ℝ) := by
    refine IsLeast.csInf_eq ⟨⟨_, hw, h⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    have := hy.sum_le hw'
    push_cast
    exact this
  refine ⟨∑ i, y i, h1, (fractionalTransversalNumber_eq hU).symm.trans h1, ⟨w, hw, ?_⟩,
    y, hy, rfl⟩
  rw [mass_eq_sum (s := w.support) Finsupp.support_mapRange] at h
  simp only [Set.mem_univ, ite_true, Finsupp.mapRange_apply] at h
  exact_mod_cast h

end TopComb.Piercing
