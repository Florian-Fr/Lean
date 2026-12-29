module

public import TopComb.RainbowRado.Rank
public import Mathlib.Algebra.Module.Submodule.Union

/-! # Positive integral directions in a rational kernel -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix

variable {ρ ι : Type*} [Fintype ι] {A : Matrix ρ ι ℚ}

/-- Clear all denominators by one positive multiplier. -/
theorem clear_positive {q : ι → ℚ} (hq : ∀ i, 0 < q i) :
    ∃ (d : ℚ) (x : ι → ℕ), 0 < d ∧ (∀ i, 0 < x i) ∧ (fun i => (x i : ℚ)) = d • q := by
  let D := ∏ i, (q i).den
  have hD : 0 < D := prod_pos fun i _ => (q i).den_pos
  have he (i) : ∃ n : ℕ, (n : ℚ) = D * q i := by
    obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
    refine ⟨m * (q i).num.toNat, ?_⟩
    have heq : ((q i).num.toNat : ℚ) = (q i).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr (hq i)).le
    rw [Nat.cast_mul, heq, show D = _ from hm, Nat.cast_mul, mul_comm _ (m : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
  choose x hx using he
  refine ⟨D, x, by positivity, fun i => ?_, funext hx⟩
  have : 0 < (x i : ℚ) := (hx i).symm ▸ (mul_pos (by positivity) (hq i))
  exact_mod_cast this

/-- A pair of positive solutions spanning all two-coordinate projections at once.
A finite union of proper hyperplanes in the rational kernel leaves a direction free. -/
theorem directions {x : ι → ℕ} (hx : Positive A x) (h : Separates A) :
    ∃ y, Positive A y ∧ ∀ i j, i ≠ j → x i * y j ≠ x j * y i := by
  let p := fun i => (x i : ℚ)
  let f (t : {t : ι × ι // t.1 ≠ t.2}) : Module.Dual ℚ (ι → ℚ) :=
    p t.val.1 • LinearMap.proj t.val.2 - p t.val.2 • LinearMap.proj t.val.1
  have he (t) : ∃ z ∈ LinearMap.ker A.mulVecLin, f t z ≠ 0 := by
    obtain ⟨⟨i, j⟩, hij⟩ := t
    obtain ⟨z, hz, hi, hj⟩ := (pivot A j i (Ne.symm hij)).mp
      (separates_iff.mp h _ _ (Ne.symm hij))
    refine ⟨z, hz, ?_⟩
    change p i * z j - p j * z i ≠ 0
    simpa [hi, hj, p] using (hx.1 i).ne'
  obtain ⟨z, hz, hf⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ f he
  let T := (∑ i, |z i|) + 1
  have hp (i) : 1 ≤ p i := by unfold p; exact_mod_cast (show 1 ≤ x i from hx.1 i)
  have hpos (i) : 0 < (z + T • p) i := by
    change 0 < z i + T * p i
    have ht : |z i| < T := lt_of_le_of_lt
      (single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ i))
      (lt_add_one _)
    linarith [neg_le_abs (z i), le_mul_of_one_le_right ((abs_nonneg _).trans ht.le) (hp i)]
  obtain ⟨d, y, hd, hy, heq⟩ := clear_positive hpos
  refine ⟨y, ⟨hy, ?_⟩, fun i j hij e => ?_⟩
  · change A *ᵥ z = 0 at hz
    rw [heq, mulVec_smul, mulVec_add, hz, mulVec_smul, show A *ᵥ p = 0 from hx.2]
    simp
  · specialize hf ⟨(i, j), hij⟩
    change p i * z j - p j * z i ≠ 0 at hf
    have he' : p i * (y j : ℚ) = p j * (y i : ℚ) := by unfold p; exact_mod_cast e
    have hy' (r) : (y r : ℚ) = d * (z r + T * p r) := congrFun heq r
    rw [hy', hy'] at he'
    apply hf
    exact (mul_eq_zero.mp (show d * (p i * z j - p j * z i) = 0 by linarith)).resolve_left hd.ne'

end TopComb.RainbowRado
