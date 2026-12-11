module

public import Trapezoid.Regular
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Finite target dimensions for regular maps -/

noncomputable section
namespace Trapezoid

open Finset
variable {d k n : ℕ}

private def homogeneous (x : E d) : Fin (d+1) → ℝ := Fin.snoc (α := fun _ => ℝ) x.ofLp 1

private theorem continuous_homogeneous (t : Fin (d+1)) : Continuous (fun x : E d => homogeneous x t) := by
  cases t using Fin.lastCases with
  | last => simpa only [homogeneous, Fin.snoc_last] using (continuous_const : Continuous fun _ : E d => (1 : ℝ))
  | cast t => simpa only [homogeneous, Fin.snoc_castSucc] using (PiLp.continuous_apply 2 _ t)

/-- There is an affine functional nonzero at `a` and vanishing at `b` whenever `b ≠ a`. -/
private theorem separator (a b : E d) : ∃ c : Fin (d+1) → ℝ,
    (∑ t, c t * homogeneous a t) ≠ 0 ∧ (a ≠ b → ∑ t, c t * homogeneous b t = 0) := by
  classical
  by_cases eq : a = b
  · refine ⟨fun t => if t = Fin.last d then 1 else 0, ?_, fun h => (h eq).elim⟩
    simp [ite_mul, homogeneous]
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, a i ≠ b i := by
      by_contra! h
      exact eq (by ext i; exact h i)
    let c := fun t : Fin (d+1) => (if t = i.castSucc then (1 : ℝ) else 0) +
      (if t = Fin.last d then -(b i) else 0)
    have eval (x : E d) : ∑ t, c t * homogeneous x t = x i - b i := by
      simp [c, add_mul, sum_add_distrib, ite_mul, homogeneous, sub_eq_add_neg]
    exact ⟨c, (eval a).trans_ne (sub_ne_zero.mpr hi), fun _ => (eval b).trans (sub_self _)⟩

private def feature (k : ℕ) (x : E d) (a : Fin k → Fin (d+1)) : ℝ :=
  ∏ j, homogeneous x (a j)

/-- Products of homogeneous affine coordinates yield a finite-dimensional regular map.
A product of `k` affine functionals separates any chosen point of a `k`-point configuration
from all the others. -/
theorem exists_regular_feature (d k : ℕ) :
    ∃ f : E d → E ((d+1)^k), IsKRegular k f := by
  classical
  let I := Fin k → Fin (d+1)
  let ord : I ≃ Fin ((d+1)^k) := Fintype.equivFinOfCardEq (by simp [I])
  let f (x : E d) : E ((d+1)^k) := WithLp.toLp 2 (fun j => feature k x (ord.symm j))
  refine ⟨f, (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_), fun xs hx => ?_⟩
  · exact continuous_finsetProd _ fun i _ => continuous_homogeneous (ord.symm j i)
  · apply Fintype.linearIndependent_iff.mpr
    intro w hw a
    have digits (z : I) : ∑ i, w i * feature k (xs i) z = 0 := by
      have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (ord z)) hw
      simpa [map_sum, f, ord, Function.comp_def] using h
    have eval (c : Fin k → Fin (d+1) → ℝ) :
        ∑ i, w i * ∏ j, ∑ t, c j t * homogeneous (xs i) t = 0 := by
      calc
        _ = ∑ i, ∑ z : I, (∏ j, c j (z j)) * (w i * feature k (xs i) z) := by
          apply sum_congr rfl
          intro i _
          rw [Fintype.prod_sum, mul_sum]
          apply sum_congr rfl
          intro z _
          rw [prod_mul_distrib]
          dsimp only [feature]
          ring
        _ = ∑ z : I, (∏ j, c j (z j)) * ∑ i, w i * feature k (xs i) z := by
          rw [sum_comm]
          simp only [mul_sum]
        _ = 0 := by simp [digits]
    choose c ha hb using fun j => separator (xs a) (xs j)
    have off (i : Fin k) (hi : i ≠ a) : ∏ j, ∑ t, c j t * homogeneous (xs i) t = 0 :=
      prod_eq_zero (mem_univ i) (hb i (hx.ne hi.symm))
    have only := eval c
    rw [sum_eq_single a (fun i _ hi => by rw [off i hi, mul_zero]) (by simp)] at only
    exact (mul_eq_zero.mp only).resolve_right (prod_ne_zero_iff.mpr (fun i _ => ha i))

/-- Every source dimension and regularity order admit a regular map into some finite dimension. -/
theorem exists_regular_dimension (d k : ℕ) : ∃ n, ∃ f : E d → E n, IsKRegular k f :=
  ⟨(d+1)^k, exists_regular_feature d k⟩

open scoped Classical in
/-- The least dimension `n(d,k)` of a Euclidean target admitting a `k`-regular map. -/
def regularDimension (d k : ℕ) : ℕ := Nat.find (exists_regular_dimension d k)

theorem exists_at_regularDimension (d k : ℕ) : ∃ f : E d → E (regularDimension d k), IsKRegular k f := by
  classical
  exact Nat.find_spec (exists_regular_dimension d k)

theorem regularDimension_le {f : E d → E n} (hf : IsKRegular k f) : regularDimension d k ≤ n := by
  classical
  exact Nat.find_min' (exists_regular_dimension d k) ⟨f,hf⟩

end Trapezoid
