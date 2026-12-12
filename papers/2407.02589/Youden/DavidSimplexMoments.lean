module

public import Youden.DavidSimplex
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-! # Squared-coordinate moments of the uniform simplex law -/

@[expose] public section

noncomputable section
namespace Youden

open MeasureTheory TauCeti.Probability
open scoped BigOperators Nat

variable {d : ℕ}

/-- The uniform Dirichlet moment formula in natural factorials. -/
theorem simplex_monomial (k : Fin (d+1) → ℕ) :
    (∫ x, ∏ i, x i ^ k i ∂simplexProb d) =
      (d.factorial : ℝ) / (d + ∑ i, k i).factorial * ∏ i, ((k i).factorial : ℝ) := by
  have moment := integral_prod_pow_dirichletMeasure (a:=fun _ : Fin (d+1) => (1:ℝ)) (fun _ => zero_lt_one) k
  rw [show (∑ _ : Fin (d+1), (1:ℝ)) = (d:ℝ)+1 by simp] at moment
  rw [show (d:ℝ)+1 + ∑ i, (k i : ℝ) = ((d + ∑ i, k i : ℕ) : ℝ) + 1 by push_cast; ring] at moment
  simpa only [simplexProb, Real.Gamma_nat_eq_factorial, Real.Gamma_one, div_one,
    add_comm (1:ℝ) ((k _) : ℝ)] using moment

private def spike (i : Fin (d+1)) (k : ℕ) (j : Fin (d+1)) : ℕ := if j = i then k else 0

private theorem spike_sum (i : Fin (d+1)) (k : ℕ) : ∑ j, spike i k j = k := by simp [spike]

private theorem spike_prod (x : Pt (d+1)) (i : Fin (d+1)) (k : ℕ) :
    ∏ j, x j ^ spike i k j = x i ^ k := by
  calc
    _ = ∏ j, if j = i then x j ^ k else 1 := Finset.prod_congr rfl fun j _ => by
      by_cases h : j = i <;> simp [spike,h]
    _ = _ := by simp

private theorem spike_factorial (i : Fin (d+1)) (k : ℕ) :
    ∏ j, ((spike i k j).factorial : ℝ) = k.factorial := by
  calc
    _ = ∏ j : Fin (d+1), if j = i then (k.factorial:ℝ) else 1 := Finset.prod_congr rfl fun j _ => by
      by_cases h : j = i <;> simp [spike,h]
    _ = _ := by simp

private theorem simplex_power (i : Fin (d+1)) (k : ℕ) :
    Integrable (fun x : Pt (d+1) => x i ^ k) (simplexProb d) ∧
      (∫ x, x i ^ k ∂simplexProb d) = (d.factorial : ℝ) / (d+k).factorial * k.factorial := by
  constructor
  · simpa only [simplexProb,spike_prod] using
      (integrable_prod_pow_dirichletMeasure (fun _ : Fin (d+1) => (1:ℝ)) (spike i k))
  · simpa only [spike_prod,spike_sum,spike_factorial] using simplex_monomial (spike i k)

private theorem simplex_two_powers {i j : Fin (d+1)} (ne : i ≠ j) (k l : ℕ) :
    Integrable (fun x : Pt (d+1) => x i ^ k * x j ^ l) (simplexProb d) ∧
      (∫ x, x i ^ k * x j ^ l ∂simplexProb d) =
        (d.factorial : ℝ) / (d + (k+l)).factorial * (k.factorial * l.factorial : ℝ) := by
  let a (s : Fin (d+1)) := spike i k s + spike j l s
  have powers (x : Pt (d+1)) : ∏ s, x s ^ a s = x i ^ k * x j ^ l := by
    simp only [a, pow_add, Finset.prod_mul_distrib, spike_prod]
  have fact (s : Fin (d+1)) : ((a s).factorial : ℝ) = (spike i k s).factorial * ((spike j l s).factorial : ℝ) := by
    by_cases hi : s=i
    · subst s
      simp [a,spike,ne]
    · simp [a,spike,hi]
  constructor
  · simpa only [simplexProb, powers] using integrable_prod_pow_dirichletMeasure (fun _ : Fin (d+1) => (1:ℝ)) a
  · simpa only [powers, fact, Finset.prod_mul_distrib, spike_factorial,
      show ∑ s, a s = k+l by simp only [a,Finset.sum_add_distrib,spike_sum]] using simplex_monomial a

private theorem simplex_coordinate_sq (i : Fin (d+1)) :
    (∫ x, x i ^ 2 ∂simplexProb d) = 2 / (((d:ℝ)+1)*(d+2)) := by
  rw [(simplex_power i 2).2]
  have fac : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ (d+1), Nat.factorial_succ d]
  push_cast
  norm_num
  field_simp
  ring

private theorem simplex_coordinate_sq_mul (i j : Fin (d+1)) :
    Integrable (fun x : Pt (d+1) => x i ^ 2 * x j ^ 2) (simplexProb d) ∧
      (∫ x, x i ^ 2 * x j ^ 2 ∂simplexProb d) =
        (4 + if i=j then 20 else 0) / (((d:ℝ)+1)*(d+2)*(d+3)*(d+4)) := by
  let A := ((d:ℝ)+1)*(d+2)*(d+3)*(d+4)
  have ratio : (d.factorial:ℝ) / (d+4).factorial = 1/A := by
    have fac : (d.factorial:ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ (d+3),Nat.factorial_succ (d+2),Nat.factorial_succ (d+1),Nat.factorial_succ d]
    push_cast
    dsimp [A]
    field_simp
    ring
  by_cases ne : i=j
  · subst j
    have eq (x : Pt (d+1)) : x i ^ 2 * x i ^ 2 = x i ^ 4 := by ring
    simp only [eq, ite_true]
    refine ⟨(simplex_power i 4).1, ?_⟩
    rw [(simplex_power i 4).2,ratio]
    rw [show ((4:ℕ).factorial:ℝ) = 24 by norm_num]
    change 1/A * 24 = (4+20)/A
    ring
  · obtain ⟨integrable, moment⟩ := simplex_two_powers ne 2 2
    refine ⟨integrable, ?_⟩
    rw [moment, show (2:ℕ)+2 = 4 by decide, ratio, ite_eq_right ne]
    rw [show ((2:ℕ).factorial:ℝ) = 2 by norm_num]
    change 1/A * (2*2) = (4+0)/A
    ring

theorem integrable_simplexSquareSum (d : ℕ) : Integrable simplexSquareSum (simplexProb d) :=
  integrable_finsetSum _ fun i _ => (simplex_power i 2).1

/-- For `m=d+1` coordinates, the first moment of the squared length is `2/(m+1)`. -/
theorem integral_simplexSquareSum (d : ℕ) : (∫ x, simplexSquareSum x ∂simplexProb d) = 2 / ((d:ℝ)+2) := by
  unfold simplexSquareSum
  rw [integral_finsetSum _ (fun i _ => (simplex_power i 2).1)]
  simp only [simplex_coordinate_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem square_simplexSquareSum (x : Pt (d+1)) :
    simplexSquareSum x ^ 2 = ∑ i, ∑ j, x i ^ 2 * x j ^ 2 := by
  simp only [simplexSquareSum, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem integrable_simplexSquareSum_sq (d : ℕ) :
    Integrable (fun x => simplexSquareSum x ^ 2) (simplexProb d) := by
  simp only [square_simplexSquareSum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (simplex_coordinate_sq_mul i j).1

/-- The second moment is `4(m+5)/((m+1)(m+2)(m+3))` for `m=d+1`. -/
theorem integral_simplexSquareSum_sq (d : ℕ) :
    (∫ x, simplexSquareSum x ^ 2 ∂simplexProb d) = 4*((d:ℝ)+6)/((d+2)*(d+3)*(d+4)) := by
  simp only [square_simplexSquareSum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (simplex_coordinate_sq_mul i j).1)]
  simp_rw [integral_finsetSum _ (fun j _ => (simplex_coordinate_sq_mul _ j).1), (simplex_coordinate_sq_mul _ _).2,
    ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Youden
