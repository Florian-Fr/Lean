module

public import TopComb.Rips.Basic

@[expose] public section

/-!
# The Welch bound

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Welch.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace Rips
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]
def dot (x y : J → ℝ) := ∑ j, x j * y j

theorem gram (x : I → J → ℝ) :
    (∑ i, ∑ l, dot (x i) (x l)^2) = ∑ a, ∑ b, (∑ i, x i a * x i b)^2 := by
  have aux (i l : I) : dot (x i) (x l)^2 = ∑ a, ∑ b, (x i a * x i b) * (x l a * x l b) := by
    unfold dot
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    exact sum_congr rfl (fun b _ => by ring)
  simp_rw [aux]
  have perm (f : I → I → J → J → ℝ) : (∑ i, ∑ l, ∑ a, ∑ b, f i l a b) = ∑ a, ∑ b, ∑ i, ∑ l, f i l a b := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset J))]
  rw [perm]
  simp_rw [← mul_sum,← sum_mul,← pow_two]

theorem trace_sq (x : I → J → ℝ) (hu : ∀ i, dot (x i) (x i) = 1) :
    (Fintype.card I : ℝ)^2 ≤ (Fintype.card J : ℝ)*(∑ i, ∑ l, dot (x i) (x l)^2) := by
  let f a := ∑ i, x i a * x i a
  have h : (∑ a, f a) = (Fintype.card I : ℝ) := by
    unfold f; rw [sum_comm]; change (∑ i, dot (x i) (x i)) = _; simp [hu]
  have hs := sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,h] at hs
  rw [gram]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  exact single_le_sum (f := fun b : J => (∑ i, x i a * x i b)^2) (fun _ _ => sq_nonneg _) (mem_univ a)

theorem welch [Nonempty I] (x : I → J → ℝ) (hu : ∀ i, dot (x i) (x i) = 1)
    {a : ℝ} (hp : ∀ i j, i ≠ j → |dot (x i) (x j)| ≤ a) (ha : (Fintype.card J : ℝ)*a^2 < 1) :
    (Fintype.card I : ℝ) ≤ Fintype.card J * (1-a^2)/(1-(Fintype.card J : ℝ)*a^2) := by
  classical
  let n : ℝ := Fintype.card I
  let d : ℝ := Fintype.card J
  have row (i : I) : (∑ j, dot (x i) (x j)^2) ≤ (1-a^2) + n*a^2 := by
    calc
      _ ≤ ∑ j : I, ((if j = i then (1-a^2) else 0)+a^2) := by
        apply sum_le_sum; intro j _
        by_cases eq : j = i
        · simp [eq,hu]
        simp only [eq,ite_false,zero_add]
        have h := abs_le.mp (hp i j (Ne.symm eq))
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ a + dot (x i) (x j) by linarith [h.1])]
      _ = _ := by simp [sum_add_distrib,n]
  have hh : n^2 ≤ d*(n*((1-a^2)+n*a^2)) := (trace_sq x hu).trans (mul_le_mul_of_nonneg_left
    (by simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := Finset.univ) (fun i _ => row i)) (Nat.cast_nonneg _))
  rw [le_div_iff₀ (sub_pos.mpr ha)]
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  change n*(n*(1-d*a^2)) ≤ n*(d*(1-a^2))
  nlinarith only [hh]
end Rips

end TopComb
