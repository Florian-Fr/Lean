module

public import TopologicalFLM.LocalVariance

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb

open TauCeti Topology Finset
open scoped Classical
variable {V J : Type*} [Fintype V] [Fintype J] {p : V → ℝ} {u : J → V → ℝ}

def cross (h g : V → ℝ) : Kernel V
  | [] => 0
  | v::l => cross h g l + 2*h v*score g l
def stat (u : J → V → ℝ) (B : J → J → ℝ) (l : List V) := ∑ i,∑ j,B i j*cross (u i) (u j) l
def frob (B : J → J → ℝ) := ∑ i,∑ j,(B i j)^2
variable (B : J → J → ℝ)
omit [Fintype V] in
theorem score_mix (c : J → ℝ) (l : List V) : score (mix u c) l = ∑ j,c j*score (u j) l := by
  induction l with
  | nil => simp [score]
  | cons v l ih => simp only [score,mix,ih,mul_add,sum_add_distrib]
omit [Fintype V] in
theorem stat_cons (v : V) (l : List V) : stat u B (v::l) =
    stat u B l + 2*mix u (fun i => score (mix u (B i)) l) v := by
  simp only [stat,cross,mul_add,sum_add_distrib,mix,mul_sum,score_mix,sum_mul]
  congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem avg_mono {a b : Kernel V} (hp : p ∈ simplex V) (n) (h : ∀ l,a l ≤ b l) : avg p n a ≤ avg p n b := by
  induction n generalizing a b with
  | zero => exact h _
  | succ n ih => exact sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (ih (fun l => h (v::l))) (hp.1 v))

structure Frame (p : V → ℝ) (u : J → V → ℝ) : Prop where
  prob : p ∈ simplex V
  mean : ∀ c,∑ v,p v*mix u c v = 0
  second : ∀ c,∑ v,p v*(mix u c v)^2 ≤ ∑ j,(c j)^2
variable (H : Frame p u)
include H
theorem row_second (c : J → ℝ) (n) : avg p n (fun l => (score (mix u c) l)^2) ≤ n*∑ j,(c j)^2 := by
  have e (l : List V) : ∑ v,p v*(score (mix u c) (v::l))^2 ≤ (score (mix u c) l)^2 + ∑ j,(c j)^2 := by
    have eq (v) : p v*(score (mix u c) (v::l))^2 = p v*(score (mix u c) l)^2 +
        (2*score (mix u c) l)*(p v*mix u c v) + p v*(mix u c v)^2 := by rw [score];ring
    simp only [eq,sum_add_distrib,←sum_mul,←mul_sum,H.prob.2,H.mean,mul_zero,add_zero,one_mul]
    exact add_le_add_right (H.second c) _
  induction n with
  | zero => simp [avg,score]
  | succ n ih =>
    rw [avg,avg_swap]
    refine (avg_mono H.prob n e).trans ?_
    simp only [avg_add,avg_const H.prob,Nat.cast_add,Nat.cast_one];linarith
theorem stat_mean (n) : avg p n (stat u B) = 0 := by
  have e (l) : ∑ v,p v*stat u B (v::l) = stat u B l := by
    simp only [stat_cons,mul_add,sum_add_distrib,mul_left_comm (p _) 2,←sum_mul,←mul_sum,H.prob.2,H.mean,
      one_mul,mul_zero,add_zero]
  induction n with
  | zero => simp [avg,stat,cross]
  | succ n ih => rw [avg,avg_swap];simpa only [e] using ih

theorem stat_second (n : ℕ) : avg p n (fun l => (stat u B l)^2) ≤ 2*n*((n : ℝ)-1)*frob B := by
  have e (l) : ∑ v,p v*(stat u B (v::l))^2 ≤ (stat u B l)^2 + 4*(∑ i,(score (mix u (B i)) l)^2) := by
    let c := fun j => score (mix u (B j)) l
    have eq (v) : p v*(stat u B (v::l))^2 = p v*(stat u B l)^2 +
        (4*stat u B l)*(p v*mix u c v) + 4*(p v*(mix u c v)^2) := by rw [stat_cons];dsimp [c];ring
    simp_rw [eq,sum_add_distrib,←sum_mul,←mul_sum,H.prob.2,H.mean]
    have := H.second c;dsimp only [c] at *;linarith
  induction n with
  | zero => simp [avg,stat,cross]
  | succ n ih =>
    rw [avg,avg_swap]
    refine (avg_mono H.prob n e).trans ?_
    have hh := sum_le_sum (s := univ) (fun i _ => row_second H (B i) n)
    rw [←mul_sum] at hh
    simp only [avg_add,avg_mul,avg_sum,Nat.cast_add,Nat.cast_one]
    unfold frob at *;nlinarith only [ih,hh]


omit H
def orderedMatrix (p : V → ℝ) (u : J → V → ℝ) (n : ℕ) (b : Kernel V) (i j : J) := avg p n (fun l => cross (u i) (u j) l*b l)

include H
theorem ordered_frob (n : ℕ) (hn : 1 ≤ n) (b : Kernel V) (hb : Unit b) {ε : ℝ} (he : 0 < ε) (hm : avg p n b ≤ ε) :
    frob (orderedMatrix p u n b) ≤ 2*n*((n:ℝ)-1)*varianceBudget ε := by
  let M := orderedMatrix p u n b
  have eq : avg p n (fun l => stat u M l*b l) = frob M := by
    simp only [stat,sum_mul,mul_assoc,avg_sum,avg_mul,frob,pow_two];rfl
  have h := centered_bound H.prob hb n _ (stat_mean M H n) he hm
  rw [eq] at h
  have h := h.trans (mul_le_mul_of_nonneg_left (stat_second M H n) (budget_pos he).le)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := budget_pos he
  change frob M ≤ _
  by_cases hh : 0 < frob M
  · apply le_of_mul_le_mul_right _ hh;nlinarith only [h]
  exact (not_lt.mp hh).trans (by positivity)
end TopologicalFLM.Sampling
