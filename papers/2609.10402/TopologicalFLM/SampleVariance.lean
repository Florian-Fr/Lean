module

public import TopologicalFLM.SampleLaw

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sampling
open TopComb
open TauCeti Topology
open scoped Classical
variable {V J : Type*} [Fintype V]

variable [Fintype J] {p : V → ℝ} {u : J → V → ℝ}
structure System (p : V → ℝ) (u : J → V → ℝ) : Prop where
  prob : p ∈ simplex V
  mean : ∀ j, ∑ v,p v*u j v = 0
  orth : ∀ i j, ∑ v,p v*(u i v*u j v) = if i=j then 1 else 0
def mix (u : J → V → ℝ) (c : J → ℝ) (v : V) := ∑ j,c j*u j v
def traceScore (u : J → V → ℝ) (l : List V) := ∑ j,pair (u j) l
def total (u : J → V → ℝ) (l : List V) := ∑ j,(score (u j) l)^2
omit [Fintype V] in
theorem trace_cons (v : V) (l : List V) :
    traceScore u (v::l) = traceScore u l + 2*mix u (fun j => score (u j) l) v := by
  unfold traceScore mix; simp only [pair,sum_add_distrib,mul_sum]
  congr 1; apply sum_congr rfl; intro j _; ring

variable (H : System p u)
include H
theorem mix_mean (c : J → ℝ) : ∑ v,p v*mix u c v = 0 := by
  simp only [mix,mul_sum];rw [sum_comm]
  simp only [mul_left_comm (p _) (c _),←mul_sum,H.mean,mul_zero,sum_const_zero]

theorem mix_second (c : J → ℝ) : ∑ v,p v*(mix u c v)^2 = ∑ j,(c j)^2 := by
  have inner (i) : ∑ v,p v*(u i v * mix u c v) = c i := by
    simp only [mix,mul_sum];rw [sum_comm]
    have e (j v) : p v*(u i v*(c j*u j v)) = c j*(p v*(u i v*u j v)) := by ring
    simp_rw [e,←mul_sum,H.orth]; simp
  have e (v) : p v*(mix u c v)^2 = ∑ j,c j*(p v*(u j v*mix u c v)) := by
    rw [pow_two];nth_rewrite 1 [mix];rw [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e];rw [sum_comm];simp only [←mul_sum,inner,pow_two]

theorem total_cons (l : List V) : ∑ v,p v*total u (v::l) = total u l + Fintype.card J := by
  have h (j) : ∑ v,p v*(score (u j) (v::l))^2 = (score (u j) l)^2 + 1 := by
    have eq (v) : p v*(score (u j) (v::l))^2 =
        p v*(score (u j) l)^2 + (2*score (u j) l)*(p v*u j v) + p v*(u j v*u j v) := by rw [score];ring
    simp_rw [eq,sum_add_distrib,←sum_mul,←mul_sum,H.mean,H.orth,H.prob.2]; simp
  simp only [total,mul_sum];rw [sum_comm];simp [h,sum_add_distrib]
theorem total_avg (n) : avg p n (total u) = n*(Fintype.card J : ℝ) := by
  induction n with
  | zero => simp [avg,total,score]
  | succ n ih =>
    rw [avg,avg_swap]
    simp only [total_cons H,avg_add,avg_const H.prob,ih,Nat.cast_add,Nat.cast_one];ring

theorem trace_mean (n) : avg p n (traceScore u) = 0 := by
  have e (l) : ∑ v,p v*traceScore u (v::l) = traceScore u l := by
    simp only [trace_cons,mul_add,sum_add_distrib,mul_left_comm (p _) 2,←sum_mul,←mul_sum,H.prob.2,mix_mean H,
      one_mul,mul_zero,add_zero]
  induction n with
  | zero => simp [avg,traceScore,pair]
  | succ n ih => rw [avg,avg_swap];simpa only [e] using ih

theorem trace_second (n : ℕ) : avg p n (fun l => (traceScore u l)^2) = 2*n*((n : ℝ)-1)*Fintype.card J := by
  have e (l) : ∑ v,p v*(traceScore u (v::l))^2 = (traceScore u l)^2 + 4*total u l := by
    let c := fun j => score (u j) l
    have eq (v) : p v*(traceScore u (v::l))^2 = p v*(traceScore u l)^2 +
        (4*traceScore u l)*(p v*mix u c v) + 4*(p v*(mix u c v)^2) := by rw [trace_cons];dsimp [c];ring
    simp_rw [eq,sum_add_distrib,←sum_mul,←mul_sum,H.prob.2,mix_mean H,mix_second H]
    simp [total,c]
  induction n with
  | zero => simp [avg,traceScore,pair]
  | succ n ih =>
    rw [avg,avg_swap]
    simp only [e,avg_add,avg_mul,total_avg H,ih,Nat.cast_add,Nat.cast_one];ring

/-- The second score paired with a bounded kernel has variance controlled
by the number of directions, independently of the size of the alphabet. -/
theorem trace_bound {b : Kernel V} (hb : Unit b) (n : ℕ) :
    (avg p n (fun l => traceScore u l*b l))^2 ≤ n*((n : ℝ)-1)/2*Fintype.card J := by
  let t := avg p n (fun l => traceScore u l*b l)
  have h := avg_nonneg H.prob.1 n (b := fun l => (traceScore u l)^2 +
    (-8*t)*(traceScore u l*b l) + (4*t)*(traceScore u l) + 4*t^2) (by
      intro l
      have e := mul_nonneg (mul_nonneg (sq_nonneg t) (hb l).1) (sub_nonneg.mpr (hb l).2)
      nlinarith only [sq_nonneg (traceScore u l-4*t*(b l-1/2)),e])
  simp only [avg_add,avg_mul,trace_second H,trace_mean H,avg_const H.prob,mul_zero,add_zero] at h
  dsimp only [t] at h
  nlinarith only [h]
end TopologicalFLM.Sampling
