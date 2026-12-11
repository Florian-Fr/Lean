module

public import TopologicalFLM.Failure
public import TopologicalFLM.Potential

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sampling
open TopComb
open TauCeti Topology
open scoped Classical ContDiff
variable {V J : Type*} [Fintype V]

abbrev Kernel (V : Type*) := List V → ℝ
def avg (p : V → ℝ) : ℕ → Kernel V → ℝ
  | 0,b => b []
  | n+1,b => ∑ v,p v * avg p n (fun l => b (v::l))
variable (p : V → ℝ) (n : ℕ) (b c : Kernel V)
theorem avg_add : avg p n (fun l => b l+c l) = avg p n b + avg p n c := by
  induction n generalizing b c with
  | zero => rfl
  | succ n ih => simp only [avg,ih,mul_add,sum_add_distrib]
theorem avg_mul (r : ℝ) : avg p n (fun l => r*b l) = r*avg p n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [avg,ih,mul_sum,mul_left_comm]
theorem avg_sum [Fintype J] (h : J → Kernel V) : avg p n (fun l => ∑ j,h j l) = ∑ j,avg p n (h j) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [avg,ih,mul_sum]; rw [sum_comm]
theorem avg_congr {f g : Kernel V} (h : ∀ l, f l = g l) : avg p n f = avg p n g := congrArg _ (funext h)
theorem avg_swap (h : V → Kernel V) : (∑ v,p v * avg p n (h v)) = avg p n (fun l => ∑ v,p v*h v l) := by
  rw [avg_sum];simp only [avg_mul]
theorem smooth (n) (b : Kernel V) : ContDiff ℝ ∞ (fun p => avg p n b) := by
  induction n generalizing b with
  | zero => exact contDiff_const
  | succ n ih => exact ContDiff.sum fun v _ => (contDiff_apply ℝ (fun _ => ℝ) v).mul (ih _)

variable {p}
theorem avg_const (hp : p ∈ simplex V) (n) (r : ℝ) : avg p n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [avg,ih,←sum_mul,hp.2]
theorem avg_nonneg (hp : 0 ≤ p) (n) {b : Kernel V} (hb : ∀ l, 0 ≤ b l) : 0 ≤ avg p n b := by
  induction n generalizing b with
  | zero => exact hb _
  | succ n ih => exact sum_nonneg fun v _ => mul_nonneg (hp v) (ih (fun l => hb (v::l)))
def Unit (b : Kernel V) : Prop := ∀ l, b l ∈ Set.Icc (0 : ℝ) 1

def score (h : V → ℝ) : Kernel V
  | [] => 0
  | v::l => h v + score h l
def pair (h : V → ℝ) : Kernel V
  | [] => 0
  | v::l => pair h l + (2*h v)*score h l
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem jet {x z : E} {g : E → V → ℝ} (h : V → ℝ)
    (hh : ∀ i, Jet x z (fun y => g y i) (g x i*h i) 0) (n) (b : Kernel V) :
    Jet x z (fun y => avg (g y) n b) (avg (g x) n (fun l => score h l*b l)) (avg (g x) n (fun l => pair h l*b l)) := by
  induction n generalizing b with
  | zero => simpa [avg,score,pair] using (Jet.const (x := x) (v := z) (b []))
  | succ n ih =>
    have H (i : V) := (hh i).mul (ih (fun l => b (i::l)))
    have h' (i : V) : Jet x z (fun y => g y i*avg (g y) n (fun l => b (i::l)))
        (g x i * avg (g x) n (fun l => score h (i::l)*b (i::l)))
        (g x i * avg (g x) n (fun l => pair h (i::l)*b (i::l))) := by
      simp only [score,pair,add_mul,mul_assoc,avg_add,avg_mul]
      convert H i using 1 <;> ring
    exact Jet.sum h' univ

def bad (K : AbstractSimplicialComplex V) (s : Finset V) (l : List V) := if Neighborhood.Good K (l.toFinset ∪ s) then (0 : ℝ) else 1
omit [Fintype V] in
theorem bad_unit (K : AbstractSimplicialComplex V) : Unit (bad K ∅) := by intro l; unfold bad; split_ifs <;> simp
theorem avg_bad (K : AbstractSimplicialComplex V) (p : V → ℝ) (n : ℕ) (s : Finset V) :
    avg p n (bad K s) = Neighborhood.failure K p n s := by
  induction n generalizing s with
  | zero => simp [avg,bad,Neighborhood.failure]
  | succ n ih =>
    have he (v : V) : (fun l => bad K s (v::l)) = bad K (insert v s) := by funext l; simp [bad]
    simp only [avg,he,ih,Neighborhood.failure]
end TopologicalFLM.Sampling
