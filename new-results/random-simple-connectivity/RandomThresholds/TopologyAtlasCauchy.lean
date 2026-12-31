import RandomThresholds.TopologySlabOptimization

/-! Exact finite integer Cauchy--Schwarz bound for the summed atlas
square-root role overhead. -/
namespace RandomThresholds
open Classical

theorem sum_sqrt_mul_le_sqrt_sum_mul_sum {I : Type} [Fintype I]
    (a b : I → ℕ) :
    (∑ i, Nat.sqrt (a i*b i)) ≤ Nat.sqrt ((∑ i,a i)*(∑ i,b i)) := by
  let t (i : I) := Nat.sqrt (a i*b i)
  have ht (i : I) : t i*t i≤a i*b i := Nat.sqrt_le _
  have hpair (i j : I) : 2*t i*t j≤a i*b j+a j*b i := by
    have hp : (t i*t j)*(t i*t j) ≤ (a i*b j)*(a j*b i) := by
      calc
        _ = (t i*t i)*(t j*t j) := by ring
        _ ≤ (a i*b i)*(a j*b j) := Nat.mul_le_mul (ht i) (ht j)
        _ = _ := by ring
    have ham : 4*((a i*b j)*(a j*b i))≤(a i*b j+a j*b i)*(a i*b j+a j*b i) := by
      nlinarith [sq_nonneg ((a i*b j : ℤ)-(a j*b i : ℤ))]
    have h' : (2*t i*t j)*(2*t i*t j) ≤
        (a i*b j+a j*b i)*(a i*b j+a j*b i) := by
      calc
        _ = 4*((t i*t j)*(t i*t j)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left 4 hp).trans ham
    exact Nat.mul_self_le_mul_self_iff.mp h'
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpair i j))
  have hleft :
      (∑ i : I, ∑ j : I, 2*t i*t j)=2*((∑ i,t i)*(∑ i,t i)) := by
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  have hright :
      (∑ i : I, ∑ j : I, (a i*b j+a j*b i))=2*((∑ i,a i)*(∑ i,b i)) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [hleft,hright] at H
  have H' : (∑ i,t i)*(∑ i,t i)≤(∑ i,a i)*(∑ i,b i) := by omega
  exact Nat.le_sqrt.mpr H'

end RandomThresholds
