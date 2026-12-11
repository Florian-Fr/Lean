module

public import TopologicalFLM.CrossScore

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb

open TauCeti Topology Finset
open scoped Classical
variable {V J : Type*} [Fintype V] [Fintype J] {p : V → ℝ} {u : J → V → ℝ}

def normalized (p : V → ℝ) (i j : V) := (if i=j then 1/Real.sqrt (p j) else 0) - Real.sqrt (p i)
def massPair (p c : V → ℝ) := ∑ i,c i*Real.sqrt (p i)
theorem normalized_mix (c : V → ℝ) (j) : mix (normalized p) c j = c j/Real.sqrt (p j) - massPair p c := by
  simp [mix,normalized,mul_sub,mul_ite,massPair,div_eq_mul_inv,sum_sub_distrib]
theorem scale_sqrt {x : ℝ} (h : 0 ≤ x) (c : ℝ) : x*(c/Real.sqrt x)=c*Real.sqrt x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  field_simp;rw [Real.sq_sqrt h.le];ring
theorem normalized_frame (hp : p ∈ simplex V) : Frame p (normalized p) := by
  have h (c : V → ℝ) j := scale_sqrt (hp.1 j) (c j)
  refine ⟨hp,fun c => ?_,fun c => ?_⟩
  · simp_rw [normalized_mix,mul_sub,sum_sub_distrib,←sum_mul,hp.2,h c]
    simp [massPair]
  let a := massPair p c
  have he (j : V) : p j*(c j/Real.sqrt (p j))^2 ≤ (c j)^2 := by
    rcases (hp.1 j).eq_or_lt with hj|hj
    · change 0=p j at hj;rw [←hj,zero_mul];positivity
    rw [div_pow,Real.sq_sqrt hj.le,mul_div_cancel₀ _ hj.ne']
  have ee j : p j*(mix (normalized p) c j)^2 ≤ (c j)^2 - (c j*Real.sqrt (p j))*(2*a)+p j*a^2 := by
    rw [normalized_mix];change p j*(_-a)^2 ≤ _
    rw [←h c j];nlinarith only [he j]
  have := sum_le_sum (s := univ) (fun j _ => ee j)
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,hp.2,one_mul] at this
  unfold a massPair at this;nlinarith [sq_nonneg (∑ j,c j*Real.sqrt (p j))]

/-- Column i of D_p Π_p. -/
def column (p : V → ℝ) (i j : V) := (if i=j then Real.sqrt (p j) else 0) - p j*Real.sqrt (p i)
omit [Fintype V] in
theorem column_eq (hp : 0 ≤ p) (i j : V) : column p i j = p j*normalized p i j := by
  unfold column normalized
  rw [mul_sub];split_ifs
  · rw [scale_sqrt (hp j),one_mul]
  rw [mul_zero]

def projected (p : V → ℝ) (n : ℕ) (b : Kernel V) (i j : V) :=
  fderiv ℝ (fderiv ℝ (fun x => avg x n b)) p (column p i) (column p j)
omit [Fintype V] in
theorem score_add (v w : V → ℝ) (l) : score (v+w) l = score v l + score w l := by
  induction l with
  | nil => simp [score]
  | cons x l ih => rw [score,ih,score,score,Pi.add_apply];ring
omit [Fintype V] in
theorem pair_add (v w : V → ℝ) (l) :
    pair (v+w) l = pair v l+pair w l+cross v w l+cross w v l := by
  induction l with
  | nil => simp [pair,cross]
  | cons x l ih => simp only [pair,ih,score_add,Pi.add_apply,cross];ring

theorem polar (hp : p ∈ simplex V) (n : ℕ) (b : Kernel V) (i j) :
    2*projected p n b i j = orderedMatrix p (normalized p) n b i j + orderedMatrix p (normalized p) n b j i := by
  let H := fderiv ℝ (fderiv ℝ (fun x => avg x n b)) p
  have hs : H (column p j) (column p i) = H (column p i) (column p j) :=
    (smooth n b).contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hh (w v : V → ℝ) (h : ∀ k,w k=p k*v k) : H w w = avg p n (fun l => pair v l*b l) :=
    (jet (x := p) (z := w) (g := fun y => y) v (fun k => by
      rw [←h k];exact Jet.linear (x := p) (v := w) (ContinuousLinearMap.proj k : (V → ℝ) →L[ℝ] ℝ)) n b).second
  have ha := hh (column p i) _ (column_eq hp.1 i)
  have hb := hh (column p j) _ (column_eq hp.1 j)
  have hc := hh (column p i+column p j) (normalized p i+normalized p j) (by
    intro k;simp only [Pi.add_apply,column_eq hp.1,mul_add])
  simp only [map_add,add_apply,hs,pair_add,add_mul,avg_add] at hc
  change 2*(H _ _) = _
  unfold orderedMatrix;linarith

theorem localized_frobenius (hp : p ∈ simplex V) (n : ℕ) (hn : 1 ≤ n) (b : Kernel V) (hb : Unit b)
    {ε : ℝ} (he : 0 < ε) (hm : avg p n b ≤ ε) :
    frob (projected p n b) ≤ 2*n*((n:ℝ)-1)*varianceBudget ε := by
  let M := orderedMatrix p (normalized p) n b
  have hh (i j : V) : (projected p n b i j)^2 ≤ (M i j)^2/2+(M j i)^2/2 := by
    have h : 2*projected p n b i j = M i j+M j i := polar hp n b i j
    nlinarith [congrArg (fun z : ℝ => z^2) h,sq_nonneg (M i j-M j i)]
  have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hh i j))
  have e : ∑ i,∑ j,(M j i)^2 = ∑ i,∑ j,(M i j)^2 := sum_comm
  simp only [sum_add_distrib,←sum_div,e] at h
  exact le_trans (show frob (projected p n b) ≤ frob M by unfold frob;linarith)
    (ordered_frob (normalized_frame hp) n hn b hb he hm)

/-- Equation (26) on the entire closed simplex, for every ordered kernel. -/
theorem projected_frobenius (hp : p ∈ simplex V) (n : ℕ) (hn : 1 ≤ n) (b : Kernel V) (hb : Unit b) :
    frob (projected p n b) ≤ n*((n:ℝ)-1)/2 := by
  have h := localized_frobenius hp n hn b hb (ε := 1) one_pos
    ((avg_mono hp n (fun l => (hb l).2)).trans_eq (avg_const hp n 1))
  norm_num [varianceBudget] at h;linarith
end TopologicalFLM.Sampling
