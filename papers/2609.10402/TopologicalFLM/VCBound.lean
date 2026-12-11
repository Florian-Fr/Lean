module

public import TopologicalFLM.Halving
public import TopologicalFLM.Resample

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Signed Finset Function
variable {I J : Type*} [Fintype J] [Nonempty J] (A : I → J → ℝ)

private theorem log_count {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Real.log (2 * (((2*n)^k * k : ℕ) : ℝ)) ≤ (2*(k : ℝ)+1) * Real.log (2*(n : ℝ)) := by
  have h : k ≤ (2*n)^k := k.lt_two_pow_self.le.trans (by gcongr; omega)
  have hp : 0 < 2 * (((2*n)^k * k : ℕ) : ℝ) := by positivity
  have hl : 2 * (((2*n)^k * k : ℕ) : ℝ) ≤ (2*(n : ℝ))^(2*k+1) := by
    have hh : 2 * ((2*n)^k * k) ≤ 2*n * ((2*n)^k * (2*n)^k) := by gcongr; omega
    rw [← pow_add, ← two_mul, ← pow_succ'] at hh
    exact_mod_cast hh
  convert Real.log_le_log hp hl using 1
  rw [Real.log_pow]; push_cast; rfl

theorem vc_positive_bound {d : ℕ} (hd : 0 < d) (hv : vc A ≤ d) :
    index (neg A) ≤ ↑(1040 * (d : ℝ) * Real.log (2*(Fintype.card J : ℝ))^2 : ℝ) := by
  let k := 32*d
  have hk : 0 < k := by unfold k; positivity
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let H := (Fin k → Label J) × Fin k
  let b := fun z : H => predict A z.1 z.2
  have h := predictor_bound A b (fun z j => predict_bounded A _ _ j) (ρ := 1/2) (by norm_num) (by norm_num) (by
    rintro p hp ⟨a,ha⟩
    let s := fun w : Fin k → Label J => fun i => val (predict A w i)
    obtain ⟨w,i,hi⟩ := Sample.good_predictor hp s (1/2) (by
      intro w i x
      have eq : predict A (update w i x) i = predict A w i := by funext j; simp [predict]
      exact congrArg (fun b => val b (w i)) eq) (by
      intro w hw
      simpa [k,s,div_eq_mul_inv] using sample_score A hd hv w a (fun i => ha _ (hw i)))
    exact ⟨(w,i),hi⟩)
  refine h.trans (WithTop.coe_le_coe.mpr ?_)
  rw [show Fintype.card H = (2*Fintype.card J)^k*k by simp [H,Fintype.card_prod,Fintype.card_sum,two_mul]]
  let L := Real.log (2*(Fintype.card J : ℝ))
  have hn : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hc := log_count hk (Fintype.card_pos (α := J))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 2*(k : ℝ)+1 ≤ 65*d := by simp [k]; linarith
  have hc' := hc.trans (mul_le_mul_of_nonneg_right ht hL)
  change 4*L*_/(1/2)^2 ≤ 1040*(d : ℝ)*L^2
  calc
    _ ≤ 4 * L * (65 * d * L) / (1/2)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity)) (by positivity)
    _ = _ := by ring

omit [Nonempty J] in
theorem vc_zero_bound (h : vc A = 0) : index (neg A) ≤ ↑(0 : ℝ) := by
  classical
  have dis (a b : I) (j : J) (ha : A a j = 1) (hb : A b j = -1) : False := by
    have hs : Shattered A {j} := by
      intro f
      cases e : f j
      · exact ⟨b,by simp [e,hb]⟩
      · exact ⟨a,by simp [e,ha]⟩
    have hh : 1 ≤ vc A := by simpa using dim_le hs
    omega
  let b := fun j => if ∃ a, A a j = 1 then (1 : ℝ) else -1
  have hh (a : I) (x : Label J) (hx : val (A a) x = 1) : val b x = 1 := by
    rcases x with j|j
    · have he : ∃ a, A a j = 1 := ⟨a,hx⟩
      simp [val,b,he]
    · change -A a j = 1 at hx
      have he : ¬ ∃ a, A a j = 1 := by rintro ⟨u,hu⟩; exact dis u a j hu (by linarith)
      simp [val,b,he]
  let f := fun x : points A => ∑ j, val b j * x.val j
  have ho (x : points A) : f (neg A x) = -f x := by
    change (∑ j, val b j * x.val (flip J j)) = _
    rw [← Equiv.sum_comp (flip J) (fun j => val b j * x.val (flip J j))]
    simp only [twice,val_flip,neg_mul,sum_neg_distrib,f]
  have eq (x : points A) (hx : positive A x.val) : f x = 1 := by
    obtain ⟨a,ha⟩ := hx
    refine (sum_congr rfl ?_).trans x.property.1.2
    intro j _
    by_cases he : x.val j = 0
    · simp [he]
    · rw [hh _ _ (ha _ he),one_mul]
  have hn (x : points A) : f x ≠ 0 := by
    obtain ⟨a,ha⟩ := x.property.2
    rcases a with a|a
    · rw [eq x ⟨a,ha⟩]; norm_num
    · have := eq (neg A x) ⟨a,fun j hj => (hit_flip A (.inl a) j).mp (ha _ hj)⟩
      rw [ho] at this
      linarith
  have hf : Continuous f := by
    exact (show Continuous (fun x : Label J → ℝ => ∑ j, val b j * x j) by fun_prop).comp continuous_subtype_val
  exact (indexLE_of_coordinates (d := 0) (fun _ => f) (fun _ => hf) (fun _ => ho)
    (fun x => ⟨0,hn x⟩)).index_le (by norm_num)

/-- A linear dependence on the VC dimension for arbitrary partial sign matrices. -/
theorem vc_bound : index (neg A) ≤ ↑(1040 * (vc A : ℝ) * Real.log (2*(Fintype.card J : ℝ))^2 : ℝ) := by
  rcases Nat.eq_zero_or_pos (vc A) with h|h
  · simpa [h] using vc_zero_bound A h
  · exact vc_positive_bound A h le_rfl

/-- Theorem 30 (36), with absolute constant 8320. -/
theorem vc_paper_bound (hn : 2 ≤ Fintype.card J) :
    index (neg A) ≤ ↑(8320 * min ((vc A : ℝ)^2 * Real.log (Fintype.card J)^2)
      ((vc A : ℝ)*Real.log (Fintype.card J)^3) : ℝ) := by
  rcases Nat.eq_zero_or_pos (vc A) with h|h
  · simpa [h] using vc_zero_bound A h
  have hd : (1 : ℝ) ≤ vc A := by exact_mod_cast h
  let L := Real.log (Fintype.card J)
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have hpos : 1/2 ≤ L := by linarith [Real.log_two_gt_d9]
  refine (vc_bound A).trans (WithTop.coe_le_coe.mpr ?_)
  rw [Real.log_mul (by norm_num) (by linarith)]
  have hs : (Real.log 2+L)^2 ≤ 4*L^2 := by nlinarith [Real.log_two_gt_d9]
  have hmin : (vc A : ℝ)*L^2/2 ≤ min ((vc A : ℝ)^2*L^2) ((vc A : ℝ)*L^3) := by
    have hx : 0 ≤ (vc A : ℝ)*L^2 := by positivity
    apply le_min
    · nlinarith only [mul_le_mul_of_nonneg_right hd hx,hx]
    · nlinarith only [mul_le_mul_of_nonneg_right hpos hx]
  change 1040*(vc A : ℝ)*(Real.log 2+L)^2 ≤ 8320 * min _ _
  dsimp only [L] at *
  nlinarith only [hmin,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (vc A))]
end Sign

end TopologicalFLM
