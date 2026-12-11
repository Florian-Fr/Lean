module

public import TopologicalFLM.ApproximateTrace
public import TopologicalFLM.Prediction
public import TopologicalFLM.Total

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Sign
open TopComb

open LowRank Signed
variable {I J H : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ)
omit [Fintype I] [Fintype J] in
theorem Total.bound {A : I → J → ℝ} (h : Total A) (i j) : |A i j| ≤ 1 := by rcases h i j with e|e <;> simp [e]
def fold {K : Type*} (p : K ⊕ K → ℝ) (x : K) := p (.inl x) + p (.inr x)
theorem fold_mem {p : I ⊕ I → ℝ} (hp : p ∈ simplex (I ⊕ I)) : fold p ∈ simplex I :=
  ⟨fun _ => add_nonneg (hp.1 _) (hp.1 _),by simpa [fold, sum_add_distrib,Fintype.sum_sum_type] using hp.2⟩

theorem doubled_approx [Nonempty J] {d k : ℕ} (hd : 0 < d) (hk : d ≤ k) (ht : Total A) (hv : vc A ≤ d) :
    Approximable (doubled A ht.bound).B (2*(Real.exp 1 * k / d)^d) (4*(d : ℝ)/k) := by
  classical
  intro p hp q hq
  obtain ⟨w,b,he⟩ := approximation A (fold q) (lt_of_lt_of_le hd hk) ht (fold_mem hq) (fold p) (fold_mem hp)
  let F := patterns A w
  let c : ↥F ⊕ ↥F → J ⊕ J → ℝ := Sum.elim (fun y => val (b y.val)) (fun y => -val (b y.val))
  let u : I → ↥F := fun i => ⟨pat A w i,pat_mem A ht w i⟩
  refine ⟨↥F ⊕ ↥F,inferInstance,c,Sum.map u u,?_,?_⟩
  · have h := patterns_count A w hd hv (by simpa using hk)
    simp only [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,Fintype.card_fin] at *
    linarith
  let R i j := (A i j - b (pat A w i) j)^2
  let B := (doubled A ht.bound).B
  have hr (i : I ⊕ I) (j : J ⊕ J) : (B i j - c (Sum.map u u i) j)^2 = R (Sum.elim id id i) (Sum.elim id id j) := by
    cases i <;> cases j <;> simp [R,B,doubled,c,u,val] <;> ring
  have eq (i : I ⊕ I) : (∑ j, (B i j - c (Sum.map u u i) j)^2*p j) =
      ∑ j, R (Sum.elim id id i) j * fold p j := by
    simp_rw [hr]; rw [Fintype.sum_sum_type]; simp [fold,mul_add,sum_add_distrib]
  change (∑ i, q i * ∑ j, (B i j - c (Sum.map u u i) j)^2*p j) ≤ _
  simp_rw [eq]; rw [Fintype.sum_sum_type,← sum_add_distrib]
  simp only [Sum.elim_inl,Sum.elim_inr,id_eq,← add_mul]
  change (∑ i, fold q i * ∑ j, R i j * fold p j) ≤ _
  simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul]
  refine he.trans ?_
  gcongr

theorem rep_bound [Nonempty I] [Nonempty J] (ht : Total A) (B : H → J → ℝ)
    (rep : ∀ a, ∃ i, B a = A i) {d k : ℕ} (hd : 0 < d) (hk : d ≤ k) (hv : vc A ≤ d) :
    index (neg B) ≤ ↑(2*(Real.exp 1 * k / d)^d + (4*(d : ℝ)/k)*
      (4*Real.log (2*(Fintype.card J : ℝ))*Real.log (2*(Fintype.card I : ℝ))) : ℝ) := by
  let D := doubled A ht.bound
  choose u hu using rep
  have mem (p : points B) : p.val ∈ D.region 1 := by
    obtain ⟨a,ha⟩ := p.property.2
    refine ⟨p.property.1,Sum.map u u a,p.property.1.2.ge.trans_eq ?_⟩
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : p.val x = 0
    · simp [h]
    have he : D.B (Sum.map u u a) x = 1 := by
      have hx := ha x h
      cases a <;> cases x <;> simpa [hit,val,hu,D,doubled] using hx
    rw [he,one_mul]
  let f : C(points B,D.region 1) := ⟨fun x => ⟨x.val,mem x⟩,continuous_subtype_val.subtype_mk _⟩
  have h := (region_bound D (doubled_approx A hd hk ht hv)).pullback (τ := neg B) f (fun x => Subtype.ext rfl)
  apply h.index_le
  rw [Fintype.card_sum,Fintype.card_sum,← two_mul,← two_mul]
  refine (Nat.floor_le (by positivity)).trans_eq ?_
  push_cast
  rfl

omit [Fintype I] in
theorem tradeoff [Nonempty I] [Nonempty J] (ht : Total A) {k : ℕ} (hd : 0 < vc A) (hk : vc A ≤ k)
    (hn : 2 ≤ Fintype.card J) :
    index (neg A) ≤ ↑(2*(Real.exp 1 * k / vc A)^(vc A) + (32*(vc A : ℝ)^2/k)*
      Real.log (2*(Fintype.card J : ℝ))^2 : ℝ) := by
  classical
  let F := patterns A id
  let B (y : ↥F) := code y.val
  have rep (a : I) : ∃ y : ↥F, A a = B y :=
    ⟨⟨pat A id a,pat_mem A ht id a⟩,funext (pat_eq A ht id a)⟩
  have : Nonempty ↥F := ⟨(rep (Classical.arbitrary I)).choose⟩
  have v : vc B ≤ vc A := by
    apply Finset.sup_le; intro s hs
    apply dim_le
    intro f
    obtain ⟨y,hy⟩ := (mem_filter.mp hs).2 f
    obtain ⟨i,hi⟩ := (mem_patterns A).mp y.property
    exact ⟨i,fun j hj => (hi j).trans (hy j hj)⟩
  have h := rep_bound B (by intro i j; unfold B code; split_ifs <;> simp) A rep hd hk v
  let n := (Fintype.card J : ℝ)
  let d := vc A
  have hn' : 2 ≤ n := Nat.cast_le.mpr hn
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hh : 2*(Fintype.card ↥F : ℝ) ≤ ((2*n)^2)^d := by
    have hc := patterns_count A id hd le_rfl (dim_card _)
    have hp : (2 : ℝ) ≤ 2^d := by
      simpa using (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 1 ≤ d from hd))
    rw [Fintype.card_coe]
    calc
      _ ≤ 2^d * (Real.exp 1*n/d)^d := mul_le_mul hp hc (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        nlinarith [Real.exp_one_lt_three,mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hd')]
  have logb := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow] at logb
  refine h.trans (WithTop.coe_le_coe.mpr ?_)
  have hl := Real.log_nonneg (show 1 ≤ 2*n by linarith)
  have key := mul_le_mul_of_nonneg_left logb (show 0 ≤ (4*(d : ℝ)/k)*(4*Real.log (2*n)) by positivity)
  norm_num only [Nat.cast_ofNat] at key
  unfold n d at key
  ring_nf at key ⊢
  linarith only [key]

omit [Fintype I] in
/-- Corollary 31, equation (39), with an explicit constant uniform
in both the number of rows and the number of columns. -/
theorem fixed_vc [Nonempty I] [Nonempty J] (ht : Total A) (hd : 0 < vc A) (hn : 2 ≤ Fintype.card J) :
    index (neg A) ≤ ↑((2*6^(vc A)+32*(vc A : ℝ)) *
      Real.log (2*(Fintype.card J : ℝ)) ^ (2*(vc A : ℝ)/((vc A : ℝ)+1)) : ℝ) := by
  let d := vc A
  let L := Real.log (2*(Fintype.card J : ℝ))
  have hL : 1 ≤ L := by
    have hn' : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let X := L ^ (2/((d : ℝ)+1) : ℝ)
  have hx : 1 ≤ X := Real.one_le_rpow hL (by positivity)
  have he : X^d = L ^ (2*(d : ℝ)/((d : ℝ)+1)) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1; ring
  have he' : X^d * X = L^2 := by
    rw [he,show X = L^(2/((d : ℝ)+1) : ℝ) from rfl,← Real.rpow_add (by positivity)]
    rw [show 2*(d : ℝ)/((d : ℝ)+1)+2/((d : ℝ)+1) = 2 by field_simp,Real.rpow_two]
  let k := d*⌈X⌉₊
  have hk : d ≤ k := Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr (by positivity))
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (hd.trans_le hk)
  have lo : (d : ℝ)*X ≤ k := by simp only [k,Nat.cast_mul]; gcongr; exact Nat.le_ceil X
  have hi : (k : ℝ) ≤ (d : ℝ)*(2*X) := by
    simp only [k,Nat.cast_mul]; gcongr; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by positivity)]
  have h₁ : (Real.exp 1 * k / d)^d ≤ 6^d * X^d := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hD]; nlinarith [Real.exp_one_lt_three]
  have h₂ : (32*(d : ℝ)^2/k)*L^2 ≤ 32*d*X^d := by
    rw [← he', div_mul_eq_mul_div,div_le_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 32*(d : ℝ)*X^d by positivity)]
  refine (tradeoff A ht hd hk hn).trans (WithTop.coe_le_coe.mpr ?_)
  change 2*(Real.exp 1*k/d)^d + (32*(d : ℝ)^2/k)*L^2 ≤ (2*6^d+32*(d : ℝ))*L^(2*(d : ℝ)/((d : ℝ)+1))
  rw [← he]; linarith
end TopologicalFLM.Sign
