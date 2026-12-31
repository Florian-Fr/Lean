import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset PowerSeries
open scoped BigOperators Classical
namespace RandomThresholds
abbrev QPS := PowerSeries ℚ

abbrev WeightedTuple (B : Type) (w : B → ℕ) (r n : ℕ) :=
  {f : Fin r → B // ∑ i, w (f i) = n}

/-- Partition finite tuples by first-child weight, retaining all distinct
children and their exact ordered slots. -/
def weightedTupleSplit {B : Type} (w : B → ℕ) (r n : ℕ) :
    WeightedTuple B w (r+1) n ≃
      Σ k : Fin (n+1), {b : B // w b=k.val} × WeightedTuple B w r (n-k.val) where
  toFun f := by
    have H := f.property
    rw [Fin.sum_univ_succ] at H
    exact ⟨⟨w (f.val 0),by omega⟩,⟨f.val 0,rfl⟩,
      ⟨fun i => f.val i.succ,by change (∑ i : Fin r, w (f.val i.succ)) = n-w (f.val 0); omega⟩⟩
  invFun p := by
    refine ⟨Fin.cases p.2.1.val p.2.2.val,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ]
    have h := p.2.1.property
    have h' := p.2.2.property
    have hk := p.1.isLt
    omega
  left_inv f := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨b,hb⟩,g⟩
    change w b=k at hb
    subst k
    rfl

theorem weightedTuple_count {B : Type} [Finite B] (w : B → ℕ) (A : QPS)
    (r n : ℕ) (h : ∀ j≤n,(Nat.card {b : B // w b=j}:ℚ)=A.coeff j) :
    (Nat.card (WeightedTuple B w r n) : ℚ) = (A^r).coeff n := by
  letI : Fintype B := Fintype.ofFinite B
  letI (k : ℕ) : Fintype {b : B // w b=k} := Fintype.ofFinite _
  letI (r n : ℕ) : Fintype (WeightedTuple B w r n) := Fintype.ofFinite _
  induction r generalizing n with
  | zero =>
    by_cases hn : n=0
    · subst n
      have e : WeightedTuple B w 0 0 ≃ Unit := {
        toFun := fun _ => ()
        invFun := fun _ => ⟨Fin.elim0,by simp⟩
        left_inv := fun f => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun x => by cases x; rfl }
      rw [Nat.card_congr e]
      simp
    · haveI : IsEmpty (WeightedTuple B w 0 n) := ⟨fun f => hn (by simpa using f.property.symm)⟩
      rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
      simp [coeff_one,hn]
  | succ r ih =>
    rw [Nat.card_congr (weightedTupleSplit w r n),Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    rw [Fintype.card_prod,Nat.cast_mul,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      h k.val (by omega),ih (n-k.val) (fun j hj => h j (by omega))]

theorem weightedFunction_count {B J : Type} [Finite B] [Fintype J]
    (w : B → ℕ) (A : QPS) (n : ℕ) (r : ℕ) (hr : Fintype.card J=r)
    (h : ∀ j≤n,(Nat.card {b : B // w b=j}:ℚ)=A.coeff j) :
    (Nat.card {f : J → B // ∑ i, w (f i)=n}:ℚ) = (A^r).coeff n := by
  let e : J ≃ Fin r := Fintype.equivFinOfCardEq hr
  let E : {f : J → B // ∑ i, w (f i)=n} ≃ WeightedTuple B w r n := {
    toFun := fun f => ⟨fun i => f.val (e.symm i),by
      have H := Fintype.sum_equiv e.symm (fun i => w (f.val (e.symm i))) (fun i => w (f.val i)) (fun _ => rfl)
      exact H.trans f.property⟩
    invFun := fun f => ⟨fun i => f.val (e i),by
      have H := Fintype.sum_equiv e (fun i => w (f.val (e i))) (fun i => w (f.val i)) (fun _ => rfl)
      exact H.trans f.property⟩
    left_inv := fun f => Subtype.ext (funext fun i => by simp)
    right_inv := fun f => Subtype.ext (funext fun i => by simp) }
  rw [Nat.card_congr E,weightedTuple_count w A r n h]

/-- Coefficients of the exact substitution A I(X A²), truncated at degree n.
There is no analytic convergence issue. -/
theorem coeff_root_substitution (A I : QPS) (n : ℕ) :
    (A * I.subst (X*A^2)).coeff n =
      ∑ k ∈ range (n+1), I.coeff k * (A^(2*k+1)).coeff (n-k) := by
  classical
  let B : QPS := X*A^2
  have hB : HasSubst B := HasSubst.of_constantCoeff_zero (show B.constantCoeff=0 by simp [B])
  have htr (j : ℕ) (hj : j≤n) :
      PowerSeries.coeff j (PowerSeries.subst B I : QPS) =
        (∑ k ∈ range (n+1), PowerSeries.C (I.coeff k)*B^k).coeff j := by
    rw [coeff_subst' hB, map_sum]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n+1))]
    · apply sum_congr rfl
      intro k _
      rw [coeff_C_mul]
      rfl
    · intro k hk
      by_contra hn
      have hn' : j<k := by change ¬ k ∈ range (n+1) at hn; simp only [mem_range,not_lt] at hn; omega
      have H : (B^k).coeff j = 0 := by
        dsimp only [B]
        rw [mul_pow,coeff_X_pow_mul']
        simp [not_le_of_gt hn']
      exact hk (by simp [H])
  have ht : (A * I.subst B).coeff n =
      (A * ∑ k ∈ range (n+1), PowerSeries.C (I.coeff k)*B^k).coeff n := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro x hx
    rw [htr x.2 (by have := Finset.mem_antidiagonal.mp hx; omega)]
  change (A*I.subst B).coeff n = _
  rw [ht,Finset.mul_sum,map_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤n := by simpa [Nat.lt_succ_iff] using hk
  have hpow : A*(PowerSeries.C (I.coeff k)*B^k) =
      PowerSeries.C (I.coeff k) * (X^k * A^(2*k+1)) := by
    dsimp only [B]
    rw [mul_pow,← pow_mul,pow_succ]
    ring
  rw [hpow,coeff_C_mul,coeff_X_pow_mul']
  simp [hk']

end RandomThresholds
