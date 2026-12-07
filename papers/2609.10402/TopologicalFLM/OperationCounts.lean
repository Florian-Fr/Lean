module

public import TopologicalFLM.RingProgram
public import TopologicalFLM.HeightProgram

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms

variable {F C : Type}
theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (M : ℕ) (h : ∀ a,(f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_cons,List.length_append,Nat.succ_mul];have := h a;omega

/-- Row reduction returns at most the dimension of the ambient vector space,
bounded by the total number of simplices in the expanded input. -/
def Small (o : Ops F C) (D M : ℕ) := ∀ d,d ≤ D → (o.atoms d).length ≤ M ∧ ∀ s,(o.thin d s).length ≤ M
variable {o : Ops F C} {D M : ℕ} (h : Small o D M)
include h
theorem stage_size (r n k d : ℕ) : (get (o.rounds r D n) k d).length ≤ M := by
  by_cases e : k ≤ D ∧ d ≤ D
  · cases n with
    | zero => rw [Ops.rounds,get_tabulate _ e.1 e.2];simp
    | succ n => rw [Ops.rounds,get_tabulate _ e.1 e.2];exact (h _ e.2).2 _
  simp [get,e]
theorem pool_size (r n k d : ℕ) (hd : d ≤ D) :
    (o.pool r (o.rounds r D n) k d).length ≤ 1+M+D*(M*M) := by
  let g := o.rounds r D n
  have hy : (o.seed r k d).length ≤ 1+M := by
    have := (h _ hd).1
    unfold Ops.seed;split_ifs <;> simp; omega
  unfold Ops.pool;rw [List.length_append]
  refine Nat.add_le_add hy (le_trans (flat_bound _ _ (M*M) ?_) ?_)
  · intro a
    split_ifs
    · simp
    refine (flat_bound _ _ M (fun x => ?_)).trans (Nat.mul_le_mul_right M (stage_size h ..))
    rw [List.length_map];exact stage_size h ..
  simpa using Nat.mul_le_mul_right (M*M) hd

omit h
open Finset
/-- Calls to table preparation, grid updates and basic operations accounted
for by charging one polynomial in the local input size per call. The cell
charge includes degree splits, pair traversal, product evaluation and thinning.
The final charge per degree pair covers all calls to solve and writing their
coordinate vectors. W includes input, cutoff, tree nodes and leaves. -/
def ringCharge (o : Ops F C) (r D W k : ℕ) :=
  W^k + (∑ n ∈ range (D+1),∑ i ∈ range (D+1),∑ d ∈ range (D+1),
    (W+(o.pool r (o.rounds r D n) i d).length)^k) +
    ∑ a ∈ range (D+1),∑ b ∈ range (D+1),
      (W+(get (o.answer r D) 1 a).length*(get (o.answer r D) 1 b).length)^k

theorem sum_budget (D W : ℕ) (h : D+1 ≤ W) {f : ℕ → ℕ} (k) (hf : ∀ d,d ≤ D → f d ≤ W^k) :
    ∑ d ∈ range (D+1), f d ≤ W^(k+1) := by
  refine (sum_le_sum (fun d hd => hf d (by simpa using hd))).trans ?_
  simp only [sum_const,card_range,nsmul_eq_mul,pow_succ']
  exact Nat.mul_le_mul_right _ h

theorem scale (W : ℕ) (h : 3 ≤ W) : W+(1+W+W*(W*W)) ≤ W^4 := by
  have : 1 ≤ W^2 := Nat.one_le_pow _ _ (by omega)
  have : 2 ≤ W^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left W this,Nat.mul_le_mul_right (W^3) h]

theorem ring_charge_bound (r W k : ℕ) (h : Small o D W) (hW : 3 ≤ W) (hd : D+1 ≤ W) :
    ringCharge o r D W k ≤ W^(4*k+4) := by
  have up (a b : ℕ) (he : a ≤ b) : W^a ≤ W^b := Nat.pow_le_pow_right (by omega) he
  have hs := scale W hW
  have he (n i d) (he : d ≤ D) : (W+(o.pool r (o.rounds r D n) i d).length)^k ≤ W^(4*k) := by
    rw [pow_mul];apply Nat.pow_le_pow_left
    have := pool_size h r n i d he
    have := Nat.mul_le_mul_right (W*W) (show D ≤ W by omega)
    omega
  have ht (a b) : (W+(get (o.answer r D) 1 a).length*(get (o.answer r D) 1 b).length)^k ≤ W^(4*k) := by
    rw [pow_mul];apply Nat.pow_le_pow_left
    have hh := Nat.mul_le_mul (stage_size h r (D+1) 1 a) (stage_size h r (D+1) 1 b)
    have := Nat.mul_le_mul_right (W*W) (show 1 ≤ W by omega)
    unfold Ops.answer;omega
  have ha := sum_budget D W hd _ (fun n _ => sum_budget D W hd _ (fun i _ => sum_budget D W hd _ (he n i)))
  have hb := sum_budget D W hd _ (fun a _ => sum_budget D W hd _ (fun b _ => ht a b))
  unfold ringCharge
  calc
    _ ≤ W^(4*k+3)+W^(4*k+3)+W^(4*k+3) :=
      Nat.add_le_add (Nat.add_le_add (up _ _ (by omega)) ha) (hb.trans (up _ _ (by omega)))
    _ ≤ _ := by
      rw [show W^(4*k+4)=W*W^(4*k+3) by rw [pow_succ']]
      have := Nat.mul_le_mul_right (W^(4*k+3)) hW;omega

variable {V : Type} [LinearOrder V]
def heightCharge (s : V → V) (fs : Facets V) (D W k : ℕ) :=
  W^k + ∑ d ∈ range (D+1),(W+(Sheets.system s (expand fs D) d).card*(d+1))^k
theorem height_charge_bound (s : V → V) (fs : Facets V) (L D k : ℕ) (hl : 2 ≤ L) :
    heightCharge s fs D (volume fs L D) k ≤ (volume fs L D)^(4*k+2) := by
  let W := volume fs L D
  have hb : 3 ≤ W ∧ D+1 ≤ W ∧ leaves fs D ≤ W := by unfold W volume;omega
  have hh (d) (hd : d ≤ D) : (W+(Sheets.system s (expand fs D) d).card*(d+1))^k ≤ W^(4*k) := by
    rw [pow_mul];apply Nat.pow_le_pow_left
    have := Nat.mul_le_mul ((Sheets.system_size s fs D d).trans hb.2.2) (show d+1 ≤ W by omega)
    have := Nat.mul_le_mul_right (W*W) (show 1 ≤ W by omega)
    have := scale W hb.1
    omega
  change W^k+_ ≤ W^(4*k+2)
  calc
    _ ≤ W^(4*k+1)+W^(4*k+1) := Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (sum_budget D W hb.2.1 _ hh)
    _ ≤ _ := by
      rw [show W^(4*k+2)=W*W^(4*k+1) by rw [pow_succ']]
      have := Nat.mul_le_mul_right (W^(4*k+1)) hb.1;omega
end TopologicalFLM.Algorithms
