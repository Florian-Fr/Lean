import RandomThresholds.EntropyTreeCount
import Mathlib.Logic.Equiv.Prod

/-! Connect the actual marked-tree enumeration to the classical Fusy
coefficient series via finite truncation. The enumerative identification of
rooted irreducible triangulations with this series is explicit input. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

variable {B X : Type*} [Fintype B] [Fintype X]

/-- The number of available block labels with exactly n+1 interior vertices. -/
noncomputable def blockCount (size : B → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun b : B => size b = n+1).card

/-- Group a finite weighted block sum by the positive integer size. -/
theorem block_weight_sum_by_size (size : B → ℕ) (w : ℕ → ℝ) (M : ℕ)
    (hpos : ∀ b, 1 ≤ size b) (hM : ∀ b, size b ≤ M) :
    ∑ b : B, w (size b) =
      ∑ n ∈ Finset.range M, (blockCount size n:ℝ)*w (n+1) := by
  classical
  calc
    _ = ∑ b : B, ∑ n ∈ Finset.range M, if size b = n+1 then w (n+1) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      have hb := hpos b
      have hs := hM b
      have hn : size b - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem (size b-1) hn]
      · rw [Nat.sub_add_cancel hb,ite_eq_left rfl]
      · intro n _ hne
        have he : size b ≠ n+1 := by omega
        simp [he]
    _ = ∑ n ∈ Finset.range M, ∑ b : B, if size b = n+1 then w (n+1) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      simp [blockCount]

/-- The local valid-exit count controls the total mass of one-exit blocks. -/
theorem valid_exit_weight_sum_le (size : B → ℕ) (valid : B × X → Prop)
    [DecidablePred valid] (z : ℝ) (hz : 0 ≤ z)
    (hexit : ∀ b : B, Fintype.card {x : X // valid (b,x)} ≤ 2*size b+1) :
    ∑ p : {p : B × X // valid p}, z^(size p.1.1) ≤
      ∑ b : B, ((2*size b+1:ℕ):ℝ)*z^(size b) := by
  classical
  let e := Equiv.subtypeProdEquivSigmaSubtype (fun (b : B) (x : X) => valid (b,x))
  have he : ∑ p : {p : B × X // valid p}, z^(size p.1.1) =
      ∑ p : Σ b : B, {x : X // valid (b,x)}, z^(size p.1) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he,Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro b _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hexit b) (pow_nonneg hz _)

/-- Any finite truncation of the irreducible block alphabet whose size
counts are dominated by the given series is bounded by its convergent mass. -/
theorem finiteBlockMass_le (size : B → ℕ) (hpos : ∀ b, 1 ≤ size b)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hcount : ∀ n, (blockCount size n:ℝ) ≤ a n)
    (z : ℝ) (hz : 0 ≤ z) (hsum : Summable (fun n : ℕ => a n*z^(n+1))) :
    ∑ b : B, z^(size b) ≤ rootSeries a z := by
  classical
  let M := ∑ b : B, size b
  have hM (b : B) : size b ≤ M :=
    Finset.single_le_sum (f := size) (fun i _ => Nat.zero_le (size i)) (Finset.mem_univ b)
  rw [block_weight_sum_by_size size (fun n => z^n) M hpos hM]
  calc
    _ ≤ ∑ n ∈ Finset.range M, a n*z^(n+1) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right (hcount n) (pow_nonneg hz _)
    _ ≤ _ := hsum.sum_le_tsum _ (fun n _ => mul_nonneg (ha n) (pow_nonneg hz _))

/-- Any finite truncation of the valid one-exit alphabet is bounded by
the actual weighted derivative series. -/
theorem finiteExitMass_le (size : B → ℕ) (hpos : ∀ b, 1 ≤ size b)
    (valid : B × X → Prop) [DecidablePred valid]
    (hexit : ∀ b : B, Fintype.card {x : X // valid (b,x)} ≤ 2*size b+1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hcount : ∀ n, (blockCount size n:ℝ) ≤ a n)
    (z : ℝ) (hz : 0 ≤ z)
    (hsum : Summable (fun n : ℕ => (2*(n+1)+1:ℝ)*a n*z^(n+1))) :
    ∑ p : {p : B × X // valid p}, z^(size p.1.1) ≤
      ∑' n : ℕ, (2*(n+1)+1:ℝ)*a n*z^(n+1) := by
  classical
  let M := ∑ b : B, size b
  have hM (b : B) : size b ≤ M :=
    Finset.single_le_sum (f := size) (fun i _ => Nat.zero_le (size i)) (Finset.mem_univ b)
  refine (valid_exit_weight_sum_le size valid z hz hexit).trans ?_
  rw [block_weight_sum_by_size size (fun n => ((2*n+1:ℕ):ℝ)*z^n) M hpos hM]
  calc
    _ ≤ ∑ n ∈ Finset.range M, (2*(n+1)+1:ℝ)*a n*z^(n+1) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      rw [← mul_assoc, mul_comm (blockCount size n:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcount n) (by positivity)) (pow_nonneg hz _)
    _ ≤ _ := hsum.sum_le_tsum _ (fun n _ =>
      mul_nonneg (mul_nonneg (by positivity) (ha n)) (pow_nonneg hz _))

theorem fuseC_le_one {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) : fuseC t ≤ 1 := by
  have hz : 0 < fuseZ t := by unfold fuseZ; positivity
  have hu : 0 ≤ 1+t-t^2 := by
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
  have hU : 0 ≤ fuseZ t*(1+t-t^2) := mul_nonneg hz.le hu
  unfold fuseC
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- Conditional only on the classical Fusy coefficient identification,
the entire finite marked-separator-tree entropy theorem at a subcritical
radius. All block counting, derivative margins, compression and code
enumeration above are checked. -/
theorem markedSepTrees_card_le_from_Fusy (size : B → ℕ) (hpos : ∀ b, 1 ≤ size b)
    (valid : B × X → Prop) [DecidablePred valid]
    (hexit : ∀ b : B, Fintype.card {x : X // valid (b,x)} ≤ 2*size b+1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hcount : ∀ n, (blockCount size n:ℝ) ≤ a n)
    {t r : ℝ} (ht : 0 < t) (ht' : t < 1/2) (hr' : fuseZ t < r)
    (hr : Summable (fun n : ℕ => a n*r^(n+1)))
    (hformula : ∀ u : ℝ, 0 < u → u < 1/2 → rootSeries a (fuseZ u) = fuseC u)
    (J N : ℕ) :
    (Nat.card (MarkedSepTrees size valid J N):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^N * 2^(2*J) *
        ((Fintype.card X:ℝ)+2)^(6*J)) := by
  have hz : 0 < fuseZ t := by unfold fuseZ; positivity
  have hb := finiteBlockMass_le size hpos a ha hcount (fuseZ t) hz.le
    (rootSeries_summable_mono a ha hz.le hr'.le hr)
  rw [hformula t ht ht'] at hb
  have hc := finiteExitMass_le size hpos valid hexit a ha hcount (fuseZ t) hz.le
    (exitSeries_eq a ha hz hr' hr).1
  exact markedSepTrees_card_le size valid hpos _ hz
    (hb.trans (fuseC_le_one ht ht'))
    (hc.trans (exitSeries_bound_from_Fusy a ha ht ht' hr' hr hformula)) J N

#print axioms block_weight_sum_by_size
#print axioms valid_exit_weight_sum_le
#print axioms finiteBlockMass_le
#print axioms finiteExitMass_le
#print axioms markedSepTrees_card_le_from_Fusy

end RandomThresholds.Pruning
