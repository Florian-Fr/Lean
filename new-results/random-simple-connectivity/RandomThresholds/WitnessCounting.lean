import RandomThresholds.UpperPathMoments
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology Finset
open scoped BigOperators
noncomputable section

namespace RandomThresholds.WitnessCounting

/-- Interior-type counts of one irreducible undecomposable quadrangular
    disk. The number of unexposed edges is 1+2a+2b+3d. -/
structure DiskType where
  a : ℕ
  b : ℕ
  d : ℕ

def DiskType.edges (H : DiskType) : ℕ := 1 + 2*H.a + 2*H.b + 3*H.d

def DiskType.interior (H : DiskType) : ℕ := H.a+H.b+H.d

variable {K : Type*} (type : K → DiskType)

def countA {k : ℕ} (q : Fin k → K) : ℕ := ∑ i, (type (q i)).a

def countB {k : ℕ} (q : Fin k → K) : ℕ := ∑ i, (type (q i)).b

def countD {k : ℕ} (q : Fin k → K) : ℕ := ∑ i, (type (q i)).d

def tests {k : ℕ} (q : Fin k → K) : ℕ := ∑ i, (type (q i)).edges

theorem test_count {k : ℕ} (q : Fin k → K) :
    tests type q = k + 2 * countA type q + 2 * countB type q + 3 * countD type q := by
  unfold tests DiskType.edges countA countB countD
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- The actual labellings of a leading forest pattern with k fresh terminal
    state slots and the three interior-type slot families.  The four pools
    are disjoint; preselected state roots are removed before this count.
    Injections, rather than independent unrestricted labels, encode the
    distinct-label constraint. -/
abbrev Labellings {k : ℕ} (q : Fin k → K) (N A B D roots : ℕ) :=
  (Fin k ↪ Fin (N-roots)) × (Fin (countA type q) ↪ Fin A) ×
    (Fin (countB type q) ↪ Fin B) × (Fin (countD type q) ↪ Fin D)

theorem labellings_card {k : ℕ} (q : Fin k → K) (N A B D roots : ℕ) :
    Fintype.card (Labellings type q N A B D roots) =
      (N-roots).descFactorial k * A.descFactorial (countA type q) *
        B.descFactorial (countB type q) * D.descFactorial (countD type q) := by
  simp [Labellings, mul_assoc]

def leadingWeight {k : ℕ} (q : Fin k → K) (N A B D roots : ℕ) (p : ℝ) : ℝ :=
  (Fintype.card (Labellings type q N A B D roots) : ℝ) * p ^ tests type q

theorem leadingWeight_split {k : ℕ} (q : Fin k → K) (N A B D roots : ℕ) (p : ℝ) :
    leadingWeight type q N A B D roots p =
      (((N-roots).descFactorial k : ℝ) * p^k) *
      ((A.descFactorial (countA type q) : ℝ) * (p^2)^(countA type q)) *
      ((B.descFactorial (countB type q) : ℝ) * (p^2)^(countB type q)) *
      ((D.descFactorial (countD type q) : ℝ) * (p^3)^(countD type q)) := by
  unfold leadingWeight
  rw [labellings_card, test_count]
  push_cast
  simp only [pow_add, pow_mul]
  ring

/-- Scaling limit of a genuine falling factorial times the corresponding
    Bernoulli power when the pool grows and its rescaled mass converges. -/
theorem descFactorial_scaled_tendsto (M : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots k : ℕ)
    (hM : Tendsto M atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hMp : Tendsto (fun n => (M n : ℝ) * p n) atTop (𝓝 y)) :
    Tendsto (fun n => ((M n-roots).descFactorial k : ℝ) * p n^k) atTop (𝓝 (y^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin := hMp.sub ((tendsto_const_nhds : Tendsto (fun _ : ℕ => ((roots+k : ℕ) : ℝ)) atTop (𝓝 ((roots+k : ℕ) : ℝ))).mul hp)
    have hevent : ∀ᶠ n in atTop,
        ((M n-roots-k : ℕ) : ℝ) * p n =
          (M n : ℝ) * p n - ((roots+k : ℕ) : ℝ) * p n := by
      filter_upwards [hM.eventually_ge_atTop (roots+k)] with n hn
      rw [Nat.sub_sub, Nat.cast_sub hn]
      ring
    have hfactor : Tendsto (fun n => ((M n-roots-k : ℕ) : ℝ) * p n) atTop (𝓝 y) :=
      by
        have hlin' : Tendsto (fun n => (M n : ℝ)*p n - ((roots+k : ℕ) : ℝ)*p n) atTop (𝓝 y) := by simpa using hlin
        apply hlin'.congr'
        filter_upwards [hevent] with n hn
        exact hn.symm
    have hprod := hfactor.mul ih
    convert hprod using 1
    · funext n
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      ring
    · rw [pow_succ]
      ring

/-- The expected weight of all fresh-label realizations of one fixed set of
    block types converges to y^(number of blocks plus interior vertices). -/
theorem leadingWeight_tendsto {k : ℕ} (q : Fin k → K)
    (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y)) :
    Tendsto (fun n => leadingWeight type q (N n) (A n) (B n) (D n) roots (p n))
      atTop (𝓝 (y^(k + countA type q + countB type q + countD type q))) := by
  have h0 := descFactorial_scaled_tendsto N p y roots k hN hp hNp
  have hp2 : Tendsto (fun n => (p n)^2) atTop (𝓝 0) := by simpa using hp.pow 2
  have hp3 : Tendsto (fun n => (p n)^3) atTop (𝓝 0) := by simpa using hp.pow 3
  have h1 := descFactorial_scaled_tendsto A (fun n => (p n)^2) y 0 (countA type q) hA hp2 hAp
  have h2 := descFactorial_scaled_tendsto B (fun n => (p n)^2) y 0 (countB type q) hB hp2 hBp
  have h3 := descFactorial_scaled_tendsto D (fun n => (p n)^3) y 0 (countD type q) hD hp3 hDp
  have hprod := ((h0.mul h1).mul h2).mul h3
  simp only [Nat.sub_zero] at hprod
  simp_rw [leadingWeight_split]
  simpa only [pow_add] using hprod

variable [Fintype K]

def lambda (y : ℝ) : ℝ := ∑ H, y^(1+(type H).interior)

theorem leading_type_sum (y : ℝ) (k : ℕ) :
    (∑ q : Fin k → K, y^(k + countA type q + countB type q + countD type q)) =
      lambda type y^k := by
  unfold lambda
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro q _
  rw [prod_pow_eq_pow_sum]
  congr 1
  unfold countA countB countD DiskType.interior
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]
  omega

/-- Summed over all disk type assignments, leading k-block forest weights
    have exactly the branching intensity limit Λ^k. -/
theorem total_leading_weight_tendsto (k : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*p n) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n)^3) atTop (𝓝 y)) :
    Tendsto (fun n => ∑ q : Fin k → K, leadingWeight type q (N n) (A n) (B n) (D n) roots (p n))
      atTop (𝓝 (lambda type y^k)) := by
  rw [← leading_type_sum type y k]
  exact tendsto_finsetSum _ fun q _ =>
    leadingWeight_tendsto type q N A B D p y roots hN hA hB hD hp hNp hAp hBp hDp

end RandomThresholds.WitnessCounting
