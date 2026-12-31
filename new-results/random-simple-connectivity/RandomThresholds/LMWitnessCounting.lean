import RandomThresholds.LMLeadingChronology
import RandomThresholds.WitnessCounting
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMWitnessCounting

variable {T : Type*} (size : T → ℕ)
def interiorCount {k : ℕ} (q : Fin k → T) : ℕ := ∑ i,size (q i)
def testCount {k : ℕ} (q : Fin k → T) : ℕ := 2*(k+interiorCount size q)

abbrev Labellings {k : ℕ} (q : Fin k → T) (N A roots : ℕ) :=
  (Fin k ↪ Fin (N-roots)) × (Fin (interiorCount size q) ↪ Fin A)

theorem labellings_card {k : ℕ} (q : Fin k → T) (N A roots : ℕ) :
    Fintype.card (Labellings size q N A roots)=
      (N-roots).descFactorial k*A.descFactorial (interiorCount size q) := by
  simp [Labellings]

def leadingWeight {k : ℕ} (q : Fin k → T) (N A roots : ℕ) (p : ℝ) : ℝ :=
  (Fintype.card (Labellings size q N A roots):ℝ)*p^testCount size q

theorem leadingWeight_split {k : ℕ} (q : Fin k → T) (N A roots : ℕ) (p : ℝ) :
    leadingWeight size q N A roots p=
      (((N-roots).descFactorial k:ℝ)*(p^2)^k) *
        ((A.descFactorial (interiorCount size q):ℝ)*(p^2)^(interiorCount size q)) := by
  unfold leadingWeight testCount
  rw [labellings_card,pow_mul,pow_add]
  push_cast
  ring

theorem leadingWeight_tendsto {k : ℕ} (q : Fin k → T)
    (N A : ℕ → ℕ) (p : ℕ → ℝ) (s y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n)^2) atTop (𝓝 s))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n)^2) atTop (𝓝 y)) :
    Tendsto (fun n => leadingWeight size q (N n) (A n) roots (p n))
      atTop (𝓝 (s^k*y^(interiorCount size q))) := by
  have hp2 : Tendsto (fun n => (p n)^2) atTop (𝓝 0) := by simpa using hp.pow 2
  have h1 := WitnessCounting.descFactorial_scaled_tendsto N (fun n => (p n)^2) s roots k hN hp2 hNp
  have h2 := WitnessCounting.descFactorial_scaled_tendsto A (fun n => (p n)^2) y 0
    (interiorCount size q) hA hp2 hAp
  simpa only [leadingWeight_split,Nat.sub_zero] using h1.mul h2

variable [Fintype T]
def lambda (s y : ℝ) : ℝ := ∑ t : T,s*y^size t

theorem total_leading_limit (k : ℕ) (N A : ℕ → ℕ) (p : ℕ → ℝ) (s y : ℝ) (roots : ℕ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hp : Tendsto p atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n:ℝ)*(p n)^2) atTop (𝓝 s))
    (hAp : Tendsto (fun n => (A n:ℝ)*(p n)^2) atTop (𝓝 y)) :
    Tendsto (fun n => ∑ q : Fin k → T,leadingWeight size q (N n) (A n) roots (p n))
      atTop (𝓝 (lambda size s y^k)) := by
  have H : (∑ q : Fin k → T,s^k*y^(interiorCount size q))=lambda size s y^k := by
    unfold lambda
    rw [Fintype.sum_pow]
    apply sum_congr rfl
    intro q _
    rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    rfl
  rw [←H]
  exact tendsto_finsetSum _ fun q _ =>
    leadingWeight_tendsto size q N A p s y roots hN hA hp hNp hAp
end RandomThresholds.LMWitnessCounting
