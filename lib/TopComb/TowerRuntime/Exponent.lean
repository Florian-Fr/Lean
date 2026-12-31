module

public import TopComb.TowerRuntime.Rates
public import TopComb.CircuitBound.Main
public import TopComb.CircuitBound.Padding

/-!
# The square matrix multiplication exponent

The exponent is the infimum of all admissible powers. Zero-padding
identifies this set with the powers admissible for dyadic orders.
The lower bound counts distinct output wires, even with sharing.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerTraversal TopComb.TowerEvents
open TopComb.TowerAlgorithm TopComb.TowerOrder
open scoped Classical

universe u v

namespace TopComb.TowerRuntime

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}

open ProductCircuits

variable (k : Type) [Field k]

/-- Exponents admitted by circuits for the full square product, at every order. -/
def admissible : Set ℝ :=
  {a | ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℕ, (price k b : ℝ) ≤ C * (b : ℝ)^a}

/-- The arithmetic circuit exponent of matrix multiplication over the field. -/
def omegaMM := sInf (admissible k)

theorem gate_lower (b : ℕ) : b^2 ≤ price k b :=
  CircuitBound.lower (spec_at k b)

theorem strassen_rate : StrassenProduct.exponent ∈ rates (price k) := by
  refine ⟨7,by norm_num,fun d => ?_⟩
  refine le_trans ?_ (StrassenProduct.price_le (2^d))
  rw [StrassenProduct.price_pow]
  exact_mod_cast price_le k d

theorem dyadic_iff : admissible k = rates (price k) := by
  ext a
  constructor
  · rintro ⟨C,hC,hf⟩
    exact ⟨C,hC,fun d => hf (2^d)⟩
  intro ha
  have h : 2 ≤ a := quadratic (fun d => gate_lower k (2^d)) ha
  have hp : 0 ≤ a := by linarith
  obtain ⟨C,hC,hf⟩ := ha
  have hC' : 0 ≤ C := by linarith
  refine ⟨C*2^a,one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_rpow (by norm_num) hp),fun b => ?_⟩
  by_cases hb : b = 0
  · have hz := price_cubic k b
    rw [hb] at hz
    simp only [Nat.mul_zero,zero_mul,Nat.le_zero] at hz
    rw [hb,hz,Nat.cast_zero]
    positivity
  let d := Nat.log 2 b + 1
  have hl : b ≤ 2^d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hu : 2^d ≤ 2*b := by
    unfold d
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hb)
  apply (show (price k b : ℝ) ≤ price k (2^d) by
    exact_mod_cast CircuitBound.monotone k hl).trans
  refine (hf d).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hC'
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) hp

theorem bounds : 2 ≤ omegaMM k ∧ omegaMM k < 2.808 := by
  rw [omegaMM,dyadic_iff]
  have hl : ∀ a ∈ rates (price k), 2 ≤ a :=
    fun _ ha => quadratic (fun d => gate_lower k (2^d)) ha
  exact ⟨le_csInf ⟨_,strassen_rate k⟩ hl,
    (csInf_le ⟨2,hl⟩ (strassen_rate k)).trans_lt StrassenProduct.exponent_bound⟩

theorem rate {a : ℝ} (ha : omegaMM k < a) : a ∈ rates (price k) := by
  rw [omegaMM,dyadic_iff] at ha
  obtain ⟨b,hb,hlt⟩ := exists_lt_of_csInf_lt ⟨_,strassen_rate k⟩ ha
  exact above hb hlt.le

end TopComb.TowerRuntime
