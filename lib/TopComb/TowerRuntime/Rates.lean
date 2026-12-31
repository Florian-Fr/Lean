module

public import TopComb.TowerRuntime.Totals

/-!
# Admissible exponents for dyadic square multiplication

A rate has one constant for the entire sequence of dyadic sides.
It controls every call in both principal passes. A quadratic lower
bound implies that no admissible rate lies below two.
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

/-- All powers giving an upper bound, with a constant independent of side. -/
def rates (f : ℕ → ℕ) : Set ℝ :=
  {a | ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, (f (2^d) : ℝ) ≤ C * ((2^d : ℕ) : ℝ)^a}

variable {f : ℕ → ℕ} {a b : ℝ}

theorem above (ha : a ∈ rates f) (h : a ≤ b) : b ∈ rates f := by
  obtain ⟨C,hC,hf⟩ := ha
  refine ⟨C,hC,fun d => (hf d).trans ?_⟩
  have hd : (1:ℝ) ≤ ((2^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d 2 (by decide)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd h) (by linarith)

theorem quadratic (hl : ∀ d : ℕ, (2^d)^2 ≤ f (2^d)) (ha : a ∈ rates f) : 2 ≤ a := by
  obtain ⟨C,_,hf⟩ := ha
  by_contra! h
  have hp : 1 < (2:ℝ)^(2-a) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C hp
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,
    Real.rpow_natCast_mul (by norm_num),Real.rpow_sub (by positivity),Real.rpow_two] at hd
  have hu : ((2:ℝ)^d)^2 ≤ f (2^d) := by exact_mod_cast hl d
  have hx := hu.trans (hf d)
  push_cast at hx
  exact (lt_div_iff₀ (by positivity)).mp hd |>.not_ge hx

/-- Evaluation of the work log by replacing each product with its scalar cost. -/
def cost (f : ℕ → ℕ) (w : FastReduction.Bill) := w.scalar + (w.calls.map f).sum

theorem calls {C : ℝ} (hc : ∀ d : ℕ, (f (2^d) : ℝ) ≤ C * ((2^d : ℕ) : ℝ)^a)
    (L : List ℕ) (hl : ∀ b ∈ L, ∃ d : ℕ, b = 2^d) :
    ((L.map f).sum : ℝ) ≤ C * (L.map fun b : ℕ => (b : ℝ)^a).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨d,rfl⟩ := hl b List.mem_cons_self
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add (hc d) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

end TopComb.TowerRuntime
