module

public import NeuralCodes.ArithmeticStep
import Mathlib.Data.Fintype.Sigma

/-!
# Finite affine rules for a counter machine

A branch uses a rule for each residue modulo the prime assigned to its counter.
The zero residue divides by the prime. All other residues preserve the integer.
Euclidean division gives coverage even at negative positions.
-/

@[expose] public section

namespace NeuralCodes.Counter

variable {Q : Type}

private noncomputable def arity : Instr Q → ℕ
  | .branch i _ _ => prime i
  | _ => 1

private noncomputable def edge (q : Q) : (a : Instr Q) → Fin (arity a) → Rule Q
  | .halt, _ => ⟨q, q, 1, 1, 0, 1, Nat.one_pos, Nat.one_pos⟩
  | .jump a, _ => ⟨q, a, 1, 1, 0, 0, Nat.one_pos, Nat.one_pos⟩
  | .inc i a, _ => ⟨q, a, 1, prime i, 0, 0, Nat.one_pos, prime_pos i⟩
  | .branch i a b, k =>
    if k.val = 0 then
      ⟨q, b, prime i, 1, k.val, 0, prime_pos i, Nat.one_pos⟩
    else
      ⟨q, a, prime i, prime i, k.val, k.val, prime_pos i, prime_pos i⟩

private theorem edge_tick (prog : Q → Instr Q) (q : Q) {a : Instr Q} (ha : prog q = a)
    (k : Fin (arity a)) (x : ℤ) :
    let e := edge q a k
    tick prog (e.src, e.m * x + e.r) = (e.dst, e.n * x + e.s) := by
  cases a with
  | halt | jump | inc => simp [edge, tick, ha]
  | branch i a b =>
    have hp : 0 < (prime i : ℤ) := by exact_mod_cast prime_pos i
    have hk : k.val < prime i := k.isLt
    by_cases h : k.val = 0
    · simp [edge, h, tick, ha, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hp.ne']
    · have hn : (k.val : ℤ) % prime i ≠ 0 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      simp [edge, h, tick, ha, hn]

private theorem edge_covers (q : Q) (a : Instr Q) (y : ℤ) :
    ∃ k : Fin (arity a), ∃ x : ℤ, (edge q a k).src = q ∧
      (edge q a k).m * x + (edge q a k).r = y := by
  cases a with
  | halt | jump | inc =>
    exact ⟨⟨0, Nat.one_pos⟩, y, rfl, by simp [edge]⟩
  | branch i a b =>
    have hp : 0 < (prime i : ℤ) := by exact_mod_cast prime_pos i
    have hy := Int.emod_nonneg y hp.ne'
    let k : Fin (prime i) := ⟨_, (Int.toNat_lt hy).mpr (Int.emod_lt_of_pos _ hp)⟩
    have he : (prime i : ℤ) * (y / prime i) + k.val = y := by
      rw [add_comm, show (k.val : ℤ) = y % prime i from Int.toNat_of_nonneg hy]
      exact Int.emod_add_mul_ediv _ _
    refine ⟨k, y / prime i, ?_⟩
    simp only [edge]
    split <;> exact ⟨rfl, he⟩

/-- The graph of one arithmetic step is a finite union of affine rules. -/
theorem finite_rules [Fintype Q] (prog : Q → Instr Q) :
    ∃ (E : Type) (_ : Fintype E) (R : E → Rule Q),
      (∀ e (x : ℤ), tick prog ((R e).src, (R e).m * x + (R e).r) =
        ((R e).dst, (R e).n * x + (R e).s)) ∧
      ∀ q (y : ℤ), ∃ e x, (R e).src = q ∧ (R e).m * x + (R e).r = y := by
  refine ⟨Σ q, Fin (arity (prog q)), inferInstance, fun e => edge e.1 (prog e.1) e.2,
    fun e x => edge_tick prog _ rfl e.2 x, ?_⟩
  intro q y
  obtain ⟨k, x, hk⟩ := edge_covers q (prog q) y
  exact ⟨⟨q, k⟩, x, hk⟩

end NeuralCodes.Counter
