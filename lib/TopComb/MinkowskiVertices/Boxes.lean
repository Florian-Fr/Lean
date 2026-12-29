module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting missing tuples by cyclic shifts

Translate a product of `k` choices per factor through all starting tuples.
If every such box contains a missing tuple, the missing tuple and the shifts
that reached it determine the starting tuple.
-/

noncomputable section

namespace TopComb.MinkowskiVertices

open Fintype

variable {r k : ℕ} {X : Fin r → Type*} [∀ i, Fintype (X i)]

/-- An injective shift in each argument. -/
lemma shifts {Y : Type*} [Fintype Y] (hk : 0 < k) (hy : k ≤ card Y) :
    ∃ s : Y → Fin k → Y, (∀ y, Function.Injective (s y)) ∧
      ∀ j, Function.Injective (fun y => s y j) := by
  let _ : NeZero (card Y) := ⟨(hk.trans_le hy).ne'⟩
  let e := equivFin Y
  refine ⟨fun y j => e.symm (e y + Fin.castLE hy j), ?_, ?_⟩
  · intro y i j h
    exact Fin.castLE_injective hy (add_left_cancel (e.symm.injective h))
  · intro j x y h
    exact e.injective (add_right_cancel (e.symm.injective h))

/-- The complement of a family missing at least one tuple in every box of side
`k` has cardinality at least the total cardinality divided by `k^r`. -/
lemma missing_count (hk : 0 < k) (hx : ∀ i, k ≤ card (X i)) (G : (∀ i, X i) → Prop)
    (h : ∀ s : ∀ i, Fin k ↪ X i, ∃ p : Fin r → Fin k, ¬G (fun i => s i (p i)))
    [Fintype {x // ¬G x}] :
    card (∀ i, X i) ≤ card {x // ¬G x} * k ^ r := by
  choose S a b using fun i => shifts hk (hx i)
  choose p hp using fun x : ∀ i, X i => h (fun i => ⟨S i (x i), a i (x i)⟩)
  let f (x : ∀ i, X i) : {x // ¬G x} × (Fin r → Fin k) :=
    (⟨fun i => S i (x i) (p x i), hp x⟩, p x)
  have inj : Function.Injective f := by
    intro x y e
    have he : p x = p y := congrArg Prod.snd e
    funext i
    apply b i (p y i)
    change S i (x i) (p y i) = S i (y i) (p y i)
    have e' : S i (x i) (p x i) = S i (y i) (p y i) := congrArg (fun z => z.1.val i) e
    rwa [he] at e'
  simpa [card_fun] using card_le_of_injective f inj

lemma box_bound (hk : 0 < k) (hx : ∀ i, k ≤ card (X i)) (G : (∀ i, X i) → Prop)
    (h : ∀ s : ∀ i, Fin k ↪ X i, ∃ p : Fin r → Fin k, ¬G (fun i => s i (p i)))
    [Fintype {x // G x}] :
    (card {x // G x} : ℝ) ≤ (1 - 1 / (k : ℝ) ^ r) * ∏ i, (card (X i) : ℝ) := by
  classical
  have hp : 0 < (k : ℝ) ^ r := by positivity
  have hc := missing_count hk hx G h
  rw [card_subtype_compl G] at hc
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul, Nat.cast_sub (card_subtype_le G), Nat.cast_pow, card_pi, Nat.cast_prod] at hh
  rw [sub_mul, one_mul, le_sub_iff_add_le, div_mul_eq_mul_div, one_mul, add_comm,
    ← le_sub_iff_add_le, div_le_iff₀ hp]
  exact hh

end TopComb.MinkowskiVertices
