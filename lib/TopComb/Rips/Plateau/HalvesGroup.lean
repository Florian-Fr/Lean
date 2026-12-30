module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Sign
import TopComb.WreathSquare.TowerDualDegrees

/-!
# Permutations that preserve a partition into two halves

Let `β` be a finite set with `h ≥ 1` elements. The permutations of `{±1} × β` that preserve the
partition into the two halves `{1} × β` and `{-1} × β` form a subgroup `halvesGroup β`, the wreath
product of `Perm β` with a group of order two. An element `w` of it has the form
`w (e, b) = (μ(w) e, σ_w(e) b)`, with the homomorphism `μ = halvesHom` to `{±1}` and the
permutations `σ_w(e) = halvesPerm w e`.

* `halvesPerm_mul`: `σ_{gh}(e) = σ_g(μ(h) e) σ_h(e)`;
* `sign_eq_of_mem_halvesGroup`: `sign w = sign σ_w(1) · sign σ_w(-1)` for even `h`;
* `odd_index_halvesGroup`: if `2 h` is a power of two, the index of the subgroup, which is
  `C(2h, h) / 2 = C(2h - 1, h)`, is odd.
-/

@[expose] public section

noncomputable section

open Equiv

namespace TopComb.Rips.Plateau

variable (β : Type)

/-- The permutations of `{±1} × β` that preserve the partition into `{1} × β` and `{-1} × β`. -/
def halvesGroup : Subgroup (Perm (ℤˣ × β)) where
  carrier := {w | ∃ μ : ℤˣ, ∀ x, (w x).1 = μ * x.1}
  one_mem' := ⟨1, fun x => (one_mul x.1).symm⟩
  mul_mem' := fun {a b} ⟨μ, hμ⟩ ⟨ν, hν⟩ => ⟨μ * ν, fun x => by
    rw [Perm.mul_apply, hμ, hν, mul_assoc]⟩
  inv_mem' := fun {a} ⟨μ, hμ⟩ => ⟨μ⁻¹, fun x => by
    have h := hμ (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h
    rw [h, inv_mul_cancel_left]⟩

variable {β} [Nonempty β]

/-- The action on the two halves. -/
def halvesHom : halvesGroup β →* ℤˣ where
  toFun w := w.2.choose
  map_one' := by
    have h := (1 : halvesGroup β).2.choose_spec (1, Classical.arbitrary β)
    rw [mul_one] at h
    exact h.symm
  map_mul' g h := by
    let x : ℤˣ × β := (1, Classical.arbitrary β)
    have h1 := (g * h).2.choose_spec x
    have h2 := g.2.choose_spec (h.1 x)
    rw [h.2.choose_spec x] at h2
    rw [mul_one] at h1 h2
    exact h1.symm.trans h2

theorem fst_apply_of_mem_halvesGroup (w : halvesGroup β) (x : ℤˣ × β) :
    (w.1 x).1 = halvesHom w * x.1 := w.2.choose_spec x

/-- The permutation `σ_w(e)` of `β` with `w (e, b) = (μ(w) e, σ_w(e) b)`. -/
def halvesPerm (w : halvesGroup β) (e : ℤˣ) : Perm β where
  toFun b := (w.1 (e, b)).2
  invFun b := (w.1⁻¹ (halvesHom w * e, b)).2
  left_inv b := by
    have h : ((halvesHom w * e, (w.1 (e, b)).2) : ℤˣ × β) = w.1 (e, b) :=
      Prod.ext (fst_apply_of_mem_halvesGroup w (e, b)).symm rfl
    change (w.1⁻¹ (halvesHom w * e, (w.1 (e, b)).2)).2 = b
    rw [h, show w.1⁻¹ (w.1 (e, b)) = (e, b) from w.1.symm_apply_apply _]
  right_inv b := by
    have h1 : (w.1⁻¹ (halvesHom w * e, b)).1 = e := by
      have h := fst_apply_of_mem_halvesGroup w (w.1⁻¹ (halvesHom w * e, b))
      rw [show w.1 (w.1⁻¹ (halvesHom w * e, b)) = _ from w.1.apply_symm_apply _] at h
      exact (mul_left_cancel h).symm
    have h : ((e, (w.1⁻¹ (halvesHom w * e, b)).2) : ℤˣ × β) = w.1⁻¹ (halvesHom w * e, b) :=
      Prod.ext h1.symm rfl
    change (w.1 (e, (w.1⁻¹ (halvesHom w * e, b)).2)).2 = b
    rw [h, show w.1 (w.1⁻¹ (halvesHom w * e, b)) = _ from w.1.apply_symm_apply _]

theorem apply_of_mem_halvesGroup (w : halvesGroup β) (e : ℤˣ) (b : β) :
    w.1 (e, b) = (halvesHom w * e, halvesPerm w e b) :=
  Prod.ext (fst_apply_of_mem_halvesGroup w (e, b)) rfl

theorem halvesPerm_mul (g h : halvesGroup β) (e : ℤˣ) :
    halvesPerm (g * h) e = halvesPerm g (halvesHom h * e) * halvesPerm h e := by
  refine Equiv.ext fun b => ?_
  change (g.1 (h.1 (e, b))).2 = _
  rw [apply_of_mem_halvesGroup h, apply_of_mem_halvesGroup g]
  rfl

/-- The permutation with given components. -/
def halvesMk (μ : ℤˣ) (σ : ℤˣ → Perm β) : halvesGroup β :=
  ⟨prodCongrLeft (fun _ : β => Equiv.mulLeft μ) * prodCongrRight σ, μ, fun _ => rfl⟩

omit [Nonempty β] in
theorem halvesMk_apply (μ : ℤˣ) (σ : ℤˣ → Perm β) (e : ℤˣ) (b : β) :
    (halvesMk μ σ).1 (e, b) = (μ * e, σ e b) := rfl

/-- An element of the subgroup is the same as its components. -/
def halvesEquiv : halvesGroup β ≃ ℤˣ × (ℤˣ → Perm β) where
  toFun w := (halvesHom w, halvesPerm w)
  invFun z := halvesMk z.1 z.2
  left_inv w := Subtype.ext (Equiv.ext fun x => (apply_of_mem_halvesGroup w x.1 x.2).symm)
  right_inv z := by
    refine Prod.ext ?_ (funext fun e => Equiv.ext fun b => rfl)
    have h := fst_apply_of_mem_halvesGroup (halvesMk z.1 z.2) (1, Classical.arbitrary β)
    rw [mul_one, halvesMk_apply, mul_one] at h
    exact h.symm

variable [Fintype β] [DecidableEq β]

/-- **The sign of a permutation that preserves the two halves**, for halves with an even number of
elements. -/
theorem sign_eq_of_mem_halvesGroup (hβ : Even (Fintype.card β)) (w : halvesGroup β) :
    Perm.sign w.1 = Perm.sign (halvesPerm w 1) * Perm.sign (halvesPerm w (-1)) := by
  have h : w.1 = prodCongrLeft (fun _ : β => Equiv.mulLeft (halvesHom w)) *
      prodCongrRight (halvesPerm w) :=
    Equiv.ext fun x => apply_of_mem_halvesGroup w x.1 x.2
  conv_lhs => rw [h]
  rw [Perm.sign_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight, Finset.prod_const,
    Finset.card_univ]
  obtain ⟨k, hk⟩ := hβ
  rw [hk, pow_add, Int.units_mul_self, one_mul,
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.prod_pair (by decide)]

/-- If the number `2 |β|` is a power of two, the subgroup has odd index. -/
theorem odd_index_halvesGroup {a : ℕ} (hβ : 2 * Fintype.card β = 2 ^ a) :
    Odd (halvesGroup β).index := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card β = k + 1 :=
    ⟨Fintype.card β - 1, by have := Fintype.card_pos (α := β); omega⟩
  have h1 := (halvesGroup β).card_mul_index
  rw [Nat.card_congr halvesEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm, Fintype.card_prod,
    Fintype.card_units_int, hk] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have h3 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ', ← Nat.choose_symm_half]
    ring
  rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, h3, ← h1] at h2
  have h4 : (halvesGroup β).index = (2 * k + 1).choose k := by
    have hf := Nat.factorial_pos (k + 1)
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 * ((k + 1).factorial * (k + 1).factorial) by
      positivity) ?_
    linear_combination -h2
  rw [h4, show 2 * k + 1 = 2 ^ a - 1 by omega]
  exact WreathTower.odd_choose_two_pow_sub_one (by omega)

end TopComb.Rips.Plateau
