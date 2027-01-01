module

public import TopComb.SquareBraids.Relations

/-!
# Propagation of the reduced commutators

For a factorization a = xy, if b commutes with y and c commutes
with x, then b commutes with c exactly when its conjugate by a
does. This lets a commutator in (27) generate the entire range
of exponents in (24) by induction on the width j−i.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- Conjugation by an integral power, using Notation 6.3. -/
def move (a : A) (t : ℤ) (b : A) := a^t * b * (a^t)⁻¹

theorem move_move (a b : A) (s t : ℤ) : move a s (move a t b) = move a (s+t) b := by
  simp only [move,zpow_add,mul_inv_rev,mul_assoc]

theorem move_commute {x y : A} (a : A) (s : ℤ) (h : Commute x y) :
    Commute (move a s x) (move a s y) := by
  rw [commute_iff_eq,move,move]
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc x y,h.eq]
  simp only [mul_assoc]

theorem move_iff {x y : A} (a : A) (s : ℤ) :
    Commute (move a s x) y ↔ Commute x (move a (-s) y) := by
  constructor
  · intro h
    have e := move_commute a (-s) h
    rw [move_move,neg_add_cancel,show move a 0 x = x by simp [move]] at e
    exact e
  intro h
  have e := move_commute a s h
  rw [move_move,add_neg_cancel,show move a 0 y = y by simp [move]] at e
  exact e

theorem jump {a b c x y : A} (he : x*y = a) (hb : Commute b y) (hc : Commute x c) :
    Commute (move a 1 b) c ↔ Commute b c := by
  have hh : move a 1 b = x * b * x⁻¹ := by
    rw [← he,move,zpow_one,mul_assoc x y b,hb.symm.eq]
    group
  rw [hh,Commute.symm_iff,conj_iff hc.symm,Commute.symm_iff]

/-- The offset m(i) of each reduced generator. -/
def offset (φ i : ℕ) : ℤ := (φ - i/2 : ℕ)

/-- The normalized relation at the position s, with j = s+i+u+1. -/
def At (φ m : ℕ) (g : ℕ → A) (i j s : ℕ) :=
  Commute (move (g m) ((s : ℤ) - offset φ i + offset φ j) (g i)) ((g j)⁻¹ * g m)

theorem at_iff {s : ℕ} :
    At φ m g i j s ↔
      Commute (g i) (move (g m) (offset φ i - offset φ j - s) ((g j)⁻¹ * g m)) := by
  rw [At,move_iff]
  rw [show -((s : ℤ) - offset φ i + offset φ j) = offset φ i - offset φ j - s by omega]

theorem propagate {s k : ℕ} (h₁ : At φ m g i k 0) (h₂ : At φ m g k j s) :
    At φ m g i j (s+1) ↔ At φ m g i j s := by
  let a := g m
  let b := move a ((s:ℤ) - offset φ i + offset φ j) (g i)
  let t := (s:ℤ) - offset φ k + offset φ j
  let c := (g j)⁻¹ * a
  let x := move a t (g k)
  let y := move a t ((g k)⁻¹ * a)
  have he : x*y = a := by
    unfold x y move
    simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    rw [← mul_assoc,(Commute.refl a).zpow_left t |>.eq,mul_inv_cancel_right]
  have hb : Commute b y := by
    have H := move_commute a t h₁
    change Commute (move a t (move a _ (g i))) y at H
    rw [move_move,show t + ((0:ℕ) - offset φ i + offset φ k) =
      (s:ℤ) - offset φ i + offset φ j by unfold t; omega] at H
    exact H
  have hh := jump he hb (show Commute x c from h₂)
  unfold b at hh
  rw [move_move,show 1 + ((s:ℤ) - offset φ i + offset φ j) =
    ((s+1:ℕ) : ℤ) - offset φ i + offset φ j by omega] at hh
  exact hh

end TopComb.SquareBraids
