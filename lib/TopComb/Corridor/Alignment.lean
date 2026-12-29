module

public import TopComb.Corridor.Moduli
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # Alignment of two windows with a common ridge -/

@[expose] public section
namespace TopComb.Corridor
open Finset

variable {d m q t u : ℕ}

theorem offset {a b : ℕ} (ha : a < d+2) (hb : b < d+2)
    (h : t+a ≡ t+b [MOD d+2]) : a = b := by
  have he : a % (d+2) = b % (d+2) := Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) h
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he

private theorem shift {a b : ℕ} (hl : t ≤ u) (ha : a < d) (hb : b < d)
    (h : t+a ≡ u+b [MOD d+2]) :
    (u-t) % (d+2) + b = a ∨ (u-t) % (d+2) + b = a + (d+2) := by
  rw [show u+b = t+(u-t+b) by omega] at h
  have he : a % (d+2) = (u-t+b) % (d+2) :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) h
  have hr := Nat.mod_lt (u-t) (show 0 < d+2 by omega)
  rw [Nat.mod_eq_of_lt (by omega : a < d+2),← Nat.mod_add_mod] at he
  by_cases hlt : (u-t) % (d+2) + b < d+2
  · rw [Nat.mod_eq_of_lt hlt] at he
    exact Or.inl he.symm
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt),Nat.mod_eq_of_lt (by omega)] at he
  omega

/-- With two more colors than positions in the window, all common
positions of a ridge have the same displacement. -/
theorem align (hl : t+1 < u) (x : ℕ)
    (h : ∀ a < d, a ≠ x → ∃ b < d, t+a ≡ u+b [MOD d+2]) :
    ∃ N : ℕ, 0 < N ∧ N ≤ u-t+1 ∧ (d+2) ∣ N ∧
      ∀ a < d, ∀ b < d, t+a ≡ u+b [MOD d+2] → t+a+N = u+b := by
  let r := (u-t) % (d+2)
  have hr : r < d+2 := Nat.mod_lt _ (by omega)
  have he : r ≤ 1 ∨ r = d+1 := by
    by_contra! hn
    have bad (a : ℕ) (ha : r-2 ≤ a) (hb : a < r) : a = x := by
      by_contra hne
      obtain ⟨b,hb',hc⟩ := h a (by omega) hne
      have := shift (by omega : t ≤ u) (by omega : a < d) hb' hc
      omega
    have h₁ := bad (r-2) le_rfl (by omega)
    have h₂ := bad (r-1) (by omega) (by omega)
    omega
  have hx : r + (d+2)*((u-t)/(d+2)) = u-t := Nat.mod_add_div _ _
  rcases he with h₁|h₂
  · refine ⟨u-t-r,by omega,by omega,⟨(u-t)/(d+2),by omega⟩,?_⟩
    intro a ha b hb h
    have := shift (by omega : t ≤ u) ha hb h
    omega
  · refine ⟨u-t+1,by omega,le_rfl,⟨(u-t)/(d+2)+1,by rw [mul_add,mul_one]; omega⟩,?_⟩
    intro a ha b hb h
    have := shift (by omega : t ≤ u) ha hb h
    omega

/-- If the windows agree at all but at most one position, the common
displacement is a multiple of `d+2` and of at least `d-1` distinct periods. -/
theorem separate (hd : 2 ≤ d) (hq : 0 < q) (p : ℕ → ℕ)
    (hp : ∀ i < d+2, q ≤ p i ∧ (d+2).Coprime (p i))
    (hc : ∀ i < d+2, ∀ j < d+2, i ≠ j → (p i).Coprime (p j))
    (hl : t+1 < u) (hu : u ≤ 2*q^(d-1)) (x : ℕ) (hx : x < d)
    (h : ∀ a < d, a ≠ x → ∃ b < d, t+a ≡ u+b [MOD d+2] ∧
      t+a ≡ u+b [MOD p ((t+a) % (d+2))]) : False := by
  obtain ⟨N,hN,hb,hh,he⟩ := align (d := d) hl x (fun a ha hne =>
    (h a ha hne).imp fun b ht => ⟨ht.1,ht.2.1⟩)
  let c (a : ℕ) := (t+a) % (d+2)
  let S := (range d).erase x
  have hS : #S = d-1 := by simp [S,card_erase_of_mem (mem_range.mpr hx)]
  have hs (a) (ha : a ∈ S) : a < d := mem_range.mp (mem_of_mem_erase ha)
  have hr (a) : c a < d+2 := Nat.mod_lt _ (by omega)
  have hv : (d+2) * (∏ a ∈ S, p (c a)) ∣ N := by
    apply periods_dvd (p := p ∘ c) S _ (fun i _ => (hp _ (hr i)).2) hh
    · intro a ha
      obtain ⟨b,hb',heq,hmod⟩ := h a (hs a ha) (mem_erase.mp ha).1
      rw [← he a (hs a ha) b hb' heq] at hmod
      exact Nat.modEq_zero_iff_dvd.mp
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (t+a)) (by simpa using hmod.symm))
    · intro i hi j hj hn
      apply hc _ (hr i) _ (hr j)
      exact fun he => hn (offset (d := d) (t := t) (by have := hs i hi; omega)
        (by have := hs j hj; omega) he)
  have hle : q^(d-1) ≤ ∏ a ∈ S, p (c a) := by
    rw [← hS, ← prod_const]
    exact Finset.prod_le_prod fun i _ => (hp _ (hr i)).1
  have hm := (Nat.mul_le_mul_left (d+2) hle).trans (Nat.le_of_dvd hN hv)
  have hq' : 0 < q^(d-1) := pow_pos hq _
  have := Nat.mul_le_mul_right (q^(d-1)) (show 4 ≤ d+2 by omega)
  omega

end TopComb.Corridor
