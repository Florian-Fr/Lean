module

public import TopComb.SquareBraids.Reduced

/-!
# Reduction of the unified generators

The third parameter c of ε(a,b,c) is determined by a+b+c = n−1.
The shift relations in (17) express each triple as a conjugate of
the reduced generator in its column.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

variable {p n a b c : ℕ}

/-- Condition (14) for a unified generator. -/
def Allowed (p n a b c : ℕ) :=
  1 ≤ b ∧ a+b+c = n-1 ∧ max a c + 1 ≤ p-1 ∧ b ≤ 2*(p-(max a c+1))

/-- The range of the five parameters in (15), including r = v = 0. -/
def Valid (p n r s t u v : ℕ) :=
  let d := max r v + 1 + (max s u + 1)
  1 ≤ t ∧ r+s+t+u+v = n-2 ∧ d ≤ p-1 ∧ t ≤ 2*(p-d)

/-- Equation (16), written with its last factor on the opposite side. -/
def Unified (p n : ℕ) (e : ℕ → ℕ → A) :=
  ∀ r s t u v, Valid p n r s t u v →
    e r (s+t+u+1) * e (r+s) t * (e r (s+t+u+1))⁻¹ = e (r+s+1) t

theorem canonical (hp : p ≤ n) (hn : n+3 ≤ 2*p) (hb : 1 ≤ b) (hb' : b ≤ n-1) :
    Allowed p n (n-p-b/2) b (n-1-(n-p-b/2)-b) := by
  unfold Allowed
  omega

theorem minimum (h : Allowed p n a b c) : n-p-b/2 ≤ a := by
  unfold Allowed at h
  omega

theorem previous (h : Allowed p n (a+1) b c) (ha : n-p-b/2 ≤ a) :
    Allowed p n a b (c+1) ∧ Valid p n 0 a b c 0 := by
  unfold Allowed at *
  dsimp only [Valid]
  omega

/-- The value of a triple after elimination by (17). -/
def expand (p n : ℕ) (g : ℕ → A) (a b : ℕ) :=
  move (g (n-1)) ((a : ℤ) - offset (n-p) b) (g b)

/-- The reduced letters from the unified family. -/
def base (p n : ℕ) (e : ℕ → ℕ → A) (b : ℕ) := e (n-p-b/2) b

theorem base_expand (p n : ℕ) (g : ℕ → A) : base p n (expand p n g) = g := by
  funext b
  simp [base,expand,move,offset]

/-- Proposition 6.2, generation by the reduced elements. -/
theorem generation {e : ℕ → ℕ → A} (he : Unified p n e) (hn : n+3 ≤ 2*p)
    (h : Allowed p n a b c) : e a b = expand p n (base p n e) a b := by
  induction a generalizing c with
  | zero =>
    have hi := minimum h
    have hz : n-p-b/2 = 0 := by omega
    simp [expand,base,move,offset,hz]
  | succ a ih =>
    have hi := minimum h
    by_cases hb : n-p-b/2 = a+1
    · simp [expand,base,move,offset,hb]
    obtain ⟨hp,hv⟩ := previous h (by omega)
    have H := he _ _ _ _ _ hv
    have hs : a+b+c+1 = n-1 := by unfold Allowed at h; omega
    rw [Nat.zero_add,hs,ih hp] at H
    have hm : e 0 (n-1) = base p n e (n-1) := by
      rw [base,show n-p-(n-1)/2 = 0 by omega]
    rw [← H,hm,expand,expand,show ((a+1:ℕ) : ℤ) - offset (n-p) b =
      1 + ((a : ℤ) - offset (n-p) b) by omega,← move_move]
    simp [move]

end TopComb.SquareBraids
