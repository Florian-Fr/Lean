module

public import TopComb.Cohomology.Steenrod.Cochains
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Squares of cocycles for a system of higher diagonals

Formulas for the products `a ∪ⱼ a` of mod-two cochains on a simplicial set, for the products of any
family `x` with the defining relation of higher diagonals:

* `Steenrod.cupWith_change`: a cocycle changed by a coboundary;
* `Steenrod.cupWith_add_self`: `(a + b) ∪ⱼ (a + b) = a ∪ⱼ a + b ∪ⱼ b + δ(a ∪ⱼ₊₁ b)` for cocycles;
* `Steenrod.cobd_cupWith_cobd`: `δ(c ∪ⱼ₊₁ δc) = δc ∪ⱼ₊₁ δc + δ(c ∪ⱼ c)`, the formula behind the
  compatibility of the squares with connecting homomorphisms;
* `Steenrod.cupWith_pull`: naturality.
-/

noncomputable section

namespace TopComb.Steenrod

open CategoryTheory Simplicial SimplexCategory TensorProduct Opposite

local notation "𝔽" => ZMod 2

universe u

variable {K : SSet.{u}} {x : ℕ → (n : ℕ) → PC n}

/-- The product `v ∪ⱼ₋₁ v`, zero for `j = 0`. -/
def prevCupWith (x : ℕ → (n : ℕ) → PC n) : ℕ → Cochains K → Cochains K
  | 0, _ => 0
  | j + 1, v => cupWith x j v v

theorem cancel_mod_two {M : Type*} [AddCommGroup M] [Module 𝔽 M] (a b : M) : a + (a + b) = b := by
  rw [← add_assoc, add_self_mod_two, zero_add]

/-- For a cocycle `a`, `δ(a ∪ⱼ₊₁ δv) = a ∪ⱼ δv + δv ∪ⱼ a`. -/
theorem cobd_cupWith_cocycle (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ)
    {a b : Cochains K} (ha : cobd a = 0) (hb : cobd b = 0) :
    cobd (cupWith x (j + 1) a b) = cupWith x j a b + cupWith x j b a := by
  rw [cobd_cupWith x hx, ha, hb, cupWith_zero_left, cupWith_zero_right, zero_add, zero_add]
  rfl

/-- **The square of a cocycle** and that of its sum with another cocycle. -/
theorem cupWith_add_self (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ)
    {a b : Cochains K} (ha : cobd a = 0) (hb : cobd b = 0) :
    cupWith x j (a + b) (a + b) =
      cupWith x j a a + cupWith x j b b + cobd (cupWith x (j + 1) a b) := by
  rw [cobd_cupWith_cocycle hx j ha hb, cupWith_add_left, cupWith_add_right, cupWith_add_right]
  abel

/-- **The square of a coboundary**: `δ(c ∪ⱼ₊₁ δc) = δc ∪ⱼ₊₁ δc + δ(c ∪ⱼ c)`. -/
theorem cobd_cupWith_cobd (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ)
    (c : Cochains K) : cobd (cupWith x (j + 1) c (cobd c)) =
      cupWith x (j + 1) (cobd c) (cobd c) + cobd (cupWith x j c c) := by
  rw [cobd_cupWith x hx, cobd_cobd, cupWith_zero_right, add_zero, cobd_cupWith x hx,
    symCupWith_self, add_zero, add_comm (cupWith x j (cobd c) c)]
  rfl

/-- The square `δv ∪ⱼ δv` as a coboundary. -/
theorem cupWith_cobd_self (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ)
    (v : Cochains K) : cupWith x j (cobd v) (cobd v) =
      cobd (cupWith x j v (cobd v) + prevCupWith x j v) := by
  rw [map_add]
  cases j with
  | zero =>
    rw [cobd_cupWith x hx, cobd_cobd, cupWith_zero_right, add_zero]
    change _ = cupWith x 0 (cobd v) (cobd v) + 0 + cobd 0
    rw [map_zero, add_zero, add_zero]
  | succ k => rw [cobd_cupWith_cobd hx, prevCupWith, add_assoc, add_self_mod_two, add_zero]

/-- **Changing a cocycle by a coboundary** changes its square by a coboundary. -/
theorem cupWith_change (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ)
    {a : Cochains K} (v : Cochains K) (ha : cobd a = 0) :
    cupWith x j (a + cobd v) (a + cobd v) = cupWith x j a a +
      cobd (cupWith x (j + 1) a (cobd v) + (cupWith x j v (cobd v) + prevCupWith x j v)) := by
  rw [cupWith_add_self hx j ha (cobd_cobd v), cupWith_cobd_self hx, map_add (cobd (K := K))
    (cupWith x (j + 1) a (cobd v))]
  abel

/-- **Naturality** of the products. -/
theorem cupWith_pull {L : SSet.{u}} (g : K ⟶ L) (i : ℕ) (a b : Cochains L) :
    cupWith x i (pullC g a) (pullC g b) = pullC g (cupWith x i a b) := by
  funext n σ
  simp only [cupWith, pullC, pr, ev_pullC]

/-- The product `a ∪ b` of cochains of degrees `p` and `q` in the degree `p + q`. -/
theorem cup_zero_apply_of_degree {a b : Cochains K} {p q : ℕ} (ha : ∀ m ≠ p, a m = 0)
    (σ : K _⦋p + q⦌) : cup 0 a b (p + q) σ =
      a p (K.map (front (p + q) p).op σ) * b q (K.map (back (p + q) q).op σ) := by
  rw [cup_zero_apply, Finset.sum_eq_single (p, q)]
  · intro u hu hne
    rw [Finset.mem_antidiagonal] at hu
    have h : u.1 ≠ p := fun h => hne (Prod.ext h (by dsimp only; omega))
    rw [ha _ h, Pi.zero_apply, zero_mul]
  · exact fun h => absurd (Finset.mem_antidiagonal.2 (rfl : p + q = p + q)) h

/-- The product `a ∪ b` of cochains of degrees `p` and `q` vanishes in the other degrees. -/
theorem cup_zero_degree {a b : Cochains K} {p q n : ℕ} (ha : ∀ m ≠ p, a m = 0)
    (hb : ∀ m ≠ q, b m = 0) (h : p + q ≠ n) : cup 0 a b n = 0 := by
  funext σ
  rw [cup_zero_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Finset.mem_antidiagonal] at hu
  by_cases h' : u.1 = p
  · rw [hb u.2 (by omega), Pi.zero_apply, mul_zero]
  · rw [ha u.1 h', Pi.zero_apply, zero_mul]

end TopComb.Steenrod
