module

public import TopComb.ChainOpt.Basic

/-!
# Maximizing dimension by minimizing squared Betti numbers

The terms with two successive ranks combine into the square of
their sum. This identity applies to arbitrary dimensions and lengths.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem Feasible.split (h : Feasible n a r) {i : ℕ} (hi : i ≤ n) :
    a i = r i + r (i+1) + betti a r i :=
  (Nat.add_sub_of_le (h.2.2 i hi)).symm

private theorem vertex {x u v : ℕ} (h : u+v ≤ x) :
    x^2 = (x-(u+v))^2 + (u*(2*x-u) + v*(2*x-2*u-v)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show u+v+w-(u+v) = w by omega,
    show 2*(u+v+w)-u = u+2*v+2*w by omega,
    show 2*(u+v+w)-2*u-v = v+2*w by omega]
  ring

private theorem edge {x y u v : ℕ} (h : u+v ≤ x) (g : v ≤ y) :
    v*(2*y-v) + v*(2*x-2*u-v) = 2*(v*(x+y-u-v)) := by
  rw [← Nat.mul_add, Nat.mul_left_comm 2]
  exact congrArg (v * ·) (by omega)

theorem dimension_identity (h : Feasible n a r) :
    (∑ i ∈ range (n+1), a i ^ 2) = squares n a r + 2 * dim n a r := by
  let u (i : ℕ) := r i * (2*a i-r i)
  let v (i : ℕ) := r (i+1) * (2*a i-2*r i-r (i+1))
  have h₁ (i : ℕ) (hi : i ∈ range (n+1)) :
      a i ^ 2 = betti a r i ^ 2 + (u i + v i) :=
    vertex (h.2.2 i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_congr rfl h₁,sum_add_distrib,squares]
  congr 1
  have hu : u 0 = 0 := by simp [u,h.1]
  have hv : v n = 0 := by simp [v,h.2.1]
  rw [sum_add_distrib,sum_range_succ' u,sum_range_succ v,hu,hv,add_zero,add_zero,
    ← sum_add_distrib,dim,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  exact edge (h.2.2 i hl.le) ((Nat.le_add_right _ _).trans (h.2.2 (i+1) hl))

theorem reverse_order (hr : Feasible n a r) (hs : Feasible n a s) :
    dim n a s ≤ dim n a r ↔ squares n a r ≤ squares n a s := by
  have he := (dimension_identity hr).symm.trans (dimension_identity hs)
  omega

theorem Maximum.le_squares (h : Maximum n a r) (g : Feasible n a s) :
    squares n a r ≤ squares n a s :=
  (reverse_order h.1 g).mp (h.2 _ g)

theorem maximum_iff (h : Feasible n a r) :
    Maximum n a r ↔ ∀ s, Feasible n a s → squares n a r ≤ squares n a s :=
  ⟨fun hm _ => hm.le_squares,fun hm => ⟨h, fun s hs => (reverse_order h hs).mpr (hm s hs)⟩⟩

end TopComb.ChainOpt
