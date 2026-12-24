module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Periodicity in a transfer sequence

Let `Aⁿ` and `Bⁿ`, `n ∈ ℕ`, be abelian groups with an exact sequence
`Aⁿ → Bⁿ → Aⁿ → Aⁿ⁺¹ → Bⁿ⁺¹` of homomorphisms `res`, `tr`, `w`, and let `u : Aⁿ → Aⁿ⁺⁴` and
`v : Bⁿ → Bⁿ⁺⁴` be homomorphisms that are compatible with them. If `v` is bijective for `n > N` and
`w` is nilpotent, then `u` is bijective for `n > N`
(`TopComb.FixedPointModules.TransferSequence.bijective`).

This is applied to the cohomology of a double cover, where `w` is the product with the
characteristic class of the cover.
-/

@[expose] public section

namespace TopComb.FixedPointModules

/-- **A transfer sequence with operators of degree four**: homomorphisms `res : Aⁿ → Bⁿ`,
`tr : Bⁿ → Aⁿ`, `w : Aⁿ → Aⁿ⁺¹`, an exactness condition for each of them, and operators
`u : Aⁿ → Aⁿ⁺⁴` and `v : Bⁿ → Bⁿ⁺⁴` that are compatible with these homomorphisms. -/
structure TransferSequence (A B : ℕ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] where
  /-- The restriction. -/
  res : ∀ n, A n →+ B n
  /-- The transfer. -/
  tr : ∀ n, B n →+ A n
  /-- The operator of degree one. -/
  w : ∀ n, A n →+ A (n + 1)
  /-- The operator of degree four on `A`. -/
  u : ∀ n, A n →+ A (n + 4)
  /-- The operator of degree four on `B`. -/
  v : ∀ n, B n →+ B (n + 4)
  res_u : ∀ n x, res (n + 4) (u n x) = v n (res n x)
  tr_v : ∀ n y, tr (n + 4) (v n y) = u n (tr n y)
  w_u : ∀ n x, w (n + 4) (u n x) = u (n + 1) (w n x)
  tr_res : ∀ n x, tr n (res n x) = 0
  res_w : ∀ n x, res (n + 1) (w n x) = 0
  exists_tr : ∀ n x, w n x = 0 → ∃ y, tr n y = x
  exists_w : ∀ n x, res (n + 1) x = 0 → ∃ z, w n z = x
  exists_res : ∀ n y, tr n y = 0 → ∃ x, res n x = y

namespace TransferSequence

variable {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  (S : TransferSequence A B)

/-- The product of `r` factors `w` is zero on `x`. -/
def IsKilled : ℕ → ∀ n, A n → Prop
  | 0, _, x => x = 0
  | r + 1, n, x => IsKilled r (n + 1) (S.w n x)

variable {N : ℕ} (hv : ∀ n, N < n → Function.Bijective (S.v n))

include hv

/-- If `w y` is a value of `u`, then `y` is a value of `u`. -/
theorem exists_u_eq_of_w {n : ℕ} (hn : N < n) {y : A (n + 4)} {a : A (n + 1)}
    (h : S.u (n + 1) a = S.w (n + 4) y) : ∃ x, S.u n x = y := by
  have h₁ : S.res (n + 1) a = 0 := by
    refine (hv (n + 1) (by omega)).1 ?_
    rw [← S.res_u, map_zero]
    exact (congrArg (S.res (n + 1 + 4)) h).trans (S.res_w (n + 4) y)
  obtain ⟨b, rfl⟩ := S.exists_w n a h₁
  have h₂ : S.w (n + 4) (y - S.u n b) = 0 := by
    rw [map_sub, S.w_u, sub_eq_zero]
    exact h.symm
  obtain ⟨z, hz⟩ := S.exists_tr (n + 4) _ h₂
  obtain ⟨z, rfl⟩ := (hv n hn).2 z
  refine ⟨b + S.tr n z, ?_⟩
  rw [map_add, ← S.tr_v, hz]
  abel

/-- An element that is annihilated by a power of `w` is a value of `u`. -/
theorem exists_u_eq (r : ℕ) {n : ℕ} (hn : N < n) (y : A (n + 4)) (h : S.IsKilled r (n + 4) y) :
    ∃ x, S.u n x = y := by
  induction r generalizing n with
  | zero => exact ⟨0, (map_zero _).trans (show y = 0 from h).symm⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := ih (n := n + 1) (by omega) (S.w (n + 4) y) h
    exact S.exists_u_eq_of_w hv hn ha

/-- **Periodicity**: if `v` is bijective in the degrees `n > N` and `w` is nilpotent, then `u` is
bijective in the degrees `n > N`. -/
theorem bijective {r : ℕ} (hw : ∀ n x, S.IsKilled r n x) {n : ℕ} (hn : N < n) :
    Function.Bijective (S.u n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    fun y ↦ S.exists_u_eq hv r hn y (hw _ y)⟩
  have key : ∀ (r n : ℕ), N < n → ∀ x, S.IsKilled r n x → S.u n x = 0 → x = 0 := by
    intro r
    induction r with
    | zero => exact fun _ _ _ h _ ↦ h
    | succ r ih =>
      intro n hn x h hx
      have h₁ : S.w n x = 0 := ih (n + 1) (by omega) _ h (by rw [← S.w_u, hx, map_zero])
      obtain ⟨z, rfl⟩ := S.exists_tr n x h₁
      rw [← S.tr_v] at hx
      obtain ⟨y, hy⟩ := S.exists_res _ _ hx
      obtain ⟨c, rfl⟩ := S.exists_u_eq hv _ hn y (hw _ y)
      rw [S.res_u] at hy
      rw [← (hv n hn).1 hy, S.tr_res]
  exact key r n hn x (hw n x) hx

end TransferSequence

end TopComb.FixedPointModules
