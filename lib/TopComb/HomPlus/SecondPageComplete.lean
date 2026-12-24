module

public import Mathlib.Data.Int.ModEq
public import TopComb.HomPlus.SecondPageEdge

/-!
# The second page for `Hom₊(C_m, K_n)`

Let `m ≥ 4` and `n ≥ 3`. This file lists the entries `E₂^{p,q}`, `p ≠ m - 1`, of the spectral
sequence of the filtration by the support for the complex `Hom₊(C_m, K_n)`, with coefficients in a
module `M` over a commutative ring `R`.

* `JoinComplex.nonempty_fullEntry_zero_zero`: `E₂^{0,0} ≅ M`.
* `JoinComplex.nonempty_fullEntry_below`, `JoinComplex.nonempty_fullEntry_top`: for `3 t < m` the
  entries `E₂^{m-t-2,t(n-2)}`, `t ≥ 1`, and `E₂^{m-t-1,t(n-2)}`, `t ≥ 2`, are the kernel and the
  cokernel of the multiplication by `1 - (-1)^{(m + t + 1) (n + 1)}`.
* `JoinComplex.nonempty_fullEntry_residue`: `E₂^{2t-1,t(n-2)} ≅ M³` for `3 t = m`.
* `JoinComplex.subsingleton_fullEntry_of_ne`: the other entries are zero.
* `JoinComplex.nonempty_ker_signDefect_equiv`, `JoinComplex.nonempty_coker_signDefect_equiv`,
  `JoinComplex.subsingleton_ker_signDefect_int`, `JoinComplex.nonempty_coker_signDefect_int`: the
  kernel and the cokernel are `M` for even `(m + t + 1) (n + 1)`; for odd `(m + t + 1) (n + 1)` and
  `M = ℤ` they are `0` and `ℤ / 2`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 20.21, p. 367, and
  Table 20.1, p. 373.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q t : ℕ}

/-! ### The kernel and the cokernel -/

omit [NeZero m] in
theorem nonempty_ker_signDefect_equiv (h : signDefect m n R M t = 0) :
    Nonempty (LinearMap.ker (signDefect m n R M t) ≃ₗ[R] M) := by
  rw [h, LinearMap.ker_zero]
  exact ⟨Submodule.topEquiv⟩

omit [NeZero m] in
theorem nonempty_coker_signDefect_equiv (h : signDefect m n R M t = 0) :
    Nonempty ((M ⧸ LinearMap.range (signDefect m n R M t)) ≃ₗ[R] M) := by
  rw [h, LinearMap.range_zero]
  exact ⟨Submodule.quotEquivOfEqBot _ rfl⟩

omit [NeZero m] in
theorem subsingleton_ker_signDefect_int (h : Odd ((m + t + 1) * (n + 1))) :
    Subsingleton (LinearMap.ker (signDefect m n ℤ (ModuleCat.of ℤ ℤ) t)) := by
  refine (Submodule.subsingleton_iff_eq_bot).2 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
  rw [signDefect_of_odd h] at hx
  change (2 : ℤ) * x = 0 at hx
  exact (mul_eq_zero.1 hx).resolve_left two_ne_zero

omit [NeZero m] in
theorem nonempty_coker_signDefect_int (h : Odd ((m + t + 1) * (n + 1))) :
    Nonempty (((ModuleCat.of ℤ ℤ) ⧸ LinearMap.range (signDefect m n ℤ (ModuleCat.of ℤ ℤ) t)) ≃ₗ[ℤ]
      ZMod 2) := by
  let f : (ModuleCat.of ℤ ℤ) →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hf : Function.Surjective f := ZMod.intCast_surjective
  have hker : LinearMap.range (signDefect m n ℤ (ModuleCat.of ℤ ℤ) t) = LinearMap.ker f := by
    rw [signDefect_of_odd h]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (∃ y : ℤ, 2 * y = x) ↔ ((x : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)⟩

/-! ### The entries -/

theorem nonempty_fullEntry_zero_zero (hm : 4 ≤ m) (hn : 3 ≤ n) :
    Nonempty (fullEntry m n R M 0 0 ≃ₗ[R] M) := by
  obtain ⟨e⟩ := nonempty_fullEntry_equiv (n := n) (R := R) (M := M) (p := 0) (q := 0)
    (by omega : 0 + 2 < m)
  obtain ⟨e'⟩ := nonempty_secondEntry_zero_zero (R := R) (M := M) hm hn
  exact ⟨e.trans e'⟩

/-- **The entries `E₂^{m-t-2,t(n-2)}`** for `t ≥ 1` and `3 t < m`. -/
theorem nonempty_fullEntry_below (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 0 < t) (ht : 3 * t < m)
    (hp : p + t + 2 = m) :
    Nonempty (fullEntry m n R M p (t * (n - 2)) ≃ₗ[R] LinearMap.ker (signDefect m n R M t)) := by
  obtain ⟨e⟩ := nonempty_fullEntry_equiv (n := n) (R := R) (M := M) (p := p) (q := t * (n - 2))
    (by omega : p + 2 < m)
  obtain ⟨e'⟩ := nonempty_secondEntry_below (R := R) (M := M) hm hn h0 ht hp
  exact ⟨e.trans e'⟩

/-- **The entries `E₂^{m-t-1,t(n-2)}`** for `t ≥ 2` and `3 t < m`. -/
theorem nonempty_fullEntry_top (hm : 3 ≤ m) (hn : 3 ≤ n) (h0 : 2 ≤ t) (ht : 3 * t < m)
    (hp : p + t + 1 = m) :
    Nonempty (fullEntry m n R M p (t * (n - 2)) ≃ₗ[R]
      (M ⧸ LinearMap.range (signDefect m n R M t))) := by
  obtain ⟨e⟩ := nonempty_fullEntry_equiv (n := n) (R := R) (M := M) (p := p) (q := t * (n - 2))
    (by omega : p + 2 < m)
  obtain ⟨e'⟩ := nonempty_secondEntry_top (R := R) (M := M) hm hn (by omega) ht hp
  exact ⟨e.trans e'⟩

/-- **The entry `E₂^{2t-1,t(n-2)}`** for `3 t = m`. -/
theorem nonempty_fullEntry_residue (hm : 4 ≤ m) (hn : 3 ≤ n) (ht : 3 * t = m) (hp : p + 1 = 2 * t) :
    Nonempty (fullEntry m n R M p (t * (n - 2)) ≃ₗ[R] (Fin 3 → M)) := by
  obtain ⟨e⟩ := nonempty_fullEntry_equiv (n := n) (R := R) (M := M) (p := p) (q := t * (n - 2))
    (by omega : p + 2 < m)
  obtain ⟨e'⟩ := nonempty_secondEntry_residue (R := R) (M := M) (by omega) hn ht hp
  exact ⟨e.trans e'⟩

omit [NeZero m] in
/-- The entries in the columns `p ≥ m` are zero. -/
theorem subsingleton_fullEntry_of_le (hp : m ≤ p) : Subsingleton (fullEntry m n R M p q) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two (Nat.cast_add p q).symm y
  have h₀ : x = 0 := (Submodule.mem_bot R).1 ((suppFiltration_eq_bot (by
    rw [Fintype.card_fin]
    exact_mod_cast hp) _).le hx.1)
  subst h₀
  exact map_zero _

/-- **The other entries `E₂^{p,q}`, `p ≠ m - 1`, are zero**: the entry can only be different from
zero for `p = q = 0` and for `q = t (n - 2)`, `t ≥ 1`, with `3 t < m` and `p = m - t - 2`, with
`t ≥ 2`, `3 t < m` and `p = m - t - 1`, or with `3 t = m` and `p = 2 t - 1`. -/
theorem subsingleton_fullEntry_of_ne (hm : 4 ≤ m) (hn : 3 ≤ n) (hp : p + 1 ≠ m)
    (h0 : ¬ (p = 0 ∧ q = 0))
    (h₁ : ∀ t, 1 ≤ t → 3 * t < m → ¬ (p + t + 2 = m ∧ q = t * (n - 2)))
    (h₂ : ∀ t, 2 ≤ t → 3 * t ≤ m → ¬ (p + t + 1 = m ∧ q = t * (n - 2))) :
    Subsingleton (fullEntry m n R M p q) := by
  by_cases hpm : m ≤ p
  · exact subsingleton_fullEntry_of_le hpm
  have hp2 : p + 2 ≤ m := by omega
  by_cases hd : n - 2 ∣ q
  swap
  · exact subsingleton_fullEntry hp2 (subsingleton_secondEntry_of_not_dvd (by omega) hn hd)
  obtain ⟨t, rfl⟩ := hd
  rw [mul_comm] at h0 h₁ h₂ ⊢
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mul] at h0 ⊢
    by_cases h : p + 2 = m
    · exact subsingleton_fullEntry_last_zero hm hn h
    · exact subsingleton_fullEntry hp2
        (subsingleton_secondEntry_zero (by omega) hn (fun h' => h0 ⟨h', rfl⟩) h)
  by_cases h : t = 1 ∧ p + 2 = m
  · obtain ⟨rfl, h⟩ := h
    rw [one_mul]
    exact subsingleton_fullEntry_edge hm hn h
  · refine subsingleton_fullEntry hp2 (subsingleton_secondEntry_of_row (by omega) hn ht
      (fun h₃ h₄ => ?_) fun h₃ h₄ => h₁ t ht h₃ ⟨h₄, rfl⟩)
    exact h₂ t (by omega) h₃ ⟨h₄, rfl⟩

end TopComb.JoinComplex
