module

public import TopComb.Cohomology.ReducedPower.Systems
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Cosimplicial modules with an action of a cyclic group

Let the cyclic group `ZMod p` act on a cosimplicial module `M` by natural maps, `T` the action of
`1` and `N = ∑ₐ Tᵃ`. A family `A m ∈ M m` is a *resolving family* if
`d (A m) = N (A (m + 1))` for `m` even and `d (A m) = (T − 1) (A (m + 1))` for `m` odd: it is a
cochain with values in `M` on the standard resolution of the group.

* `ReducedPower.exists_resolving`: an element of even degree `n` with `T e − e` a coboundary is the
  term of degree `n` of such a family, if the cohomology of `M` vanishes below `n`.
* `ReducedPower.IsResolving.exists_sub_step_mem_cob`: the family is unique up to the evident
  changes.
* `ReducedPower.IsResolving.norm_mem_cob`: the norms `N (A m)` are coboundaries.
* `ReducedPower.IsResolving.twist`: the families for the generators `Tˢ`.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

variable {F : Type} [CommRing F] {M : CosimplicialModule F}

/-- **An action of the cyclic group** `ZMod p` on a cosimplicial module by natural maps. -/
structure CyclicAction (p : ℕ) (M : CosimplicialModule F) where
  /-- The action of an element. -/
  act : ZMod p → CosimplicialModule.Hom M M
  act_zero : ∀ {m : ℕ} (x : M.obj m), (act 0).app m x = x
  act_add : ∀ (a b : ZMod p) {m : ℕ} (x : M.obj m),
    (act (a + b)).app m x = (act a).app m ((act b).app m x)

namespace CyclicAction

variable {p : ℕ} [NeZero p] (R : CyclicAction p M)

/-- **The norm** `N = ∑ₐ Tᵃ`. -/
def norm : CosimplicialModule.Hom M M where
  app m := ∑ a, (R.act a).app m
  naturality f x := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun a _ => (R.act a).naturality f x

/-- **The difference** `T − 1`. -/
def diff : CosimplicialModule.Hom M M where
  app m := (R.act 1).app m - LinearMap.id
  naturality f x := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, (R.act 1).naturality]
    rfl

/-- **The maps of the standard resolution**: `N` for even and `T − 1` for odd indices. -/
def step (j : ℕ) : CosimplicialModule.Hom M M :=
  if Even j then R.norm else R.diff

variable {R}

theorem norm_apply {m : ℕ} (x : M.obj m) : R.norm.app m x = ∑ a, (R.act a).app m x :=
  LinearMap.sum_apply _ _ _

omit [NeZero p] in
theorem diff_apply {m : ℕ} (x : M.obj m) : R.diff.app m x = (R.act 1).app m x - x :=
  rfl

theorem step_of_even {j : ℕ} (h : Even j) : R.step j = R.norm :=
  ite_eq_left h

theorem step_of_odd {j : ℕ} (h : ¬ Even j) : R.step j = R.diff :=
  ite_eq_right h

theorem step_add_two (j : ℕ) : R.step (j + 1 + 1) = R.step j := by
  by_cases h : Even j
  · rw [step_of_even h, step_of_even (by rwa [Nat.even_add_one, Nat.even_add_one, not_not])]
  · rw [step_of_odd h, step_of_odd (by rwa [Nat.even_add_one, Nat.even_add_one, not_not])]

omit [NeZero p] in
theorem act_comm (a b : ZMod p) {m : ℕ} (x : M.obj m) :
    (R.act a).app m ((R.act b).app m x) = (R.act b).app m ((R.act a).app m x) := by
  rw [← R.act_add, ← R.act_add, add_comm]

theorem act_norm (a : ZMod p) {m : ℕ} (x : M.obj m) :
    (R.act a).app m (R.norm.app m x) = R.norm.app m x := by
  rw [norm_apply, map_sum]
  simp only [← R.act_add]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl

theorem norm_act (a : ZMod p) {m : ℕ} (x : M.obj m) :
    R.norm.app m ((R.act a).app m x) = R.norm.app m x := by
  rw [norm_apply, norm_apply]
  simp only [← R.act_add]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem step_step (j : ℕ) {m : ℕ} (x : M.obj m) :
    (R.step j).app m ((R.step (j + 1)).app m x) = 0 := by
  by_cases h : Even j
  · rw [step_of_even h, step_of_odd (by rw [Nat.even_add_one, not_not]; exact h), diff_apply,
      map_sub, norm_act, sub_self]
  · rw [step_of_odd h, step_of_even (by rw [Nat.even_add_one]; exact h), diff_apply, act_norm,
      sub_self]

theorem norm_norm (hp : (p : F) = 0) {m : ℕ} (x : M.obj m) :
    R.norm.app m (R.norm.app m x) = 0 := by
  rw [norm_apply]
  simp only [act_norm]
  rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul F, hp, zero_smul]

variable (R)

/-- **Resolving families**: `d (A m) = N (A (m + 1))` or `(T − 1) (A (m + 1))`, according to the
parity of `m`. -/
def IsResolving (A : ∀ m, M.obj m) : Prop :=
  ∀ m, M.d m (A m) = (R.step m).app (m + 1) (A (m + 1))

variable {R}

/-- **Existence of resolving families.** -/
theorem exists_resolving {n : ℕ} (hn : Even n) (hM : ∀ m < n, M.ExactAt m) {e : M.obj n}
    (he : M.d n e = 0) (hT : (R.act 1).app n e - e ∈ M.cob n) :
    ∃ A : ∀ m, M.obj m, A n = e ∧ (∀ m, n < m → A m = 0) ∧ R.IsResolving A := by
  have key : ∀ j ≤ n, ∃ A : ∀ m, M.obj m, A n = e ∧ (∀ m, n < m → A m = 0) ∧
      ∀ m, n - j ≤ m → M.d m (A m) = (R.step m).app (m + 1) (A (m + 1)) := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨fun m => if h : m = n then h ▸ e else 0, ?_, ?_, ?_⟩
      · dsimp only
        rw [dite_eq_left rfl]
      · intro m hm
        dsimp only
        rw [dite_eq_right (by omega)]
      · intro m hm
        dsimp only
        rw [dite_eq_right (show ¬ m + 1 = n by omega), map_zero]
        by_cases h : m = n
        · subst h
          rw [dite_eq_left rfl]
          exact he
        · rw [dite_eq_right h, map_zero]
    | succ j ih =>
      intro hj
      obtain ⟨A, h₁, h₂, h₃⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, n - j = i + 1 := ⟨n - j - 1, by omega⟩
      have hc : (R.step i).app (i + 1) (A (i + 1)) ∈ M.cob (i + 1) := by
        by_cases h : i + 1 = n
        · subst h
          rw [h₁, step_of_odd (by rw [Nat.even_add_one] at hn; exact hn)]
          exact hT
        · refine hM (i + 1) (by omega) _ ?_
          rw [← (R.step i).app_d, h₃ (i + 1) (by omega), step_step]
      obtain ⟨y, hy⟩ := M.mem_cob_succ.1 hc
      refine ⟨Function.update A i y, ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [Function.update_of_ne (by omega), h₁]
      · rw [Function.update_of_ne (by omega), h₂ m hm]
      · rw [Function.update_of_ne (show m + 1 ≠ i by omega)]
        by_cases h : m = i
        · subst h
          rw [Function.update_self, hy]
        · rw [Function.update_of_ne h, h₃ m (by omega)]
  obtain ⟨A, h₁, h₂, h₃⟩ := key n le_rfl
  exact ⟨A, h₁, h₂, fun m => h₃ m (by omega)⟩

/-- **Uniqueness of resolving families**: if the term of degree `n` is a coboundary, all lower terms
are coboundaries up to the image of the resolution. -/
theorem IsResolving.exists_sub_step_mem_cob {n : ℕ} (hM : ∀ m < n, M.ExactAt m)
    {A : ∀ m, M.obj m} (hA : R.IsResolving A) (h : A n ∈ M.cob n) (m : ℕ) (hm : m ≤ n) :
    ∃ b, A m - (R.step m).app m b ∈ M.cob m := by
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨0, by rwa [map_zero, sub_zero]⟩
  | of_succ m hm ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := M.mem_cob_succ.1 hb
    refine ⟨c, hM m hm _ ?_⟩
    rw [map_sub, hA m, ← (R.step m).app_d, hc, map_sub, step_step, sub_zero, sub_self]

theorem act_sub_mem_cob {n : ℕ} {e : M.obj n} (hT : (R.act 1).app n e - e ∈ M.cob n)
    (a : ZMod p) : (R.act a).app n e - e ∈ M.cob n := by
  have key : ∀ i : ℕ, (R.act (i : ZMod p)).app n e - e ∈ M.cob n := by
    intro i
    induction i with
    | zero => rw [Nat.cast_zero, R.act_zero, sub_self]; exact Submodule.zero_mem _
    | succ i ih =>
      rw [Nat.cast_succ, R.act_add,
        show ((R.act i).app n ((R.act 1).app n e) - e) =
          (R.act i).app n ((R.act 1).app n e - e) + ((R.act i).app n e - e) by
            rw [map_sub]; abel]
      exact Submodule.add_mem _ ((R.act i).app_mem_cob hT) ih
  rw [← ZMod.natCast_zmod_val a]
  exact key _

/-- **The norms of the terms of a resolving family** are coboundaries. -/
theorem IsResolving.norm_mem_cob (hp : (p : F) = 0) {n : ℕ} (hn : Even n)
    (hM : ∀ m < n, M.ExactAt m) {A : ∀ m, M.obj m} (hA : R.IsResolving A)
    (h₀ : ∀ m, n < m → A m = 0) (hT : (R.act 1).app n (A n) - A n ∈ M.cob n) (m : ℕ) :
    R.norm.app m (A m) ∈ M.cob m := by
  rcases lt_trichotomy m n with h | rfl | h
  · by_cases hm : Even m
    · refine hM m h _ ?_
      rw [← R.norm.app_d, hA m, step_of_even hm, norm_norm hp]
    · obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hm)
      rw [Nat.even_add_one, not_not] at hm
      rw [← step_of_even hm, ← hA m]
      exact M.d_mem_cob _
  · have e : R.norm.app m (A m) = ∑ a, ((R.act a).app m (A m) - A m) := by
      rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul F, hp,
        zero_smul, sub_zero, norm_apply]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => act_sub_mem_cob hT a
  · rw [h₀ m h, map_zero]
    exact Submodule.zero_mem _

/-- In degree `0` the terms of a resolving family are invariant. -/
theorem IsResolving.diff_zero {A : ∀ m, M.obj m} (hA : R.IsResolving A) (hM : M.ExactAt 0) :
    R.diff.app 0 (A 0) = 0 := by
  refine M.mem_cob_zero.1 (hM _ ?_)
  rw [← R.diff.app_d, hA 0, ← step_of_odd (R := R) (j := 1) (by decide)]
  have h := step_step (R := R) 1 (A 1)
  rwa [step_of_even (show Even (1 + 1) from ⟨1, rfl⟩),
    ← step_of_even (R := R) (show Even 0 from ⟨0, rfl⟩)] at h

/-! ### Other generators -/

/-- **The action precomposed with the multiplication by `s`.** -/
def twist (R : CyclicAction p M) (s : ZMod p) : CyclicAction p M where
  act a := R.act (s * a)
  act_zero x := by rw [mul_zero, R.act_zero]
  act_add a b m x := by rw [mul_add, R.act_add]

/-- The partial norm `1 + T + ⋯ + Tˢ⁻¹`. -/
def partialNorm (R : CyclicAction p M) (s : ℕ) : CosimplicialModule.Hom M M where
  app m := ∑ i ∈ range s, (R.act i).app m
  naturality f x := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun a _ => (R.act a).naturality f x

omit [NeZero p] in
theorem partialNorm_apply (s : ℕ) {m : ℕ} (x : M.obj m) :
    (R.partialNorm s).app m x = ∑ i ∈ range s, (R.act i).app m x :=
  LinearMap.sum_apply _ _ _

omit [NeZero p] in
theorem diff_partialNorm (s : ℕ) {m : ℕ} (x : M.obj m) :
    R.diff.app m ((R.partialNorm s).app m x) = (R.twist s).diff.app m x := by
  rw [diff_apply, diff_apply, partialNorm_apply, map_sum]
  simp only [← R.act_add]
  rw [← sum_sub_distrib, sum_congr rfl fun i _ => by
    rw [show (1 : ZMod p) + (i : ℕ) = ((i + 1 : ℕ) : ZMod p) by push_cast; ring],
    sum_range_sub fun i => (R.act (i : ℕ)).app m x, Nat.cast_zero, R.act_zero]
  change _ = (R.act (s * 1)).app m x - x
  rw [mul_one]

omit [NeZero p] in
theorem diff_comm (s : ℕ) {m : ℕ} (x : M.obj m) :
    R.diff.app m ((R.partialNorm s).app m x) = (R.partialNorm s).app m (R.diff.app m x) := by
  rw [diff_apply, partialNorm_apply, partialNorm_apply, map_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [diff_apply, map_sub, act_comm]

theorem norm_comm (s : ℕ) {m : ℕ} (x : M.obj m) :
    R.norm.app m ((R.partialNorm s).app m x) = (R.partialNorm s).app m (R.norm.app m x) := by
  rw [partialNorm_apply, partialNorm_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [norm_act, act_norm]

theorem norm_twist {s : ZMod p} (hs : IsUnit s) {m : ℕ} (x : M.obj m) :
    (R.twist s).norm.app m x = R.norm.app m x := by
  rw [norm_apply, norm_apply]
  exact Fintype.sum_equiv (Units.mulLeft hs.unit) _ _ fun _ => rfl

/-- Iterates of the partial norm. -/
def partialPow (R : CyclicAction p M) (s g : ℕ) {m : ℕ} (x : M.obj m) : M.obj m :=
  ((R.partialNorm s).app m)^[g] x

omit [NeZero p] in
theorem partialPow_succ (s g : ℕ) {m : ℕ} (x : M.obj m) :
    R.partialPow s (g + 1) x = (R.partialNorm s).app m (R.partialPow s g x) :=
  Function.iterate_succ_apply' _ _ _

omit [NeZero p] in
theorem partialPow_zero (s g : ℕ) {m : ℕ} : R.partialPow s g (0 : M.obj m) = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => rw [partialPow_succ, ih, map_zero]

omit [NeZero p] in
theorem d_partialPow (s g : ℕ) {m : ℕ} (x : M.obj m) :
    M.d m (R.partialPow s g x) = R.partialPow s g (M.d m x) := by
  induction g with
  | zero => rfl
  | succ g ih => rw [partialPow_succ, partialPow_succ, ← ih, (R.partialNorm s).app_d]

theorem norm_partialPow (s g : ℕ) {m : ℕ} (x : M.obj m) :
    R.norm.app m (R.partialPow s g x) = R.partialPow s g (R.norm.app m x) := by
  induction g with
  | zero => rfl
  | succ g ih => rw [partialPow_succ, partialPow_succ, ← ih, norm_comm]

omit [NeZero p] in
theorem diff_partialPow (s g : ℕ) {m : ℕ} (x : M.obj m) :
    R.diff.app m (R.partialPow s g x) = R.partialPow s g (R.diff.app m x) := by
  induction g with
  | zero => rfl
  | succ g ih => rw [partialPow_succ, partialPow_succ, ← ih, diff_comm]

/-- **Resolving families for another generator.** -/
theorem IsResolving.twist {n : ℕ} (hn : Even n) {A : ∀ m, M.obj m} (hA : R.IsResolving A)
    (h₀ : ∀ m, n < m → A m = 0) {s : ℕ} (hs : IsUnit (s : ZMod p)) :
    (R.twist s).IsResolving fun m => R.partialPow s ((n + 1 - m) / 2) (A m) := by
  intro m
  dsimp only
  rw [d_partialPow, hA m]
  rcases lt_or_ge n (m + 1) with h | h
  · rw [h₀ (m + 1) h, map_zero, partialPow_zero, partialPow_zero, map_zero]
  by_cases hm : Even m
  · rw [step_of_even hm, step_of_even hm, norm_twist hs, norm_partialPow]
    congr 1
    obtain ⟨a, rfl⟩ := hn
    obtain ⟨b, rfl⟩ := hm
    omega
  · rw [step_of_odd hm, step_of_odd hm, ← diff_partialNorm, ← partialPow_succ, diff_partialPow]
    congr 1
    obtain ⟨a, rfl⟩ := hn
    obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.1 hm
    omega

end CyclicAction

end TopComb.ReducedPower
