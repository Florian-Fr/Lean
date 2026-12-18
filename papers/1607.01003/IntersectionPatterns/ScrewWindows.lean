module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Weights on windows of consecutive integers

This file is the combinatorial core of the homeomorphism `K ≅ B^{t-2} × S¹` in Example 4.9 of
arXiv:1607.01003. A weight `X : ℤ → ℝ` is *window-supported* at `A` if it is nonnegative and
vanishes outside the window `[A, A + M]` of `M + 1` consecutive integers. Its *class sums*
`clsSum M X A i` add the weights in each residue class `i` modulo `M`, and its *mean* is
`∑ X j * j`.

* `IntersectionPatterns.Screw.eq_of_winSupp`: a window-supported weight is determined by its class
  sums and its mean.
* `IntersectionPatterns.Screw.exists_winSupp`: every nonnegative family of class sums with total
  `1` and every mean occur.

Geometrically, placing the vertex `j` at height `j` over the vertex `j mod M` of a simplex with `M`
vertices, the simplices of `M + 1` consecutive vertices tile the prism `ℝ × Δ^{M-1}`; the two
results say that the map to the prism is bijective.
-/

@[expose] public section

noncomputable section

open Finset

namespace IntersectionPatterns

namespace Screw

variable {M : ℕ}

/-- `X` is nonnegative and vanishes outside the window `[A, A + M]`. -/
def WinSupp (M : ℕ) (X : ℤ → ℝ) (A : ℤ) : Prop :=
  (∀ j, 0 ≤ X j) ∧ ∀ j, X j ≠ 0 → A ≤ j ∧ j ≤ A + M

/-- The sum `∑ X j • f j` over the window `[A, A + M]`. -/
def wsum {V : Type*} [AddCommMonoid V] [Module ℝ V] (M : ℕ) (X : ℤ → ℝ) (A : ℤ) (f : ℤ → V) :
    V :=
  ∑ j ∈ Icc A (A + M), X j • f j

/-- The mean `∑ X j * j` of a weight on the window `[A, A + M]`. -/
def mean (M : ℕ) (X : ℤ → ℝ) (A : ℤ) : ℝ := wsum M X A fun j => (j : ℝ)

/-- The class sums of a weight on the window `[A, A + M]`: the total weight of each residue class
modulo `M`. -/
def clsSum (M : ℕ) (X : ℤ → ℝ) (A : ℤ) (i : ZMod M) : ℝ :=
  wsum M X A fun j => if (j : ZMod M) = i then 1 else 0

/-- The mean of the weight `c (j mod M)` on the `M` integers `A, …, A + M - 1`. -/
def T (M : ℕ) (c : ZMod M → ℝ) (A : ℤ) : ℝ := ∑ j ∈ Ico A (A + M), c j * j

theorem wsum_add {V : Type*} [AddCommMonoid V] [Module ℝ V] (X Y : ℤ → ℝ) (A : ℤ)
    (f : ℤ → V) : wsum M (X + Y) A f = wsum M X A f + wsum M Y A f := by
  simp [wsum, add_smul, sum_add_distrib]

theorem wsum_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (X Y : ℤ → ℝ) (A : ℤ)
    (f : ℤ → V) : wsum M (X - Y) A f = wsum M X A f - wsum M Y A f := by
  simp [wsum, sub_smul, sum_sub_distrib]

/-- The window sum only depends on the support: two windows containing the support give the same
sum. -/
theorem wsum_congr_window {V : Type*} [AddCommMonoid V] [Module ℝ V] {X : ℤ → ℝ} {A A' : ℤ}
    (h : ∀ j, X j ≠ 0 → A ≤ j ∧ j ≤ A + M) (h' : ∀ j, X j ≠ 0 → A' ≤ j ∧ j ≤ A' + M)
    (f : ℤ → V) : wsum M X A f = wsum M X A' f := by
  have key : ∀ B, (∀ j, X j ≠ 0 → B ≤ j ∧ j ≤ B + M) →
      wsum M X B f = ∑ j ∈ Icc B (B + M) ∩ Icc A (A + M) ∩ Icc A' (A' + M), X j • f j := by
    intro B hB
    unfold wsum
    refine (sum_subset (fun j hj => by
      simp only [mem_inter] at hj
      exact hj.1.1) ?_).symm
    intro j hj hj'
    by_cases hx : X j = 0
    · simp [hx]
    · exfalso
      apply hj'
      have h1 := h j hx
      have h2 := h' j hx
      simp only [mem_inter, mem_Icc]
      exact ⟨⟨mem_Icc.mp hj, h1⟩, h2⟩
  rw [key A h, key A' h']
  congr 1
  ext j
  simp only [mem_inter, mem_Icc]
  tauto

variable [NeZero M]

omit [NeZero M] in
theorem intCast_eq_intCast_iff {j j' : ℤ} :
    ((j : ZMod M) = (j' : ZMod M)) ↔ (M : ℤ) ∣ j' - j :=
  ZMod.intCast_eq_intCast_iff_dvd_sub j j' M

/-- Two integers in a window of length `M` with the same residue are equal. -/
theorem eq_of_intCast_eq {j j' : ℤ} (h : (j : ZMod M) = (j' : ZMod M))
    (hlt : j' - j < M) (hgt : j - j' < M) : j = j' := by
  obtain ⟨k, hk⟩ := intCast_eq_intCast_iff.mp h
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · nlinarith
  · linarith
  · nlinarith

/-- A window of `M` consecutive integers meets every residue class exactly once. -/
theorem sum_Ico_intCast {V : Type*} [AddCommMonoid V] (B : ℤ) (g : ZMod M → V) :
    ∑ j ∈ Ico B (B + M), g (j : ZMod M) = ∑ i, g i := by
  refine sum_nbij (fun j : ℤ => (j : ZMod M)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro j hj j' hj' h
    simp only [coe_Ico, Set.mem_Ico] at hj hj'
    exact eq_of_intCast_eq h (by omega) (by omega)
  · intro i _
    refine ⟨B + ((i - B : ZMod M).val : ℤ), ?_, ?_⟩
    · have := ZMod.val_lt (i - B : ZMod M)
      simp only [coe_Ico, Set.mem_Ico]
      omega
    · simp

omit [NeZero M] in
theorem intCast_add_M (j : ℤ) : (((j + M : ℤ)) : ZMod M) = (j : ZMod M) := by
  simp

omit [NeZero M] in
theorem intCast_sub_M (j : ℤ) : (((j - M : ℤ)) : ZMod M) = (j : ZMod M) := by
  simp

omit [NeZero M] in
theorem clsSum_nonneg {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp M X A) (i : ZMod M) :
    0 ≤ clsSum M X A i := by
  unfold clsSum wsum
  refine sum_nonneg fun j _ => ?_
  show 0 ≤ X j * (if (j : ZMod M) = i then 1 else 0)
  split_ifs <;> simp [hX.1 j]

/-- The class sum of a class with a single member `j₀` in the window. -/
theorem clsSum_eq_single {X : ℤ → ℝ} {A j₀ : ℤ} (h0 : A < j₀) (h1 : j₀ < A + M) :
    clsSum M X A (j₀ : ZMod M) = X j₀ := by
  unfold clsSum wsum
  rw [sum_eq_single j₀]
  · simp
  · intro j hj hne
    have hj := mem_Icc.mp hj
    have : (j : ZMod M) ≠ (j₀ : ZMod M) := fun h =>
      hne (eq_of_intCast_eq h (by omega) (by omega))
    simp [this]
  · intro h
    exact absurd (mem_Icc.mpr ⟨by omega, by omega⟩) h

/-- The class sum of the class of the window's ends. -/
theorem clsSum_ends {X : ℤ → ℝ} {A : ℤ} :
    clsSum M X A (A : ZMod M) = X A + X (A + M) := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  unfold clsSum wsum
  rw [sum_eq_add A (A + M) (by omega)]
  · simp
  · intro j hj hne
    have hj := mem_Icc.mp hj
    have : (j : ZMod M) ≠ (A : ZMod M) := by
      intro h
      obtain ⟨k, hk⟩ := intCast_eq_intCast_iff.mp h
      have : k = 0 ∨ k = -1 := by
        rcases lt_trichotomy k 0 with hk0 | rfl | hk0
        · right
          by_contra hne'
          have : k ≤ -2 := by omega
          nlinarith
        · left; rfl
        · exfalso
          nlinarith
      rcases this with rfl | rfl
      · exact hne.1 (by linarith)
      · exact hne.2 (by linarith)
    simp [this]
  · intro h
    exact absurd (mem_Icc.mpr ⟨le_rfl, by omega⟩) h
  · intro h
    exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) h

/-- The explicit form of a window-supported weight: it is `c j` inside the window and splits `c A`
between the two ends. -/
theorem winSupp_apply {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp M X A) (j : ℤ) :
    X j = if j = A then clsSum M X A (A : ZMod M) - X (A + M)
      else if A < j ∧ j < A + M then clsSum M X A (j : ZMod M)
      else if j = A + M then X (A + M) else 0 := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  split_ifs with h1 h2 h3
  · subst h1
    rw [clsSum_ends]
    ring
  · rw [clsSum_eq_single h2.1 h2.2]
  · rw [h3]
  · by_contra hne
    have := hX.2 j hne
    omega

theorem T_succ (c : ZMod M → ℝ) (A : ℤ) : T M c (A + 1) = T M c A + M * c (A : ZMod M) := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  unfold T
  have e1 : Ico A (A + M) = cons A (Ioo A (A + M)) (by simp) := by
    ext j; simp only [mem_Ico, mem_cons, mem_Ioo]; omega
  have e2 : Ico (A + 1) (A + 1 + M) = cons (A + M) (Ioo A (A + M)) (by simp) := by
    ext j; simp only [mem_Ico, mem_cons, mem_Ioo]; omega
  rw [e1, e2, sum_cons, sum_cons, intCast_add_M]
  push_cast
  ring

theorem T_add (c : ZMod M → ℝ) (A : ℤ) {B : ℤ} (hAB : A ≤ B) :
    T M c B = T M c A + M * ∑ j ∈ Ico A B, c (j : ZMod M) := by
  induction B, hAB using Int.leInduction with
  | base => simp
  | succ B hAB ih =>
    have e : Ico A (B + 1) = insert B (Ico A B) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [T_succ, ih, e, sum_insert (by simp)]
    ring

theorem T_mono (c : ZMod M → ℝ) (hc : ∀ i, 0 ≤ c i) {A B : ℤ} (hAB : A ≤ B) :
    T M c A ≤ T M c B := by
  rw [T_add c A hAB]
  have := sum_nonneg fun j (_ : j ∈ Ico A B) => hc (j : ZMod M)
  have : (0 : ℝ) ≤ M := by positivity
  nlinarith

theorem T_add_M (c : ZMod M → ℝ) (A : ℤ) : T M c (A + M) = T M c A + M * ∑ i, c i := by
  rw [T_add c A (by omega), sum_Ico_intCast]

theorem T_add_mul (c : ZMod M → ℝ) (hc : ∑ i, c i = 1) (A : ℤ) (k : ℕ) :
    T M c (A + M * k) = T M c A + M * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : A + (M : ℤ) * ((k + 1 : ℕ) : ℤ) = (A + M * k) + M := by push_cast; ring
    rw [this, T_add_M, ih, hc]
    push_cast
    ring

/-- The mean of a window-supported weight. -/
theorem mean_eq (X : ℤ → ℝ) (A : ℤ) :
    mean M X A = T M (clsSum M X A) A + M * X (A + M) := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  unfold mean wsum T
  have e1 : Ico A (A + M) = cons A (Ioo A (A + M)) (by simp) := by
    ext j; simp only [mem_Ico, mem_cons, mem_Ioo]; omega
  have e2 : Icc A (A + M) = cons (A + M) (cons A (Ioo A (A + M)) (by simp))
      (by simp only [mem_cons, mem_Ioo]; omega) := by
    ext j; simp only [mem_Icc, mem_cons, mem_Ioo]; omega
  rw [e1, e2, sum_cons, sum_cons, sum_cons, clsSum_ends]
  have : ∀ j ∈ Ioo A (A + M), X j • (j : ℝ) = clsSum M X A (j : ZMod M) * j := by
    intro j hj
    rw [clsSum_eq_single (mem_Ioo.mp hj).1 (mem_Ioo.mp hj).2, smul_eq_mul]
  rw [sum_congr rfl this, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **Uniqueness.** A window-supported weight is determined by its class sums and its mean. -/
theorem eq_of_winSupp {X X' : ℤ → ℝ} {A A' : ℤ} (hX : WinSupp M X A) (hX' : WinSupp M X' A')
    (hc : clsSum M X A = clsSum M X' A') (hm : mean M X A = mean M X' A') : X = X' := by
  wlog hAA' : A ≤ A' generalizing X X' A A'
  · exact (this hX' hX hc.symm hm.symm (le_of_not_ge hAA')).symm
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set c := clsSum M X A with hcdef
  have hc0 : ∀ i, 0 ≤ c i := clsSum_nonneg hX
  rw [mean_eq X A, mean_eq X' A', ← hc] at hm
  have hu := hX.1 (A + M)
  have hu' := hX'.1 (A' + M)
  have huc : X (A + M) ≤ c A := by
    have := hX.1 A
    rw [hcdef, clsSum_ends]
    linarith
  have hu'c : X' (A' + M) ≤ c A' := by
    have := hX'.1 A'
    rw [hc, clsSum_ends]
    linarith
  rcases hAA'.lt_or_eq with hlt | rfl
  · -- the two windows differ: the weights fill the overlap
    have hstep := T_succ c A
    have hmono := T_mono c hc0 (show A + 1 ≤ A' by omega)
    have hu1 : X (A + M) = c A := by nlinarith
    have hu2 : X' (A' + M) = 0 := by nlinarith
    have hTeq : T M c (A + 1) = T M c A' := by nlinarith
    have hzero : ∀ j ∈ Ico (A + 1) A', c (j : ZMod M) = 0 := by
      have h := T_add c (A + 1) (show A + 1 ≤ A' by omega)
      rw [← hTeq] at h
      have hs : ∑ j ∈ Ico (A + 1) A', c (j : ZMod M) = 0 := by
        have : (M : ℝ) * ∑ j ∈ Ico (A + 1) A', c (j : ZMod M) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hMr.ne'
      exact (sum_eq_zero_iff_of_nonneg fun j _ => hc0 _).mp hs
    funext j
    rw [winSupp_apply hX j, winSupp_apply hX' j, ← hc, ← hcdef, hu1, hu2]
    by_cases hj1 : j = A
    · subst hj1
      rw [ite_eq_left rfl, sub_self, ite_eq_right (by omega), ite_eq_right (by omega)]
      split_ifs <;> rfl
    rw [ite_eq_right hj1]
    by_cases hj2 : A < j ∧ j < A + M
    · rw [ite_eq_left hj2]
      by_cases hj3 : j < A'
      · rw [hzero j (mem_Ico.mpr ⟨by omega, hj3⟩), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      · by_cases hj4 : j = A'
        · rw [ite_eq_left hj4, sub_zero, hj4]
        · rw [ite_eq_right hj4, ite_eq_left ⟨by omega, by omega⟩]
    rw [ite_eq_right hj2]
    by_cases hj3 : j = A + M
    · rw [ite_eq_left hj3]
      have hcA : c (A : ZMod M) = c (j : ZMod M) := by rw [hj3, intCast_add_M]
      by_cases hj4 : j = A'
      · rw [ite_eq_left hj4, sub_zero, hcA, hj4]
      · by_cases hj5 : A' < j ∧ j < A' + M
        · rw [ite_eq_right hj4, ite_eq_left hj5, hcA]
        · rw [ite_eq_right hj4, ite_eq_right hj5, ite_eq_right (by omega), hcA]
          exact hzero j (mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_right hj3]
    by_cases hj4 : j = A'
    · rw [ite_eq_left hj4, sub_zero]
      have : j < A + M ∨ A + M < j := by omega
      rcases this with h | h
      · omega
      · have := hzero (A' - M) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [intCast_sub_M] at this
        rw [this]
    rw [ite_eq_right hj4]
    by_cases hj5 : A' < j ∧ j < A' + M
    · rw [ite_eq_left hj5]
      have := hzero (j - M) (mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [intCast_sub_M] at this
      rw [this]
    rw [ite_eq_right hj5]
    split_ifs <;> rfl
  · -- the same window
    have hu1 : X (A + M) = X' (A + M) := by
      have := hm
      have h2 : (M : ℝ) * X (A + M) = M * X' (A + M) := by linarith
      exact mul_left_cancel₀ hMr.ne' h2
    funext j
    rw [winSupp_apply hX j, winSupp_apply hX' j, ← hc, hu1]

/-- **Existence.** Every nonnegative family of class sums with total `1` and every mean are those
of a window-supported weight. -/
theorem exists_winSupp (c : ZMod M → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) (s : ℝ) :
    ∃ A X, WinSupp M X A ∧ clsSum M X A = c ∧ mean M X A = s := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- the largest `A` with `T A ≤ s`
  obtain ⟨A, hA, hAmax⟩ : ∃ A, T M c A ≤ s ∧ ∀ z, T M c z ≤ s → z ≤ A := by
    apply Int.exists_greatest_of_bdd
    · obtain ⟨k, hk⟩ := exists_nat_gt ((s - T M c 0) / M)
      refine ⟨M * k, fun z hz => ?_⟩
      by_contra hlt
      have h1 := T_mono c hc0 (le_of_lt (not_le.mp hlt))
      have h2 := T_add_mul c hc1 0 k
      rw [zero_add] at h2
      rw [div_lt_iff₀ hMr] at hk
      nlinarith
    · obtain ⟨k, hk⟩ := exists_nat_gt ((T M c 0 - s) / M)
      refine ⟨-(M * k), ?_⟩
      have h2 := T_add_mul c hc1 (-(M * k)) k
      rw [neg_add_cancel] at h2
      rw [div_lt_iff₀ hMr] at hk
      nlinarith
  have hA1 : s < T M c (A + 1) := by
    by_contra h
    have := hAmax (A + 1) (not_lt.mp h)
    omega
  rw [T_succ] at hA1
  set u := (s - T M c A) / M with hudef
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hMr.le
  have huc : u ≤ c A := by
    rw [hudef, div_le_iff₀ hMr]
    linarith
  -- one full period of `c`, with mass `u` moved from `A` to `A + M`
  let Y : ℤ → ℝ := fun j => if A ≤ j ∧ j < A + M then c j else 0
  let Z : ℤ → ℝ := fun j => if j = A + M then u else 0
  let Z' : ℤ → ℝ := fun j => if j = A then u else 0
  refine ⟨A, Y + Z - Z', ⟨fun j => ?_, fun j hj => ?_⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply, Y, Z, Z']
    by_cases h : j = A
    · subst h
      rw [ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_right (by omega), ite_eq_left rfl]
      linarith
    · rw [ite_eq_right h, sub_zero]
      have := hc0 (j : ZMod M)
      split_ifs <;> linarith
  · simp only [Pi.add_apply, Pi.sub_apply, Y, Z, Z'] at hj
    by_contra hout
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hj
    simp at hj
  · have hY : clsSum M Y A = c := by
      funext i
      unfold clsSum wsum
      have e : Icc A (A + M) = cons (A + M) (Ico A (A + M)) (by simp) := by
        ext j; simp only [mem_Icc, mem_cons, mem_Ico]; omega
      rw [e, sum_cons]
      simp only [Y]
      rw [ite_eq_right (by omega), zero_smul, zero_add]
      rw [sum_congr rfl fun j hj => by rw [ite_eq_left (mem_Ico.mp hj)]]
      have := sum_Ico_intCast A (fun k : ZMod M => c k • (if k = i then (1 : ℝ) else 0))
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
        at this ⊢
      exact this
    have hZ : clsSum M Z A = clsSum M Z' A := by
      funext i
      unfold clsSum wsum
      simp only [Z, Z', ite_smul, zero_smul]
      rw [sum_ite_eq', sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨by omega, le_rfl⟩),
        ite_eq_left (mem_Icc.mpr ⟨le_rfl, by omega⟩), intCast_add_M]
    funext i
    unfold clsSum at hY hZ ⊢
    rw [wsum_sub, wsum_add]
    have := congrFun hZ i
    rw [this, add_sub_cancel_right]
    exact congrFun hY i
  · unfold mean
    rw [wsum_sub, wsum_add]
    have hY : wsum M Y A (fun j => (j : ℝ)) = T M c A := by
      unfold wsum T
      have e : Icc A (A + M) = cons (A + M) (Ico A (A + M)) (by simp) := by
        ext j; simp only [mem_Icc, mem_cons, mem_Ico]; omega
      rw [e, sum_cons]
      simp only [Y]
      rw [ite_eq_right (by omega), zero_smul, zero_add]
      exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_Ico.mp hj), smul_eq_mul]
    have hZ : wsum M Z A (fun j => (j : ℝ)) = u * (A + M) := by
      unfold wsum
      simp only [Z, ite_smul, zero_smul]
      rw [sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨by omega, le_rfl⟩), smul_eq_mul]
      push_cast
      ring
    have hZ' : wsum M Z' A (fun j => (j : ℝ)) = u * A := by
      unfold wsum
      simp only [Z', ite_smul, zero_smul]
      rw [sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨le_rfl, by omega⟩), smul_eq_mul]
    rw [hY, hZ, hZ', hudef]
    field_simp
    ring

/-! ### Translating a weight -/

omit [NeZero M] in
/-- Translating a weight by `c` translates its window and the argument of the summed function. -/
theorem wsum_shift {V : Type*} [AddCommMonoid V] [Module ℝ V] (X : ℤ → ℝ) (A c : ℤ)
    (f : ℤ → V) : wsum M (fun j => X (j - c)) (A + c) f = wsum M X A fun j => f (j + c) := by
  unfold wsum
  rw [show A + c + (M : ℤ) = A + M + c by ring, ← Finset.map_add_right_Icc, sum_map]
  simp

omit [NeZero M] in
theorem winSupp_shift {X : ℤ → ℝ} {A : ℤ} (hX : WinSupp M X A) (c : ℤ) :
    WinSupp M (fun j => X (j - c)) (A + c) :=
  ⟨fun j => hX.1 _, fun j hj => by have := hX.2 _ hj; omega⟩

omit [NeZero M] in
theorem mean_shift (X : ℤ → ℝ) (A c : ℤ) :
    mean M (fun j => X (j - c)) (A + c) = mean M X A + c * wsum M X A (fun _ => (1 : ℝ)) := by
  unfold mean
  rw [wsum_shift]
  unfold wsum
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]
  push_cast
  ring

omit [NeZero M] in
theorem clsSum_shift (X : ℤ → ℝ) (A c : ℤ) (i : ZMod M) :
    clsSum M (fun j => X (j - c)) (A + c) i = clsSum M X A (i - c) := by
  unfold clsSum
  rw [wsum_shift]
  congr 1
  funext j
  push_cast
  congr 1
  exact propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩

/-- The total weight equals the sum of the class sums. -/
theorem sum_clsSum (X : ℤ → ℝ) (A : ℤ) :
    ∑ i, clsSum M X A i = wsum M X A (fun _ => (1 : ℝ)) := by
  unfold clsSum wsum
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [smul_eq_mul]

/-- A window sum of a function of the residue modulo `M` is a combination with the class sums. -/
theorem wsum_eq_sum_clsSum {V : Type*} [AddCommGroup V] [Module ℝ V] (X : ℤ → ℝ)
    (A : ℤ) (g : ZMod M → V) :
    wsum M X A (fun j => g (j : ZMod M)) = ∑ i, clsSum M X A i • g i := by
  unfold clsSum wsum
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [ite_smul]

end Screw

end IntersectionPatterns
