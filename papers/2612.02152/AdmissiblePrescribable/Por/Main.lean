module

public import AdmissiblePrescribable.Por.Universal
public import AdmissiblePrescribable.Por.Tverberg
public import AdmissiblePrescribable.Por.Generic
public import AdmissiblePrescribable.Results.Affine

@[expose] public section

/-!
# Pór's theorem: colourful partitions occur in generic sequences

The occurrence half of [Pór, Thm 1.6], the part of [paper, Thm 9.1] that the paper uses:

* `occurs_of_generic`: for `r ≥ 2`, a colourful colouring occurs in every sequence of `M` points of
  `ℝ^d` in general position (all `p × p` minors of the lifted points `(1, xᵢ)` are nonzero,
  `p ≤ d + 1`), for some `M`. Proof: universality (`universal`) gives a subsequence and an injective
  linear map `T` making the lifted points `q`-ordered; for `q`-ordered points the colouring is a
  Tverberg partition (`tverberg_of_ordQ`); `T` is injective, so the Tverberg relations pull back.
* `porInput`: `PorInput r d` holds for all `r` and `d`, by density of general position
  (`dense_generic`).
* `theorem_9_2'`, `theorem_9_2_admissible'`, `theorem_1_8'`: the paper's Theorems 9.2 and 1.8
  (the affine AP-conjecture) without hypotheses.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

theorem lift_eq_zero {M d : ℕ} (x : Fin M → Fin d → ℝ) (i : Fin M) {t : ℕ} (ht : d < t) :
    lift x i t = 0 := by
  simp [lift, show t ≠ 0 by omega, show ¬ t - 1 < d by omega]

/-- **Pór's theorem, occurrence direction**: a colourful colouring occurs in every long enough
sequence in general position. -/
theorem occurs_of_generic {r d : ℕ} (hr : 2 ≤ r) {c : Fin ((r - 1) * (d + 1) + 1) → Fin r}
    (hc : Colorful r d c) :
    ∃ M, ∀ x : Fin M → Fin d → ℝ, (∀ p ≤ d + 1, GP p (lift x)) → Occurs c x := by
  set q : ℝ := ((r * (d + 1)).factorial : ℝ) + 100 with hq
  obtain ⟨M, hM⟩ := universal (D := d + 1) (by omega) (q := q)
    (by rw [hq]; have := (r * (d + 1)).factorial_pos; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      ((r * (d + 1)).factorial : ℝ))]) ((r - 1) * (d + 1) + 1)
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨e, T, hTinj, hTid, hord⟩ :=
    hM (lift x) (fun i => by rw [lift_zero]; exact one_pos) (fun p _ hp => hx p hp)
  obtain ⟨y, hy, hsum⟩ := tverberg_of_ordQ hr (by rw [hq]; linarith) hord hc
  -- the weighted sums of the lifted points of each colour class
  obtain ⟨W, hW⟩ : ∃ W : Fin r → ℕ → ℝ,
      W = fun m => ∑ i ∈ univ.filter (c · = m), y i • lift x (e i) := ⟨_, rfl⟩
  have hWt : ∀ m t, W m t = ∑ i ∈ univ.filter (c · = m), y i * lift x (e i) t := fun m t => by
    subst hW
    simp [Finset.sum_apply]
  have hWeq : ∀ m m', W m = W m' := by
    intro m m'
    apply hTinj
    funext t
    by_cases ht : t ≤ d
    · subst hW
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_filter, Finset.sum_filter]
      have := hsum m m' t ht
      rw [Finset.sum_filter, Finset.sum_filter] at this
      exact this
    · rw [hTid _ _ (by omega), hTid _ _ (by omega), hWt, hWt]
      simp [lift_eq_zero x _ (show d < t by omega)]
  -- each colour class carries positive total weight
  have hS : ∀ m, 0 < W m 0 := by
    intro m
    rw [hWt]
    obtain ⟨j, hj⟩ := (hc ⟨0, by omega⟩).2 m
    refine Finset.sum_pos (fun i _ => by rw [lift_zero, mul_one]; exact hy i) ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj⟩⟩
  set m₀ : Fin r := ⟨0, by omega⟩
  refine ⟨e, fun s => W m₀ (s + 1) / W m₀ 0, fun m => ?_⟩
  rw [mem_convexHull_image_iff]
  refine ⟨fun k => if c k = m then y k / W m 0 else 0, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (div_pos (hy k) (hS m)).le
    · exact le_rfl
  · have hk' : c k ≠ m := hk
    simp [hk']
  · rw [← Finset.sum_filter, ← Finset.sum_div, div_eq_one_iff_eq (hS m).ne', hWt]
    simp [lift_zero]
  · funext s
    rw [hWeq m₀ m]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [eq_div_iff (hS m).ne', Finset.sum_mul, hWt m ((s : ℕ) + 1), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = m
    · simp only [h, ↓reduceIte, lift_succ]
      field_simp [(hS m).ne']
    · simp [h]

/-- **Pór's theorem** as used by the paper ([Pór, Thm 1.6], [paper, Thm 9.1]): proved. -/
theorem porInput (r d : ℕ) : PorInput r d := by
  rcases Nat.lt_or_ge r 2 with h | h
  · interval_cases r
    · intro c _
      exact (c ⟨0, by omega⟩).elim0
    · exact porInput_one d
  · intro c hc
    obtain ⟨M, hM⟩ := occurs_of_generic h hc
    exact ⟨M, (dense_generic M d).mono fun x hx => hM x hx⟩

/-- **Theorem 9.2**, unconditionally.

Superseded by `Final.theorem_9_2` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2' {r d : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ M : ℕ, ∀ p : Fin M → Fin d → ℝ, ∃ X : Fin r → Finset (Fin M),
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = dd i + 1) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin M)))).Nonempty :=
  theorem_9_2 hr (porInput r d) hdd hsum

/-- **Theorem 9.2** for admissible tuples, unconditionally.

Superseded by `Final.theorem_9_2_admissible` (`Results/Final.lean`), the final form. -/
theorem theorem_9_2_admissible' {r d : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) : AffPrescribable r d dd :=
  theorem_9_2_admissible hr (porInput r d) hadm

/-- **Theorem 1.8**: the affine AP-conjecture holds.

Superseded by `Final.theorem_1_8` (`Results/Final.lean`), the final form. -/
theorem theorem_1_8' : AffAPConjecture :=
  theorem_1_8 porInput

end AdmissiblePrescribable
