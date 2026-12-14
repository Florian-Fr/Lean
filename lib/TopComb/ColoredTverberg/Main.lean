module

public import TopComb.ColoredTverberg.Core
public import TopComb.ColoredTverberg.Reduction
public import TopComb.Tverberg.Constraints.BMZ

@[expose] public section

/-!
# The optimal colored Tverberg theorem

For a prime `r`, a coloring with at most `r-1` vertices in each class has a rainbow Tverberg
`r`-partition whenever the simplex dimension is at least `(r-1)(d+1)`. The map needs to be
continuous only on the rainbow complex. The reduction covers every target dimension,
including `d=0`, and any color type with decidable equality.

The compatibility theorem `exists_colored_tverberg_partition` proves the existing finite-color,
whole-simplex interface used by *Tverberg plus constraints*. The stronger statement is
`optimal_colored_tverberg`.
-/

noncomputable section

open Finset

namespace TopComb

/-- **The optimal colored Tverberg theorem** [BMZ, Theorem 2.1]. The target dimension may be
zero, and continuity is required only on the rainbow complex. -/
theorem optimal_colored_tverberg {r d N : ℕ} (hr : r.Prime)
    (hN : (r - 1) * (d + 1) ≤ N) {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι) (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  optimal_colored_tverberg_of_core hr.two_le (fun _ hD => bmz_core hr hD) hN col hcol f hf

/-- The whole-simplex form of BMZ, also Theorem 9.1 of *Tverberg plus constraints*. -/
theorem optimal_colored_tverberg_simplex {r d N : ℕ} (hr : r.Prime)
    (hN : (r - 1) * (d + 1) ≤ N) {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι) (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, (σ i).Nonempty ∧ Set.InjOn col (σ i : Set (Fin (N + 1)))) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  exact optimal_colored_tverberg hr hN col hcol f
    (hf.mono (fun _ hx => ⟨hx.1, hx.2.1⟩))

/-- The previously conditional BMZ interface is proved for every prime multiplicity. -/
theorem exists_colored_tverberg_partition {r : ℕ} (hr : r.Prime) (d : ℕ) : BMZStatement r d := by
  intro N c hN col hcol f hf
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := optimal_colored_tverberg_simplex hr hN col hcol f hf
  exact ⟨σ, ⟨fun i => (hσ i).1, hdisj, hmeet⟩, fun i => (hσ i).2⟩

@[deprecated (since := "2026-12-13")] alias bmzInput := exists_colored_tverberg_partition

end TopComb
