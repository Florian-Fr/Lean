module

public import GHRTopology.Bounds

@[expose] public section

/-!
# Section 4: `Δ(2, 2) = 3` and `Δ(1, 3) = 3`

Section 4 of arXiv:1502.02975. The paper proves `Δ(2, 2) ≤ 3` by a `ℤ/4`-degree argument on a circle
of common bisectors (Lemmas 4.2 and 4.3). Here `Δ(2, 2) = 3` is the library's
`massDelta_two_pow 1`, which rests on the `D₄` theorem of the library (`TopComb.Dihedral`), a
different argument.

* `theorem_4_1`: Hadwiger's theorem for two compact sets of positive volume in `ℝ³`;
* `theorem_4_4`: `Δ(2, 2) = 3`;
* `corollary_4_5`: `Δ(1, 3) = 3`, from the reduction (3.1), Theorem 4.4 and Theorem 3.1.
-/

noncomputable section

open MeasureTheory Set TopComb.MassPartition

namespace GHRTopology

/-- **Theorem 4.4** of arXiv:1502.02975: `Δ(2, 2) = 3`. -/
theorem theorem_4_4 : massDelta 2 2 = 3 := by
  have := massDelta_two_pow 1
  rw [ramosBound_two] at this
  simpa using this

/-- **Theorem 4.1** of arXiv:1502.02975 (Hadwiger): for compact sets `A, B ⊆ ℝ³` of positive
volume, the restrictions `μ_A`, `μ_B` of Lebesgue measure have a common equipartition by two affine
hyperplanes. -/
theorem theorem_4_1 {A B : Set (E 3)} (hA : IsCompact A) (hB : IsCompact B)
    (_hA0 : 0 < volume A) (_hB0 : 0 < volume B) :
    ∃ (u : Fin 2 → E 3) (a : Fin 2 → ℝ),
      IsEquipartitionK (volume.restrict A) u a ∧ IsEquipartitionK (volume.restrict B) u a := by
  have hmass : ∀ C : Set (E 3), IsCompact C → IsMass (volume.restrict C) := fun C hC => by
    have : IsFiniteMeasure (volume.restrict C) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    exact isMass_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self)
  have h := massEquipartPropK_massDelta (j := 2) (k := 2) (by norm_num)
  rw [theorem_4_4] at h
  obtain ⟨u, a, hua⟩ := h ![volume.restrict A, volume.restrict B] fun l => by
    fin_cases l
    · exact hmass A hA
    · exact hmass B hB
  exact ⟨u, a, hua 0, hua 1⟩

/-- **Corollary 4.5** of arXiv:1502.02975 (Hadwiger): `Δ(1, 3) = 3`. -/
theorem corollary_4_5 : massDelta 1 3 = 3 := by
  refine le_antisymm ?_ ?_
  · have := reduction_3_1 (j := 1) (k := 3) (by norm_num)
    rw [show 2 * 1 = 2 from rfl, show 3 - 1 = 2 from rfl, theorem_4_4] at this
    exact this
  · refine le_trans ?_ (theorem_3_1 (j := 1) (k := 3) le_rfl (by norm_num))
    by_contra h
    push Not at h
    have := (ramosBound_le_iff (j := 1) (k := 3) (d := 2) (by norm_num)).mp (by omega)
    norm_num at this

end GHRTopology
