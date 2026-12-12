module

public import Youden.Main
public import Youden.ConvexPosition
public import Youden.FiniteValues

/-! # Four Gaussian points in the plane -/

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory Set
open scoped ENNReal

/-- Equation (1), due to Maehara and Blatter. Four independent standard Gaussian points in the
plane are in convex position with probability `(6 / π) * arcsin (1 / 3)`. -/
theorem cor_planar : gaussPts 4 2 {x | ConvexPosition x} =
    ENNReal.ofReal (6 / Real.pi * Real.arcsin (1/3)) := by
  have heq : {x : Fin 4 → Pt 2 | ConvexPosition x} =ᵐ[gaussPts 4 2] smallSideEq 2 2 := by
    filter_upwards [ae_radon_unique 2] with x huniq
    obtain ⟨A, hA⟩ := radon_exists x
    have hsize : Aᶜ.card = 4-A.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hbound : A.card ≤ 4 := by simpa using A.card_le_univ
    have side (k : ℕ) : x ∈ smallSideEq 2 k ↔ min A.card (4-A.card) = k := by
      refine ⟨?_, fun h => ⟨A, hA, h⟩⟩
      rintro ⟨B, hB, h⟩
      rcases huniq A B hA hB with rfl | rfl
      · exact h
      · omega
    have hsingleton := (Set.ext_iff.mp (not_convexPosition_eq 2) x).trans (side 1)
    have hpos := (radon_nonempty_sides hA).1.card_pos
    have hneg := (radon_nonempty_sides hA).2.card_pos
    change ConvexPosition x ↔ x ∈ smallSideEq 2 2
    calc
      ConvexPosition x ↔ ¬ min A.card (4-A.card) = 1 := by tauto
      _ ↔ min A.card (4-A.card) = 2 := by omega
      _ ↔ _ := (side 2).symm
  have hfinite : youden 4 2 ≠ ⊤ := by unfold youden gaussSamples; exact measure_ne_top _ _
  calc
    _ = youden 4 2 := (measure_congr heq).trans (thm4_mid (d := 2) (k := 2) (by decide))
    _ = _ := by rw [← david_four, ENNReal.ofReal_toReal hfinite]

end Youden
