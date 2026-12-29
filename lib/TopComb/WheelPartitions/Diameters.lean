module

public import TopComb.WheelPartitions.Disk

/-!
# Disk quartering lines are diameters
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

/-- The half-plane on the positive side of a cut. -/
def half (u : Idx → Plane) (b : Four) (i : Idx) : Set Plane :=
  {p | 0 ≤ side u b i p}

theorem closed_half {i : Idx} : IsClosed (half u b i) :=
  isClosed_le continuous_const continuous_side

theorem interior_half {i : Idx} {p : Plane} (hp : 0 < side u b i p) :
    p ∈ interior (half u b i) :=
  mem_interior.mpr ⟨{q | 0 < side u b i q}, fun q h => (show 0 < side u b i q from h).le,
    isOpen_lt continuous_const continuous_side, hp⟩

theorem Quarters.half_mass [IsFiniteMeasure μ] (h : Quarters μ u b) (ha : μ ≪ volume)
    (i : Idx) : μ.real (half u b i) = 1/2 := by
  have he : half u b i = sector u b i ∪ sector u b (i+1+2) := by
    ext p
    have hi : i+1+2+1 = i := (by decide : ∀ i : Idx, i+1+2+1 = i) i
    simp only [half, sector, mem_union, mem_ofPred_eq, hi, h.side_neg (i+1)]
    exact ⟨fun hp => (le_total 0 (side u b (i+1) p)).imp (fun hh => ⟨hp, hh⟩)
      (fun hh => ⟨neg_nonneg.mpr hh, hp⟩), fun hh => hh.elim (·.1) (·.2)⟩
  have hi : i ≠ i+1+2 := (by decide : ∀ i : Idx, i ≠ i+1+2) i
  have hd : AEDisjoint μ (sector u b i) (sector u b (i+1+2)) := ha (h.sector_null hi)
  rw [he, measureReal_union₀ closed_sector.measurableSet.nullMeasurableSet hd,
    h.2.2.2, h.2.2.2]
  norm_num

theorem Quarters.disk_nonpos (h : Quarters uniform u b) (i : Idx) : b i ≤ 0 := by
  by_contra! hb
  let f : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ
  have hs : half u b i ⊆ f ⁻¹' half u b (i+2) := by
    intro p hp
    change 0 ≤ side u b i p at hp
    change 0 ≤ side u b (i+2) (-p)
    rw [h.side_neg, side, inner_neg_right]
    unfold side at hp
    linarith
  have h0 : (0 : Plane) ∈ interior (f ⁻¹' half u b (i+2)) := by
    apply preimage_interior_subset_interior_preimage f.continuous
    apply interior_half
    rw [map_zero, h.side_neg, side, inner_zero_right]
    linarith
  have hn : (0 : Plane) ∉ half u b i := by
    simp [half, side, hb.not_ge]
  have he := uniform_strict hs closed_half center_mem h0 hn
  rw [uniform_preserved _ closed_half.measurableSet, h.half_mass uniform_ac,
    h.half_mass uniform_ac] at he
  exact (lt_irrefl _ he)

theorem Quarters.diameters (h : Quarters uniform u b) (i : Idx) : b i = 0 := by
  have hn := h.disk_nonpos (i+2)
  rw [h.2.1] at hn
  exact le_antisymm (h.disk_nonpos i) (neg_nonpos.mp hn)

end TopComb.WheelPartitions.Cobweb
