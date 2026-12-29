module

public import TopComb.WheelPartitions.StrictDisk

/-!
# A positive mass vector unattainable by any cobweb
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

theorem Quarters.mirror_masses (h : Quarters uniform u b) (r s : Four) (i : Idx)
    (hi : s i = r (i+2)) (hj : s (i+1) = r (i+1)) :
    masses uniform u b s i = masses uniform u b r (i+1) := by
  let f := mirror (u (i+1))
  have he : triangle u b s i = f ⁻¹' triangle u b r (i+1) := by
    ext p
    have he' : ⟪u (i+2), f p⟫ = ⟪u i, p⟫ := by
      unfold f
      rw [h.1, inner_neg_left, mirror_cross, h.perpendicular]
      ring
    have he'' : ⟪u (i+1), f p⟫ = ⟪u (i+1), p⟫ := mirror_coord _ _
    simp only [triangle, mem_preimage, mem_ofPred_eq, h.disk_sector, gauge, h.disk_side,
      show i+1+1=i+2 by abel, he', he'', hi, hj]
    rw [add_comm (⟪u i, p⟫ / r (i+2))]
    tauto
  unfold masses
  rw [he, uniform_preserved f closed_triangle.measurableSet]

theorem Quarters.compare_adjacent (h : Quarters uniform u b) (r : Four) (i : Idx)
    (hr : r (i+2) ≤ r i) :
    masses uniform u b r (i+1) ≤ masses uniform u b r i := by
  let s := Function.update r i (r (i+2))
  have hi : s i = r (i+2) := Function.update_self _ _ _
  have hj : s (i+1) = r (i+1) :=
    Function.update_of_ne ((by decide : ∀ i : Idx, i+1 ≠ i) i) _ _
  rw [← h.mirror_masses r s i hi hj]
  exact masses_mono i s r (by rw [hi]; exact hr) hj.le

theorem Quarters.compare_strict (h : Quarters uniform u b) (r : Four) (i : Idx)
    (hp : ∀ j, 0 < r j) (hr : r (i+2) < r i)
    (hm : masses uniform u b r (i+1) < 1/4) :
    masses uniform u b r (i+1) < masses uniform u b r i := by
  let s := Function.update r i (r (i+2))
  have hi : s i = r (i+2) := Function.update_self _ _ _
  have hj : s (i+1) = r (i+1) :=
    Function.update_of_ne ((by decide : ∀ i : Idx, i+1 ≠ i) i) _ _
  have hs (j : Idx) : 0 < s j := by
    by_cases he : j = i
    · rw [he, hi]; exact hp _
    · rw [show s j = r j from Function.update_of_ne he _ _]; exact hp _
  rw [← h.mirror_masses r s i hi hj] at hm ⊢
  exact h.disk_strict hs hp (by rw [hi]; exact hr) hj hm

/-- The four inner masses used in Proposition 4.3. -/
def obstructed : Four := ![1/16, 1/16, 1/16, 1/8]

/-- The prescribed masses and their four complements are positive and total one. -/
theorem obstructed_positive :
    (∀ i, 0 < obstructed i ∧ 0 < 1/4 - obstructed i) ∧
    (∑ i, obstructed i) + (∑ i, (1/4 - obstructed i)) = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [obstructed]
  · rw [Finset.sum_sub_distrib]
    simp [Idx]

/-- **Proposition 4.3 of arXiv:2612.18899.** Even for uniform probability
on the unit disk, the prescribed positive vector cannot be attained. -/
theorem no_cobweb :
    ¬ ∃ T E : Idx → Set Plane, IsCobweb T E ∧
      (∀ i, uniform.real (T i) = obstructed i) ∧
      ∀ i, uniform.real (E i) = 1/4 - obstructed i := by
  rintro ⟨T, E, h, ht, he⟩
  obtain ⟨u, b, r, hq, hp, rfl, rfl⟩ := h.quarters uniform_ac (fun i => by
    rw [ht, he]; ring)
  have hm : masses uniform u b r = obstructed := funext ht
  rcases le_or_gt (r 0) (r 2) with hh | hh
  · have hf := hq.compare_adjacent r 2 hh
    rw [hm] at hf
    norm_num [obstructed] at hf
  · have hf := hq.compare_strict r 0 hp hh (by rw [hm]; norm_num [obstructed])
    rw [hm] at hf
    norm_num [obstructed] at hf

end TopComb.WheelPartitions.Cobweb
