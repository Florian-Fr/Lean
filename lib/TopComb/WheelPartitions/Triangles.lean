module

public import TopComb.WheelPartitions.Transverse
public import TopComb.WheelPartitions.Intercepts

/-!
# Sectors cut by prescribed intercepts
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

/-- Signed sum of coordinates measured relative to the ray intercepts. -/
def gauge (u : Idx → Plane) (b r : Four) (i : Idx) (p : Plane) :=
  side u b i p / r i + side u b (i+1) p / r (i+1)

/-- The inner triangle of the sector, extended by the empty set when either
intercept fails to be positive. -/
def triangle (u : Idx → Plane) (b r : Four) (i : Idx) : Set Plane :=
  {p | p ∈ sector u b i ∧ 0 < r i ∧ 0 < r (i+1) ∧ gauge u b r i p ≤ 1}

/-- The outer cell of the sector. -/
def exterior (u : Idx → Plane) (b r : Four) (i : Idx) : Set Plane :=
  {p | p ∈ sector u b i ∧ 1 ≤ gauge u b r i p}

/-- Four triangle masses in cyclic order. -/
def masses (μ : Measure Plane) (u : Idx → Plane) (b r : Four) : Four :=
  fun i => μ.real (triangle u b r i)

variable {r : Four} {i : Idx}

theorem continuous_side : Continuous (side u b i) := by unfold side; fun_prop

theorem continuous_gauge : Continuous (gauge u b r i) := by unfold gauge side; fun_prop

theorem closed_sector : IsClosed (sector u b i) :=
  (isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_side (u := u) (b := b)
    (i := i))).inter (isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_side
      (u := u) (b := b) (i := i+1)))

theorem closed_triangle : IsClosed (triangle u b r i) := by
  by_cases h : 0 < r i ∧ 0 < r (i+1)
  · simp only [triangle, h.1, h.2, true_and]
    exact closed_sector.inter (isClosed_le (continuous_gauge (u := u) (b := b) (r := r) (i := i))
      (continuous_const (y := (1 : ℝ))))
  · have hem : triangle u b r i = ∅ :=
      eq_empty_of_forall_notMem fun _ hp => h ⟨hp.2.1, hp.2.2.1⟩
    rw [hem]
    exact isClosed_empty

theorem closed_exterior : IsClosed (exterior u b r i) :=
  closed_sector.inter (isClosed_le (continuous_const (y := (1 : ℝ)))
    (continuous_gauge (u := u) (b := b) (r := r) (i := i)))

theorem masses_zero : ZeroEnd (masses μ u b) := by
  intro r i h
  simp [masses, triangle, h]

theorem masses_mono [IsFiniteMeasure μ] : SectorMonotone (masses μ u b) := by
  intro i r s h h'
  refine measureReal_mono fun p hp => ?_
  rcases hp with ⟨hs, hi, hj, hg⟩
  exact ⟨hs, hi.trans_le h, hj.trans_le h',
    (add_le_add (div_le_div_of_nonneg_left hs.1 hi h)
      (div_le_div_of_nonneg_left hs.2 hj h')).trans hg⟩

theorem bounds_of_mem {p : Plane} (h : p ∈ triangle u b r i) :
    side u b i p ≤ r i ∧ side u b (i+1) p ≤ r (i+1) := by
  rcases h with ⟨⟨hs, hs'⟩, hi, hj, hg⟩
  unfold gauge at hg
  exact ⟨(div_le_one hi).mp (by linarith [div_nonneg hs' hj.le]),
    (div_le_one hj).mp (by linarith [div_nonneg hs hi.le])⟩

theorem Transverse.gauge_null (h : Transverse u) (ha : μ ≪ volume)
    (hi : 0 < r i) : μ {p | gauge u b r i p = 1} = 0 := by
  have hv : (r i)⁻¹ • u i + (r (i+1))⁻¹ • u (i+1) ≠ 0 := by
    intro he
    exact (inv_pos.mpr hi).ne' (h i _ _ he).1
  refine measure_mono_null ?_
    (PowerDiagrams.measure_setOf_inner_eq ha hv (1 + b i / r i + b (i+1) / r (i+1)))
  intro p hp
  simp only [mem_ofPred_eq, gauge, side, inner_add_left, real_inner_smul_left,
    div_eq_mul_inv] at hp ⊢
  linarith

theorem split_sector (hr : ∀ i, 0 < r i) :
    triangle u b r i ∪ exterior u b r i = sector u b i := by
  ext p
  exact ⟨fun h => h.elim (·.1) (·.1), fun h => (le_total (gauge u b r i p) 1).imp
    (fun he => ⟨h, hr _, hr _, he⟩) (fun he => ⟨h, he⟩)⟩

theorem Quarters.exterior_mass [IsFiniteMeasure μ] (h : Quarters μ u b) (ha : μ ≪ volume)
    (hr : ∀ i, 0 < r i) (i : Idx) : μ.real (exterior u b r i) = 1/4 - masses μ u b r i := by
  have hd : AEDisjoint μ (triangle u b r i) (exterior u b r i) :=
    measure_mono_null (fun _ hp => le_antisymm hp.1.2.2.2 hp.2.2)
      ((h.transverse ha).gauge_null (b := b) ha (hr i))
  have he := measureReal_union₀ closed_exterior.measurableSet.nullMeasurableSet hd
  rw [split_sector hr, h.2.2.2] at he
  unfold masses
  linarith

end TopComb.WheelPartitions.Cobweb
