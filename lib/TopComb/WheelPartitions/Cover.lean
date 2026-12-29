module

public import TopComb.WheelPartitions.Regions

/-!
# Cobweb cells form a convex partition
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {r : Four}

theorem Quarters.cover (h : Quarters μ u b) : (⋃ i, sector u b i) = univ := by
  apply eq_univ_of_forall
  intro p
  rw [mem_iUnion]
  have h₂ : side u b 2 p = -side u b 0 p := h.side_neg 0 p
  have h₃ : side u b 3 p = -side u b 1 p := h.side_neg 1 p
  rcases le_total 0 (side u b 0 p) with h₀ | h₀ <;>
    rcases le_total 0 (side u b 1 p) with h₁ | h₁
  · exact ⟨0, h₀, h₁⟩
  · exact ⟨3, by linarith, h₀⟩
  · exact ⟨1, h₁, show 0 ≤ side u b 2 p by linarith⟩
  · exact ⟨2, by linarith, show 0 ≤ side u b 3 p by linarith⟩

theorem Quarters.sector_null (h : Quarters μ u b) :
    Pairwise fun i j => AEDisjoint volume (sector u b i) (sector u b j) := by
  have hd (i : Idx) : volume {p | 0 ≤ side u b i p ∧ 0 ≤ side u b (i+2) p} = 0 := by
    refine measure_mono_null ?_ (PowerDiagrams.measure_setOf_inner_eq
      (Measure.AbsolutelyContinuous.refl volume) (h.2.2.1 i) (b i))
    intro p hp
    rw [mem_ofPred_eq, h.side_neg, neg_nonneg] at hp
    exact sub_eq_zero.mp (le_antisymm hp.2 hp.1)
  intro i j hij
  have hc : i+2 = j ∨ i+2 = j+1 ∨ i+1+2 = j :=
    (by decide : ∀ i j : Idx, i ≠ j → i+2 = j ∨ i+2 = j+1 ∨ i+1+2 = j) i j hij
  rcases hc with he | he | he
  · subst j
    refine measure_mono_null ?_ (hd i)
    exact fun _ hp => ⟨hp.1.1, hp.2.1⟩
  · have hh := hd i
    rw [he] at hh
    refine measure_mono_null ?_ hh
    exact fun _ hp => ⟨hp.1.1, hp.2.2⟩
  · subst j
    refine measure_mono_null ?_ (hd (i+1))
    exact fun _ hp => ⟨hp.1.2, hp.2.1⟩

theorem interior_disjoint_of_null {s t : Set Plane} (h : AEDisjoint volume s t) :
    Disjoint (interior s) (interior t) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra he
  have hp := (isOpen_interior.inter isOpen_interior).measure_pos volume
    (Set.nonempty_iff_ne_empty.mpr he)
  exact hp.ne' (measure_mono_null (inter_subset_inter interior_subset interior_subset) h)

/-- A cobweb consists of four sectors, each split into a triangle and its
unbounded exterior. The ray directions use arbitrary positive scales. -/
structure IsCobweb (T E : Idx → Set Plane) : Prop where
  closed : ∀ i, IsClosed (T i) ∧ IsClosed (E i)
  convex : ∀ i, Convex ℝ (T i) ∧ Convex ℝ (E i)
  cover : (⋃ i, T i ∪ E i) = univ
  split : ∀ i, Disjoint (interior (T i)) (interior (E i))
  separate : Pairwise fun i j => Disjoint (interior (T i ∪ E i)) (interior (T j ∪ E j))
  geometry : ∃ (w : Plane) (e : Idx → Plane) (r : Four), Transverse e ∧
    (∀ i, e (i+2) = -e i) ∧ (∀ i, 0 < r i) ∧
    (∀ i, T i = convexHull ℝ {w, w + r i • e i, w + r (i+1) • e (i+1)}) ∧
    ∀ i, E i = outer w e r i

theorem Quarters.isCobweb (h : Quarters μ u b) (ha : μ ≪ volume) (hr : ∀ i, 0 < r i) :
    IsCobweb (triangle u b r) (exterior u b r) := by
  obtain ⟨w, e, hw⟩ := h.axes ha
  refine ⟨fun _ => ⟨closed_triangle, closed_exterior⟩,
    fun _ => ⟨convex_triangle, convex_exterior⟩, ?_, ?_, ?_, w, e, r, hw.transverse,
    hw.opposite, hr, hw.triangle_eq hr, hw.exterior_eq r⟩
  · simp only [split_sector hr, h.cover]
  · intro i
    apply interior_disjoint_of_null
    exact measure_mono_null (fun _ hp => le_antisymm hp.1.2.2.2 hp.2.2)
      ((h.transverse ha).gauge_null (b := b) (Measure.AbsolutelyContinuous.refl volume) (hr i))
  · intro i j hij
    rw [split_sector hr, split_sector hr]
    exact interior_disjoint_of_null (h.sector_null hij)

end TopComb.WheelPartitions.Cobweb
