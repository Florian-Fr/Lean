module

public import TopComb.WheelPartitions.Cover

/-!
# Every geometric cobweb admits signed side coordinates
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace TopComb.WheelPartitions.Cobweb

variable {μ : Measure Plane} {u : Idx → Plane} {b : Idx → ℝ}

variable {w : Plane} {e : Idx → Plane} {T E : Idx → Set Plane}

theorem Transverse.nonzero (h : Transverse u) (i : Idx) : u i ≠ 0 := by
  intro he
  exact one_ne_zero (h i 1 0 (by simp [he])).1

theorem Transverse.dual (h : Transverse e) (ho : ∀ i, e (i+2) = -e i) (w : Plane) :
    ∃ u b, Transverse u ∧ (∀ i, u (i+2) = -u i) ∧ (∀ i, b (i+2) = -b i) ∧ Axes u b w e := by
  choose u hu using fun i => (h.bijective i).2 (1,0)
  have hd (i : Idx) : ⟪u i, e i⟫ = 1 := by
    rw [real_inner_comm]
    exact congrArg Prod.fst (hu i)
  have hp (i : Idx) : ⟪u i, e (i+1)⟫ = 0 := by
    rw [real_inner_comm]
    exact congrArg Prod.snd (hu i)
  have hq (i : Idx) : ⟪u (i+1), e i⟫ = 0 := by
    have hx := hp (i+1)
    rwa [show i+1+1=i+2 by abel, ho, inner_neg_right, neg_eq_zero] at hx
  have ht : Transverse u := by
    intro i x y he
    have hh (j : Idx) := congrArg (fun v => ⟪v, e j⟫) he
    constructor
    · simpa only [inner_add_left, real_inner_smul_left, hd, hq,
        inner_zero_left, mul_one, mul_zero, add_zero] using hh i
    · simpa only [inner_add_left, real_inner_smul_left, hd, hp,
        inner_zero_left, mul_one, mul_zero, zero_add] using hh (i+1)
  have hu' (i : Idx) : u (i+2) = -u i := by
    apply (h.bijective (i+2)).1
    rw [hu]
    apply Prod.ext
    · change 1 = ⟪e (i+2), -u i⟫
      rw [ho, inner_neg_right, inner_neg_left, neg_neg, real_inner_comm, hd]
    · change 0 = ⟪e (i+2+1), -u i⟫
      rw [show i+2+1=i+1+2 by abel, ho, inner_neg_right, inner_neg_left, neg_neg,
        real_inner_comm, hp]
  exact ⟨u, fun i => ⟪u i, w⟫, ht, hu', fun i => by simp only [hu', inner_neg_left],
    fun _ => rfl, hd, hq, hp, ho, fun i => (ht.bijective i).1⟩

theorem IsCobweb.quarters [IsFiniteMeasure μ] (h : IsCobweb T E) (ha : μ ≪ volume)
    (hs : ∀ i, μ.real (T i) + μ.real (E i) = 1/4) :
    ∃ u b r, Quarters μ u b ∧ (∀ i, 0 < r i) ∧ T = triangle u b r ∧ E = exterior u b r := by
  obtain ⟨w, e, r, ht, ho, hp, hT, hE⟩ := h.geometry
  obtain ⟨u, b, hu, hu', hb, hw⟩ := ht.dual ho w
  have he : T = triangle u b r := funext fun i => (hT i).trans (hw.triangle_eq hp i).symm
  have he' : E = exterior u b r := funext fun i => (hE i).trans (hw.exterior_eq r i).symm
  refine ⟨u, b, r, ⟨hu', hb, hu.nonzero, fun i => ?_⟩, hp, he, he'⟩
  have hd : AEDisjoint μ (triangle u b r i) (exterior u b r i) :=
    measure_mono_null (fun _ hx => le_antisymm hx.1.2.2.2 hx.2.2)
      (hu.gauge_null (b := b) ha (hp i))
  rw [← split_sector hp, measureReal_union₀ closed_exterior.measurableSet.nullMeasurableSet hd,
    ← he, ← he', hs]

end TopComb.WheelPartitions.Cobweb
