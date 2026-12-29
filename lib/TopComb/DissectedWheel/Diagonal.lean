module

public import TopComb.DissectedWheel.Selection

/-!
# A common diagonal for the two halves

First cut off the total mass requested on each side. The half-plane
construction works for every sufficiently long base, so taking the
larger of the two bounds gives a single four-wheel.
-/

@[expose] public section

open Set MeasureTheory TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem horizontal_cut (hμ : μ ≪ volume) (hb : Bornology.IsBounded μ.support)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
    ∃ t B : ℝ, 0 < B ∧ Bounds μ t 1 B ∧ Bounds μ t (-1) B ∧
      μ.real (half t 1) = u ∧ μ.real (half t (-1)) = v := by
  obtain ⟨R, hR, hr⟩ := norm_bound hb
  have hc : Continuous fun t => μ.real (half t (-1)) := by
    have hh (z : ℝ) := y_null hμ z 0 (neg_ne_zero.mpr one_ne_zero)
    have hd : Continuous (Function.uncurry (fun t => y t (-1))) := by
      unfold Function.uncurry y; fun_prop
    simpa [half] using three μ _ _ _ hd hd hd hh hh hh
  have huniv : μ.real univ = 1 := by simp [measureReal_def]
  have hlo : μ.real (half (-R) (-1)) ≤ μ.real ∅ := by
    apply mass_le_support
    intro p hp he
    change 0 ≤ -1 * (p 1 - -R) at he
    exfalso
    linarith [(abs_lt.mp (hr p hp 1)).1]
  have hhi : μ.real univ ≤ μ.real (half R (-1)) := by
    apply mass_le_support
    intro p hp _
    change 0 ≤ -1 * (p 1 - R)
    linarith [(abs_lt.mp (hr p hp 1)).2]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hc.continuousOn
    (show v ∈ Icc _ _ from
      ⟨hlo.trans (by simpa using hv.le), le_trans (by rw [huniv]; linarith) hhi⟩)
  have hl : half t 1 ∪ half t (-1) = univ := by
    ext p
    simp only [half, mem_union, mem_ofPred_eq, y, mem_univ, iff_true]
    rcases le_total (p 1) t with h | h
    · right; linarith
    · left; linarith
  have hn : AEDisjoint μ (half t 1) (half t (-1)) := by
    refine measure_mono_null ?_ (y_null hμ t 0 one_ne_zero)
    rintro p ⟨(hp : 0 ≤ 1 * (p 1 - t)), (hp' : 0 ≤ -1 * (p 1 - t))⟩
    change 1 * (p 1 - t) = 0
    linarith
  have hm : IsClosed (half t (-1)) :=
    isClosed_le continuous_const (show Continuous (y t (-1)) by unfold y; fun_prop)
  have hsum := measureReal_union₀ hm.measurableSet.nullMeasurableSet hn
  rw [hl, huniv] at hsum
  change μ.real (half t (-1)) = v at he
  refine ⟨t, 2 * R, by positivity, ?_, ?_, by linarith, he⟩
  · intro p hp
    exact ⟨by linarith [hr p hp 0], by unfold y; linarith [(abs_lt.mp (hr p hp 1)).2, ht.1]⟩
  · intro p hp
    exact ⟨by linarith [hr p hp 0], by unfold y; linarith [(abs_lt.mp (hr p hp 1)).1, ht.2]⟩

/-- **Theorem 1.3 of arXiv:2612.18899**, in coordinates. The upper sector
uses the first and second exterior masses from right to left, the
lower sector uses the third and fourth from left to right. -/
theorem dissected_wheel (hμ : μ ≪ volume) (hb : Bornology.IsBounded μ.support)
    {a₁ a₂ a₃ a₄ b₁ b₂ : ℝ} (p₁ : 0 < a₁) (p₂ : 0 < a₂) (p₃ : 0 < a₃) (p₄ : 0 < a₄)
    (q₁ : 0 < b₁) (q₂ : 0 < b₂) (hs : a₁ + a₂ + a₃ + a₄ + b₁ + b₂ = 1) :
    ∃ t w : ℝ, 0 < w ∧ Realizes μ t 1 w b₁ a₁ a₂ ∧ Realizes μ t (-1) w b₂ a₄ a₃ := by
  obtain ⟨t, B, hB, hu, hl, eu, el⟩ := horizontal_cut hμ hb
    (show 0 < b₁ + a₁ + a₂ by positivity) (show 0 < b₂ + a₄ + a₃ by positivity) (by linarith)
  obtain ⟨r, hr, h⟩ := realize_half hμ one_ne_zero hu hB q₁ p₁ p₂ eu
  obtain ⟨r', _, h'⟩ := realize_half hμ (neg_ne_zero.mpr one_ne_zero) hl hB q₂ p₄ p₃ el
  exact ⟨t, max r r', hr.trans_le (le_max_left _ _), h _ (le_max_left _ _), h' _ (le_max_right _ _)⟩

end TopComb.DissectedWheel
