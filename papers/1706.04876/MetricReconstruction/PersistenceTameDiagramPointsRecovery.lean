module

public import MetricReconstruction.PersistenceTameDiagramPointsExistence

import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# Recovery of rectangle counts on boundaries of zero multiplicity
-/

noncomputable section

open CategoryTheory
open scoped NNReal BigOperators

namespace MetricReconstruction
namespace PersistenceDiagramRectangle

variable {k : Type*} [Field k] {V : ℝ≥0 ⥤ ModuleCat k}

/-- The positive-multiplicity points in the closed rectangle. -/
def pointSupport (V : ℝ≥0 ⥤ ModuleCat k) (R : PersistenceDiagramRectangle) :
    Set (ℝ≥0 × ℝ≥0) :=
  {p ∈ R.closedRectangle | 0 < persistencePointMultiplicity V p}

/-- A separated closed rectangle with positive left edge meets only finitely many
positive-multiplicity points. -/
theorem finite_pointSupport (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left) : (R.pointSupport V).Finite := by
  obtain ⟨b, hb, hb'⟩ := exists_between R.right_lt_bottom
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have hd : R.top < R.top + 1 := lt_add_of_pos_right _ (by norm_num)
  let S : PersistenceDiagramRectangle :=
    ⟨0, b, c, R.top + 1, zero_le, hc, hc'.le.trans (R.bottom_le_top.trans hd.le)⟩
  exact (finite_positive_persistencePointMultiplicity_in_rectangle V hV S).subset
    fun p ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, hpos⟩ =>
      ⟨⟨hleft.trans_le h₁, h₂.trans_lt hb, hc'.trans_le h₃, h₄.trans_lt hd⟩, hpos⟩

private theorem support_mono {R S : PersistenceDiagramRectangle}
    (ha : R.left ≤ S.left) (hb : S.right ≤ R.right)
    (hc : R.bottom ≤ S.bottom) (hd : S.top ≤ R.top) :
    S.pointSupport V ⊆ R.pointSupport V :=
  fun _ ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, hp⟩ =>
    ⟨⟨⟨ha.trans h₁, h₂.trans hb⟩, hc.trans h₃, h₄.trans hd⟩, hp⟩

private theorem count_eq_zero_of_pointSupport_empty (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    (h : ∀ p, p ∉ R.pointSupport V) : R.count V = 0 := by
  by_contra he
  obtain ⟨p, hp, hn⟩ := R.exists_pos_persistencePointMultiplicity_of_count_pos hV hleft
    (Nat.pos_of_ne_zero he)
  exact h p ⟨hp, hn⟩

private theorem count_eq_multiplicity_of_unique (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left) {p : ℝ≥0 × ℝ≥0}
    (hp : R.Contains p) (hunique : ∀ q ∈ R.pointSupport V, q = p) :
    R.count V = persistencePointMultiplicity V p := by
  obtain ⟨S, hS, hSCount, ha, hb, hc, hd⟩ :=
    exists_nested_count_eq_persistencePointMultiplicity V hV hp
  let R₁ := R.splitBirthUpper S.left (S.left_le_right.trans hb)
  let R₂ := R₁.splitBirthLower S.right S.left_le_right hb
  let R₃ := R₂.splitDeathUpper S.bottom hc (S.bottom_le_top.trans hd)
  have hn₁ : (R.splitBirthLower S.left ha (S.left_le_right.trans hb)).count V = 0 := by
    refine count_eq_zero_of_pointSupport_empty hV
      (R.splitBirthLower S.left ha (S.left_le_right.trans hb)) hleft ?_
    intro q hq
    have he := hunique q (support_mono (R := R) (S := R.splitBirthLower S.left ha (S.left_le_right.trans hb))
      le_rfl (S.left_le_right.trans hb) le_rfl le_rfl hq)
    exact hS.1.not_ge (he ▸ hq.1.1.2)
  have hn₂ : (R₁.splitBirthUpper S.right hb).count V = 0 := by
    refine count_eq_zero_of_pointSupport_empty hV (R₁.splitBirthUpper S.right hb)
      (hleft.trans_le (ha.trans S.left_le_right)) ?_
    intro q hq
    have he := hunique q (support_mono (R := R) (S := R₁.splitBirthUpper S.right hb)
      (ha.trans S.left_le_right) le_rfl le_rfl le_rfl hq)
    exact hS.2.1.not_ge (he ▸ hq.1.1.1)
  have hn₃ : (R₂.splitDeathLower S.bottom hc).count V = 0 := by
    refine count_eq_zero_of_pointSupport_empty hV (R₂.splitDeathLower S.bottom hc)
      (hleft.trans_le ha) ?_
    intro q hq
    have he := hunique q (support_mono (R := R) (S := R₂.splitDeathLower S.bottom hc)
      ha hb le_rfl (S.bottom_le_top.trans hd) hq)
    exact hS.2.2.1.not_ge (he ▸ hq.1.2.2)
  have hn₄ : (R₃.splitDeathUpper S.top S.bottom_le_top hd).count V = 0 := by
    refine count_eq_zero_of_pointSupport_empty hV (R₃.splitDeathUpper S.top S.bottom_le_top hd)
      (hleft.trans_le ha) ?_
    intro q hq
    have he := hunique q (support_mono (R := R) (S := R₃.splitDeathUpper S.top S.bottom_le_top hd)
      ha hb (hc.trans S.bottom_le_top) le_rfl hq)
    exact hS.2.2.2.not_ge (he ▸ hq.1.2.1)
  have h₁ := R.count_splitBirth hV ha (S.left_le_right.trans hb)
  have h₂ := R₁.count_splitBirth hV S.left_le_right hb
  have h₃ := R₂.count_splitDeath hV hc (S.bottom_le_top.trans hd)
  have h₄ := R₃.count_splitDeath hV S.bottom_le_top hd
  change R.count V = _ + R₁.count V at h₁
  change R₁.count V = R₂.count V + _ at h₂
  change R₂.count V = _ + R₃.count V at h₃
  change R₃.count V = S.count V + _ at h₄
  omega

private theorem count_eq_sum_of_clean_split (V : ℝ≥0 ⥤ ModuleCat k)
    {s : Finset (ℝ≥0 × ℝ≥0)} {R R₁ R₂ : PersistenceDiagramRectangle}
    (coord : ℝ≥0 × ℝ≥0 → ℝ≥0) {t : ℝ≥0} {p q : ℝ≥0 × ℝ≥0}
    (hp : p ∈ s) (hq : q ∈ s) (hpt : coord p < t) (hqt : t < coord q)
    (hcount : R.count V = R₁.count V + R₂.count V)
    (ih : ∀ s' ⊂ s, ∀ R' : PersistenceDiagramRectangle, 0 < R'.left →
      (∀ p, p ∈ s' ↔ p ∈ R'.pointSupport V) → (∀ p ∈ s', R'.Contains p) →
      R'.count V = ∑ p ∈ s', persistencePointMultiplicity V p)
    (hl₁ : 0 < R₁.left) (hl₂ : 0 < R₂.left)
    (hf₁ : ∀ p, p ∈ s ∧ coord p < t ↔ p ∈ R₁.pointSupport V)
    (hf₂ : ∀ p, p ∈ s ∧ ¬ coord p < t ↔ p ∈ R₂.pointSupport V)
    (hc₁ : ∀ p ∈ s, coord p < t → R₁.Contains p)
    (hc₂ : ∀ p ∈ s, ¬ coord p < t → R₂.Contains p) :
    R.count V = ∑ p ∈ s, persistencePointMultiplicity V p := by
  classical
  let s₁ := s.filter fun p => coord p < t
  let s₂ := s.filter fun p => ¬ coord p < t
  have h₁ : s₁ ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he =>
    hqt.not_gt (Finset.mem_filter.mp (he ▸ hq : q ∈ s₁)).2⟩
  have h₂ : s₂ ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he =>
    (Finset.mem_filter.mp (he ▸ hp : p ∈ s₂)).2 hpt⟩
  have he₁ := ih s₁ h₁ R₁ hl₁ (fun p => Finset.mem_filter.trans (hf₁ p)) fun p hp =>
    hc₁ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have he₂ := ih s₂ h₂ R₂ hl₂ (fun p => Finset.mem_filter.trans (hf₂ p)) fun p hp =>
    hc₂ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  rw [hcount, he₁, he₂]
  exact Finset.sum_filter_add_sum_filter_not s _ _

private theorem count_eq_sum_of_pointSupport (hV : IsQTamePersistenceModule V)
    (s : Finset (ℝ≥0 × ℝ≥0)) (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    (hs : ∀ p, p ∈ s ↔ p ∈ R.pointSupport V) (hborder : ∀ p ∈ s, R.Contains p) :
    R.count V = ∑ p ∈ s, persistencePointMultiplicity V p := by
  classical
  revert R
  refine s.strongInductionOn ?_
  intro s ih R hleft hs hborder
  by_cases h : s.Nonempty
  · obtain ⟨p, hp⟩ := h
    by_cases hpair : ∃ q ∈ s, q ≠ p
    · obtain ⟨q, hq, hpq⟩ := hpair
      have hpR := hborder p hp
      have hqR := hborder q hq
      by_cases hb : p.1 = q.1
      · have hd : p.2 ≠ q.2 := fun he => hpq (Prod.ext hb.symm he.symm)
        wlog hlt : p.2 < q.2 generalizing p q
        · exact this q hq p hp hpq.symm hqR hpR hb.symm hd.symm
            (lt_of_le_of_ne (le_of_not_gt hlt) hd.symm)
        obtain ⟨t, ⟨hpt, hqt⟩, ht⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset (s.image Prod.snd)
        have ht₁ := hpR.2.2.1.trans hpt
        have ht₂ := hqt.trans hqR.2.2.2
        have hne : ∀ z ∈ s, z.2 ≠ t := fun z hz he => ht (Finset.mem_image.mpr ⟨z, hz, he⟩)
        refine count_eq_sum_of_clean_split V Prod.snd hp hq hpt hqt
          (R.count_splitDeath hV ht₁.le ht₂.le) ih hleft hleft ?_ ?_ ?_ ?_
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨hc.1, hc.2.1, hzt.le⟩, hpos⟩
          · intro hmem
            have hz := (hs z).mpr (support_mono (R := R) (S := R.splitDeathLower t ht₁.le) le_rfl le_rfl le_rfl ht₂.le hmem)
            exact ⟨hz, lt_of_le_of_ne hmem.1.2.2 (hne z hz)⟩
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨hc.1, le_of_not_gt hzt, hc.2.2⟩, hpos⟩
          · intro hmem
            exact ⟨(hs z).mpr (support_mono (R := R) (S := R.splitDeathUpper t ht₁.le ht₂.le)
              le_rfl le_rfl ht₁.le le_rfl hmem), hmem.1.2.1.not_gt⟩
        · intro z hz hzt
          obtain ⟨ha, hb, hc, hd⟩ := hborder z hz
          exact ⟨ha, hb, hc, hzt⟩
        · intro z hz hzt
          obtain ⟨ha, hb, hc, hd⟩ := hborder z hz
          exact ⟨ha, hb, lt_of_le_of_ne (le_of_not_gt hzt) (hne z hz).symm, hd⟩
      · wlog hlt : p.1 < q.1 generalizing p q
        · exact this q hq p hp hpq.symm hqR hpR (Ne.symm hb)
            (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hb))
        obtain ⟨t, ⟨hpt, hqt⟩, ht⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset (s.image Prod.fst)
        have ht₁ := hpR.1.trans hpt
        have ht₂ := hqt.trans hqR.2.1
        have hne : ∀ z ∈ s, z.1 ≠ t := fun z hz he => ht (Finset.mem_image.mpr ⟨z, hz, he⟩)
        refine count_eq_sum_of_clean_split V Prod.fst hp hq hpt hqt
          (R.count_splitBirth hV ht₁.le ht₂.le) ih hleft (hleft.trans ht₁) ?_ ?_ ?_ ?_
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨⟨hc.1.1, hzt.le⟩, hc.2⟩, hpos⟩
          · intro hmem
            have hz := (hs z).mpr (support_mono (R := R) (S := R.splitBirthLower t ht₁.le ht₂.le) le_rfl ht₂.le le_rfl le_rfl hmem)
            exact ⟨hz, lt_of_le_of_ne hmem.1.1.2 (hne z hz)⟩
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨⟨le_of_not_gt hzt, hc.1.2⟩, hc.2⟩, hpos⟩
          · intro hmem
            exact ⟨(hs z).mpr (support_mono (R := R) (S := R.splitBirthUpper t ht₂.le)
              ht₁.le le_rfl le_rfl le_rfl hmem), hmem.1.1.1.not_gt⟩
        · intro z hz hzt
          obtain ⟨ha, hb, hc, hd⟩ := hborder z hz
          exact ⟨ha, hzt, hc, hd⟩
        · intro z hz hzt
          obtain ⟨ha, hb, hc, hd⟩ := hborder z hz
          exact ⟨lt_of_le_of_ne (le_of_not_gt hzt) (hne z hz).symm, hb, hc, hd⟩
    · have hsingle : ∀ q ∈ s, q = p := fun q hq => not_ne_iff.mp fun he => hpair ⟨q, hq, he⟩
      have he : s = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, hsingle⟩
      rw [he, Finset.sum_singleton]
      exact count_eq_multiplicity_of_unique hV R hleft (hborder p hp)
        (fun q hq => hsingle q ((hs q).mpr hq))
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty]
    exact count_eq_zero_of_pointSupport_empty hV R hleft (fun p hp => h ⟨p, (hs p).mpr hp⟩)

/-- A rectangle with positive left edge and zero point multiplicity along its boundary
counts exactly the total multiplicity of its diagram points. -/
theorem count_eq_sum_persistencePointMultiplicity (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    (hborder : ∀ p ∈ R.pointSupport V, R.Contains p) :
    R.count V = ∑ p ∈ (R.finite_pointSupport hV hleft).toFinset,
      persistencePointMultiplicity V p := by
  classical
  exact count_eq_sum_of_pointSupport hV _ R hleft
    (fun _ => (R.finite_pointSupport hV hleft).mem_toFinset)
    (fun p hp => hborder p ((R.finite_pointSupport hV hleft).mem_toFinset.mp hp))

end PersistenceDiagramRectangle
end MetricReconstruction
