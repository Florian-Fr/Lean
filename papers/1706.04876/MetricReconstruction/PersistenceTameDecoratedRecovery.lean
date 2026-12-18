module

public import MetricReconstruction.PersistenceTameDecoratedPoints

import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# Recovery of rank rectangles with decorated diagram points

The decoration selects which cell owns a point on a cut. A rectangle with a
single point in its closure has the count of exactly the corners it contains.
-/

noncomputable section

open CategoryTheory
open scoped NNReal BigOperators Classical

namespace MetricReconstruction
namespace PersistenceDiagramRectangle

variable {k : Type*} [Field k] {V : ℝ≥0 ⥤ ModuleCat k}

/-- A decorated point lies in a rectangle if each coordinate belongs to its
corresponding cut cell. -/
def ContainsDecorated (R : PersistenceDiagramRectangle) (p : ℝ≥0 × ℝ≥0)
    (birth death : PersistenceEndpointSide) : Prop :=
  birth.InCell R.left R.right p.1 ∧ death.InCell R.bottom R.top p.2

private theorem count_zero_of_birth_eq (R : PersistenceDiagramRectangle) (h : R.left = R.right) :
    R.count V = 0 := by
  rcases R with ⟨l, r, b, t, hl, hr, hb⟩
  change l = r at h
  subst r
  unfold count persistenceRectangleCount
  omega

private theorem count_zero_of_death_eq (R : PersistenceDiagramRectangle) (h : R.bottom = R.top) :
    R.count V = 0 := by
  rcases R with ⟨l, r, b, t, hl, hr, hb⟩
  change b = t at h
  subst t
  unfold count persistenceRectangleCount
  simp only [Int.add_sub_cancel, sub_self, Int.toNat_zero]

private theorem cornerClosed_isSubrectangle (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ R.closedRectangle) (b d : PersistenceEndpointSide) :
    (R.cornerClosed hp b d).IsSubrectangle R := by
  cases b <;> cases d
  · exact ⟨le_rfl, hp.1.2, le_rfl, hp.2.2⟩
  · exact ⟨le_rfl, hp.1.2, hp.2.1, le_rfl⟩
  · exact ⟨hp.1.1, le_rfl, le_rfl, hp.2.2⟩
  · exact ⟨hp.1.1, le_rfl, hp.2.1, le_rfl⟩

private theorem count_zero_of_no_support (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left) (h : ∀ q, q ∉ R.pointSupport V) :
    R.count V = 0 := by
  by_contra hn
  obtain ⟨q, hq, hqpos⟩ := R.exists_pos_persistencePointMultiplicity_of_count_pos hV hleft
    (Nat.pos_of_ne_zero hn)
  exact h q ⟨hq, hqpos⟩

private theorem count_eq_count_of_nested_no_other_support (hV : IsQTamePersistenceModule V)
    {R S : PersistenceDiagramRectangle} (hleft : 0 < R.left) (h : S.IsSubrectangle R)
    {p : ℝ≥0 × ℝ≥0} (huniq : ∀ q ∈ R.pointSupport V, q = p)
    (ha : S.left = R.left ∨ S.left < p.1) (hb : S.right = R.right ∨ p.1 < S.right)
    (hc : S.bottom = R.bottom ∨ S.bottom < p.2) (hd : S.top = R.top ∨ p.2 < S.top) :
    R.count V = S.count V := by
  let R₁ := R.splitBirthUpper S.left (S.left_le_right.trans h.right_le)
  let R₂ := R₁.splitBirthLower S.right S.left_le_right h.right_le
  let R₃ := R₂.splitDeathUpper S.bottom h.bottom_le (S.bottom_le_top.trans h.top_le)
  have hzero (A : PersistenceDiagramRectangle) (hA : A.IsSubrectangle R)
      (hnot : p ∉ A.closedRectangle) : A.count V = 0 :=
    count_zero_of_no_support hV A (hleft.trans_le hA.left_le) fun q hq => hnot
      ((huniq q ⟨hA.closedRectangle_subset hq.1, hq.2⟩) ▸ hq.1)
  have hn₁ : (R.splitBirthLower S.left h.left_le (S.left_le_right.trans h.right_le)).count V = 0 := by
    rcases ha with he | hlt
    · exact count_zero_of_birth_eq _ he.symm
    · refine hzero _ ⟨le_rfl, S.left_le_right.trans h.right_le, le_rfl, le_rfl⟩ ?_
      exact fun hp => hlt.not_ge hp.1.2
  have hn₂ : (R₁.splitBirthUpper S.right h.right_le).count V = 0 := by
    rcases hb with he | hlt
    · exact count_zero_of_birth_eq _ he
    · refine hzero _ ⟨h.left_le.trans S.left_le_right, le_rfl, le_rfl, le_rfl⟩ ?_
      exact fun hp => hlt.not_ge hp.1.1
  have hn₃ : (R₂.splitDeathLower S.bottom h.bottom_le).count V = 0 := by
    rcases hc with he | hlt
    · exact count_zero_of_death_eq _ he.symm
    · refine hzero _ ⟨h.left_le, h.right_le, le_rfl, S.bottom_le_top.trans h.top_le⟩ ?_
      exact fun hp => hlt.not_ge hp.2.2
  have hn₄ : (R₃.splitDeathUpper S.top S.bottom_le_top h.top_le).count V = 0 := by
    rcases hd with he | hlt
    · exact count_zero_of_death_eq _ he
    · refine hzero _ ⟨h.left_le, h.right_le, h.bottom_le.trans S.bottom_le_top, le_rfl⟩ ?_
      exact fun hp => hlt.not_ge hp.2.1
  have h₁ := R.count_splitBirth hV h.left_le (S.left_le_right.trans h.right_le)
  have h₂ := R₁.count_splitBirth hV S.left_le_right h.right_le
  have h₃ := R₂.count_splitDeath hV h.bottom_le (S.bottom_le_top.trans h.top_le)
  have h₄ := R₃.count_splitDeath hV S.bottom_le_top h.top_le
  change R.count V = _ + R₁.count V at h₁
  change R₁.count V = R₂.count V + _ at h₂
  change R₂.count V = _ + R₃.count V at h₃
  change R₃.count V = S.count V + _ at h₄
  omega

private def restrictLower (side : PersistenceEndpointSide) (a b : ℝ≥0) : ℝ≥0 :=
  match side with
  | .before => max a b
  | .after => a

private def restrictUpper (side : PersistenceEndpointSide) (a b : ℝ≥0) : ℝ≥0 :=
  match side with
  | .before => a
  | .after => min a b

private theorem le_restrictLower (side : PersistenceEndpointSide) (a b : ℝ≥0) :
    a ≤ restrictLower side a b := by
  cases side
  · exact le_max_left _ _
  · rfl

private theorem restrictUpper_le (side : PersistenceEndpointSide) (a b : ℝ≥0) :
    restrictUpper side a b ≤ a := by
  cases side
  · rfl
  · exact min_le_left _ _

private theorem restrictLower_lt (side : PersistenceEndpointSide) {a b c x : ℝ≥0}
    (ha : a < x) (hb : side.InCell b c x) : restrictLower side a b < x := by
  cases side
  · exact max_lt ha hb.1
  · exact ha

private theorem lt_restrictUpper (side : PersistenceEndpointSide) {a b c x : ℝ≥0}
    (ha : x < a) (hb : side.InCell b c x) : x < restrictUpper side a c := by
  cases side
  · exact ha
  · exact lt_min ha hb.2

private theorem exists_corner_subrectangle (R : PersistenceDiagramRectangle) {p : ℝ≥0 × ℝ≥0}
    (hleft : 0 < R.left) (hp : p ∈ R.closedRectangle) (b d : PersistenceEndpointSide)
    (hb : R.ContainsDecorated p b d) :
    ∃ (S : PersistenceDiagramRectangle) (hS : S.Contains p),
      (S.corner hS b d).IsSubrectangle (R.cornerClosed hp b d) := by
  have hpd := hp.1.2.trans_lt (R.right_lt_bottom.trans_le hp.2.1)
  obtain ⟨r, hr, hr'⟩ := exists_between hpd
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  have ht : p.2 < p.2 + 1 := lt_add_of_pos_right _ zero_lt_one
  have h₁ := restrictLower_lt b (hleft.trans_le hp.1.1) hb.1
  have h₂ := lt_restrictUpper b hr hb.1
  have h₃ := restrictLower_lt d hs' hb.2
  have h₄ := lt_restrictUpper d ht hb.2
  let S : PersistenceDiagramRectangle :=
    ⟨restrictLower b 0 R.left, restrictUpper b r R.right, restrictLower d s R.bottom,
      restrictUpper d (p.2 + 1) R.top, h₁.le.trans h₂.le,
      (restrictUpper_le b r R.right).trans_lt (hs.trans_le (le_restrictLower d s R.bottom)),
      h₃.le.trans h₄.le⟩
  refine ⟨S, ⟨h₁, h₂, h₃, h₄⟩, ?_⟩
  cases b <;> cases d
  · exact ⟨le_max_right _ _, le_rfl, le_max_right _ _, le_rfl⟩
  · exact ⟨le_max_right _ _, le_rfl, le_rfl, min_le_right _ _⟩
  · exact ⟨le_rfl, min_le_right _ _, le_max_right _ _, le_rfl⟩
  · exact ⟨le_rfl, min_le_right _ _, le_rfl, min_le_right _ _⟩

/-- A corner of a positive-left rectangle containing at most one support point
counts exactly that point's decoration when it belongs to the rectangle. -/
theorem count_cornerClosed_eq_decorated_of_unique (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ R.closedRectangle)
    (huniq : ∀ q ∈ R.pointSupport V, q = p) (b d : PersistenceEndpointSide) :
    (R.cornerClosed hp b d).count V =
      if R.ContainsDecorated p b d then persistenceDecoratedPointMultiplicity V p b d else 0 := by
  have hCR := R.cornerClosed_isSubrectangle hp b d
  by_cases h : R.ContainsDecorated p b d
  · rw [ite_eq_left h]
    obtain ⟨S, hS, hSC⟩ := exists_corner_subrectangle R hleft hp b d h
    obtain ⟨T, hT, hTm, hTS⟩ :=
      exists_nested_corner_count_eq_persistenceDecoratedPointMultiplicity V hV hS b d
    have hnest := (hTS.cornerClosed hT.mem_closedRectangle hS.mem_closedRectangle b d).trans hSC
    change (T.corner hT b d).IsSubrectangle (R.cornerClosed hp b d) at hnest
    rw [← hTm]
    refine count_eq_count_of_nested_no_other_support hV (hleft.trans_le hCR.left_le) hnest
      (fun q hq => huniq q ⟨hCR.closedRectangle_subset hq.1, hq.2⟩) ?_ ?_ ?_ ?_
    · cases b <;> cases d
      · exact Or.inr hT.1
      · exact Or.inr hT.1
      · exact Or.inl rfl
      · exact Or.inl rfl
    · cases b <;> cases d
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hT.2.1
      · exact Or.inr hT.2.1
    · cases d
      · cases b <;> exact Or.inr hT.2.2.1
      · exact Or.inl rfl
    · cases d
      · exact Or.inl rfl
      · cases b <;> exact Or.inr hT.2.2.2
  · rw [ite_eq_right h]
    by_cases hb : b.InCell R.left R.right p.1
    · have hd : ¬d.InCell R.bottom R.top p.2 := fun hd => h ⟨hb, hd⟩
      cases d
      · have he : R.bottom = p.2 := hp.2.1.antisymm (le_of_not_gt fun hh => hd ⟨hh, hp.2.2⟩)
        cases b <;> exact count_zero_of_death_eq _ he
      · have he : p.2 = R.top := hp.2.2.antisymm (le_of_not_gt fun hh => hd ⟨hp.2.1, hh⟩)
        cases b <;> exact count_zero_of_death_eq _ he
    · cases b
      · have he : R.left = p.1 := hp.1.1.antisymm (le_of_not_gt fun hh => hb ⟨hh, hp.1.2⟩)
        cases d <;> exact count_zero_of_birth_eq _ he
      · have he : p.1 = R.right := hp.1.2.antisymm (le_of_not_gt fun hh => hb ⟨hp.1.1, hh⟩)
        cases d <;> exact count_zero_of_birth_eq _ he

/-- Total multiplicity of the four possible decorations belonging to the rectangle at a point. -/
def decoratedContribution (V : ℝ≥0 ⥤ ModuleCat k) (R : PersistenceDiagramRectangle)
    (p : ℝ≥0 × ℝ≥0) : ℕ :=
  ((if R.ContainsDecorated p .before .before then
      persistenceDecoratedPointMultiplicity V p .before .before else 0) +
    (if R.ContainsDecorated p .before .after then
      persistenceDecoratedPointMultiplicity V p .before .after else 0)) +
  ((if R.ContainsDecorated p .after .before then
      persistenceDecoratedPointMultiplicity V p .after .before else 0) +
    (if R.ContainsDecorated p .after .after then
      persistenceDecoratedPointMultiplicity V p .after .after else 0))

theorem count_eq_decoratedContribution_of_unique (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    {p : ℝ≥0 × ℝ≥0} (hp : p ∈ R.closedRectangle)
    (huniq : ∀ q ∈ R.pointSupport V, q = p) :
    R.count V = R.decoratedContribution V p := by
  rw [R.count_eq_cornerClosed_add hV hp]
  simp only [decoratedContribution, R.count_cornerClosed_eq_decorated_of_unique hV hleft hp huniq]


private theorem sum_of_clean_split {R R₁ R₂ : PersistenceDiagramRectangle}
    {s : Finset (ℝ≥0 × ℝ≥0)} (coord : ℝ≥0 × ℝ≥0 → ℝ≥0) {t : ℝ≥0}
    {p q : ℝ≥0 × ℝ≥0} (hp : p ∈ s) (hq : q ∈ s) (hpt : coord p < t) (hqt : t < coord q)
    (ih : ∀ s' ⊂ s, ∀ R' : PersistenceDiagramRectangle, 0 < R'.left →
      (∀ z, z ∈ s' ↔ z ∈ R'.pointSupport V) → R'.count V = ∑ z ∈ s', R'.decoratedContribution V z)
    (hcount : R.count V = R₁.count V + R₂.count V)
    (h₁ : 0 < R₁.left) (h₂ : 0 < R₂.left)
    (hs₁ : ∀ z, z ∈ s ∧ coord z < t ↔ z ∈ R₁.pointSupport V)
    (hs₂ : ∀ z, z ∈ s ∧ ¬ coord z < t ↔ z ∈ R₂.pointSupport V)
    (hc₁ : ∀ z ∈ s, coord z < t → R₁.decoratedContribution V z = R.decoratedContribution V z)
    (hc₂ : ∀ z ∈ s, ¬ coord z < t → R₂.decoratedContribution V z = R.decoratedContribution V z) :
    R.count V = ∑ z ∈ s, R.decoratedContribution V z := by
  classical
  let s₁ := s.filter fun z => coord z < t
  let s₂ := s.filter fun z => ¬ coord z < t
  have hsub₁ : s₁ ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he =>
    hqt.not_gt (Finset.mem_filter.mp (he ▸ hq : q ∈ s₁)).2⟩
  have hsub₂ : s₂ ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he =>
    (Finset.mem_filter.mp (he ▸ hp : p ∈ s₂)).2 hpt⟩
  rw [hcount, ih s₁ hsub₁ R₁ h₁ (fun z => Finset.mem_filter.trans (hs₁ z)),
    ih s₂ hsub₂ R₂ h₂ (fun z => Finset.mem_filter.trans (hs₂ z))]
  have he₁ : ∑ z ∈ s₁, R₁.decoratedContribution V z = ∑ z ∈ s₁, R.decoratedContribution V z :=
    Finset.sum_congr rfl fun z hz => hc₁ z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  have he₂ : ∑ z ∈ s₂, R₂.decoratedContribution V z = ∑ z ∈ s₂, R.decoratedContribution V z :=
    Finset.sum_congr rfl fun z hz => hc₂ z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  rw [he₁, he₂]
  exact Finset.sum_filter_add_sum_filter_not s _ _

private theorem count_eq_sum_decoratedContribution_of_pointSupport (hV : IsQTamePersistenceModule V)
    (s : Finset (ℝ≥0 × ℝ≥0)) (R : PersistenceDiagramRectangle) (hleft : 0 < R.left)
    (hs : ∀ p, p ∈ s ↔ p ∈ R.pointSupport V) :
    R.count V = ∑ p ∈ s, R.decoratedContribution V p := by
  classical
  revert R
  refine s.strongInductionOn ?_
  intro s ih R hleft hs
  by_cases h : s.Nonempty
  · obtain ⟨p, hp⟩ := h
    by_cases hpair : ∃ q ∈ s, q ≠ p
    · obtain ⟨q, hq, hpq⟩ := hpair
      have hpR := ((hs p).mp hp).1
      have hqR := ((hs q).mp hq).1
      by_cases hb : p.1 = q.1
      · have hd : p.2 ≠ q.2 := fun he => hpq (Prod.ext hb.symm he.symm)
        wlog hlt : p.2 < q.2 generalizing p q
        · exact this q hq p hp hpq.symm hqR hpR hb.symm hd.symm
            (lt_of_le_of_ne (le_of_not_gt hlt) hd.symm)
        obtain ⟨t, ⟨hpt, hqt⟩, ht⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset (s.image Prod.snd)
        have ht₁ := hpR.2.1.trans hpt.le
        have ht₂ := hqt.le.trans hqR.2.2
        have hne : ∀ z ∈ s, z.2 ≠ t := fun z hz he => ht (Finset.mem_image.mpr ⟨z, hz, he⟩)
        refine sum_of_clean_split Prod.snd hp hq hpt hqt ih
          (R.count_splitDeath hV ht₁ ht₂) hleft hleft ?_ ?_ ?_ ?_
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨hc.1, hc.2.1, hzt.le⟩, hpos⟩
          · intro hmem
            let S := R.splitDeathLower t ht₁
            have hn : S.IsSubrectangle R := ⟨le_rfl, le_rfl, le_rfl, ht₂⟩
            have hz := (hs z).mpr ⟨hn.closedRectangle_subset hmem.1, hmem.2⟩
            exact ⟨hz, lt_of_le_of_ne hmem.1.2.2 (hne z hz)⟩
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨hc.1, le_of_not_gt hzt, hc.2.2⟩, hpos⟩
          · intro hmem
            let S := R.splitDeathUpper t ht₁ ht₂
            have hn : S.IsSubrectangle R := ⟨le_rfl, le_rfl, ht₁, le_rfl⟩
            exact ⟨(hs z).mpr ⟨hn.closedRectangle_subset hmem.1, hmem.2⟩, hmem.1.2.1.not_gt⟩
        · intro z hz hzt
          have hu : z.2 < R.top := hzt.trans_le ht₂
          simp [decoratedContribution, ContainsDecorated, PersistenceEndpointSide.InCell,
            splitDeathLower, hzt, hzt.le, hu, hu.le]
        · intro z hz hzt
          have hlt' := lt_of_le_of_ne (le_of_not_gt hzt) (hne z hz).symm
          have hl : R.bottom < z.2 := ht₁.trans_lt hlt'
          simp [decoratedContribution, ContainsDecorated, PersistenceEndpointSide.InCell,
            splitDeathUpper, hlt', hlt'.le, hl, hl.le]
      · wlog hlt : p.1 < q.1 generalizing p q
        · exact this q hq p hp hpq.symm hqR hpR (Ne.symm hb)
            (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hb))
        obtain ⟨t, ⟨hpt, hqt⟩, ht⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset (s.image Prod.fst)
        have ht₁ := hpR.1.1.trans_lt hpt
        have ht₂ := hqt.le.trans hqR.1.2
        have hne : ∀ z ∈ s, z.1 ≠ t := fun z hz he => ht (Finset.mem_image.mpr ⟨z, hz, he⟩)
        refine sum_of_clean_split Prod.fst hp hq hpt hqt ih
          (R.count_splitBirth hV ht₁.le ht₂) hleft (hleft.trans ht₁) ?_ ?_ ?_ ?_
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨⟨hc.1.1, hzt.le⟩, hc.2⟩, hpos⟩
          · intro hmem
            let S := R.splitBirthLower t ht₁.le ht₂
            have hn : S.IsSubrectangle R := ⟨le_rfl, ht₂, le_rfl, le_rfl⟩
            have hz := (hs z).mpr ⟨hn.closedRectangle_subset hmem.1, hmem.2⟩
            exact ⟨hz, lt_of_le_of_ne hmem.1.1.2 (hne z hz)⟩
        · intro z
          constructor
          · intro ⟨hz, hzt⟩
            obtain ⟨hc, hpos⟩ := (hs z).mp hz
            exact ⟨⟨⟨le_of_not_gt hzt, hc.1.2⟩, hc.2⟩, hpos⟩
          · intro hmem
            let S := R.splitBirthUpper t ht₂
            have hn : S.IsSubrectangle R := ⟨ht₁.le, le_rfl, le_rfl, le_rfl⟩
            exact ⟨(hs z).mpr ⟨hn.closedRectangle_subset hmem.1, hmem.2⟩, hmem.1.1.1.not_gt⟩
        · intro z hz hzt
          have hu : z.1 < R.right := hzt.trans_le ht₂
          simp [decoratedContribution, ContainsDecorated, PersistenceEndpointSide.InCell,
            splitBirthLower, hzt, hzt.le, hu, hu.le]
        · intro z hz hzt
          have hlt' := lt_of_le_of_ne (le_of_not_gt hzt) (hne z hz).symm
          have hl : R.left < z.1 := ht₁.le.trans_lt hlt'
          simp [decoratedContribution, ContainsDecorated, PersistenceEndpointSide.InCell,
            splitBirthUpper, hlt', hlt'.le, hl, hl.le]
    · have hsingle : ∀ q ∈ s, q = p := fun q hq => not_ne_iff.mp fun he => hpair ⟨q, hq, he⟩
      obtain rfl : s = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, hsingle⟩
      rw [Finset.sum_singleton]
      exact R.count_eq_decoratedContribution_of_unique hV hleft ((hs p).mp hp).1
        fun q hq => hsingle q ((hs q).mpr hq)
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty]
    exact count_zero_of_no_support hV R hleft (fun p hp => h ⟨p, (hs p).mpr hp⟩)

/-- A separated rectangle with positive left edge counts the total decorated
multiplicity assigned to it, including when any of its cuts passes through points. -/
theorem count_eq_sum_decoratedContribution (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) (hleft : 0 < R.left) :
    R.count V = ∑ p ∈ (R.finite_pointSupport hV hleft).toFinset, R.decoratedContribution V p := by
  classical
  exact count_eq_sum_decoratedContribution_of_pointSupport hV _ R hleft
    (fun _ => (R.finite_pointSupport hV hleft).mem_toFinset)

end PersistenceDiagramRectangle
end MetricReconstruction
