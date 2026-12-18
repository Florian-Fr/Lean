module

public import MetricReconstruction.PersistenceTameDiagramBox

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Interior point multiplicities of q-tame persistence

At a point with positive birth and finite death, the multiplicity is the least
count of a separated rectangle whose interior contains that point. Separating
finitely many such points by cuts bounds the total multiplicity by the
rectangle count.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal BigOperators

namespace MetricReconstruction

/-- A rectangle with finite endpoints and with birth range strictly below death range. -/
structure PersistenceDiagramRectangle where
  left : ℝ≥0
  right : ℝ≥0
  bottom : ℝ≥0
  top : ℝ≥0
  left_le_right : left ≤ right
  right_lt_bottom : right < bottom
  bottom_le_top : bottom ≤ top

namespace PersistenceDiagramRectangle

/-- Membership in the open interior of a rectangle. -/
def Contains (R : PersistenceDiagramRectangle) (p : ℝ≥0 × ℝ≥0) : Prop :=
  R.left < p.1 ∧ p.1 < R.right ∧ R.bottom < p.2 ∧ p.2 < R.top

variable {k : Type*} [Field k]

/-- The count of the associated half-open rectangle. -/
def count (R : PersistenceDiagramRectangle) (V : ℝ≥0 ⥤ ModuleCat k) : ℕ :=
  persistenceRectangleCount V R.left_le_right R.right_lt_bottom R.bottom_le_top

/-- The part of a rectangle whose birth coordinate is below the cut. -/
def splitBirthLower (R : PersistenceDiagramRectangle) (t : ℝ≥0)
    (ht₁ : R.left ≤ t) (ht₂ : t ≤ R.right) : PersistenceDiagramRectangle :=
  ⟨R.left, t, R.bottom, R.top, ht₁, ht₂.trans_lt R.right_lt_bottom, R.bottom_le_top⟩

/-- The part of a rectangle whose birth coordinate is above the cut. -/
def splitBirthUpper (R : PersistenceDiagramRectangle) (t : ℝ≥0)
    (ht : t ≤ R.right) : PersistenceDiagramRectangle :=
  ⟨t, R.right, R.bottom, R.top, ht, R.right_lt_bottom, R.bottom_le_top⟩

/-- The part of a rectangle whose death coordinate is below the cut. -/
def splitDeathLower (R : PersistenceDiagramRectangle) (t : ℝ≥0)
    (ht : R.bottom ≤ t) : PersistenceDiagramRectangle :=
  ⟨R.left, R.right, R.bottom, t, R.left_le_right, R.right_lt_bottom, ht⟩

/-- The part of a rectangle whose death coordinate is above the cut. -/
def splitDeathUpper (R : PersistenceDiagramRectangle) (t : ℝ≥0)
    (ht₁ : R.bottom ≤ t) (ht₂ : t ≤ R.top) : PersistenceDiagramRectangle :=
  ⟨R.left, R.right, t, R.top, R.left_le_right, R.right_lt_bottom.trans_le ht₁, ht₂⟩

/-- Rectangle counts are additive across a split of the birth range. -/
theorem count_splitBirth {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) {t : ℝ≥0} (h₁ : R.left ≤ t) (h₂ : t ≤ R.right) :
    R.count V = (R.splitBirthLower t h₁ h₂).count V + (R.splitBirthUpper t h₂).count V :=
  persistenceRectangleCount_add_birth hV h₁ h₂ R.right_lt_bottom R.bottom_le_top

/-- Rectangle counts are additive across a split of the death range. -/
theorem count_splitDeath {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) {t : ℝ≥0} (h₁ : R.bottom ≤ t) (h₂ : t ≤ R.top) :
    R.count V = (R.splitDeathLower t h₁).count V + (R.splitDeathUpper t h₁ h₂).count V :=
  persistenceRectangleCount_add_death hV R.left_le_right R.right_lt_bottom h₁ h₂

/-- Rectangle counts are monotone under nesting. -/
theorem count_mono {V : ℝ≥0 ⥤ ModuleCat k} (hV : IsQTamePersistenceModule V)
    {R S : PersistenceDiagramRectangle}
    (ha : S.left ≤ R.left) (hb : R.right ≤ S.right)
    (hc : S.bottom ≤ R.bottom) (hd : R.top ≤ S.top) :
    R.count V ≤ S.count V := by
  let S₁ := S.splitBirthUpper R.left (R.left_le_right.trans hb)
  let S₂ := S₁.splitBirthLower R.right R.left_le_right hb
  let S₃ := S₂.splitDeathUpper R.bottom hc (R.bottom_le_top.trans hd)
  have h₁ := S.count_splitBirth hV ha (R.left_le_right.trans hb)
  have h₂ := S₁.count_splitBirth hV R.left_le_right hb
  have h₃ := S₂.count_splitDeath hV hc (R.bottom_le_top.trans hd)
  have h₄ := S₃.count_splitDeath hV R.bottom_le_top hd
  change S.count V = _ + S₁.count V at h₁
  change S₁.count V = S₂.count V + _ at h₂
  change S₂.count V = _ + S₃.count V at h₃
  change S₃.count V = R.count V + _ at h₄
  omega

/-- Two interiors containing the same point admit a common smaller rectangle around it. -/
theorem exists_nested_of_contains {R S : PersistenceDiagramRectangle} {p : ℝ≥0 × ℝ≥0}
    (hR : R.Contains p) (hS : S.Contains p) :
    ∃ T : PersistenceDiagramRectangle, T.Contains p ∧
      R.left ≤ T.left ∧ T.right ≤ R.right ∧ R.bottom ≤ T.bottom ∧ T.top ≤ R.top ∧
      S.left ≤ T.left ∧ T.right ≤ S.right ∧ S.bottom ≤ T.bottom ∧ T.top ≤ S.top := by
  have h₁ : max R.left S.left < p.1 := max_lt hR.1 hS.1
  have h₂ : p.1 < min R.right S.right := lt_min hR.2.1 hS.2.1
  have h₃ : max R.bottom S.bottom < p.2 := max_lt hR.2.2.1 hS.2.2.1
  have h₄ : p.2 < min R.top S.top := lt_min hR.2.2.2 hS.2.2.2
  exact ⟨⟨max R.left S.left, min R.right S.right, max R.bottom S.bottom, min R.top S.top,
      h₁.le.trans h₂.le, (min_le_left _ _).trans_lt
        (R.right_lt_bottom.trans_le (le_max_left _ _)), h₃.le.trans h₄.le⟩,
    ⟨h₁, h₂, h₃, h₄⟩, le_max_left _ _, min_le_left _ _, le_max_left _ _,
    min_le_left _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _, min_le_right _ _⟩

end PersistenceDiagramRectangle

open PersistenceDiagramRectangle

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- The multiplicity of a finite diagram point, obtained by shrinking separated rectangles
around its undecorated coordinates. The multiplicity is zero if no such interior exists. -/
def persistencePointMultiplicity (p : ℝ≥0 × ℝ≥0) : ℕ :=
  sInf {n | ∃ R : PersistenceDiagramRectangle, R.Contains p ∧ R.count V = n}

theorem persistencePointMultiplicity_le_count {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) :
    persistencePointMultiplicity V p ≤ R.count V :=
  Nat.sInf_le ⟨R, hp, rfl⟩

theorem exists_count_eq_persistencePointMultiplicity {p : ℝ≥0 × ℝ≥0}
    (hp : ∃ R : PersistenceDiagramRectangle, R.Contains p) :
    ∃ R : PersistenceDiagramRectangle, R.Contains p ∧
      R.count V = persistencePointMultiplicity V p :=
  Nat.sInf_mem (by
    obtain ⟨R, hR⟩ := hp
    exact ⟨R.count V, R, hR, rfl⟩ : {n | ∃ R : PersistenceDiagramRectangle,
      R.Contains p ∧ R.count V = n}.Nonempty)

/-- A count realizing the multiplicity can be attained inside any containing rectangle. -/
theorem exists_nested_count_eq_persistencePointMultiplicity
    (hV : IsQTamePersistenceModule V) {R : PersistenceDiagramRectangle}
    {p : ℝ≥0 × ℝ≥0} (hp : R.Contains p) :
    ∃ S : PersistenceDiagramRectangle, S.Contains p ∧
      S.count V = persistencePointMultiplicity V p ∧
      R.left ≤ S.left ∧ S.right ≤ R.right ∧ R.bottom ≤ S.bottom ∧ S.top ≤ R.top := by
  obtain ⟨T, hT, he⟩ := exists_count_eq_persistencePointMultiplicity V ⟨R, hp⟩
  obtain ⟨S, hS, hRa, hRb, hRc, hRd, hTa, hTb, hTc, hTd⟩ :=
    exists_nested_of_contains hp hT
  refine ⟨S, hS, ?_, hRa, hRb, hRc, hRd⟩
  exact (count_mono hV hTa hTb hTc hTd).trans_eq he |>.antisymm
    (persistencePointMultiplicity_le_count V hS)

private theorem exists_clean_cut (s : Finset (ℝ≥0 × ℝ≥0)) (coord : ℝ≥0 × ℝ≥0 → ℝ≥0)
    {x y : ℝ≥0 × ℝ≥0} (hx : x ∈ s) (hy : y ∈ s) (hne : coord x ≠ coord y) :
    ∃ cut : ℝ≥0, (∀ z ∈ s, coord z ≠ cut) ∧
      (∃ z ∈ s, coord z < cut) ∧ (∃ z ∈ s, cut < coord z) := by
  classical
  obtain ⟨cut, hcut, hf⟩ := (Set.Ioo_infinite (min_lt_max.mpr hne)).exists_notMem_finset
    (s.image coord)
  refine ⟨cut, fun z hz h => hf (Finset.mem_image.mpr ⟨z, hz, h⟩), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, hx, (min_eq_left h.le) ▸ hcut.1⟩
    · exact ⟨y, hy, (min_eq_right h.le) ▸ hcut.1⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, hy, (max_eq_right h.le) ▸ hcut.2⟩
    · exact ⟨x, hx, (max_eq_left h.le) ▸ hcut.2⟩

private theorem sum_le_of_clean_cut
    (s : Finset (ℝ≥0 × ℝ≥0)) (coord : ℝ≥0 × ℝ≥0 → ℝ≥0) (cut : ℝ≥0)
    {R R₁ R₂ : PersistenceDiagramRectangle}
    (ih : ∀ t ⊂ s, ∀ Q : PersistenceDiagramRectangle, (∀ p ∈ t, Q.Contains p) →
      ∑ p ∈ t, persistencePointMultiplicity V p ≤ Q.count V)
    (hcut : ∀ z ∈ s, coord z ≠ cut)
    (h₁ : ∃ z ∈ s, coord z < cut) (h₂ : ∃ z ∈ s, cut < coord z)
    (hmem₁ : ∀ z ∈ s, coord z < cut → R₁.Contains z)
    (hmem₂ : ∀ z ∈ s, cut < coord z → R₂.Contains z)
    (hcount : R.count V = R₁.count V + R₂.count V) :
    ∑ p ∈ s, persistencePointMultiplicity V p ≤ R.count V := by
  classical
  let S₁ := s.filter fun p => coord p < cut
  let S₂ := s.filter fun p => ¬ coord p < cut
  have hs₁ : S₁ ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    rintro he
    obtain ⟨z, hz, h⟩ := h₂
    have hz' : z ∈ S₁ := by rwa [he]
    exact h.not_gt (Finset.mem_filter.mp hz').2
  have hs₂ : S₂ ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    rintro he
    obtain ⟨z, hz, h⟩ := h₁
    have hz' : z ∈ S₂ := by rwa [he]
    exact (Finset.mem_filter.mp hz').2 h
  have hn₁ (p) (hp : p ∈ S₁) : R₁.Contains p :=
    hmem₁ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hn₂ (p) (hp : p ∈ S₂) : R₂.Contains p := by
    obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
    exact hmem₂ p hp (lt_of_le_of_ne (le_of_not_gt h) (hcut p hp).symm)
  calc
    ∑ p ∈ s, persistencePointMultiplicity V p =
        (∑ p ∈ S₁, persistencePointMultiplicity V p) +
          (∑ p ∈ S₂, persistencePointMultiplicity V p) :=
      (Finset.sum_filter_add_sum_filter_not s (fun p => coord p < cut)
        (persistencePointMultiplicity V)).symm
    _ ≤ R₁.count V + R₂.count V :=
      add_le_add (ih S₁ hs₁ R₁ hn₁) (ih S₂ hs₂ R₂ hn₂)
    _ = R.count V := hcount.symm

/-- The total multiplicity of a finite collection of interior points is bounded by the
count of its containing rectangle. -/
theorem sum_persistencePointMultiplicity_le_count (hV : IsQTamePersistenceModule V)
    (s : Finset (ℝ≥0 × ℝ≥0)) (R : PersistenceDiagramRectangle)
    (hs : ∀ p ∈ s, R.Contains p) :
    ∑ p ∈ s, persistencePointMultiplicity V p ≤ R.count V := by
  classical
  revert R
  refine s.strongInductionOn ?_
  intro s ih R hs
  by_cases hpair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hpair
    by_cases hbirth : x.1 = y.1
    · have hdeath : x.2 ≠ y.2 := fun he => hxy (Prod.ext hbirth he)
      obtain ⟨cut, hcut, h₁, h₂⟩ := exists_clean_cut s Prod.snd hx hy hdeath
      have hc₁ : R.bottom ≤ cut := by
        obtain ⟨z, hz, h⟩ := h₁
        exact ((hs z hz).2.2.1.trans h).le
      have hc₂ : cut ≤ R.top := by
        obtain ⟨z, hz, h⟩ := h₂
        exact (h.trans (hs z hz).2.2.2).le
      refine sum_le_of_clean_cut V s Prod.snd cut ih hcut h₁ h₂ ?_ ?_
        (R.count_splitDeath hV hc₁ hc₂)
      · intro z hz h
        exact ⟨(hs z hz).1, (hs z hz).2.1, (hs z hz).2.2.1, h⟩
      · intro z hz h
        exact ⟨(hs z hz).1, (hs z hz).2.1, h, (hs z hz).2.2.2⟩
    · obtain ⟨cut, hcut, h₁, h₂⟩ := exists_clean_cut s Prod.fst hx hy hbirth
      have hc₁ : R.left ≤ cut := by
        obtain ⟨z, hz, h⟩ := h₁
        exact ((hs z hz).1.trans h).le
      have hc₂ : cut ≤ R.right := by
        obtain ⟨z, hz, h⟩ := h₂
        exact (h.trans (hs z hz).2.1).le
      refine sum_le_of_clean_cut V s Prod.fst cut ih hcut h₁ h₂ ?_ ?_
        (R.count_splitBirth hV hc₁ hc₂)
      · intro z hz h
        exact ⟨(hs z hz).1, h, (hs z hz).2.2⟩
      · intro z hz h
        exact ⟨h, (hs z hz).2⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have he : s = {x} := by
        ext y
        rw [Finset.mem_singleton]
        exact ⟨fun hy => of_not_not fun hn => hpair ⟨y, hy, x, hx, hn⟩, fun h => h ▸ hx⟩
      simpa [he] using persistencePointMultiplicity_le_count V (hs x hx)

/-- Positive-multiplicity points are finite in every separated open rectangle. -/
theorem finite_positive_persistencePointMultiplicity_in_rectangle
    (hV : IsQTamePersistenceModule V) (R : PersistenceDiagramRectangle) :
    {p | R.Contains p ∧ 0 < persistencePointMultiplicity V p}.Finite := by
  classical
  by_contra hi
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (R.count V + 1)
  have hn (p) (hp : p ∈ t) : R.Contains p ∧ 0 < persistencePointMultiplicity V p :=
    ht hp
  have hs := sum_persistencePointMultiplicity_le_count V hV t R (fun p hp => (hn p hp).1)
  have hc : t.card ≤ ∑ p ∈ t, persistencePointMultiplicity V p := by
    simpa using Finset.sum_le_sum (s := t) (f := fun _ => 1) (g := persistencePointMultiplicity V)
      (fun p hp => Nat.succ_le_of_lt (hn p hp).2)
  rw [hcard] at hc
  omega


theorem persistencePointMultiplicity_pos_imp {p : ℝ≥0 × ℝ≥0}
    (hp : 0 < persistencePointMultiplicity V p) : 0 < p.1 ∧ p.1 < p.2 := by
  have hex : ∃ R : PersistenceDiagramRectangle, R.Contains p := by
    by_contra! hn
    have he : {n : ℕ | ∃ R : PersistenceDiagramRectangle, R.Contains p ∧ R.count V = n} = ∅ := by
      ext n
      exact iff_false_intro (fun ⟨R, h, _⟩ => hn R h)
    rw [persistencePointMultiplicity, he, Nat.sInf_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨R, hR⟩ := hex
  exact ⟨zero_le.trans_lt hR.1, hR.2.1.trans (R.right_lt_bottom.trans hR.2.2.1)⟩

/-- A bounded window contains finitely many positive-multiplicity points whose distance in
scale from birth to death is bounded below by a positive constant. -/
theorem finite_positive_persistencePointMultiplicity_in_window
    (hV : IsQTamePersistenceModule V) (B D : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    {p : ℝ≥0 × ℝ≥0 | p.1 ≤ B ∧ p.2 ≤ D ∧ p.1 + η ≤ p.2 ∧
      0 < persistencePointMultiplicity V p}.Finite := by
  let q := η / 4
  have hq : 0 < q := div_pos hη (by norm_num)
  have hqmul : q * 4 = η := div_mul_cancel₀ _ (by norm_num)
  have hqq : q + q < η := by
    rw [← hqmul]
    exact_mod_cast (by nlinarith only [NNReal.coe_pos.mpr hq] : (q : ℝ) + q < q * 4)
  have hbounded (n : ℕ) :
      {p : ℝ≥0 × ℝ≥0 | p.1 < n * q ∧ p.2 ≤ D ∧ p.1 + η ≤ p.2 ∧
        0 < persistencePointMultiplicity V p}.Finite := by
    induction n with
    | zero => simp
    | succ n ih =>
      let a : ℝ≥0 := n * q - q
      let b : ℝ≥0 := (n + 1 : ℕ) * q
      let c : ℝ≥0 := b + q
      let d := max c (D + 1)
      have hb : b = n * q + q := by dsimp [b]; push_cast; ring
      have hab : a ≤ b := tsub_le_self.trans (by rw [hb]; exact le_self_add)
      let R : PersistenceDiagramRectangle :=
        ⟨a, b, c, d, hab, lt_add_of_pos_right _ hq, le_max_left _ _⟩
      refine (ih.union (finite_positive_persistencePointMultiplicity_in_rectangle V hV R)).subset ?_
      intro p hp
      obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
      by_cases hprev : p.1 < n * q
      · exact Or.inl ⟨hprev, hp₂, hp₃, hp₄⟩
      · have hn : (n : ℝ≥0) * q ≤ p.1 := le_of_not_gt hprev
        have ha : a < p.1 := by
          change (n : ℝ≥0) * q - q < p.1
          rcases eq_or_lt_of_le (zero_le : 0 ≤ (n : ℝ≥0) * q) with h | h
          · rw [← h, zero_tsub]
            exact (persistencePointMultiplicity_pos_imp V hp₄).1
          · exact (tsub_lt_self h hq).trans_le hn
        have hc : c < p.2 := by
          change b + q < p.2
          rw [hb, add_assoc]
          exact (add_lt_add_right hqq _).trans_le ((add_le_add hn le_rfl).trans hp₃)
        have hd : p.2 < d := hp₂.trans_lt ((lt_add_of_pos_right D zero_lt_one).trans_le (le_max_right _ _))
        exact Or.inr ⟨⟨ha, hp₁, hc, hd⟩, hp₄⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / q)
  have hB := (div_lt_iff₀ hq).mp hn
  exact (hbounded n).subset (fun p ⟨hp₁, hp₂, hp₃, hp₄⟩ =>
    ⟨hp₁.trans_lt hB, hp₂, hp₃, hp₄⟩)

/-- Labels for the positive-birth finite-death part of the diagram, with one label
for each unit of point multiplicity. -/
abbrev PersistenceInteriorDiagramLabel :=
  Σ p : {p : ℝ≥0 × ℝ≥0 // 0 < persistencePointMultiplicity V p},
    Fin (persistencePointMultiplicity V p.val)

/-- The bar represented by a label in the interior diagram. -/
def persistenceInteriorDiagramBar (j : PersistenceInteriorDiagramLabel V) : PersistenceBar :=
  ⟨j.1.val.1, j.1.val.2,
    ENNReal.coe_lt_coe.mpr (persistencePointMultiplicity_pos_imp V j.1.property).2⟩

theorem finite_persistenceInteriorDiagramLabels_in_window
    (hV : IsQTamePersistenceModule V) (B D : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    {j : PersistenceInteriorDiagramLabel V |
      (persistenceInteriorDiagramBar V j).birth ≤ B ∧
      (persistenceInteriorDiagramBar V j).death ≤ (D : ℝ≥0∞) ∧
      ((persistenceInteriorDiagramBar V j).birth + η : ℝ≥0) ≤
        (persistenceInteriorDiagramBar V j).death}.Finite := by
  let W := {p : ℝ≥0 × ℝ≥0 | p.1 ≤ B ∧ p.2 ≤ D ∧ p.1 + η ≤ p.2 ∧
    0 < persistencePointMultiplicity V p}
  have : Finite W := (finite_positive_persistencePointMultiplicity_in_window V hV B D hη).to_subtype
  let := Fintype.ofFinite W
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (β := Σ p : W, Fin (persistencePointMultiplicity V p.val))
    (fun ⟨j, hj⟩ => ⟨⟨j.1.val, hj.1, ENNReal.coe_le_coe.mp hj.2.1,
      ENNReal.coe_le_coe.mp hj.2.2, j.1.property⟩, j.2⟩) ?_
  rintro ⟨⟨⟨p, hp⟩, j⟩, hj⟩ ⟨⟨⟨q, hq⟩, l⟩, hl⟩ he
  have h : p = q := congrArg (fun x : Σ p : W, Fin (persistencePointMultiplicity V p.val) => x.1.val) he
  subst q
  injection he with _ hh
  cases hh
  rfl


end MetricReconstruction
