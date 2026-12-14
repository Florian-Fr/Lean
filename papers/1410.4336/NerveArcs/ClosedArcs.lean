module

public import NerveArcs.Arcs
public import NerveArcs.DiscreteArcs

/-!
# Closed circular arcs and endpoint domination

Clockwise coordinates in `[0,1)` define closed and half-open arcs on `ℝ/ℤ`.
The three endpoint criteria of Lemma 9.1 of arXiv:1410.4336 imply domination
in the nerve, including arcs reduced to a single point.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex

namespace NerveArcs

/-- Clockwise distance from `a` to `x`, represented in `[0,1)`. -/
def arcCoord (a x : UnitAddCircle) : ℝ := cutLift 0 (x - a)

theorem arcCoord_mem (a x : UnitAddCircle) : arcCoord a x ∈ Ico (0 : ℝ) 1 := by
  simpa [arcCoord] using cutLift_mem 0 (x - a)

@[simp] theorem coe_arcCoord (a x : UnitAddCircle) : (arcCoord a x : UnitAddCircle) = x - a :=
  coe_cutLift 0 (x - a)

@[simp] theorem cutLift_zero : cutLift 0 (0 : UnitAddCircle) = 0 := by
  simpa using cutLift_coe (show (0 : ℝ) ∈ Ico 0 (0 + 1) by constructor <;> norm_num)

@[simp] theorem arcCoord_self (a : UnitAddCircle) : arcCoord a a = 0 := by
  simp [arcCoord]

theorem arcCoord_eq_zero_iff (a x : UnitAddCircle) : arcCoord a x = 0 ↔ x = a := by
  constructor
  · intro h
    have hc := congrArg (fun t : ℝ => (t : UnitAddCircle)) h
    simpa only [coe_arcCoord, AddCircle.coe_zero, sub_eq_zero] using hc
  · rintro rfl
    simp

/-- The closed clockwise arc `[a,b]`, with `[a,a] = {a}`. -/
def closedArc (a b : UnitAddCircle) : Set UnitAddCircle := {x | arcCoord a x ≤ arcCoord a b}

/-- The half-open clockwise arc `[a,b)`. -/
def clockwiseIco (a b : UnitAddCircle) : Set UnitAddCircle := {x | arcCoord a x < arcCoord a b}

/-- The half-open clockwise arc `(a,b]`. -/
def clockwiseIoc (a b : UnitAddCircle) : Set UnitAddCircle :=
  {x | 0 < arcCoord a x ∧ arcCoord a x ≤ arcCoord a b}

theorem mem_closedArc_left (a b : UnitAddCircle) : a ∈ closedArc a b := by
  simpa [closedArc] using (arcCoord_mem a b).1

theorem mem_closedArc_right (a b : UnitAddCircle) : b ∈ closedArc a b := by
  change arcCoord a b ≤ arcCoord a b
  exact le_rfl

theorem closedArc_nonempty (a b : UnitAddCircle) : (closedArc a b).Nonempty :=
  ⟨a, mem_closedArc_left a b⟩

@[simp] theorem closedArc_self (a : UnitAddCircle) : closedArc a a = {a} := by
  ext x
  change arcCoord a x ≤ arcCoord a a ↔ x = a
  rw [arcCoord_self, ← arcCoord_eq_zero_iff]
  exact ⟨fun h => le_antisymm h (arcCoord_mem a x).1, fun h => h.le⟩

/-- Translating all three points preserves closed-arc membership. -/
theorem mem_closedArc_sub_iff (a b x o : UnitAddCircle) :
    x - o ∈ closedArc (a - o) (b - o) ↔ x ∈ closedArc a b := by
  simp only [closedArc, mem_ofPred_eq, arcCoord]
  have h₁ : x - o - (a - o) = x - a := by abel
  have h₂ : b - o - (a - o) = b - a := by abel
  rw [h₁, h₂]

/-- The representative of the difference of two representatives in `[0,1)`. -/
theorem cutLift_sub_coe {A X : ℝ} (hA : A ∈ Ico (0 : ℝ) 1)
    (hX : X ∈ Ico (0 : ℝ) 1) :
    cutLift 0 ((X : UnitAddCircle) - (A : UnitAddCircle)) =
      if A ≤ X then X - A else X - A + 1 := by
  by_cases h : A ≤ X
  · rw [ite_eq_left h, ← AddCircle.coe_sub]
    exact cutLift_coe ⟨sub_nonneg.mpr h, by linarith [hX.2, hA.1]⟩
  · rw [ite_eq_right h]
    have he : ((X - A + 1 : ℝ) : UnitAddCircle) = (X : UnitAddCircle) - (A : UnitAddCircle) := by
      simp
    rw [← he]
    exact cutLift_coe ⟨by linarith [hX.1, hA.2], by linarith⟩

/-- Closed-arc membership in representatives, including arcs crossing zero. -/
theorem mem_closedArc_coe_iff {A B X : ℝ}
    (hA : A ∈ Ico (0 : ℝ) 1) (hB : B ∈ Ico (0 : ℝ) 1)
    (hX : X ∈ Ico (0 : ℝ) 1) :
    (X : UnitAddCircle) ∈ closedArc (A : UnitAddCircle) (B : UnitAddCircle) ↔
      if A ≤ B then A ≤ X ∧ X ≤ B else A ≤ X ∨ X ≤ B := by
  change cutLift 0 ((X : UnitAddCircle) - (A : UnitAddCircle)) ≤
    cutLift 0 ((B : UnitAddCircle) - (A : UnitAddCircle)) ↔ _
  rw [cutLift_sub_coe hA hX, cutLift_sub_coe hA hB]
  split_ifs <;> grind

/-- Closed-arc membership after cutting at any chosen point. -/
theorem mem_closedArc_iff_coords (o a b x : UnitAddCircle) :
    x ∈ closedArc a b ↔
      if arcCoord o a ≤ arcCoord o b then
        arcCoord o a ≤ arcCoord o x ∧ arcCoord o x ≤ arcCoord o b
      else arcCoord o a ≤ arcCoord o x ∨ arcCoord o x ≤ arcCoord o b := by
  rw [← mem_closedArc_sub_iff a b x o]
  simpa only [coe_arcCoord] using
    mem_closedArc_coe_iff (arcCoord_mem o a) (arcCoord_mem o b) (arcCoord_mem o x)

theorem mem_clockwiseIoc_sub_iff (a b x o : UnitAddCircle) :
    x - o ∈ clockwiseIoc (a - o) (b - o) ↔ x ∈ clockwiseIoc a b := by
  simp only [clockwiseIoc, mem_ofPred_eq, arcCoord]
  have h₁ : x - o - (a - o) = x - a := by abel
  have h₂ : b - o - (a - o) = b - a := by abel
  rw [h₁, h₂]

/-- A half-open arc which does not cross the chosen cut is an ordinary real interval. -/
theorem mem_clockwiseIoc_iff_coords (o a b x : UnitAddCircle)
    (hab : arcCoord o a ≤ arcCoord o b) :
    x ∈ clockwiseIoc a b ↔
      arcCoord o a < arcCoord o x ∧ arcCoord o x ≤ arcCoord o b := by
  have hc {A B X : ℝ} (hA : A ∈ Ico (0 : ℝ) 1) (hB : B ∈ Ico (0 : ℝ) 1)
      (hX : X ∈ Ico (0 : ℝ) 1) (hAB : A ≤ B) :
      (X : UnitAddCircle) ∈ clockwiseIoc (A : UnitAddCircle) (B : UnitAddCircle) ↔
        A < X ∧ X ≤ B := by
    change (0 < cutLift 0 ((X : UnitAddCircle) - (A : UnitAddCircle)) ∧
      cutLift 0 ((X : UnitAddCircle) - (A : UnitAddCircle)) ≤
        cutLift 0 ((B : UnitAddCircle) - (A : UnitAddCircle))) ↔ _
    rw [cutLift_sub_coe hA hX, cutLift_sub_coe hA hB, ite_eq_left hAB]
    split_ifs <;> grind
  rw [← mem_clockwiseIoc_sub_iff a b x o]
  simpa only [coe_arcCoord] using
    hc (arcCoord_mem o a) (arcCoord_mem o b) (arcCoord_mem o x) hab

/-- A closed clockwise arc is the image of a compact real interval. -/
theorem closedArc_eq_image (a b : UnitAddCircle) :
    closedArc a b = (fun t : ℝ => (t : UnitAddCircle)) ''
      Icc (cutLift 0 a) (cutLift 0 a + arcCoord a b) := by
  ext x
  constructor
  · intro hx
    change arcCoord a x ≤ arcCoord a b at hx
    refine ⟨cutLift 0 a + arcCoord a x, ?_, ?_⟩
    · exact ⟨by linarith [(arcCoord_mem a x).1], by linarith⟩
    · simp
  · rintro ⟨t, ht, rfl⟩
    have hmem : t - cutLift 0 a ∈ Ico (0 : ℝ) (0 + 1) := by
      constructor
      · linarith [ht.1]
      · linarith [ht.2, (arcCoord_mem a b).2]
    change cutLift 0 ((t : UnitAddCircle) - a) ≤ arcCoord a b
    have he : ((t - cutLift 0 a : ℝ) : UnitAddCircle) = (t : UnitAddCircle) - a := by simp
    rw [← he, cutLift_coe hmem]
    linarith [ht.2]

theorem isArc_closedArc (a b : UnitAddCircle) : IsArc (closedArc a b) := by
  refine ⟨Icc (cutLift 0 a) (cutLift 0 a + arcCoord a b), ?_, ordConnected_Icc,
    closedArc_eq_image a b⟩
  exact nonempty_Icc.mpr (by linarith [(arcCoord_mem a b).1])

theorem isCompact_closedArc (a b : UnitAddCircle) : IsCompact (closedArc a b) := by
  rw [closedArc_eq_image]
  exact isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))

theorem isClosed_closedArc (a b : UnitAddCircle) : IsClosed (closedArc a b) :=
  (isCompact_closedArc a b).isClosed

/-- The relation `[a,b] ≼ [c,d]` of Section 9: `a ≼ c ≼ b ≼ d ≺ a`. -/
def ArcLE (a b c d : UnitAddCircle) : Prop :=
  arcCoord a c ≤ arcCoord a b ∧ arcCoord a b ≤ arcCoord a d ∧ 0 < arcCoord a d

/-- The nerve of a family of closed circular arcs. -/
abbrev closedArcNerve {ι : Type*} (a b : ι → UnitAddCircle) : AbstractSimplicialComplex ι :=
  nerve (fun i => closedArc (a i) (b i)) (fun i => closedArc_nonempty (a i) (b i))

theorem mem_closedArcNerve {ι : Type*} {a b : ι → UnitAddCircle} {s : Finset ι} :
    s ∈ closedArcNerve a b ↔
      s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ closedArc (a i) (b i) := by
  rw [mem_nerve_iff]
  simp only [Set.Nonempty, Set.mem_iInter₂]

/-- Comparing clockwise distances to a common endpoint identifies the shorter subarc. -/
theorem arcCoord_sub_of_le {a b x : UnitAddCircle} (h : arcCoord b x ≤ arcCoord a x) :
    arcCoord a b = arcCoord a x - arcCoord b x := by
  have hm : arcCoord a x - arcCoord b x ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨sub_nonneg.mpr h, by linarith [(arcCoord_mem a x).2, (arcCoord_mem b x).1]⟩
  have he : ((arcCoord a x - arcCoord b x : ℝ) : UnitAddCircle) = b - a := by
    simp only [AddCircle.coe_sub, coe_arcCoord]
    abel
  unfold arcCoord
  rw [← he]
  exact cutLift_coe hm

/-- Every nonempty intersection of finitely many closed circular arcs contains one
of their opening endpoints. -/
theorem exists_closedArc_start_mem_intersection {ι : Type*} {a b : ι → UnitAddCircle}
    {s : Finset ι} (hs : s.Nonempty) {x : UnitAddCircle}
    (hx : ∀ i ∈ s, x ∈ closedArc (a i) (b i)) :
    ∃ j ∈ s, ∀ i ∈ s, a j ∈ closedArc (a i) (b i) := by
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun i => arcCoord (a i) x) hs
  refine ⟨j, hj, fun i hi => ?_⟩
  change arcCoord (a i) (a j) ≤ arcCoord (a i) (b i)
  rw [arcCoord_sub_of_le (hmin i hi)]
  have hxi : arcCoord (a i) x ≤ arcCoord (a i) (b i) := hx i hi
  linarith [(arcCoord_mem (a j) x).1]

/-- **Lemma 9.1(a) of arXiv:1410.4336.** Containment of arcs gives domination. -/
theorem lemma_9_1_a {ι : Type*} (a b : ι → UnitAddCircle) {i j : ι} (hij : i ≠ j)
    (h : closedArc (a i) (b i) ⊆ closedArc (a j) (b j)) :
    Dominated (closedArcNerve a b) i j := by
  classical
  refine ⟨hij, fun s hs hi => ?_⟩
  obtain ⟨-, x, hx⟩ := mem_closedArcNerve.mp hs
  refine mem_closedArcNerve.mpr ⟨Finset.insert_nonempty _ _, x, ?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact h (hx i hi)
  · exact hx k hk

/-- **Lemma 9.1(b) of arXiv:1410.4336.** If no closing endpoint intervenes between
the two opening endpoints, adjoining the later arc preserves every face. -/
theorem lemma_9_1_b {ι : Type*} (a b : ι → UnitAddCircle) {i j : ι} (hij : i ≠ j)
    (h : ArcLE (a i) (b i) (a j) (b j))
    (hend : ∀ k, b k ∉ clockwiseIco (a i) (a j)) :
    Dominated (closedArcNerve a b) i j := by
  classical
  refine ⟨hij, fun s hs hi => ?_⟩
  obtain ⟨-, x, hx⟩ := mem_closedArcNerve.mp hs
  by_cases hxj : x ∈ closedArc (a j) (b j)
  · refine mem_closedArcNerve.mpr ⟨Finset.insert_nonempty _ _, x, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hxj
    · exact hx k hk
  · have hxi : arcCoord (a i) x ≤ arcCoord (a i) (b i) := hx i hi
    rw [mem_closedArc_iff_coords (a i) (a j) (b j) x,
      ite_eq_left (h.1.trans h.2.1)] at hxj
    have hxt : arcCoord (a i) x < arcCoord (a i) (a j) := by
      by_contra hge
      exact hxj ⟨by linarith, hxi.trans h.2.1⟩
    have hcommon : ∀ k ∈ s, a j ∈ closedArc (a k) (b k) := by
      intro k hk
      have hd : arcCoord (a i) (a j) ≤ arcCoord (a i) (b k) := by
        have he := hend k
        change ¬ arcCoord (a i) (b k) < arcCoord (a i) (a j) at he
        exact le_of_not_gt he
      have hkx := hx k hk
      rw [mem_closedArc_iff_coords (a i) (a k) (b k) x] at hkx
      rw [mem_closedArc_iff_coords (a i) (a k) (b k) (a j)]
      split_ifs at hkx ⊢
      · exact ⟨hkx.1.trans hxt.le, hd⟩
      · exact Or.inr hd
    refine mem_closedArcNerve.mpr ⟨Finset.insert_nonempty _ _, a j, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_closedArc_left _ _
    · exact hcommon k hk

/-- **Lemma 9.1(c) of arXiv:1410.4336.** The corresponding condition on opening
endpoints gives domination using the earlier closing endpoint as common witness. -/
theorem lemma_9_1_c {ι : Type*} (a b : ι → UnitAddCircle) {i j : ι} (hij : i ≠ j)
    (h : ArcLE (a j) (b j) (a i) (b i))
    (hstart : ∀ k, a k ∉ clockwiseIoc (b j) (b i)) :
    Dominated (closedArcNerve a b) i j := by
  classical
  refine ⟨hij, fun s hs hi => ?_⟩
  obtain ⟨-, x, hx⟩ := mem_closedArcNerve.mp hs
  by_cases hxj : x ∈ closedArc (a j) (b j)
  · refine mem_closedArcNerve.mpr ⟨Finset.insert_nonempty _ _, x, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hxj
    · exact hx k hk
  · have hxi := hx i hi
    rw [mem_closedArc_iff_coords (a j) (a i) (b i) x,
      ite_eq_left (h.1.trans h.2.1)] at hxi
    have hbx : arcCoord (a j) (b j) < arcCoord (a j) x := by
      exact lt_of_not_ge hxj
    have hcommon : ∀ k ∈ s, b j ∈ closedArc (a k) (b k) := by
      intro k hk
      have haout : arcCoord (a j) (a k) ≤ arcCoord (a j) (b j) ∨
          arcCoord (a j) (b i) < arcCoord (a j) (a k) := by
        have he := hstart k
        rw [mem_clockwiseIoc_iff_coords (a j) (b j) (b i) (a k) h.2.1] at he
        push Not at he
        by_cases hb : arcCoord (a j) (a k) ≤ arcCoord (a j) (b j)
        · exact Or.inl hb
        · exact Or.inr (he (by linarith))
      have hkx := hx k hk
      rw [mem_closedArc_iff_coords (a j) (a k) (b k) x] at hkx
      rw [mem_closedArc_iff_coords (a j) (a k) (b k) (b j)]
      split_ifs at hkx ⊢
      · refine ⟨?_, hbx.le.trans hkx.2⟩
        rcases haout with ha | ha
        · exact ha
        · linarith [hkx.1, hxi.2]
      · rcases haout with ha | ha
        · exact Or.inl ha
        · rcases hkx with hkx | hkx
          · linarith [hxi.2]
          · exact Or.inr (hbx.le.trans hkx)
    refine mem_closedArcNerve.mpr ⟨Finset.insert_nonempty _ _, b j, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_closedArc_right _ _
    · exact hcommon k hk

/-- **Lemma 9.1 of arXiv:1410.4336**, with all three alternatives. -/
theorem lemma_9_1 {ι : Type*} (a b : ι → UnitAddCircle) {i j : ι} (hij : i ≠ j)
    (h : closedArc (a i) (b i) ⊆ closedArc (a j) (b j) ∨
      (ArcLE (a i) (b i) (a j) (b j) ∧
        ∀ k, b k ∉ clockwiseIco (a i) (a j)) ∨
      (ArcLE (a j) (b j) (a i) (b i) ∧
        ∀ k, a k ∉ clockwiseIoc (b j) (b i))) :
    Dominated (closedArcNerve a b) i j := by
  rcases h with h | h | h
  · exact lemma_9_1_a a b hij h
  · exact lemma_9_1_b a b hij h.1 h.2
  · exact lemma_9_1_c a b hij h.1 h.2

end NerveArcs
