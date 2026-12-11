module

public import TopComb.Unknot.Collapse

@[expose] public section

/-!
# Shadows and sunny collapses

Zeeman's vocabulary for the proof of his Lemma 20 (*Seminar on combinatorial topology*, Ch. IV). Fix
a direction `e` ("up"). A point `a` lies **below** `b` if `b = a + t • e` with `t > 0`. The
**shadow** of `V` is the set of points below some point of `V`. An elementary collapse `X ↘ Y` is
**sunny** if no removed point lies in the shadow of `X`. A **sunny collapse** is a sequence of sunny
elementary collapses.

The **down-set** `↓V = {a | ∃ t ≥ 0, a + t • e ∈ V}` is `V` together with its shadow. It is
closed when `V` is compact. Zeeman's sets `Lᵢ = base ∪ X ∪ (shadow of Kᵢ)` are
`(base ∪ X ∪ ↓Kᵢ) ∩ P` in this notation.

## Main definitions

* `TopComb.Below e a b`, `TopComb.shadow e V`, `TopComb.downSet e V`.
* `TopComb.SimpleSunny e X Y`, `TopComb.SunnyCollapses e X Y`.

## Main results

* `TopComb.downSet_eq_union_shadow`: `↓V = V ∪ shadow e V`.
* `IsCompact.isClosed_downSet`: `↓V` is closed for compact `V`.
* `TopComb.shadow_mono`, `TopComb.downSet_mono`.
* `TopComb.SunnyCollapses.collapses`, `TopComb.SunnyCollapses.subset`.
* `TopComb.SimpleSunny.not_below`: a removed point lies below no point of the current set.
-/

noncomputable section

open Set Pointwise

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `a` lies strictly **below** `b` with respect to the direction `e`. -/
def Below (e a b : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ b = a + t • e

/-- The **shadow** of `V`: the points strictly below some point of `V`. -/
def shadow (e : E) (V : Set E) : Set E :=
  {a | ∃ b ∈ V, Below e a b}

/-- The **down-set** `↓V`: the points `a` with `a + t • e ∈ V` for some `t ≥ 0`. -/
def downSet (e : E) (V : Set E) : Set E :=
  {a | ∃ t : ℝ, 0 ≤ t ∧ a + t • e ∈ V}

theorem mem_shadow {e a : E} {V : Set E} :
    a ∈ shadow e V ↔ ∃ t : ℝ, 0 < t ∧ a + t • e ∈ V := by
  constructor
  · rintro ⟨b, hb, t, ht, rfl⟩
    exact ⟨t, ht, hb⟩
  · rintro ⟨t, ht, hb⟩
    exact ⟨_, hb, t, ht, rfl⟩

theorem subset_downSet (e : E) (V : Set E) : V ⊆ downSet e V :=
  fun a ha => ⟨0, le_rfl, by simpa using ha⟩

theorem shadow_subset_downSet (e : E) (V : Set E) : shadow e V ⊆ downSet e V := by
  intro a ha
  obtain ⟨t, ht, hb⟩ := mem_shadow.1 ha
  exact ⟨t, ht.le, hb⟩

theorem downSet_eq_union_shadow (e : E) (V : Set E) : downSet e V = V ∪ shadow e V := by
  refine Subset.antisymm (fun a ⟨t, ht, hb⟩ => ?_)
    (union_subset (subset_downSet e V) (shadow_subset_downSet e V))
  rcases ht.eq_or_lt with rfl | ht
  · left
    simpa using hb
  · exact Or.inr (mem_shadow.2 ⟨t, ht, hb⟩)

theorem shadow_mono (e : E) {V W : Set E} (h : V ⊆ W) : shadow e V ⊆ shadow e W :=
  fun _ ⟨b, hb, hab⟩ => ⟨b, h hb, hab⟩

theorem downSet_mono (e : E) {V W : Set E} (h : V ⊆ W) : downSet e V ⊆ downSet e W :=
  fun _ ⟨t, ht, hb⟩ => ⟨t, ht, h hb⟩

theorem shadow_union (e : E) (V W : Set E) :
    shadow e (V ∪ W) = shadow e V ∪ shadow e W := by
  ext a
  simp only [shadow, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨b, hb | hb, h⟩
    · exact Or.inl ⟨b, hb, h⟩
    · exact Or.inr ⟨b, hb, h⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, Or.inl hb, h⟩
    · exact ⟨b, Or.inr hb, h⟩

theorem downSet_union (e : E) (V W : Set E) :
    downSet e (V ∪ W) = downSet e V ∪ downSet e W := by
  rw [downSet_eq_union_shadow, downSet_eq_union_shadow, downSet_eq_union_shadow, shadow_union]
  ac_rfl

/-- `a` below `b` below `c` gives `a` below `c`. -/
theorem Below.trans {e a b c : E} (h₁ : Below e a b) (h₂ : Below e b c) : Below e a c := by
  obtain ⟨s, hs, rfl⟩ := h₁
  obtain ⟨t, ht, rfl⟩ := h₂
  exact ⟨s + t, add_pos hs ht, by rw [add_smul, add_assoc]⟩

/-- The down-set is downward closed. -/
theorem downSet_downward {e a b : E} {V : Set E} (hb : b ∈ downSet e V) (hab : Below e a b) :
    a ∈ downSet e V := by
  obtain ⟨t, ht, hv⟩ := hb
  obtain ⟨s, hs, rfl⟩ := hab
  exact ⟨s + t, by positivity, by rwa [add_smul, ← add_assoc]⟩

/-- The down-set of a compact set is closed: it is `V + (-[0, ∞)) • e`. -/
theorem _root_.IsCompact.isClosed_downSet [FiniteDimensional ℝ E] {e : E} {V : Set E}
    (hV : IsCompact V) : IsClosed (downSet e V) := by
  by_cases he : e = 0
  · subst he
    have : downSet (0 : E) V = V := by
      ext a
      simp only [downSet, smul_zero, add_zero, mem_ofPred_eq]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, le_rfl, h⟩⟩
    rw [this]
    exact hV.isClosed
  have hemb : Topology.IsClosedEmbedding fun t : ℝ => t • e :=
    isClosedEmbedding_smul_left he
  have hcone : IsClosed ((fun t : ℝ => t • e) '' Iic 0) := hemb.isClosedMap _ isClosed_Iic
  have : downSet e V = V + (fun t : ℝ => t • e) '' Iic 0 := by
    ext a
    simp only [downSet, mem_ofPred_eq, Set.mem_add, mem_image, mem_Iic]
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨_, hv, _, ⟨-t, by linarith, rfl⟩, by rw [neg_smul, add_neg_cancel_right]⟩
    · rintro ⟨v, hv, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨-t, by linarith, by rwa [neg_smul, add_neg_cancel_right]⟩
  rw [this]
  exact hcone.add_left_of_isCompact hV

/-! ### Sunny collapses -/

/-- A **simple sunny collapse**: an elementary collapse `X ↘ Y` in which no removed point lies
in the shadow of `X`. -/
def SimpleSunny (e : E) (X Y : Set E) : Prop :=
  ElemCollapse X Y ∧ X ∩ shadow e X ⊆ Y

/-- A **sunny collapse**: a finite sequence of simple sunny collapses (Zeeman). -/
def SunnyCollapses (e : E) : Set E → Set E → Prop :=
  Relation.ReflTransGen (SimpleSunny e)

theorem SimpleSunny.not_below {e : E} {X Y : Set E} (h : SimpleSunny e X Y) {a b : E}
    (ha : a ∈ X) (haY : a ∉ Y) (hb : b ∈ X) : ¬ Below e a b :=
  fun hab => haY (h.2 ⟨ha, b, hb, hab⟩)

theorem SunnyCollapses.collapses {e : E} {X Y : Set E} (h : SunnyCollapses e X Y) :
    Collapses X Y := by
  induction h with
  | refl => exact Collapses.refl _
  | tail _ hYZ ih => exact ih.trans hYZ.1.collapses

theorem SunnyCollapses.subset {e : E} {X Y : Set E} (h : SunnyCollapses e X Y) : Y ⊆ X :=
  h.collapses.subset

theorem SunnyCollapses.trans {e : E} {X Y Z : Set E} (h₁ : SunnyCollapses e X Y)
    (h₂ : SunnyCollapses e Y Z) : SunnyCollapses e X Z :=
  Relation.ReflTransGen.trans h₁ h₂

end TopComb
