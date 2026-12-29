module

public import TopComb.KneserProducts.Rank
public import TopComb.Kneser.Box

@[expose] public section

/-!
# The categorical product of Kneser hypergraphs

A set of tuples is an edge exactly when each of its coordinate projections
is an edge. Such a set may have more elements than the common rank. For the
lower bounds it suffices to test the edges that are matchings of that rank.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset

variable {ι : Type} {X : ι → Type} {F : Families X} {r c : ℕ}

/-- Vertex set of the product. -/
abbrev Vertex (F : Families X) := ∀ i, ↥(F i)

/-- The product hypergraph with the categorical edge convention of §1.1. -/
def product (r : ℕ) (F : Families X) : Set (Finset (Vertex F)) :=
  {U | ∀ i, ∃ z : Fin r → Finset (X i), (∀ j, z j ∈ F i) ∧ Function.Injective z ∧ Separate z ∧
    ∀ y, y ∈ Set.range z ↔ ∃ x ∈ U, (x i : Finset (X i)) = y}

/-- Chromatic number of the categorical product. -/
def chromatic (r : ℕ) (F : Families X) := hypergraphChromatic (product r F)

lemma project_color (i : ι) (h : FamilyColorable r c (F i)) :
    HypergraphColorable (product r F) c := by
  obtain ⟨f, lt, diff⟩ := h
  refine ⟨fun x => ⟨f (x i), lt _ (x i).property⟩, fun U m => ?_⟩
  obtain ⟨z, mem, _, sep, proj⟩ := m i
  obtain ⟨j, k, ne⟩ := diff z mem sep
  obtain ⟨x, mx, ex⟩ := (proj _).mp ⟨j, rfl⟩
  obtain ⟨y, my, ey⟩ := (proj _).mp ⟨k, rfl⟩
  exact ⟨x, mx, y, my, fun e => ne (by rw [← ex, ← ey]; exact congrArg Fin.val e)⟩

lemma matching_edge (ne : ∀ i, ∅ ∉ F i) (z : Fin r → Vertex F)
    (sep : ∀ j k, j ≠ k → ∀ i, Disjoint (z j i).val (z k i).val) :
    ∃ U ∈ product r F, ∀ x ∈ U, ∃ j, z j = x := by
  classical
  refine ⟨univ.image z, fun i => ⟨fun j => (z j i).val, fun j => (z j i).property, ?_,
    fun j k h => sep _ _ h _, ?_⟩, ?_⟩
  · intro j k e
    by_contra h
    have d := sep _ _ h i
    dsimp only at e
    rw [e, disjoint_self] at d
    exact ne i ((show (z k i).val = ∅ from d) ▸ (z k i).property)
  · intro y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨z j, mem_image_of_mem _ (mem_univ j), rfl⟩
    · rintro ⟨x, mx, rfl⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp mx
      exact ⟨j, rfl⟩
  · intro x mx
    obtain ⟨j, _, e⟩ := mem_image.mp mx
    exact ⟨j, e⟩

lemma proper_of_colorable (ne : ∀ i, ∅ ∉ F i) (h : HypergraphColorable (product r F) c) :
    ∃ f, Proper r c F f := by
  classical
  obtain ⟨g, diff⟩ := h
  let f := fun x : Tuple X => if m : Member F x then (g (fun i => ⟨_, m i⟩)).val else 0
  refine ⟨f, fun x m => ?_, fun z mem dis => ?_⟩
  · dsimp only [f]
    rw [dite_eq_left m]
    exact Fin.isLt _
  · let w (j : Fin r) : Vertex F := fun i => ⟨_, mem j i⟩
    obtain ⟨U, m, loc⟩ := matching_edge ne w dis
    obtain ⟨x, mx, y, my, e⟩ := diff U m
    obtain ⟨j, rfl⟩ := loc x mx
    obtain ⟨k, rfl⟩ := loc y my
    refine ⟨j, k, ?_⟩
    dsimp only [f]
    rw [dite_eq_left (mem j), dite_eq_left (mem k)]
    exact fun he => e (Fin.ext he)

variable [Fintype ι] [Nonempty ι] [∀ i, Fintype (X i)]

omit [Fintype ι] in
lemma attained (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    HypergraphColorable (product r F) (chromatic r F) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact csInf_mem (s := {c | HypergraphColorable (product r F) c})
    ⟨_, project_color i (familyColorable_familyChromatic hr (ne i))⟩

omit [Fintype ι] [Nonempty ι] in
lemma chromatic_le (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) (i : ι) :
    chromatic r F ≤ familyChromatic r (F i) :=
  hypergraphChromatic_le (project_color i (familyColorable_familyChromatic hr (ne i)))

/-- Theorem 2, with the denominator cleared. -/
theorem alternation_bound (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    (⨅ i, Fintype.card (X i) - alternationNumber r 0 (F i)) ≤
      (r - 1) * chromatic r F := by
  obtain ⟨_, h⟩ := proper_of_colorable ne (attained hr ne)
  obtain ⟨i, hi⟩ := h.alternation hr ne
  exact (ciInf_le (OrderBot.bddBelow _) i).trans hi

/-- Theorem 1, with the denominator cleared. -/
theorem defect_bound (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i) :
    (⨅ i, colorabilityDefect r (F i)) ≤ (r - 1) * chromatic r F := by
  apply le_trans _ (alternation_bound hr ne)
  exact ciInf_mono (OrderBot.bddBelow _) fun i =>
    colorabilityDefect_le_card_sub_alternationNumber (by omega)

/-- An integer upper bound on the ceiling of a ratio. -/
lemma ceiling_le {a b c : ℕ} (hb : 2 ≤ b) (h : a ≤ (b - 1) * c) :
    (a + b - 2) / (b - 1) ≤ c := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- Products of factors attaining the alternation bound satisfy Zhu's equality. -/
theorem chromatic_eq_min (hr : 2 ≤ r) (ne : ∀ i, ∅ ∉ F i)
    (tight : ∀ i, familyChromatic r (F i) ≤
      (Fintype.card (X i) - alternationNumber r 0 (F i) + r - 2) / (r - 1)) :
    chromatic r F = ⨅ i, familyChromatic r (F i) := by
  refine le_antisymm (le_ciInf (chromatic_le hr ne)) ?_
  obtain ⟨_, h⟩ := proper_of_colorable ne (attained hr ne)
  obtain ⟨i, hi⟩ := h.alternation hr ne
  exact (ciInf_le (OrderBot.bddBelow _) i).trans ((tight i).trans (ceiling_le hr hi))

end TopComb.KneserProducts
