module

public import TopComb.RayCaratheodory.Generic

@[expose] public section

/-!
# One step of the ray algorithm

The missing colour either supplies a point in front of the transversal,
or each represented colour supplies its own alternative. In the former
case the same alternative is used at every position. Unless the exchange
covers zero, it increases the reciprocal of the ray parameter.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

/-- An allowed move replaces vertices by points in the open half-space. -/
def Moves [Fintype κ] (T U : Face A κ) : Prop :=
  ∀ i, U.B i = T.B i ∨ height T.B (U.B i) < 1

/-- Local stopping test for the ray search. -/
def Lands [Fintype κ] (T : Face A κ) (f : ι → E) : Prop :=
  Covers A f ∧ ∀ i, f (T.c i) = T.B i ∨ height T.B (f (T.c i)) < 1

/-- An exchange covering zero extends to a full labelled selection. -/
lemma finish [Fintype ι] [Fintype κ] {T : Face A κ} {j : ι}
    (count : Fintype.card ι = Fintype.card κ + 1)
    (miss : ∀ i, T.c i ≠ j) {a : E} (m : a ∈ A j)
    {g : κ → E} (hg : ∀ i, g i ∈ A (T.c i) ∨ g i = a)
    (mv : ∀ i, g i = T.B i ∨ height T.B (g i) < 1)
    (hit : (0 : E) ∈ convexHull ℝ (insert a (Set.range g))) : ∃ f, Lands T f := by
  let u (i) := if g i ∈ A (T.c i) then g i else T.B i
  let f := Function.extend T.c u (fun _ => a)
  have used (i) : f (T.c i) = u i := T.inj.extend_apply _ _ i
  have fj : f j = a := Function.extend_apply' _ _ _ (by push Not; exact miss)
  refine ⟨f, ⟨fun i => ?_, convexHull_mono ?_ hit⟩, fun i => ?_⟩
  · by_cases e : i = j
    · rwa [e, fj]
    obtain ⟨k, rfl⟩ := almost_surj T.inj count miss e
    rw [used]
    unfold u
    split
    · assumption
    · exact T.mem _
  · have ma : a ∈ Set.range f := ⟨j, fj⟩
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ma
    rcases hg i with b | e
    · exact ⟨_, (used i).trans (ite_eq_left b)⟩
    · rwa [e]
  · rw [used]
    unfold u
    split
    · exact mv _
    · exact Or.inl rfl

lemma recolour {T : Face A κ} {j : ι} (miss : ∀ i, T.c i ≠ j) {a : E} (m : a ∈ A j)
    {g : κ → E} (hg : ∀ i, g i ∈ A (T.c i) ∨ g i = a) (inj : Function.Injective g) :
    ∃ c : κ → ι, Function.Injective c ∧ ∀ i, g i ∈ A (c i) := by
  let c (i) := if g i = a then j else T.c i
  refine ⟨c, ?_, fun i => ?_⟩
  · intro i k e
    unfold c at e
    split_ifs at e with h u
    · exact inj (h.trans u.symm)
    · exact (miss k e.symm).elim
    · exact (miss i e).elim
    · exact T.inj e
  · unfold c
    split
    next h => rwa [h]
    next h => exact (hg i).resolve_right h

variable [Fintype κ] {p : E}

lemma alternatives (T : Face A κ) (ne : ∀ i, (A i).Nonempty) (hs : HalfSpace A κ)
    {j : ι} (miss : ∀ i, T.c i ≠ j) :
    ∃ a ∈ A j, ∃ w : κ → E, ∀ i, (w i ∈ A (T.c i) ∨ w i = a) ∧ height T.B (w i) < 1 := by
  by_cases h : ∃ a ∈ A j, height T.B a < 1
  · obtain ⟨a, m, lt⟩ := h
    exact ⟨a, m, fun _ => a, fun _ => ⟨Or.inr rfl, lt⟩⟩
  obtain ⟨a, m⟩ := ne j
  choose w mw lt using hs T j miss
  exact ⟨a, m, w, fun i => ⟨Or.inl ((mem_union.mp (mw i)).resolve_right
    fun e => h ⟨w i, e, lt i⟩), lt i⟩⟩

lemma improves {T : Face A κ} {g : κ → E} {u : κ → ℝ}
    (eq : ∑ i, u i • g i = p) (pos : ∀ i, 0 ≤ u i)
    (le : ∀ i, height T.B (g i) ≤ 1)
    (strict : ∃ i, 0 < u i ∧ height T.B (g i) < 1) :
    height T.B p < ∑ i, u i := by
  rw [← eq, map_sum]
  simp only [map_smul, smul_eq_mul]
  obtain ⟨k, a, b⟩ := strict
  exact sum_lt_sum (fun i _ => mul_le_of_le_one_right (pos i) (le i))
    ⟨k, mem_univ _, mul_lt_of_lt_one_right a b⟩

variable [Fintype ι]

/-- One pivot either solves the problem or advances to an earlier transversal. -/
theorem pivot (ne : ∀ i, (A i).Nonempty) (count : Fintype.card ι = Fintype.card κ + 1)
    (hs : HalfSpace A κ) (reg : Regular A κ p) (T : Face A κ) (act : Active T p) :
    (∃ f, Lands T f) ∨ ∃ U : Face A κ, Moves T U ∧ Active U p ∧ height T.B p < height U.B p := by
  obtain ⟨j, miss⟩ := T.missing count
  obtain ⟨a, ma, w, hw⟩ := alternatives T ne hs miss
  obtain ⟨g, side, hit | ⟨u, pos, eq, k, pk, ek⟩⟩ :=
    exchange T.B (l := fun i => T.B.repr p i) act w a
  · refine Or.inl (finish count miss ma (g := g) ?_ ?_ hit)
    swap
    · intro i
      rcases side i with e | e
      · exact Or.inl e
      · exact Or.inr (e.symm ▸ (hw i).2)
    intro i
    rcases side i with h | h
    · exact Or.inl (h.symm ▸ T.mem i)
    · rw [h]
      exact (hw i).1
  right
  rw [T.B.sum_repr] at eq
  have mg (i) : g i ∈ A (T.c i) ∨ g i = a := by
    rcases side i with h | h
    · exact Or.inl (h.symm ▸ T.mem i)
    · rw [h]
      exact (hw i).1
  have pts (i) : g i ∈ points A := by
    rcases mg i with h | h
    · exact in_points h
    · rw [h]
      exact in_points ma
  have li := reg g pts (in_span eq)
  have : Nonempty κ := ⟨k⟩
  obtain ⟨c, inj, mem⟩ := recolour miss ma mg li.injective
  let B := basisOfLinearIndependentOfCardEqFinrank li (finrank_eq_card_basis T.B).symm
  have eb : ⇑B = g := coe_basisOfLinearIndependentOfCardEqFinrank li _
  let U : Face A κ := ⟨c, inj, B, fun i => by rw [eb]; exact mem i⟩
  have rep : U.B.equivFun p = u := by
    apply U.B.equivFun.symm.injective
    rw [U.B.equivFun.symm_apply_apply, Basis.equivFun_symm_apply,
      show ⇑U.B = g from eb, eq]
  have mv : Moves T U := by
    intro i
    rw [show ⇑U.B = g from eb]
    rcases side i with e | e
    · exact Or.inl e
    · exact Or.inr (e.symm ▸ (hw i).2)
  refine ⟨U, mv, ?_, ?_⟩
  · intro i
    change 0 < U.B.equivFun p i
    rw [rep]
    exact reg.positive pts pos eq i
  · rw [height_apply U.B, ← Basis.equivFun_apply, rep]
    refine improves eq pos ?_ ⟨k, pk, by rw [ek]; exact (hw k).2⟩
    intro i
    rcases side i with e | e
    · rw [e, height_vertex]
    · rw [e]
      exact (hw i).2.le

end TopComb.RayCaratheodory
