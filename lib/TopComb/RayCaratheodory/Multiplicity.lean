module

public import TopComb.RayCaratheodory.Second
public import TopComb.RayCaratheodory.Search

@[expose] public section

/-!
# Number of covering simplices

If each colour had an unused point, pairing that point with the point
of a known solution would force a second solution using an unused
point. Thus one colour projects surjectively from the set of solutions.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Proposition 3.1 with both points of each pair specified. -/
theorem another (count : Fintype.card ι = finrank ℝ E + 1)
    {v : ι → E} (hit : (0 : E) ∈ convexHull ℝ (Set.range v)) (w : ι → E)
    (ne : ∀ i, w i ≠ v i) : Another v w := by
  obtain ⟨K, _, b, l, sub, aff, pos, one, eq⟩ := eq_pos_convex_span_of_mem_convexHull hit
  choose c col using fun k => sub (Set.mem_range_self k)
  have inj : Function.Injective c := fun i j e => aff.injective (by rw [← col, ← col, e])
  by_cases sur : Function.Surjective c
  · let e := Equiv.ofBijective c ⟨inj, sur⟩
    have size := (Fintype.card_congr e).trans count
    obtain ⟨g, mg, diff, zero⟩ := second_full size aff pos one eq (w ∘ c)
      (fun i => by rw [← col]; exact ne _)
    refine ⟨g ∘ e.symm, fun i => ?_, ?_, convexHull_mono ?_ zero⟩
    · obtain ⟨k, rfl⟩ := e.surjective i
      rw [Function.comp_apply, e.symm_apply_apply]
      change g k = v (c k) ∨ g k = w (c k)
      rw [col]
      exact mg k
    · intro h
      refine diff (funext fun k => ?_)
      have z := congrFun h (e k)
      rw [Function.comp_apply, e.symm_apply_apply] at z
      exact z.trans (col k)
    · rintro _ ⟨k, rfl⟩
      exact ⟨e k, by simp⟩
  · unfold Function.Surjective at sur
    push Not at sur
    obtain ⟨i, miss⟩ := sur
    let f := Function.update v i (w i)
    refine ⟨f, fun j => ?_, fun h => ne i ?_, ?_⟩
    · by_cases e : j = i <;> simp [f, e]
    · simpa [f] using congrFun h i
    · rw [← eq]
      refine (convex_convexHull ℝ _).sum_mem (fun k _ => (pos k).le) one
        fun k _ => subset_convexHull ℝ _ ⟨c k, ?_⟩
      simpa [f, miss k] using col k

/-- Proposition 3.1 for colour classes of size at least two. -/
theorem second (count : Fintype.card ι = finrank ℝ E + 1)
    (size : ∀ i, 2 ≤ #(A i)) {v : ι → E} (hit : Covers A v) :
    ∃ g, Covers A g ∧ g ≠ v := by
  choose w mw ne using fun i => exists_mem_ne (size i) (v i)
  obtain ⟨g, mg, d, h⟩ := another count hit.2 w ne
  refine ⟨g, ⟨fun i => ?_, h⟩, d⟩
  rcases mg i with e | e
  · rw [e]
    exact hit.1 i
  · rw [e]
    exact mw i

/-- A whole colour is covered, also for infinite colour classes. -/
theorem full_colour (count : Fintype.card ι = finrank ℝ E + 1)
    (S : ι → Set E) {v : ι → E} (mem : ∀ i, v i ∈ S i)
    (hit : (0 : E) ∈ convexHull ℝ (Set.range v)) :
    ∃ i, ∀ x ∈ S i, ∃ g : ι → E, (∀ j, g j ∈ S j) ∧
      (0 : E) ∈ convexHull ℝ (Set.range g) ∧ g i = x := by
  by_contra! none
  choose w mw bad using none
  have ne (i) : w i ≠ v i := (bad i v mem hit).symm
  obtain ⟨g, mg, d, h⟩ := another count hit w ne
  have inside (i) : g i ∈ S i := by
    rcases mg i with e | e
    · rw [e]
      exact mem i
    · rw [e]
      exact mw i
  exact d (funext fun i => (mg i).resolve_right (bad i g inside h))

/-- The finite family of all labelled covering choices. -/
def solutions (A : ι → Finset E) :=
  (selections A).filter fun f => (0 : E) ∈ convexHull ℝ (Set.range f)

/-- Corollary 3.2, using the smallest colour class. -/
theorem multiplicity [Nonempty ι] (count : Fintype.card ι = finrank ℝ E + 1)
    {v : ι → E} (hit : Covers A v) :
    univ.inf' univ_nonempty (fun i => #(A i)) ≤ #(solutions A) := by
  obtain ⟨i, h⟩ := full_colour count (fun i => ↑(A i)) hit.1 hit.2
  refine (inf'_le _ (mem_univ i)).trans (card_le_card_of_surjOn (fun f => f i) ?_)
  intro x m
  obtain ⟨g, a, b, e⟩ := h x m
  exact ⟨g, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr a, b⟩, e⟩

end TopComb.RayCaratheodory
