module

public import TopComb.ColourfulDepth.Configuration
public import TopComb.ColourfulDepth.Lower
public import TopComb.Convex.VeryColorfulCaratheodory

/-!
# The lower bound for colourful simplicial depth

The form of the colourful Carathéodory theorem with a prescribed point
gives full coverage of all colour classes. By perturbation the octahedral
system estimate applies even if the given points are not in general position.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions
open scoped Classical

variable {d : ℕ} {F : Points d}

theorem mem_system {x : Tuple (d+1)} :
    x ∈ edges (system F) ↔ Hit (rainbow F x) := by simp [system]

theorem all_covered (h : ∀ i, Hit (F i)) : covered (system F) = univ := by
  apply eq_univ_of_forall
  intro i
  refine mem_covered.mpr fun a => ?_
  let A (j : Idx d) := if j = i then {F i a} else Set.range (F j)
  have hne (j) : (A j).Nonempty := by
    unfold A
    split
    · exact Set.singleton_nonempty _
    exact Set.range_nonempty _
  have hA (j k) (hjk : j ≠ k) : (0 : Point d) ∈ convexHull ℝ (A j ∪ A k) := by
    by_cases e : j = i
    · subst j
      apply convexHull_mono Set.subset_union_right
      simpa [A, Hit, hjk.symm] using h k
    apply convexHull_mono Set.subset_union_left
    simpa [A, Hit, e] using h j
  obtain ⟨z, hz, he⟩ := exists_mem_convexHull_range_of_pairwise (by simp [Idx]) A hne hA
  have hw (j) : ∃ b, F j b = z j ∧ (j = i → b = a) := by
    by_cases e : j = i
    · subst j
      exact ⟨a, (show z i = F i a by simpa [A] using hz i).symm, fun _ => rfl⟩
    obtain ⟨b, hb⟩ := (show z j ∈ Set.range (F j) by simpa [A, e] using hz j)
    exact ⟨b, hb, fun h' => (e h').elim⟩
  choose x hx hx' using hw
  refine ⟨x, mem_edges.mp (mem_system.mpr ?_), hx' i rfl⟩
  rw [show rainbow F x = z from funext hx]
  exact he

/-- Number of full colourful simplices containing zero, with labelled points. -/
def fullDepth (F : Points d) : ℕ := (edges (system F)).card

/-- Lower bound in Theorem 1 of arXiv:1402.3413. The number of full choices suffices
even if some smaller colourful simplex already contains the origin. -/
theorem lower (hd : 1 ≤ d) (h : ∀ i, Hit (F i)) : d^2 + 1 ≤ fullDepth F := by
  obtain ⟨q, hq, hb, hs⟩ := perturb F h
  have he := all_covered hb.hit
  have hc := hq.oct.lower (by omega) (he.symm ▸ univ_nonempty)
  rw [he, card_univ, Fintype.card_fin, size] at hc
  refine le_trans ?_ (card_le_card hs)
  zify
  push_cast at hc ⊢
  nlinarith

end TopComb.ColourfulDepth
