module

public import TopComb.SkeletonChordal.Forward

/-!
# The 1-skeleton from a vertex decomposition of the dual

For Main Theorem I of arXiv:2607.21166 the shedding condition gives
the required graph-simplicial vertex directly. Recursion only uses the
link part of the decomposition. The stronger implication from sequential
Cohen–Macaulayness in Theorem 134 uses a different hypothesis.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.SkeletonChordal

variable {V : Type*} [LinearOrder V] {K D : Set (Finset V)} {S T U : Finset V} {v : V}

theorem chordal_of_erase (h : Chordal .clique K (S.erase v)) (hK : IsLowerSet K)
    (hs : GraphSimplicial K S v) : Chordal .clique K S := by
  rw [chordal_iff]
  intro T ht hne
  by_cases hv : v ∈ T
  · exact ⟨v, hv, (hs.restrict ht).clique hK⟩
  exact (h.restrict (subset_erase.mpr ⟨ht, hv⟩)).exists_simplicial hne

/-- If all edges on a vertex set avoiding one vertex are present then
the 1-skeleton is chordal. -/
theorem chordal_of_clique_erase (hK : IsLowerSet K) (h : Clique K (S.erase v)) :
    Chordal .clique K S := by
  rw [chordal_iff]
  intro T ht hne
  by_cases hv : v ∈ T
  · refine ⟨v, hv, GraphSimplicial.clique ?_ hK⟩
    intro x hx ex y hy ey hxy
    by_cases hxv : x = v
    · rwa [hxv]
    by_cases hyv : y = v
    · rwa [hyv, pair_comm]
    exact h x (mem_erase.mpr ⟨hxv, ht hx⟩) y (mem_erase.mpr ⟨hyv, ht hy⟩) hxy
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, hw, ((h.restrict (subset_erase.mpr ⟨ht, hv⟩)).simplicial w).clique hK⟩

theorem complementary_face {F : Finset V} (hf : F ⊆ S) (hn : F ∉ K) :
    S \ F ∈ dualOn S K :=
  ⟨sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hf]⟩

/-- If the dual is a simplex and the empty set is a face of the original
complex, every nonface contains a fixed vertex. -/
theorem chordal_of_simplex_dual (hK : IsLowerSet K) (hem : ∅ ∈ K)
    (he : dualOn S K = {F | F ⊆ U}) : Chordal .clique K S := by
  have hn : ¬ S ⊆ U := fun h =>
    (show S ∈ dualOn S K by rw [he]; exact h).2 (by simpa)
  obtain ⟨v, hv, hu⟩ := Finset.not_subset.mp hn
  refine chordal_of_clique_erase (v := v) hK ?_
  intro x hx y hy _
  by_contra hmiss
  have hf := insert_subset (mem_of_mem_erase hx) (singleton_subset_iff.mpr (mem_of_mem_erase hy))
  have hi := complementary_face hf hmiss
  rw [he] at hi
  exact hu (hi (mem_sdiff.mpr ⟨hv, by
    simp [Ne.symm (mem_erase.mp hx).1, Ne.symm (mem_erase.mp hy).1]⟩))

theorem Decomposable.clique_aux (h : Decomposable D) (hK : IsLowerSet K) (hem : ∅ ∈ K)
    (he : dualOn S K = D) : Chordal .clique K S := by
  induction h generalizing S with
  | empty =>
    have hall : Clique K S := by
      intro x hx y hy _
      by_contra hn
      have hi := complementary_face (insert_subset hx (singleton_subset_iff.mpr hy)) hn
      rw [he] at hi
      exact hi
    rw [chordal_iff]
    intro T ht hne
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, ((hall.restrict ht).simplicial v).clique hK⟩
  | simplex U => exact chordal_of_simplex_dual hK hem he
  | @step D v hv hs _ _ _ ih =>
    subst D
    have hvs := singleton_subset_iff.mp (mem_dualOn.mp hv).1
    exact chordal_of_erase (ih (link_dual hvs K).symm) hK (hs.graph hvs hK)

/-- **Main Theorem I(ii) of arXiv:2607.21166.** A vertex-decomposable
Alexander dual implies skeleton-clique-chordality. -/
theorem Decomposable.clique (h : Decomposable (dualOn S K)) (hK : IsLowerSet K) :
    Chordal .clique K S := by
  by_cases hem : ∅ ∈ K
  · exact h.clique_aux hK hem rfl
  rw [chordal_iff]
  rintro T _ ⟨v, hv⟩
  exact ⟨v, hv, fun F _ hF => (hem (hK (empty_subset F) hF)).elim⟩

/-- **Main Theorem I and Corollary 135 of arXiv:2607.21166.** For
subflag complexes, each skeleton chordality is equivalent to vertex
decomposability of the Alexander dual. -/
theorem Subflag.decomposable_iff (hs : Subflag K S) (hK : IsLowerSet K) (p : Kind) :
    Decomposable (dualOn S K) ↔ Chordal p K S := by
  rw [hs.chordal_iff hK p]
  exact ⟨fun h => h.clique hK, fun h =>
    ((hs.chordal_iff hK .emtander).mpr h).decomposable hK⟩

end TopComb.SkeletonChordal
