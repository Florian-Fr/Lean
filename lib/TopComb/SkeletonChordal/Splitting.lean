module

public import TopComb.SkeletonChordal.Subflag

/-!
# Splitting over a clique

Main Theorem II of arXiv:2607.21166. The elimination argument chooses
a simplicial vertex outside a prescribed proper clique. This also gives
the reverse implication for clique chordality without a subflag assumption.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {S T A B : Finset V}
  {v : V} {p : Kind}

/-- A decomposition into proper induced subcomplexes intersecting in a clique. -/
def Split (p : Kind) (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∃ A ⊂ S, ∃ B ⊂ S, S = A ∪ B ∧ (∀ F ⊆ S, F ∈ K → F ⊆ A ∨ F ⊆ B) ∧
    Clique K (A ∩ B) ∧ Chordal p K A ∧ Chordal p K B

theorem Clique.chordal (h : Clique K S) (hK : IsLowerSet K) : Chordal .clique K S := by
  rw [chordal_iff]
  rintro T ht ⟨x, hx⟩
  exact ⟨x, hx, ((h.restrict ht).simplicial x).clique hK⟩

theorem GraphSimplicial.extend (h : GraphSimplicial K T v)
    (hn : ∀ x ∈ S, ({v, x} : Finset V) ∈ K → x ∈ T) : GraphSimplicial K S v :=
  fun x hx ex y hy ey => h x (hn x hx ex) ex y (hn y hy ey) ey

/-- The closed neighborhood in the induced 1-skeleton. -/
noncomputable def neighborhood (K : Set (Finset V)) (S : Finset V) (v : V) :=
  open Classical in S.filter fun x => x = v ∨ ({v, x} : Finset V) ∈ K

theorem mem_neighborhood {x : V} :
    x ∈ neighborhood K S v ↔ x ∈ S ∧ (x = v ∨ ({v, x} : Finset V) ∈ K) :=
  by classical exact mem_filter

theorem neighborhood_subset : neighborhood K S v ⊆ S :=
  fun _ hx => (mem_neighborhood.mp hx).1

theorem GraphSimplicial.closed (h : GraphSimplicial K S v) : Clique K (neighborhood K S v) := by
  intro x hx y hy hxy
  obtain ⟨hx, rfl | ex⟩ := mem_neighborhood.mp hx
  · obtain ⟨_, hy' | ey⟩ := mem_neighborhood.mp hy
    · exact (hxy hy'.symm).elim
    · exact ey
  obtain ⟨hy, rfl | ey⟩ := mem_neighborhood.mp hy
  · rw [pair_comm]
    exact ex
  · exact h x hx ex y hy ey hxy

/-- Lemma 112 of arXiv:2607.21166, the elimination step outside a clique. -/
theorem Chordal.outside (h : Chordal .clique K S) (hK : IsLowerSet K)
    (ht : T ⊂ S) (hc : Clique K T) : ∃ v ∈ S, v ∉ T ∧ GraphSimplicial K S v := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    obtain ⟨u, hu, hnu⟩ := exists_of_ssubset ht
    obtain ⟨v, hv, hsim⟩ := h.exists_simplicial ⟨u, hu⟩
    have hv' := hsim.graph hK hv
    by_cases hvt : v ∈ T
    · by_cases hcomplete : S ⊆ neighborhood K S v
      · exact ⟨u, hu, hnu, (hv'.closed.restrict hcomplete).simplicial u⟩
      let N := (neighborhood K S v).erase v
      have hN : N ⊂ S.erase v := by
        refine ⟨erase_subset_erase v neighborhood_subset, fun hin => hcomplete ?_⟩
        intro x hx
        by_cases he : x = v
        · exact mem_neighborhood.mpr ⟨hx, .inl he⟩
        · exact mem_of_mem_erase (hin (mem_erase.mpr ⟨he, hx⟩))
      obtain ⟨w, hw, hwN, hw'⟩ := ih _ (erase_ssubset hv)
        (h.restrict (erase_subset _ _)) hN (hv'.closed.restrict (erase_subset _ _))
      obtain ⟨hne, hws⟩ := mem_erase.mp hw
      have hnon : ({v, w} : Finset V) ∉ K := fun he =>
        hwN (mem_erase.mpr ⟨hne, mem_neighborhood.mpr ⟨hws, .inr he⟩⟩)
      refine ⟨w, hws, fun hwT => hnon (hc v hvt w hwT (Ne.symm hne)), hw'.extend ?_⟩
      intro x hx he
      by_cases h' : x = v
      · subst x
        exact (hnon (by rwa [pair_comm])).elim
      exact mem_erase.mpr ⟨h', hx⟩
    · exact ⟨v, hv, hvt, hv'⟩

/-- Lemma 111 of arXiv:2607.21166. -/
theorem Chordal.nonadjacent (h : Chordal .clique K S) (hK : IsLowerSet K)
    (hne : ¬ Clique K S) :
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ ({v, w} : Finset V) ∉ K ∧
      Simplicial .clique K S v ∧ Simplicial .clique K S w := by
  have hs : S.Nonempty := by
    by_contra hem
    exact hne fun x hx => (hem ⟨x, hx⟩).elim
  obtain ⟨v, hv, hv'⟩ := h.exists_simplicial hs
  have hc := (hv'.graph hK hv).closed
  obtain ⟨w, hw, hn, hw'⟩ := h.outside hK
    ⟨neighborhood_subset, fun h' => hne (hc.restrict h')⟩ hc
  exact ⟨v, hv, w, hw, fun e => hn (mem_neighborhood.mpr ⟨hw, .inl e.symm⟩),
    fun he => hn (mem_neighborhood.mpr ⟨hw, .inr he⟩), hv', hw'.clique hK⟩

/-- Forward implication in Corollary 117, also for each skeleton property
without the subflag hypothesis. -/
theorem Chordal.split (h : Chordal p K S) (hK : IsLowerSet K)
    (hne : ¬ Clique K S) : Split p K S := by
  obtain ⟨v, hv, w, hw, hvw, hw', hv', -⟩ := (h.clique hK).nonadjacent hK hne
  let N := neighborhood K S v
  have hc := (hv'.graph hK hv).closed
  have hN : N ⊂ S := ⟨neighborhood_subset, fun he =>
    (mem_neighborhood.mp (he hw)).2.elim (fun e => hvw e.symm) hw'⟩
  refine ⟨S.erase v, erase_ssubset hv, N, hN, ?_, ?_, hc.restrict inter_subset_right,
    h.restrict (erase_subset _ _), h.restrict hN.1⟩
  · refine Subset.antisymm ?_ (union_subset (erase_subset _ _) hN.1)
    intro x hx
    by_cases he : x = v
    · exact mem_union_right _ (mem_neighborhood.mpr ⟨hx, .inl he⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨he, hx⟩)
  · intro F hf hF
    by_cases he : v ∈ F
    · exact .inr fun _ hx => mem_neighborhood.mpr ⟨hf hx, .inr (pair_of_face hK hF he hx)⟩
    exact .inl (subset_erase.mpr ⟨hf, he⟩)

theorem exists_simplicial_side (hK : IsLowerSet K) (h : Chordal .clique K A)
    (hc : Clique K (A ∩ B)) (cov : ∀ F ⊆ S, F ∈ K → F ⊆ A ∨ F ⊆ B)
    (ht : T ⊆ S) (hx : ¬ T ∩ A ⊆ T ∩ B) :
    ∃ v ∈ T, Simplicial .clique K T v := by
  have hi : T ∩ A ∩ B ⊂ T ∩ A := by
    refine ⟨inter_subset_left, fun he => hx ?_⟩
    exact fun _ ha => mem_inter.mpr ⟨(mem_inter.mp ha).1, (mem_inter.mp (he ha)).2⟩
  obtain ⟨v, hv, hn, hs⟩ := (h.restrict inter_subset_right).outside hK hi
    (hc.restrict fun _ h' => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h').1).2,
      (mem_inter.mp h').2⟩)
  have hvT := (mem_inter.mp hv).1
  refine ⟨v, hvT, GraphSimplicial.clique (hs.extend ?_) hK⟩
  intro x hxt he
  rcases cov {v, x} (insert_subset (ht hvT) (singleton_subset_iff.mpr (ht hxt))) he with ha | hb
  · exact mem_inter.mpr ⟨hxt, ha (by simp)⟩
  · exact (hn (mem_inter.mpr ⟨hv, hb (by simp)⟩)).elim

/-- Theorem 116(2) of arXiv:2607.21166 for induced pieces. -/
theorem Split.clique (h : Split p K S) (hK : IsLowerSet K) : Chordal .clique K S := by
  obtain ⟨A, -, B, -, hS, cov, hc, hA, hB⟩ := h
  rw [chordal_iff]
  intro T ht hne
  by_cases hx : T ∩ A ⊆ T ∩ B
  · have htB : T ⊆ B := by
      intro x hxt
      rcases mem_union.mp (hS ▸ ht hxt : x ∈ A ∪ B) with ha | hb
      · exact (mem_inter.mp (hx (mem_inter.mpr ⟨hxt, ha⟩))).2
      · exact hb
    exact ((hB.clique hK).restrict htB).exists_simplicial hne
  exact exists_simplicial_side hK (hA.clique hK) hc cov ht hx

/-- **Corollary 117 of arXiv:2607.21166** for all five notions. -/
theorem Subflag.split_iff (hs : Subflag K S) (hK : IsLowerSet K) (hne : ¬ Clique K S)
    (p : Kind) : Chordal p K S ↔ Split p K S :=
  ⟨fun h => h.split hK hne, fun h => (hs.chordal_iff hK p).mpr (h.clique hK)⟩

/-- **Main Theorem II of arXiv:2607.21166.** A subflag complex is
skeleton-E-chordal exactly when its 1-skeleton is complete or the complex
splits into two proper induced skeleton-E-chordal pieces over a clique. -/
theorem Subflag.decomposition (hs : Subflag K S) (hK : IsLowerSet K) :
    Chordal .emtander K S ↔ Clique K S ∨ Split .emtander K S := by
  by_cases h : Clique K S
  · exact iff_of_true ((hs.chordal_iff hK _).mpr (h.chordal hK)) (.inl h)
  exact (hs.split_iff hK h _).trans (or_iff_right h).symm

end TopComb.SkeletonChordal
