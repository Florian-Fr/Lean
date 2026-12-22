module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

/-!
# Duplicating vertices in a finite three-dimensional complex

A new vertex over an old one is joined to each face of size at most three
containing the old vertex. The old vertex dominates the new one. Repetition
lifts every edge and triangle along any choice of copies.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Finset PreAbstractSimplicialComplex

private def duplicate (L : PreAbstractSimplicialComplex ℕ) (x a : ℕ) :
    PreAbstractSimplicialComplex ℕ where
  faces := {t | t ∈ L ∨ t.Nonempty ∧ ∃ s ∈ L, s.card ≤ 3 ∧ a ∈ s ∧ t ⊆ insert x s}
  isRelLowerSet_faces := by
    rintro t (ht | ⟨ht, s, hs, hd, ha, hts⟩)
    · have h := L.isRelLowerSet_faces ht
      exact ⟨h.1, fun _ e hn => Or.inl (h.2 e hn)⟩
    · exact ⟨ht, fun _ e hn => Or.inr ⟨hn, s, hs, hd, ha, e.trans hts⟩⟩

private theorem duplicate_finite {L : PreAbstractSimplicialComplex ℕ}
    (hf : L.faces.Finite) (x a : ℕ) : (duplicate L x a).faces.Finite := by
  let T := hf.toFinset.biUnion fun s => (insert x s).powerset
  refine (hf.union T.finite_toSet).subset ?_
  rintro t (ht | ⟨_, s, hs, _, _, hts⟩)
  · exact Or.inl ht
  · exact Or.inr (mem_biUnion.mpr ⟨s, hf.mem_toFinset.mpr hs, mem_powerset.mpr hts⟩)

private theorem duplicate_collapses {L : PreAbstractSimplicialComplex ℕ} {x a : ℕ}
    (hf : L.faces.Finite) (ha : a ≠ x) (hx : ∀ t ∈ L, x ∉ t) :
    (duplicate L x a).CollapsesTo L := by
  have e : deletion (duplicate L x a) {x} = L := by
    ext t
    rw [mem_faces, mem_faces, mem_deletion, singleton_subset_iff]
    constructor
    · rintro ⟨ht | ⟨hn, s, hs, _, _, hts⟩, hxt⟩
      · exact ht
      · exact (L.isRelLowerSet_faces hs).2 ((subset_insert_iff_of_notMem hxt).mp hts) hn
    · exact fun h => ⟨Or.inl h, hx t h⟩
  conv_rhs => rw [← e]
  refine collapsesTo_deletion_vertex_of_dominated ha
    ((duplicate_finite hf x a).subset (fun _ h => h.1)) ?_
  rintro t (ht | ⟨_, s, hs, hd, has, hts⟩) hxt
  · exact (hx _ ht hxt).elim
  · exact Or.inr ⟨insert_nonempty _ _, s, hs, hd, has,
      insert_subset_iff.mpr ⟨mem_insert_of_mem has, hts⟩⟩

/-- The complex with copies collapses onto the original, and its two-skeleton
contains all nonempty lifts of faces with at most three vertices. -/
theorem clones (K : PreAbstractSimplicialComplex ℕ) (hf : K.faces.Finite)
    (hd : ∀ t ∈ K, t.card ≤ 4) (S : Finset ℕ) (hs : ∀ v ∈ S, ({v} : Finset ℕ) ∉ K)
    (f : ℕ → ℕ) (ha : ∀ v ∈ S, ({f v} : Finset ℕ) ∈ K) (he : ∀ v ∉ S, f v = v) :
    ∃ Y : PreAbstractSimplicialComplex ℕ, Y.faces.Finite ∧ (∀ t ∈ Y, t.card ≤ 4) ∧
      Y.CollapsesTo K ∧ (∀ t ∈ Y, t.image f ∈ K) ∧
      ∀ t : Finset ℕ, t.Nonempty → t.card ≤ 3 → t.image f ∈ K → t ∈ Y := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e : f = id := funext fun v => he v (notMem_empty _)
    subst f
    exact ⟨K, hf, hd, .refl _, by simp, by simp⟩
  | @insert x S hxs ih =>
    have hxn := hs x (mem_insert_self _ _)
    have hax := ha x (mem_insert_self _ _)
    have hx : f x ≠ x := fun e => hxn (e ▸ hax)
    have hfix : f (f x) = f x := he _ (fun h => hs _ h hax)
    let g (v : ℕ) := if v = x then x else f v
    have hag (v : ℕ) (hv : v ∈ S) : ({g v} : Finset ℕ) ∈ K := by
      have h : v ≠ x := fun e => hxs (e ▸ hv)
      simpa [g, h] using ha v (mem_insert_of_mem hv)
    have heg (v : ℕ) (hv : v ∉ S) : g v = v := by
      by_cases h : v = x
      · simp [g, h]
      · exact (ite_eq_right h).trans (he v (by simp [h, hv]))
    obtain ⟨L, hfin, hdim, hc, hp, hl⟩ :=
      ih (fun v hv => hs v (mem_insert_of_mem hv)) g hag heg
    have hmiss (t : Finset ℕ) (ht : t ∈ L) : x ∉ t := by
      intro h
      have hm : g x ∈ t.image g := mem_image_of_mem g h
      rw [heg x hxs] at hm
      exact hxn ((K.isRelLowerSet_faces (hp t ht)).2 (singleton_subset_iff.mpr hm)
        (singleton_nonempty _))
    have him (t : Finset ℕ) (h : x ∉ t) : t.image g = t.image f := by
      apply image_congr
      intro v hv
      have e : v ≠ x := fun e => h (e ▸ hv)
      exact ite_eq_right e
    have proj (t : Finset ℕ) (ht : t ∈ L) : t.image f ∈ K := by
      rw [← him t (hmiss t ht)]
      exact hp t ht
    refine ⟨duplicate L x (f x), duplicate_finite hfin _ _, ?_,
      (duplicate_collapses hfin hx hmiss).trans hc, ?_, ?_⟩
    · rintro t (ht | ⟨_, s, _, hcard, _, hts⟩)
      · exact hdim _ ht
      · exact (card_le_card hts).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hcard))
    · rintro t (ht | ⟨hn, s, hs, _, has, hts⟩)
      · exact proj _ ht
      have hmem := mem_image_of_mem f has
      rw [hfix] at hmem
      have hsub := image_subset_image (f := f) hts
      rw [image_insert, insert_eq_of_mem hmem] at hsub
      exact (K.isRelLowerSet_faces (proj s hs)).2 hsub (hn.image _)
    · intro t hn hcard ht
      by_cases h : x ∈ t
      · let s := insert (f x) (t.erase x)
        have hsz : s.card ≤ 3 := by
          apply (card_insert_le _ _).trans
          rw [card_erase_of_mem h]
          omega
        have heq : s.image g = t.image f := by
          have hga : g (f x) = f x := (ite_eq_right hx).trans hfix
          unfold s
          rw [image_insert, hga, him _ (notMem_erase _ _),
            ← image_insert, insert_erase h]
        have hsub : t ⊆ insert x s := by
          simpa only [insert_erase h] using
            insert_subset_insert x (subset_insert (f x) (t.erase x))
        exact Or.inr ⟨hn, s, hl s (insert_nonempty _ _) hsz (heq.symm ▸ ht), hsz,
          mem_insert_self _ _, hsub⟩
      · exact Or.inl (hl t hn hcard ((him t h).symm ▸ ht))

end NeuralCodes.Cells
