module

public import TopComb.SkeletonChordal.Reductions

/-!
# Vertex-chordality and the Emtander order

Theorem 88(II) of arXiv:2607.21166. The inductive construction keeps
spare labels for all vertices of the original complex. Consequently,
vertices disappearing along with a deleted vertex can always be assigned
smaller labels.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {A : Finset (Finset V)} {S : Finset V}
  {d : ℕ}

theorem Reduction.labeling (h : Reduction 1 (d + 1) A) (hk : Uniform A (d+1))
    (hS : vertices A ⊆ S) :
    ∃ l : V → ℕ, Set.InjOn l S ∧ FacetOrder .emtander A l ∧ ∀ x ∈ S, l x < #S := by
  induction h generalizing S with
  | empty =>
    have ht : ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, Simplicial .emtander ∅ T v := by
      rintro T _ ⟨v, hv⟩
      exact ⟨v, hv, fun _ _ h => h.elim⟩
    obtain ⟨l, hi, -, hb⟩ := exists_labeling ht
    exact ⟨l, hi, fun F hf => (notMem_empty F hf).elim, hb⟩
  | @step A R hr hR hstar _ ih =>
    obtain ⟨v, rfl⟩ := card_eq_one.mp hr
    have hS' : vertices (above A {v}) ⊆ S.erase v := by
      intro x hx
      obtain ⟨F, hf, hfx⟩ := mem_vertices.mp hx
      obtain ⟨ha, hv⟩ := above_vertex.mp hf
      exact mem_erase.mpr ⟨fun he => hv (he ▸ hfx), hS (mem_vertices.mpr ⟨_, ha, hfx⟩)⟩
    obtain ⟨l, hi, hl, hb⟩ := ih (fun F hf => hk F (above_subset hf)) hS'
    let L (x : V) := if x = v then #(S.erase v) else l x
    have ord : Ordered .emtander ∅ (S.erase v) l := fun _ _ _ _ h => h.elim
    have ht : Simplicial .emtander ∅ S v := fun _ _ h => h.elim
    have hv : v ∈ S := by
      obtain ⟨F, hf, hfv⟩ := hR
      exact hS (mem_vertices.mpr ⟨F, hf, singleton_subset_iff.mp hfv⟩)
    refine ⟨L, (ord.append hi ht _ hb).1, ?_, ?_⟩
    · intro F hf G hg hne he x hxf hxg H hu hc
      by_cases hx : x = v
      · subst x
        refine hstar H (hc.trans (hk F hf)).le ?_
        intro y hy
        rcases mem_union.mp (hu hy) with h | h
        · exact ⟨_, hf, singleton_subset_iff.mpr hxf.1, h⟩
        · exact ⟨_, hg, singleton_subset_iff.mpr hxg.1, h⟩
      have descend (T : Finset V) (hT : T ∈ A) (hxt : AtTop L T x) :
          T ∈ above A {v} ∧ AtTop l T x := by
        have hxb := hb x (mem_erase.mpr ⟨hx, hS (mem_vertices.mpr ⟨_, hT, hxt.1⟩)⟩)
        have hnv : v ∉ T := by
          intro h
          apply hxb.not_ge
          simpa [L, hx] using hxt.2 _ h
        refine ⟨above_vertex.mpr ⟨hT, hnv⟩, hxt.1, ?_⟩
        intro y hy
        have hyv : y ≠ v := fun e => hnv (e ▸ hy)
        simpa [L, hx, hyv] using hxt.2 y hy
      obtain ⟨hf', hxf'⟩ := descend F hf hxf
      obtain ⟨hg', hxg'⟩ := descend G hg hxg
      obtain ⟨U, hu', hs⟩ := hl _ hf' _ hg' hne he x hxf' hxg' H hu hc
      exact ⟨_, above_subset hu', hs⟩
    · intro x hx
      have hv' := card_lt_card (erase_ssubset hv)
      dsimp [L]
      split
      · exact hv'
      · exact (hb _ (mem_erase.mpr ⟨by assumption, hx⟩)).trans hv'

/-- Theorem 88(II) of arXiv:2607.21166. -/
theorem vertex_iff (hk : Uniform A (d + 1)) :
    Reduction 1 (d+1) A ↔ FacetChordal .emtander A := by
  refine ⟨fun h => ?_, fun h => h.vertex hk⟩
  obtain ⟨l, hi, hl, -⟩ := h.labeling hk (Subset.refl _)
  exact ⟨l, hi, hl⟩

end TopComb.SkeletonChordal
