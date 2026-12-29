module

public import TopComb.SkeletonChordal.Converse
public import TopComb.FlagObstructions.Independence

/-!
# Shelling the pure skeleta of vertex-decomposable complexes

For Corollary 135 of arXiv:2607.21166, the nonpure shelling and
shellings of every pure skeleton follow by the same induction.
-/

@[expose] public section

open Finset TopComb.Leray PreAbstractSimplicialComplex TauCeti.SetLike
open TopComb.ShellabilityObstructions TopComb.IndCx
open TopComb.FlagObstructions (layer Sequential mem_deletionOn shellable_layer
  shellable_layer_of_top cm_layer_of_shellable)

namespace TopComb.SkeletonChordal

variable {V : Type} {D : Set (Finset V)}

/-- Convert from a hereditary family to the convention of nonempty faces. -/
def nonemptyFaces (D : Set (Finset V)) (hD : IsLowerSet D) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ∈ D}
  isRelLowerSet_faces := by
    rintro s ⟨h, hs⟩
    exact ⟨h, fun t ht hn => ⟨hn, hD ht hs⟩⟩

theorem mem_nonemptyFaces (hD : IsLowerSet D) (t : Finset V) :
    t ∈ nonemptyFaces D hD ↔ t.Nonempty ∧ t ∈ D := Iff.rfl

variable [LinearOrder V] {v : V}

omit [LinearOrder V] in
theorem nonemptyFaces_delete (hD : IsLowerSet D) (v : V) :
    subcomplexOn (nonemptyFaces D hD) {v}ᶜ =
      nonemptyFaces (vertexDeletion D v) (isLowerSet_vertexDeletion hD) := by
  refine SetLike.ext fun s => ?_
  rw [mem_deletionOn, mem_nonemptyFaces, mem_nonemptyFaces, mem_vertexDeletion, and_assoc]

theorem nonemptyFaces_link (hD : IsLowerSet D) (v : V) :
    PreAbstractSimplicialComplex.link (nonemptyFaces D hD) {v} =
      nonemptyFaces (vertexLink D v) (isLowerSet_vertexLink hD) := by
  refine SetLike.ext fun s => ?_
  rw [mem_link_nonempty, disjoint_singleton_right, union_comm, ← insert_eq,
    mem_nonemptyFaces, mem_nonemptyFaces, mem_vertexLink, and_iff_right (insert_nonempty _ _)]

theorem Shedding.replace (h : Shedding D v) (hD : IsLowerSet D)
    {t : Finset V} (ht : t ∈ D) (hv : v ∈ t) :
    ∃ u ∈ D, #u = #t ∧ v ∉ u ∧ t.erase v ⊆ u := by
  have hl : t.erase v ∈ vertexLink D v :=
    ⟨notMem_erase _ _, by rwa [insert_erase hv]⟩
  have hm : ¬ Maximal (· ∈ vertexDeletion D v) (t.erase v) := by
    intro hm
    exact h _ ⟨hl, fun _ hu => hm.2 (vertexLink_subset_vertexDeletion hD hu)⟩ hm
  have hsub : ∃ u ∈ vertexDeletion D v, t.erase v ⊆ u ∧ ¬ u ⊆ t.erase v := by
    by_contra! he
    exact hm ⟨vertexLink_subset_vertexDeletion hD hl, fun _ hu => he _ hu⟩
  obtain ⟨u, hu, hs, hn⟩ := hsub
  obtain ⟨x, hx, hnx⟩ := not_subset.mp hn
  have hi := isLowerSet_vertexDeletion hD (insert_subset hx hs) hu
  exact ⟨_, hi.1, by rw [card_insert_of_notMem hnx, card_erase_add_one hv],
    hi.2, subset_insert _ _⟩

/-- Corollary 135(c) implies (d) in arXiv:2607.21166, with shellability
of every pure skeleton as well. -/
theorem Decomposable.shellings (h : Decomposable D) (hD : IsLowerSet D) :
    IsNonpureShellable (nonemptyFaces D hD) ∧
      ∀ n, IsNonpureShellable (layer (nonemptyFaces D hD) n) := by
  induction h with
  | empty =>
    have he : nonemptyFaces (∅ : Set (Finset V)) hD = ⊥ := by
      refine SetLike.ext fun t => iff_of_false
        (fun ht => ((mem_nonemptyFaces hD t).mp ht).2) notMem_bot
    rw [he]
    exact ⟨isNonpureShellable_bot, fun _ => shellable_layer_of_top
      isNonpureShellable_bot (fun _ ht => (notMem_bot ht).elim)⟩
  | simplex S =>
    have he : nonemptyFaces {F | F ⊆ S} hD = indPre ⊥ S := by
      refine SetLike.ext fun s => ?_
      exact ⟨fun h => ⟨h.1, h.2, fun _ _ _ _ => id⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [he]
    have hh : FlagObstructions.Decomposable ⊥ S := .discrete fun _ _ _ _ => id
    exact ⟨hh.shellable, hh.layer_shellable⟩
  | @step D v hv hs _ _ idel ilink =>
    obtain ⟨hd, hd'⟩ := idel (isLowerSet_vertexDeletion hD)
    obtain ⟨hl, hl'⟩ := ilink (isLowerSet_vertexLink hD)
    constructor
    · apply isNonpureShellable_of_link (v := v)
      · rwa [isNonpureShellable_restrict_iff_subcomplexOn, nonemptyFaces_delete]
      · rwa [nonemptyFaces_link]
      rw [nonemptyFaces_delete, nonemptyFaces_link]
      intro s ht hm
      exact hs s ⟨ht.1.2, fun _ hu he => ht.2 ⟨ht.1.1.mono he, hu⟩ he⟩
        ⟨hm.1.2, fun _ hu he => hm.2 ⟨hm.1.1.mono he, hu⟩ he⟩
    · intro n
      apply shellable_layer (v := v)
      · rw [nonemptyFaces_delete]
        exact hd' _
      · rw [nonemptyFaces_link]
        exact hl' _
      intro t ht he hvt
      obtain ⟨u, hu, hc, hnu, hs⟩ := hs.replace hD ht.2 hvt
      exact ⟨u, ⟨card_pos.mp (hc.symm ▸ card_pos.mpr ht.1), hu⟩, hc.trans he, hnu, hs⟩

/-- Corollary 135(c) implies (e) in arXiv:2607.21166. -/
theorem Decomposable.sequential (h : Decomposable D) (hD : IsLowerSet D)
    (R : Type*) [CommRing R] : Sequential R (nonemptyFaces D hD) :=
  fun n => cm_layer_of_shellable ((h.shellings hD).2 n)

end TopComb.SkeletonChordal
