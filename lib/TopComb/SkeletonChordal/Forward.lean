module

public import TopComb.SkeletonChordal.Dual

/-!
# Vertex decomposition of the Alexander dual

The forward implication in Main Theorem I of arXiv:2607.21166. The
induction allows the ground set to have elements outside the complex.
Such elements are taken first to handle singleton nonfaces.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.SkeletonChordal

variable {V : Type*} [LinearOrder V] {K : Set (Finset V)} {S : Finset V} {v : V}

/-- The exchange criterion at a skeleton-very-weakly-simplicial vertex. -/
theorem Simplicial.exchange (h : Simplicial .veryWeak K S v)
    (hv : v ∈ S) (hem : ∅ ∈ K) (hall : ∀ a ∈ S, ({a} : Finset V) ∈ K) :
    Exchange K S v := by
  intro H hh hmiss
  obtain ⟨hs, hnv⟩ := subset_erase.mp hh
  have hbig : 1 < #H := by
    by_contra! he
    have hn : #H ≠ 0 := fun e => hmiss ((card_eq_zero.mp e).symm ▸ hem)
    obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : #H = 1)
    exact hmiss (hall a (hs (mem_singleton_self _)))
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hbig
  by_contra! he
  have hn : insert v (H.erase x) ≠ insert v (H.erase y) := by
    intro h'
    have hmem : x ∈ insert v (H.erase y) := mem_insert_of_mem (mem_erase.mpr ⟨hxy, hx⟩)
    rw [← h'] at hmem
    exact (mem_insert.mp hmem).elim (fun e => hnv (e ▸ hx)) (notMem_erase _ _)
  have hc (x : V) (hx : x ∈ H) : #(insert v (H.erase x)) = #H := by
    rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hnv), card_erase_of_mem hx]
    omega
  have hu : insert v (H.erase x) ∪ insert v (H.erase y) = insert v H := by
    ext i
    simp only [mem_union, mem_insert, mem_erase]
    grind
  have hres := h _ (insert_subset hv ((erase_subset x H).trans hs)) (he x hx)
    (mem_insert_self _ _) _ (insert_subset hv ((erase_subset y H).trans hs)) (he y hy)
    (mem_insert_self _ _) hn ((hc _ hx).trans (hc _ hy).symm)
    (by rw [hu, card_insert_of_notMem hnv, hc x hx])
  rw [hu, erase_insert hnv] at hres
  exact hmiss hres

/-- Lemma 125 of arXiv:2607.21166. -/
theorem Simplicial.shedding (h : Simplicial .veryWeak K S v)
    (hK : IsLowerSet K) (hv : v ∈ S) (hall : ∀ a ∈ S, ({a} : Finset V) ∈ K) :
    Shedding (dualOn S K) v :=
  (h.exchange hv (hK (empty_subset _) (hall v hv)) hall).shedding hv

/-- At an E-simplicial vertex in every skeleton, the link satisfies
the ordered condition for every labeling. -/
theorem Simplicial.ordered_link (h : Simplicial .emtander K S v) (hv : v ∈ S)
    (l : V → ℕ) : Ordered .emtander (vertexLink K v) (S.erase v) l := by
  intro w _ F hf hF _ G hg hG _ hne he H hh hc
  have hfs := (hf.trans (filter_subset _ _)).trans (erase_subset _ _)
  have hgs := (hg.trans (filter_subset _ _)).trans (erase_subset _ _)
  have hn : insert v F ≠ insert v G := by
    intro h'
    apply hne
    simpa only [erase_insert hF.1, erase_insert hG.1] using congrArg (·.erase v) h'
  have hvH : v ∉ H := fun hx => (mem_union.mp (hh hx)).elim hF.1 hG.1
  refine ⟨hvH, h _ (insert_subset hv hfs) hF.2 (mem_insert_self _ _) _
    (insert_subset hv hgs) hG.2 (mem_insert_self _ _) hn ?_ _ ?_ ?_⟩
  · rw [card_insert_of_notMem hF.1, card_insert_of_notMem hG.1, he]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ (mem_insert_self _ _)
    exact (mem_union.mp (hh hx)).elim (fun hx => mem_union_left _ (mem_insert_of_mem hx))
      fun hx => mem_union_right _ (mem_insert_of_mem hx)
  · rw [card_insert_of_notMem hvH, card_insert_of_notMem hF.1, hc]

theorem Chordal.exists_exchange (h : Chordal .emtander K S) (hK : IsLowerSet K)
    (hs : S.Nonempty) (hem : ∅ ∈ K) :
    ∃ v ∈ S, Simplicial .emtander K S v ∧ Exchange K S v := by
  by_cases hall : ∀ a ∈ S, ({a} : Finset V) ∈ K
  · obtain ⟨v, hv, hp⟩ := h.exists_simplicial hs
    exact ⟨v, hv, hp, (hp.mid hK).weak.veryWeak.exchange hv hem hall⟩
  push Not at hall
  obtain ⟨v, hv, hn⟩ := hall
  refine ⟨v, hv, fun _ _ hF hvF => (hn (hK (singleton_subset_iff.mpr hvF) hF)).elim, ?_⟩
  intro H _ hmiss
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (show H ≠ ∅ from fun e => hmiss (e.symm ▸ hem))
  exact ⟨x, hx, fun he => hn (hK (singleton_subset_iff.mpr (mem_insert_self _ _)) he)⟩

/-- **Theorem 126 of arXiv:2607.21166.** The Alexander dual of a
skeleton-E-chordal complex is vertex-decomposable, without a purity
assumption on either complex. -/
theorem Chordal.decomposable (h : Chordal .emtander K S) (hK : IsLowerSet K) :
    Decomposable (dualOn S K) := by
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    by_cases hem : ∅ ∈ K
    · by_cases hs : S.Nonempty
      · obtain ⟨v, hv, hsim, he⟩ := h.exists_exchange hK hs hem
        obtain ⟨l, hi, hl⟩ := h
        have h : Chordal .emtander K S := ⟨l, hi, hl⟩
        have hd : Decomposable (vertexDeletion (dualOn S K) v) := by
          rw [deletion_dual hv]
          exact ih _ (erase_ssubset hv)
            ⟨l, hi.mono (coe_subset.mpr (erase_subset _ _)), hsim.ordered_link hv l⟩
            (isLowerSet_vertexLink hK)
        by_cases hv' : ({v} : Finset V) ∈ dualOn S K
        · refine .step v hv' (he.shedding hv) hd ?_
          rw [link_dual hv]
          exact ih _ (erase_ssubset hv) (h.restrict (erase_subset _ _)) hK
        have hm : ∀ F ∈ dualOn S K, v ∉ F := fun _ hf hvF =>
          hv' (isLowerSet_dualOn _ hK (singleton_subset_iff.mpr hvF) hf)
        rwa [vertexDeletion_eq_self hm] at hd
      · have hn : dualOn S K = ∅ := by
          rw [not_nonempty_iff_eq_empty.mp hs]
          exact Set.eq_empty_of_forall_notMem fun _ hf => hf.2 (by simpa)
        rw [hn]
        exact .empty
    · have eq : dualOn S K = {F | F ⊆ S} := by
        ext F
        exact ⟨fun hf => hf.1, fun hf => ⟨hf, fun he => hem (hK (empty_subset _) he)⟩⟩
      rw [eq]
      exact .simplex _

end TopComb.SkeletonChordal
