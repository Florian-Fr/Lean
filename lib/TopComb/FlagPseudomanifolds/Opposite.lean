module

public import TopComb.FlagPseudomanifolds.Incidence

/-! # Opposite vertices of a facet

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
theorem vertex_of_mem (h : S ∈ K) {x : ι} (hx : x ∈ S) : {x} ∈ K :=
  down h (singleton_subset_iff.mpr hx) (singleton_nonempty _)

theorem exists_opposite (h : ClosedFlag K d) (ht : T ∈ K) (hc : #T = d)
    {i : ι} (hi : i ∈ T) :
    ∃ x, x ∉ T ∧ insert x (T.erase i) ∈ K ∧ {x,i} ∉ K ∧ more K (T.erase i) = {i,x} := by
  have he : #(more K (T.erase i)) = 2 := by
    apply h.two
    · rcases (T.erase i).eq_empty_or_nonempty with he|he
      · exact .inl he
      exact .inr (down ht (erase_subset _ _) he)
    rw [card_erase_of_mem hi]
    have := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    omega
  have ha : i ∈ more K (T.erase i) := mem_more.mpr
    ⟨notMem_erase _ _,by rwa [insert_erase hi]⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp
    (show #((more K (T.erase i)).erase i) = 1 by rw [card_erase_of_mem ha,he])
  obtain ⟨hne,hx'⟩ := mem_erase.mp
    (show x ∈ (more K (T.erase i)).erase i by simp [hx])
  obtain ⟨hxt,hx'⟩ := mem_more.mp hx'
  have hxt' : x ∉ T := fun hx => hxt (mem_erase.mpr ⟨hne,hx⟩)
  refine ⟨x,hxt',hx',fun hx => ?_,by rw [← hx,insert_erase ha]⟩
  have h' : insert x T ∈ K := by
    apply insert_flag h.flag ht (vertex_of_mem hx (by simp))
    intro y hy
    by_cases e : y = i
    · exact e.symm ▸ hx
    exact pair_mem hx' (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨e,hy⟩))
  have := h.card_le h'
  rw [card_insert_of_notMem hxt',hc] at this
  omega

/-- Opposite vertices, indexed by the vertices in the chosen facet. -/
structure Opposite (K : PreAbstractSimplicialComplex ι) (T : Finset ι) (u : ι → ι) : Prop where
  outside : ∀ i ∈ T, u i ∉ T
  across : ∀ i ∈ T, insert (u i) (T.erase i) ∈ K
  nonedge : ∀ i ∈ T, {u i,i} ∉ K
  ridge : ∀ i ∈ T, more K (T.erase i) = {i,u i}

theorem opposites (h : ClosedFlag K d) (ht : T ∈ K) (hc : #T = d) :
    ∃ u, Opposite K T u := by
  obtain ⟨i,_⟩ := (K.isRelLowerSet_faces ht).1
  have : Nonempty ι := ⟨i⟩
  choose! u h₁ h₂ h₃ h₄ using fun i hi => exists_opposite h ht hc (i := i) hi
  exact ⟨u,h₁,h₂,h₃,h₄⟩

variable {u : ι → ι} {i j : ι}

theorem Opposite.mixed (ho : Opposite K T u) (hi : i ∈ T) (hj : j ∈ T) (he : i ≠ j) :
    {u i,j} ∈ K :=
  pair_mem (ho.across i hi) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_erase.mpr ⟨he.symm,hj⟩))

theorem Opposite.inj (ho : Opposite K T u) : Set.InjOn u (T : Set ι) := by
  intro i hi j hj he
  by_contra hn
  exact ho.nonedge j hj (he ▸ ho.mixed hi hj hn)

theorem more_lower (h : ClosedFlag K d) (hs : S = ∅ ∨ S ∈ K) :
    2*(d - #S) ≤ #(more K S) := by
  obtain ⟨T,hT,hst,hc⟩ := h.pure S hs
  obtain ⟨u,hu⟩ := opposites h hT hc
  let A := T \ S
  have ha : A ⊆ T := sdiff_subset
  have hd : Disjoint A (A.image u) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    exact hu.outside i (ha hi) (ha hx)
  have he : #(A ∪ A.image u) = 2*(d-#S) := by
    rw [card_union_of_disjoint hd,card_image_of_injOn (hu.inj.mono (coe_subset.mpr ha)),
      show #A = d-#S from (card_sdiff_of_subset hst).trans (by rw [hc]),two_mul]
  rw [← he]
  apply card_le_card
  refine union_subset (fun x hx => mem_more.mpr ⟨(mem_sdiff.mp hx).2,
    down hT (insert_subset (ha hx) hst) (insert_nonempty _ _)⟩) ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine mem_more.mpr ⟨fun e => hu.outside i (ha hi) (hst e),
    down (hu.across i (ha hi)) (insert_subset_insert _ ?_) (insert_nonempty _ _)⟩
  exact fun j hj => mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hi).2 hj,hst hj⟩

end TopComb.FlagPseudomanifolds
