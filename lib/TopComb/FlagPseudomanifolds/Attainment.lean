module

public import TopComb.FlagPseudomanifolds.Cross
public import TopComb.FlagPseudomanifolds.Spheres

/-! # The minimizing example is a flag homology sphere

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical


open SetChain MissingFaces
open StellarMoves (mem_deletion_singleton)

private theorem cone_delete_aux {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
    {K : PreAbstractSimplicialComplex ι} {m : ℕ} {v w : ι}
    (hv : {v} ∈ K) (hc : (deletion K {v}).IsCone w) (hl : IsAcyclicBelow k (link K {v}) m) :
    IsAcyclicBelow k K (m+1) := by
  apply isAcyclicBelow_iff.mpr
  rintro (_|j) hj
  · exact acyc_zero k (.inr hv)
  have hs (s) (hs : s ∈ Leray.vertexDeletion (augFaces K) v) :
      insert w s ∈ Leray.vertexDeletion (augFaces K) v := by
    obtain ⟨hs,hs'⟩ := Leray.mem_vertexDeletion.mp hs
    have h : insert w s ∈ deletion K {v} := by
      rcases hs with rfl|hs
      · exact hc.apex_mem
      exact hc.insert_mem (mem_deletion_singleton.mpr ⟨hs,hs'⟩)
    obtain ⟨h,h'⟩ := mem_deletion_singleton.mp h
    exact Leray.mem_vertexDeletion.mpr ⟨.inr h,h'⟩
  apply Leray.acyc_of_boundsIn (S := augFaces K) (v := v)
    (fun s t h ht => augFaces_down _ ht _ h) (acyc_of_cone k hs _)
  apply Leray.Acyc.boundsIn
  have he : Leray.vertexLink (augFaces K) v = augFaces (link K {v}) := by
    ext
    rw [Leray.mem_vertexLink,mem_augFaces_link (.inr hv),disjoint_singleton_right,
      union_comm,← insert_eq]
  rw [he]
  exact isAcyclicBelow_iff.mp hl j (by omega)

private theorem cone_delete {ι : Type*} [Fintype ι] [de : DecidableEq ι] {k : Type*} [Field k]
    {K : PreAbstractSimplicialComplex ι} {m : ℕ} {v w : ι}
    (hv : {v} ∈ K) (hc : (deletion K {v}).IsCone w) (hl : IsAcyclicBelow k (link K {v}) m) :
    IsAcyclicBelow k K (m+1) := by
  let o := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [Subsingleton.elim de o.toDecidableEq] at hc hl
  exact cone_delete_aux hv hc hl

variable {d : ℕ} {S : Finset (Fin d × Fin 2)}

private theorem aug_cross : S ∈ augFaces (cross d) ↔
    ∀ i : Fin d, ∃ j : Fin 2, (i,j) ∉ S := by
  constructor
  · rintro (rfl|h)
    · exact fun _ => ⟨0,notMem_empty _⟩
    exact h.2
  · intro h
    rcases S.eq_empty_or_nonempty with he|he
    exacts [.inl he,.inr ⟨he,h⟩]

private theorem cross_inj (h : S ∈ augFaces (cross d)) :
    Set.InjOn Prod.fst (S : Set (Fin d × Fin 2)) := by
  rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy (he : i = i')
  subst i'
  obtain ⟨k,hk⟩ := aug_cross.mp h i
  have hne : k ≠ j := by rintro rfl; contradiction
  have hne' : k ≠ j' := by rintro rfl; contradiction
  rw [show j=j' by omega]

private theorem cross_le (h : S ∈ augFaces (cross d)) : #S ≤ d := by
  simpa using card_le_card_of_injOn Prod.fst
    (show Set.MapsTo Prod.fst (S : Set (Fin d × Fin 2)) (↑(univ : Finset (Fin d)) : Set _) from
      fun _ _ => mem_univ _) (cross_inj h)

theorem cross_flag (d : ℕ) : (cross d).IsFlag := by
  apply isFlag_iff.mpr
  intro T ht h
  refine ⟨ht,fun i => ?_⟩
  by_contra! hn
  have e := h (insert_nonempty (i,(0 : Fin 2)) {(i,1)})
    (insert_subset (hn 0) (singleton_subset_iff.mpr (hn 1))) card_le_two
  have eq := cross_inj (Or.inr e) (show (i,0) ∈ _ from mem_insert_self _ _)
    (show (i,1) ∈ _ from mem_insert_of_mem (mem_singleton_self _)) rfl
  simp at eq

private theorem cross_link (k : Type*) [Field k] (h : S ∈ augFaces (cross d))
    {m : ℕ} (hm : #S + m = d) :
    IsAcyclicBelow k (link (cross d) S) m ∧
      1 - (link (cross d) S).eulerChar = (-1)^m := by
  induction m generalizing S with
  | zero =>
    have he : link (cross d) S = ⊥ := by
      apply SetLike.ext
      intro t
      refine iff_of_false (fun ht => ?_) notMem_bot
      have hne := ((link (cross d) S).isRelLowerSet_faces ht).1.card_pos
      obtain ⟨hd,ht⟩ := (mem_augFaces_link h).mp (.inr ht)
      have hc := cross_le ht
      rw [card_union_of_disjoint hd] at hc
      omega
    exact ⟨isAcyclicBelow_zero,by rw [he,eulerChar_bot]; simp⟩
  | succ m ih =>
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show #(S.image Prod.fst) < #(univ : Finset (Fin d)) by
        rw [card_image_of_injOn (cross_inj h),card_univ,Fintype.card_fin]
        omega)
    have hx (j : Fin 2) : (i,j) ∉ S := fun he => hi (mem_image_of_mem _ he)
    let v := (i,(0 : Fin 2))
    let w := (i,(1 : Fin 2))
    let L := link (cross d) S
    have hv' (j : Fin 2) : {(i,j)} ∈ L := by
      apply (mem_augFaces_of_nonempty (singleton_nonempty _)).mp
      apply (mem_augFaces_link h).mpr
      refine ⟨disjoint_singleton_left.mpr (hx _),aug_cross.mpr fun a => ?_⟩
      by_cases ha : a = i
      · subst a
        obtain ⟨b,hb⟩ := exists_ne j
        exact ⟨b,by simp [hb,hx]⟩
      obtain ⟨b,hb⟩ := aug_cross.mp h a
      exact ⟨b,by simp [ha,hb]⟩
    have hv : {v} ∈ L := hv' _
    have hc : (deletion L {v}).IsCone w := by
      refine ⟨mem_deletion_singleton.mpr ⟨hv' _,by simp [v,w]⟩,?_⟩
      intro t ht
      obtain ⟨ht,hn⟩ := mem_deletion_singleton.mp ht
      refine mem_deletion_singleton.mpr ⟨?_,by simp [hn,show v ≠ w by simp [v,w]]⟩
      apply (mem_augFaces_of_nonempty (insert_nonempty _ _)).mp
      obtain ⟨hd,ht'⟩ := (mem_augFaces_link h).mp (.inr ht)
      refine (mem_augFaces_link h).mpr ⟨disjoint_insert_left.mpr ⟨hx _,hd⟩,
        aug_cross.mpr fun a => ?_⟩
      by_cases ha : a = i
      · subst a
        exact ⟨0,by simp [w,hx,show (i,0) ∉ t from hn]⟩
      obtain ⟨b,hb⟩ := aug_cross.mp ht' a
      simp only [mem_union,not_or] at hb
      exact ⟨b,by simp [w,ha,hb]⟩
    have hs := (mem_augFaces_link h).mp (Or.inr hv)
    obtain ⟨hl,he⟩ := ih hs.2 (by rw [card_union_of_disjoint hs.1,card_singleton]; omega)
    have hlink : link L {v} = link (cross d) ({v} ∪ S) := by
      rw [union_comm]
      exact link_link hs.1.symm
    rw [← hlink] at hl he
    refine ⟨cone_delete hv hc hl,?_⟩
    change 1 - L.eulerChar = _
    rw [eulerChar_eq_deletion_add_one_sub_link v (Set.toFinite _) hv,
      hc.eulerChar_eq_one (Set.toFinite _),pow_succ]
    linarith

/-- The minimizing flag complex has the homology sphere property over every field. -/
theorem cross_sphere (k : Type*) [Field k] (n : ℕ) : IsGorensteinStar k (cross (n+1)) n := by
  refine isGorensteinStar_iff_eulerChar.mpr ⟨fun _ hs => cross_le (.inr hs),
    fun S hs => cross_link k hs ?_⟩
  exact Nat.add_sub_of_le (cross_le hs)

end TopComb.FlagPseudomanifolds
