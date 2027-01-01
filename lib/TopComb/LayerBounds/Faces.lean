module

public import TopComb.LayerBounds.Stars

/-! # Counting faces by connected expansion -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

/-- The `q`-element faces of a family of facets on the given ground set. -/
noncomputable def level (S : Set (Finset ι)) (W : Finset ι) (q : ℕ) : Finset (Finset ι) := by
  classical
  exact (W.powersetCard q).filter fun T => T ∈ faces S

omit [DecidableEq ι] in
theorem level_spec : T ∈ level S W q ↔ (T ⊆ W ∧ T.card = q) ∧ T ∈ faces S := by
  classical
  simp only [level, mem_filter, mem_powersetCard]

omit [DecidableEq ι] in
theorem Pure.mem_level (h : Pure S d W) (ha : A ∈ S) (ht : T ⊆ A) (hc : T.card = q) :
    T ∈ level S W q :=
  level_spec.mpr ⟨⟨ht.trans (h _ ha).1, hc⟩, _, ha, ht⟩

omit [DecidableEq ι] in
theorem level_upper : (level S W q).card ≤ W.card.choose q := by
  rw [← card_powersetCard]
  exact card_le_card fun _ hx => mem_powersetCard.mpr (level_spec.mp hx).1

theorem level_grow (h : Pure S d W) (hb : B ∈ S) {x : ι} (hx : x ∈ B)
    (hxU : x ∉ U) (hsub : B ⊆ insert x U) (hq : 1 ≤ q) :
    (level S U q).card + (d - 1).choose (q - 1) ≤ (level S (insert x U) q).card := by
  let J := (B.erase x).powersetCard (q - 1)
  let R := J.image (insert x)
  have hxJ (T) (ht : T ∈ J) : x ∉ T := fun hxT =>
    notMem_erase _ _ ((mem_powersetCard.mp ht).1 hxT)
  have hR : R.card = (d - 1).choose (q - 1) := by
    have hi : Set.InjOn (insert x) (↑J : Set (Finset ι)) := by
      intro V hV Z hZ he
      simpa only [erase_insert (hxJ V hV), erase_insert (hxJ Z hZ)]
        using congrArg (fun D : Finset ι => D.erase x) he
    unfold R
    rw [card_image_of_injOn hi]
    unfold J
    rw [card_powersetCard, card_erase_of_mem hx, (h _ hb).2]
  have hd : Disjoint (level S U q) R := by
    apply disjoint_left.mpr
    intro V hv hr
    obtain ⟨Z, _, rfl⟩ := mem_image.mp hr
    exact hxU ((level_spec.mp hv).1.1 (mem_insert_self _ _))
  rw [← hR, ← card_union_of_disjoint hd]
  apply card_le_card
  intro V hv
  apply level_spec.mpr
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨⟨hs, hc⟩, hm⟩ := level_spec.mp hv
    exact ⟨⟨hs.trans (subset_insert _ _), hc⟩, hm⟩
  obtain ⟨Z, hz, rfl⟩ := mem_image.mp hv
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hz
  have hs' := insert_subset hx (hs.trans (erase_subset _ _))
  exact ⟨⟨hs'.trans hsub, by rw [card_insert_of_notMem (hxJ _ hz)]; omega⟩, B, hb, hs'⟩

/-- Every new vertex in a connected expansion contributes at least
`choose (d - 1) (q - 1)` new faces. -/
theorem level_lower (h : Pure S d W) (hc : Linked S d ∅) (ha : A ∈ S)
    (hw : ∀ x ∈ W, ∃ D ∈ S, x ∈ D) (hq : 1 ≤ q) :
    d.choose q + (d - 1).choose (q - 1) * (W.card - d) ≤ (level S W q).card := by
  classical
  let P (U : Finset ι) := A ⊆ U ∧
    d.choose q + (d - 1).choose (q - 1) * (U.card - d) ≤ (level S U q).card
  let L := W.powerset.filter P
  have hA := (h A ha).2
  have h₀ : A ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (h A ha).1, Subset.refl _, ?_⟩
    have hs : A.powersetCard q ⊆ level S A q := by
      intro V hv
      exact level_spec.mpr ⟨mem_powersetCard.mp hv, A, ha, (mem_powersetCard.mp hv).1⟩
    simpa [card_powersetCard, hA] using card_le_card hs
  obtain ⟨U, hu, hmax⟩ := L.exists_max_image Finset.card ⟨A, h₀⟩
  obtain ⟨hW, hAU, hsize⟩ := mem_filter.mp hu
  have hUW := mem_powerset.mp hW
  have hdu := hA.symm.trans_le (card_le_card hAU)
  have contain (B) (hb : B ∈ S) : B ⊆ U := by
    have hp := hc A ha B hb (empty_subset _) (empty_subset _)
    clear hb
    induction hp with
    | refl => exact hAU
    | @tail C D _ he ih =>
      intro x hx
      by_contra hxu
      have hD := he.1.2.1.1
      have heq : insert x (C ∩ D) = D := by
        have hx' : x ∉ C ∩ D := fun hh => hxu (ih (mem_inter.mp hh).1)
        exact eq_of_subset_of_card_le (insert_subset hx inter_subset_right)
          (by rw [card_insert_of_notMem hx', he.1.2.2, (h _ hD).2])
      have hsub : D ⊆ insert x U := by
        nth_rw 1 [← heq]
        exact insert_subset_insert _ (inter_subset_left.trans ih)
      have hg := level_grow h hD hx hxu hsub hq
      have h₁ : insert x U ∈ L := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ((h D hD).1 hx) hUW),
          hAU.trans (subset_insert _ _), ?_⟩
        rw [card_insert_of_notMem hxu, show U.card + 1 - d = (U.card - d) + 1 by omega,
          Nat.mul_succ]
        omega
      have := hmax _ h₁
      rw [card_insert_of_notMem hxu] at this
      omega
  have he : W = U := by
    refine Subset.antisymm (fun x hx => ?_) hUW
    obtain ⟨D, hD, hxD⟩ := hw x hx
    exact contain D hD hxD
  rwa [he]

theorem star_lower (h : Pure S d W) (hn : QNormal S d q) (ht : T.card = q)
    (ha : A ∈ star S T) (hq : 1 ≤ q) :
    d.choose q + (d - 1).choose (q - 1) * ((support S W T).card - d) ≤
      (level (star S T) W q).card := by
  have hl := level_lower (h.support T) (hn.star ht.ge _ (Nat.zero_le _)) ha
    (fun _ hx => (support_spec.mp hx).2) hq
  refine hl.trans (card_le_card ?_)
  intro V hv
  obtain ⟨⟨hs, hc⟩, hm⟩ := level_spec.mp hv
  exact level_spec.mpr ⟨⟨fun _ hx => (support_spec.mp (hs hx)).1, hc⟩, hm⟩

end TopComb.LayerBounds
