module

public import BeyondPrimePowers.Birch.MatchingExchange

@[expose] public section

/-!
# Completing a larger matching to odd triangles

Hall's theorem assigns distinct third vertices after the local exchanges.
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {g : EdgeLabel V}
variable {M : Finset (Finset V)} {S : Finset V} {F : MatchingFrame g M S}
variable {L : Finset (Finset V)}

private theorem Optimal.new_covered_card (H : Optimal F L) :
    (covered L \ covered M).card = 2 := by
  rw [card_sdiff_of_subset H.covered_subset, H.matching.card_covered,
    F.matching.card_covered,H.size]
  omega

private theorem Optimal.exists_end (H : Optimal F L) {e : Finset V}
    (he : e ∈ L) (h : ¬ e ⊆ covered M) :
    ∃ a y, e = {a,y} ∧ a ∈ covered M ∧ y ∈ unused M := by
  obtain ⟨y,hy,hY⟩ := not_subset.mp h
  obtain ⟨a,hne,heq⟩ := H.matching.exists_other he hy
  have hEdge : g.Adj y a := g.isEdge_pair_iff.mp (heq ▸ (H.matching.1 e he).2)
  have ha : a ∈ covered M := by
    by_contra hn
    exact zero_ne_one ((F.free_independent y (mem_unused.mpr hY) a (mem_unused.mpr hn)).symm.trans hEdge)
  exact ⟨a,y,heq.trans (pair_comm _ _),ha,mem_unused.mpr hY⟩

private theorem Optimal.internal_odd (H : Optimal F L) {e : Finset V}
    (he : e ∈ L) (hOld : e ∉ M) (hCov : e ⊆ covered M)
    {u : V} (hu : u ∈ unused L) : g.IsOddTriple (insert u e) := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (H.matching.1 e he).1
  have ha := H.internal_label_zero he hOld (hCov (by simp : b ∈ ({a,b} : Finset V))) hu
  have he' : ({b,a} : Finset V) ∈ L := by rwa [pair_comm b a]
  have hn : ({b,a} : Finset V) ∉ M := by rwa [pair_comm b a]
  have hb := H.internal_label_zero he' hn (hCov (by simp : a ∈ ({a,b} : Finset V))) hu
  exact odd_insert_of_equal_labels (g.isEdge_pair_iff.mp (H.matching.1 _ he).2)
    ((g.symm _ _).trans (ha.trans (hb.symm.trans (g.symm _ _))))

private theorem Optimal.end_spare_odd (H : Optimal F L) {a y u : V} (he : ({a,y} : Finset V) ∈ L)
    (hy : y ∈ unused M) (hu : u ∈ unused L) (huS : u ∈ S) :
    g.IsOddTriple (insert u {a,y}) := by
  apply odd_insert_of_equal_labels (g.isEdge_pair_iff.mp (H.matching.1 _ he).2)
  rw [g.symm u a,H.end_spare_zero he hy hu huS,F.free_independent u (F.spare_free huS) y hy]

private theorem Optimal.end_tip_odd (H : Optimal F L) (m : M) {a y : V} (ha : a ∈ m.val)
    (he : ({a,y} : Finset V) ∈ L) (hy : y ∈ unused M) (hu : F.tip m ∈ unused L) :
    g.IsOddTriple (insert (F.tip m) {a,y}) := by
  apply odd_insert_of_equal_labels (g.isEdge_pair_iff.mp (H.matching.1 _ he).2)
  rw [g.symm (F.tip m) a,H.end_tip_zero m ha he hy hu,
    F.free_independent _ (F.tip_free m) y hy]

private theorem MatchingFrame.old_tip_odd (F : MatchingFrame g M S) (m : M) :
    g.IsOddTriple (insert (F.tip m) m.val) := by
  obtain ⟨a,b,_,heq⟩ := card_eq_two.mp (F.matching.1 m m.prop).1
  have hE : g.Adj a b := g.isEdge_pair_iff.mp (heq ▸ (F.matching.1 m m.prop).2)
  exact heq.symm ▸ odd_insert_of_equal_labels hE
    (F.tip_balance m a b (heq.symm ▸ (by simp : a ∈ ({a,b} : Finset V)))
      (heq.symm ▸ (by simp : b ∈ ({a,b} : Finset V))))

private theorem MatchingFrame.old_spare_odd (F : MatchingFrame g M S) (m : M) :
    ∃ r, ∀ u ∈ S, u ≠ r → g.IsOddTriple (insert u m.val) := by
  obtain ⟨r,hr⟩ := F.allowed m
  obtain ⟨a,b,_,heq⟩ := card_eq_two.mp (F.matching.1 m m.prop).1
  refine ⟨r,fun u hu hne => heq.symm ▸ ?_⟩
  have ha := hr a (heq.symm ▸ (by simp : a ∈ ({a,b} : Finset V))) u hu hne
  have hb := hr b (heq.symm ▸ (by simp : b ∈ ({a,b} : Finset V))) u hu hne
  exact odd_insert_of_equal_labels (g.isEdge_pair_iff.mp (heq ▸ (F.matching.1 m m.prop).2))
    ((g.symm _ _).trans (ha.trans (hb.symm.trans (g.symm _ _))))

private noncomputable def completionList (g : EdgeLabel V) (L : Finset (Finset V)) (e : Finset V) :
    Finset V :=
  haveI : DecidablePred (fun u => g.IsOddTriple (insert u e)) := Classical.decPred _
  (unused L).filter (fun u => g.IsOddTriple (insert u e))

@[simp]
private theorem mem_completionList {e : Finset V} {x : V} :
    x ∈ completionList g L e ↔ x ∈ unused L ∧ g.IsOddTriple (insert x e) := by
  classical
  unfold completionList
  exact mem_filter

private theorem Optimal.card_ends (H : Optimal F L) {B : Finset (Finset V)} (hB : B ⊆ L)
    (hEnd : ∀ e ∈ B, e ∉ M → ¬e ⊆ covered M) : (B \ M).card ≤ 2 := by
  have hp (e : ↥(B \ M)) : ∃ y : ↥(covered L \ covered M), y.val ∈ e.val := by
    have h := mem_sdiff.mp e.prop
    obtain ⟨a,y,he,_,hy⟩ := H.exists_end (hB h.1) (hEnd e h.1 h.2)
    have hyE : y ∈ e.val := he.symm ▸ (by simp : y ∈ ({a,y} : Finset V))
    exact ⟨⟨y,mem_sdiff.mpr ⟨mem_covered.mpr ⟨e,hB h.1,hyE⟩,mem_unused.mp hy⟩⟩,hyE⟩
  choose f hf using hp
  have hInj : Function.Injective f := fun e e' he => Subtype.ext
    (H.matching.eq_of_mem_both (hB (mem_sdiff.mp e.prop).1) (hB (mem_sdiff.mp e'.prop).1)
      (hf e) (he.symm ▸ hf e'))
  have h := Fintype.card_le_of_injective f hInj
  rw [Fintype.card_coe,Fintype.card_coe,H.new_covered_card] at h
  exact h


/-- Hall's cardinality inequalities for the possible third vertices of the larger matching. -/
private theorem Optimal.hall (H : Optimal F L) (hFree : L.card ≤ (unused L).card)
    {B : Finset (Finset V)} (hBL : B ⊆ L) : B.card ≤ (B.biUnion (completionList g L)).card := by
  classical
  let U := unused L
  let C := B.biUnion (completionList g L)
  change B.card ≤ C.card
  by_cases hInternal : ∃ e ∈ B, e ∉ M ∧ e ⊆ covered M
  · obtain ⟨e,he,hO,hS⟩ := hInternal
    have hSub : U ⊆ C := fun u hu => mem_biUnion.mpr
      ⟨e,he,mem_completionList.mpr ⟨hu,H.internal_odd (hBL he) hO hS hu⟩⟩
    exact (card_le_card hBL).trans (hFree.trans (card_le_card hSub))
  have hEnd (e) (he : e ∈ B) (hO : e ∉ M) : ¬ e ⊆ covered M :=
    fun hs => hInternal ⟨e,he,hO,hs⟩
  have hOwn (e : B) : ∃ m : M, (e.val ∈ M ∧ m.val = e.val) ∨
      (e.val ∉ M ∧ ∃ a y, e.val = {a,y} ∧ a ∈ m.val ∧ y ∈ unused M) := by
    by_cases he : e.val ∈ M
    · exact ⟨⟨e,he⟩,Or.inl ⟨he,rfl⟩⟩
    · obtain ⟨a,y,heq,hA,hY⟩ := H.exists_end (hBL e.prop) (hEnd e e.prop he)
      obtain ⟨m,hm,ha⟩ := mem_covered.mp hA
      exact ⟨⟨m,hm⟩,Or.inr ⟨he,a,y,heq,ha,hY⟩⟩
  choose owner ho using hOwn
  let A := univ.image (fun e : B => (owner e).val)
  have hAM : A ⊆ M := by
    intro m hm
    obtain ⟨e,-,rfl⟩ := mem_image.mp hm
    exact (owner e).prop
  have hOldSub : B ∩ M ⊆ A := by
    intro e he
    obtain ⟨heB,heM⟩ := mem_inter.mp he
    have hm := (ho ⟨e,heB⟩).resolve_right (fun h => h.1 heM)
    exact mem_image.mpr ⟨⟨e,heB⟩,mem_univ _,hm.2⟩
  let tip (m : A) := F.tip ⟨m,hAM m.prop⟩
  let T := univ.image tip
  have hTc : T.card = A.card := by
    have hinj : Function.Injective tip := fun m n h => Subtype.ext
      (congrArg (fun a : M => a.val) (F.tip_injective h))
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have hKept : T ∩ U ⊆ C := by
    intro v hv
    obtain ⟨hvt,hvu⟩ := mem_inter.mp hv
    obtain ⟨m,-,rfl⟩ := mem_image.mp hvt
    obtain ⟨e,-,heq⟩ := mem_image.mp m.prop
    have heOwn : (⟨m.val,hAM m.prop⟩ : M) = owner e := Subtype.ext heq.symm
    have hEqTip : tip m = F.tip (owner e) := congrArg F.tip heOwn
    rw [hEqTip] at hvu
    refine mem_biUnion.mpr ⟨e,e.prop,mem_completionList.mpr ⟨hEqTip.symm ▸ hvu,?_⟩⟩
    rw [hEqTip]
    rcases ho e with ⟨-,he⟩ | ⟨-,a,y,he,ha,hy⟩
    · rw [← he]
      exact F.old_tip_odd (owner e)
    · rw [he]
      apply H.end_tip_odd (owner e) ha (he ▸ hBL e.prop) hy hvu
  let W := covered L \ covered M
  let K := S ∩ U
  have hW : W.card = 2 := H.new_covered_card
  have hTdis : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro v hv hs
    obtain ⟨m,-,rfl⟩ := mem_image.mp hv
    exact F.tip_not_spare ⟨m,hAM m.prop⟩ hs
  have hMiss : T \ U ⊆ W \ S := by
    intro v hv
    obtain ⟨hvT,hvU⟩ := mem_sdiff.mp hv
    obtain ⟨m,-,rfl⟩ := mem_image.mp hvT
    have hL : tip m ∈ covered L := by simpa [U] using hvU
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hL,mem_unused.mp (F.tip_free ⟨m,hAM m.prop⟩)⟩,
      F.tip_not_spare ⟨m,hAM m.prop⟩⟩
  have hK : K = S \ W := by
    ext v
    simp only [K,U,W,mem_inter,mem_unused,mem_sdiff,not_and,not_not]
    exact ⟨fun ⟨hv,hn⟩ => ⟨hv,fun h => (hn h).elim⟩,
      fun ⟨hv,h⟩ => ⟨hv,fun hc => mem_unused.mp (F.spare_free hv) (h hc)⟩⟩
  have hLost : (T \ U).card + 1 ≤ K.card := by
    have ha := card_sdiff_add_card_inter W S
    have hb := card_sdiff_add_card_inter S W
    rw [inter_comm W S,hW] at ha
    rw [← hK,F.spare_card] at hb
    have := card_le_card hMiss
    omega
  have hTsum := card_sdiff_add_card_inter T U
  by_cases hChange : (B \ M).Nonempty
  · obtain ⟨e,heB,heM⟩ := hChange.imp (fun _ he => mem_sdiff.mp he)
    let e' : B := ⟨e,heB⟩
    obtain ⟨-,a,y,heq,ha,hy⟩ := (ho e').resolve_left (fun h => heM h.1)
    change e = {a,y} at heq
    have hKsub : K ⊆ C := by
      intro u hu
      obtain ⟨huS,huL⟩ := mem_inter.mp hu
      refine mem_biUnion.mpr ⟨e,heB,mem_completionList.mpr ⟨huL,?_⟩⟩
      rw [heq]
      exact H.end_spare_odd (heq ▸ hBL heB) hy huL huS
    have hOb : (owner e').val ∉ B ∩ M := by
      intro h
      have hv : a ∈ e := heq.symm ▸ (by simp : a ∈ ({a,y} : Finset V))
      have h := H.matching.eq_of_mem_both (hBL heB) (hBL (mem_inter.mp h).1) hv ha
      exact heM (h.symm ▸ (owner e').prop)
    have hSub : insert ((owner e').val) (B ∩ M) ⊆ A := by
      intro m hm
      rcases mem_insert.mp hm with rfl | hm
      · exact mem_image.mpr ⟨e',mem_univ _,rfl⟩
      · exact hOldSub hm
    have hAC := card_le_card hSub
    rw [card_insert_of_notMem hOb] at hAC
    have hBC := H.card_ends hBL hEnd
    have hEq := card_sdiff_add_card_inter B M
    have hTot := card_le_card (union_subset hKept hKsub)
    have hD : Disjoint (T ∩ U) K := hTdis.mono inter_subset_left inter_subset_left
    rw [card_union_of_disjoint hD] at hTot
    omega
  · have hBM : B ⊆ M := fun e h => not_not.mp (fun hn => hChange ⟨e,mem_sdiff.mpr ⟨h,hn⟩⟩)
    have hBA : B ⊆ A := fun e he => hOldSub (mem_inter.mpr ⟨he,hBM he⟩)
    have hBAc := card_le_card hBA
    rcases (T \ U).eq_empty_or_nonempty with hNil | ⟨t,ht⟩
    · have h := card_le_card hKept
      rw [hNil,card_empty] at hTsum
      omega
    · obtain ⟨m,-,rfl⟩ := mem_image.mp (mem_sdiff.mp ht).1
      obtain ⟨e,-,hmEq⟩ := mem_image.mp m.prop
      have heq := ((ho e).resolve_right (fun h => h.1 (hBM e.prop))).2
      have hmB : m.val ∈ B := (hmEq.symm.trans heq).symm ▸ e.prop
      obtain ⟨r,hr⟩ := F.old_spare_odd ⟨m,hAM m.prop⟩
      have hSp : K.erase r ⊆ C := by
        intro u hu
        obtain ⟨hur,huK⟩ := mem_erase.mp hu
        exact mem_biUnion.mpr ⟨m.val,hmB,mem_completionList.mpr
          ⟨(mem_inter.mp huK).2, hr u (mem_inter.mp huK).1 hur⟩⟩
      have hSpa : K.card ≤ (K.erase r).card + 1 := by
        by_cases h : r ∈ K
        · rw [card_erase_add_one h]
        · rw [erase_eq_of_notMem h]
          omega
      have hTot := card_le_card (union_subset hKept hSp)
      have hD : Disjoint (T ∩ U) (K.erase r) :=
        hTdis.mono inter_subset_left ((erase_subset _ _).trans inter_subset_left)
      rw [card_union_of_disjoint hD] at hTot
      omega

/-- A matching larger than the selected matching yields an odd triangle packing of size one
larger, provided there are at least three vertices per old edge and three spare vertices. -/
theorem MatchingFrame.exists_larger_oddPacking (F : MatchingFrame g M S)
    (hSpace : 3 * M.card + 3 ≤ Fintype.card V)
    {K : Finset (Finset V)} (hK : IsPacking 2 g.IsEdge K) (hKc : M.card < K.card) :
    ∃ Q, IsPacking 3 g.IsOddTriple Q ∧ Q.card = M.card + 1 := by
  classical
  obtain ⟨L,⟨H⟩⟩ := F.exists_optimal hK hKc
  have hFree : L.card ≤ (unused L).card := by
    unfold unused
    rw [card_sdiff_of_subset (subset_univ _),card_univ,H.matching.card_covered,H.size]
    omega
  let choices (e : L) := completionList g L e.val
  have hh (D : Finset L) : D.card ≤ (D.biUnion choices).card := by
    let B := D.image Subtype.val
    have hb : B ⊆ L := fun _ h => by
      obtain ⟨e,-,rfl⟩ := mem_image.mp h
      exact e.prop
    have h := H.hall hFree hb
    have hCard : B.card = D.card := card_image_of_injective _ Subtype.val_injective
    rw [hCard] at h
    change D.card ≤ ((D.image Subtype.val).biUnion (completionList g L)).card at h
    have heq : (D.image Subtype.val).biUnion (completionList g L) = D.biUnion choices := by
      ext u
      simp only [mem_biUnion,mem_image]
      constructor
      · rintro ⟨_,⟨d,hd,rfl⟩,hu⟩
        exact ⟨d,hd,hu⟩
      · rintro ⟨d,hd,hu⟩
        exact ⟨d.val,⟨d,hd,rfl⟩,hu⟩
    rwa [heq] at h
  obtain ⟨tip,hinj,htip⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hh
  obtain ⟨hQ,hQcard⟩ := H.matching.complete tip hinj
    (fun e => (mem_completionList.mp (htip e)).1) (fun e => (mem_completionList.mp (htip e)).2)
  exact ⟨_,hQ,hQcard.trans H.size⟩


/-- In the absence of a packing of size `q`, some switch has no matching of size `q`.
The condition on five-cycles is the one supplied by the integer Jordan index. -/
theorem EdgeLabel.exists_switch_no_matching (g : EdgeLabel V) {q : ℕ}
    (hV : Fintype.card V = 3 * q) (hLink : g.NoLinkFiveCycle)
    (hNo : ¬ ∃ P, IsPacking 3 g.IsOddTriple P ∧ P.card = q) :
    ∃ s : V → ZMod 2, ∀ K, IsPacking 2 (g.switch s).IsEdge K → K.card < q := by
  classical
  let all := univ.filter (fun P : Finset (Finset V) => IsPacking 3 g.IsOddTriple P)
  have hEmp : (∅ : Finset (Finset V)) ∈ all := by
    exact mem_filter.mpr ⟨mem_univ _, by simp [IsPacking]⟩
  obtain ⟨P,hP,hMax⟩ := exists_max_image all card ⟨∅,hEmp⟩
  have hp := (mem_filter.mp hP).2
  have hm (Q) (hQ : IsPacking 3 g.IsOddTriple Q) : Q.card ≤ P.card :=
    hMax Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)
  have hlt : P.card < q := by
    by_contra! h
    obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq h
    exact hNo ⟨R,hp.mono hR,hRc⟩
  have hUnused : 3 ≤ (unused P).card := by
    unfold unused
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hV,hp.card_covered]
    omega
  obtain ⟨s,M,S,hMC,⟨F⟩⟩ := g.exists_matchingFrame hp hm hLink hUnused
  refine ⟨s,fun K hK => ?_⟩
  by_contra! h
  have hKM : M.card < K.card := by omega
  have hSpace : 3 * M.card + 3 ≤ Fintype.card V := by omega
  obtain ⟨R,hR,hRc⟩ := F.exists_larger_oddPacking hSpace hK hKM
  have hR' : IsPacking 3 g.IsOddTriple R :=
    ⟨fun e he => ⟨(hR.1 e he).1,(g.switch_isOddTriple s e).mp (hR.1 e he).2⟩,hR.2⟩
  have := hm R hR'
  omega

end BeyondPrimePowers.Birch
