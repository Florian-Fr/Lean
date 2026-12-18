module

public import BeyondPrimePowers.Birch.SelectedMatching

@[expose] public section

/-!
# Exchanges in a larger matching

A larger matching is chosen to maximize the retained edges, then the covered spare vertices,
then the edges joining an endpoint to the tip of its original triangle.
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {g : EdgeLabel V}

omit [Fintype V] in
theorem IsPacking.exists_other {e : Finset V} {P : Finset (Finset V)} {good : Finset V → Prop}
    (hP : IsPacking 2 good P) (he : e ∈ P) {a : V} (ha : a ∈ e) :
    ∃ b, a ≠ b ∧ e = {a,b} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (hP.1 e he).1
  rcases mem_insert.mp ha with rfl | h
  · exact ⟨y,hxy,rfl⟩
  · rw [mem_singleton.mp h]
    exact ⟨x,hxy.symm,pair_comm _ _⟩

omit [Fintype V] in
theorem IsPacking.covered_erase {r : ℕ} {good : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) {e : Finset V} (he : e ∈ P) :
    covered (P.erase e) = covered P \ e := by
  ext x
  simp only [mem_covered, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨f, ⟨hne,hf⟩, hxf⟩
    exact ⟨⟨f,hf,hxf⟩, fun hxe => hne (hP.eq_of_mem_both hf he hxf hxe)⟩
  · rintro ⟨⟨f,hf,hxf⟩,hxe⟩
    exact ⟨f,⟨fun h => hxe (h ▸ hxf),hf⟩,hxf⟩

omit [Fintype V] in
theorem adj_of_mem_pair_of_edge {e : Finset V} {a b : V} (he : g.IsEdge e)
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : g.Adj a b := by
  have he' : ({a,b} : Finset V) ⊆ e := by simp [insert_subset_iff, ha, hb]
  have heq := eq_of_subset_of_card_le he' (by rw [g.card_of_edge he]; simp [hne])
  exact g.isEdge_pair_iff.mp (heq.symm ▸ he)

omit [Fintype V] in
theorem odd_insert_of_equal_labels {a b x : V} (he : g.Adj a b)
    (h : g.label x a = g.label x b) : g.IsOddTriple {x,a,b} := by
  refine ⟨x,a,b,rfl,?_⟩
  change g.label a b = 1 at he
  unfold EdgeLabel.triple
  rw [he, g.symm b x, ← h, add_right_comm, bit_add_self, zero_add]

variable {M : Finset (Finset V)} {S : Finset V}

def MatchingFrame.IsTipEdge (F : MatchingFrame g M S) (f : Finset V) : Prop :=
  ∃ (m : M) (a : V), a ∈ m.val ∧ f = {a,F.tip m}

noncomputable def MatchingFrame.tipScore (F : MatchingFrame g M S) (L : Finset (Finset V)) : ℕ :=
  haveI : DecidablePred F.IsTipEdge := Classical.decPred _
  (L.filter F.IsTipEdge).card

/-- The three maximization criteria used for the exchanges. -/
structure Optimal (F : MatchingFrame g M S) (L : Finset (Finset V)) where
  matching : IsPacking 2 g.IsEdge L
  size : L.card = M.card + 1
  retain : ∀ Q, IsPacking 2 g.IsEdge Q → Q.card = L.card →
    (Q ∩ M).card ≤ (L ∩ M).card
  spares : ∀ Q, IsPacking 2 g.IsEdge Q → Q.card = L.card →
    (Q ∩ M).card = (L ∩ M).card → (covered Q ∩ S).card ≤ (covered L ∩ S).card
  tips : ∀ Q, IsPacking 2 g.IsEdge Q → Q.card = L.card →
    (Q ∩ M).card = (L ∩ M).card → (covered Q ∩ S).card = (covered L ∩ S).card →
    F.tipScore Q ≤ F.tipScore L

theorem MatchingFrame.exists_optimal (F : MatchingFrame g M S)
    {K : Finset (Finset V)} (hK : IsPacking 2 g.IsEdge K) (hKc : M.card < K.card) :
    ∃ L, Nonempty (Optimal F L) := by
  classical
  obtain ⟨L₀,hL₀,hL₀c⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hKc)
  let all := univ.filter (fun Q : Finset (Finset V) => IsPacking 2 g.IsEdge Q ∧ Q.card = M.card + 1)
  let r (Q : Finset (Finset V)) := (Q ∩ M).card
  let t (Q : Finset (Finset V)) := (covered Q ∩ S).card
  have hLmem : L₀ ∈ all := mem_filter.mpr ⟨mem_univ _, hK.mono hL₀, hL₀c⟩
  obtain ⟨R,hR,hRtop⟩ := exists_max_image all r ⟨L₀,hLmem⟩
  let allR := all.filter (fun Q => r Q = r R)
  have hRmem : R ∈ allR := mem_filter.mpr ⟨hR,rfl⟩
  obtain ⟨T,hT,hTtop⟩ := exists_max_image allR t ⟨R,hRmem⟩
  let allT := allR.filter (fun Q => t Q = t T)
  have hTmem : T ∈ allT := mem_filter.mpr ⟨hT,rfl⟩
  obtain ⟨L,hL,hLtop⟩ := exists_max_image allT F.tipScore ⟨T,hTmem⟩
  have hLR := (mem_filter.mp hL).1
  have heR := (mem_filter.mp hLR).2
  have heT := (mem_filter.mp hL).2
  obtain ⟨hLpack,hLc⟩ := (mem_filter.mp (mem_filter.mp hLR).1).2
  refine ⟨L,⟨hLpack,hLc,?_,?_,?_⟩⟩
  · intro Q hQ hQc
    exact (hRtop Q (mem_filter.mpr ⟨mem_univ _,hQ,hQc.trans hLc⟩)).trans_eq heR.symm
  · intro Q hQ hQc hEq
    exact (hTtop Q (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hQ,hQc.trans hLc⟩,
      hEq.trans heR⟩)).trans_eq heT.symm
  · intro Q hQ hQc hEq hEq'
    exact hLtop Q (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hQ,hQc.trans hLc⟩,hEq.trans heR⟩,hEq'.trans heT⟩)

omit [Fintype V] in
private theorem isPacking_insert_erase {L : Finset (Finset V)} (hL : IsPacking 2 g.IsEdge L)
    {f e : Finset V} (he : g.IsEdge e)
    (hdis : ∀ z ∈ L, z ≠ f → Disjoint e z) :
    IsPacking 2 g.IsEdge (insert e (L.erase f)) := by
  apply (hL.mono (erase_subset _ _)).insert_of_disjoint (g.card_of_edge he) he
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨z,hz,hxz⟩ := mem_covered.mp h
  exact Finset.disjoint_left.mp (hdis z (mem_erase.mp hz).2 (mem_erase.mp hz).1) hx hxz

/-- The chosen larger matching covers every vertex of the selected matching. -/
theorem Optimal.covered_subset {F : MatchingFrame g M S} {L : Finset (Finset V)}
    (H : Optimal F L) : covered M ⊆ covered L := by
  intro a ha
  by_contra hFree
  obtain ⟨e,he,ha⟩ := mem_covered.mp ha
  obtain ⟨b,hab,rfl⟩ := F.matching.exists_other he ha
  have hN : ({a,b} : Finset V) ∉ L := fun h => hFree (mem_covered.mpr ⟨_,h,by simp⟩)
  have hF : ∃ f ∈ L, f ∉ M ∧ (b ∈ covered L → b ∈ f) := by
    by_cases hb : b ∈ covered L
    · obtain ⟨f,hf,hbf⟩ := mem_covered.mp hb
      exact ⟨f,hf,fun hfM => hN
        ((F.matching.eq_of_mem_both hfM he hbf (by simp)) ▸ hf),fun _ => hbf⟩
    · have hne : ¬ L ⊆ M := fun h => by have := card_le_card h; have := H.size; omega
      obtain ⟨f,hf,hfM⟩ := not_subset.mp hne
      exact ⟨f,hf,hfM,fun h => (hb h).elim⟩
  obtain ⟨f,hf,hfM,hbf⟩ := hF
  let Q := insert ({a,b} : Finset V) (L.erase f)
  have hPack : IsPacking 2 g.IsEdge Q := by
    apply isPacking_insert_erase H.matching (F.matching.1 _ he).2
    intro z hz hzf
    rw [Finset.disjoint_left]
    intro u hu huz
    rcases mem_insert.mp hu with rfl | hu
    · exact hFree (mem_covered.mpr ⟨z,hz,huz⟩)
    · obtain rfl := mem_singleton.mp hu
      exact hzf (H.matching.eq_of_mem_both hz hf huz (hbf (mem_covered.mpr ⟨z,hz,huz⟩)))
  have hc : Q.card = L.card := by
    rw [card_insert_of_notMem (fun h => hN (mem_erase.mp h).2),card_erase_add_one hf]
  have hsub : insert ({a,b} : Finset V) (L ∩ M) ⊆ Q ∩ M := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨mem_insert_self _ _,he⟩
    · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
        ⟨fun h => hfM (h ▸ (mem_inter.mp hw).2),(mem_inter.mp hw).1⟩),(mem_inter.mp hw).2⟩
  have hlt := card_le_card hsub
  rw [card_insert_of_notMem (fun h => hN (mem_inter.mp h).1)] at hlt
  have := H.retain Q hPack hc
  omega


/-- If a changed edge has two old endpoints, an uncovered vertex has label zero to either. -/
theorem Optimal.internal_label_zero {F : MatchingFrame g M S} {L : Finset (Finset V)}
    (H : Optimal F L) {a b x : V} (he : ({a,b} : Finset V) ∈ L)
    (hNot : ({a,b} : Finset V) ∉ M) (hb : b ∈ covered M) (hx : x ∈ unused L) :
    g.label a x = 0 := by
  apply bit_eq_zero_of_ne_one
  intro hax
  obtain ⟨old,hm,hbOld⟩ := mem_covered.mp hb
  obtain ⟨c,hbc,rfl⟩ := F.matching.exists_other hm hbOld
  have hca : c ≠ a := fun h => hNot (by simpa [h,pair_comm] using hm)
  have hac := hca.symm
  have hcx : c ≠ x := fun h => mem_unused.mp hx
    (H.covered_subset (mem_covered.mpr ⟨_,hm,by simp [h]⟩))
  have hbx : b ≠ x := fun h => mem_unused.mp hx (h ▸ H.covered_subset hb)
  have hab : a ≠ b := fun h => by
    have hh : g.Adj a b := g.isEdge_pair_iff.mp (H.matching.1 _ he).2
    exact g.not_adj_diag b (h ▸ hh)
  have hcCov : c ∈ covered M := mem_covered.mpr ⟨{b,c},hm,by simp⟩
  obtain ⟨f,hf,hcf⟩ := mem_covered.mp (H.covered_subset hcCov)
  have hEf : ({a,b} : Finset V) ≠ f := fun h => by
    have hcE : c ∈ ({a,b} : Finset V) := h.symm ▸ hcf
    simp [hca,hbc.symm] at hcE
  have hFnot : f ∉ M := fun hfM => by
    have hfbc := F.matching.eq_of_mem_both hfM hm hcf (by simp)
    have hSame := H.matching.eq_of_mem_both he hf (v := b) (by simp) (hfbc.symm ▸ (by simp : b ∈ ({b,c} : Finset V)))
    exact hEf hSame
  let A : Finset V := {a,x}
  let B : Finset V := {b,c}
  have hAB : Disjoint A B := by simp [A,B,Finset.disjoint_left,hab,hac,hbx.symm,hcx.symm]
  have hA : g.IsEdge A := ⟨a,x,rfl,hax⟩
  have hB : g.IsEdge B := (F.matching.1 _ hm).2
  let R : Finset (Finset V) := {{a,b}, f}
  let Z : Finset (Finset V) := {A,B}
  have hZ : IsPacking 2 g.IsEdge Z :=
    (isPacking_singleton (g.card_of_edge hB) hB).insert_of_disjoint (g.card_of_edge hA) hA
      (by simpa [covered] using hAB)
  have hZa : A ≠ B := fun h => Finset.disjoint_left.mp hAB (by simp [A] : a ∈ A)
    (h ▸ (by simp [A] : a ∈ A))
  have hRsub : R ⊆ L := by simp [R,insert_subset_iff,he,hf]
  have hOld : IsPacking 2 g.IsEdge (L \ R) := H.matching.mono sdiff_subset
  have hDs : Disjoint (covered (L \ R)) (covered Z) := by
    rw [Finset.disjoint_left]
    intro u hu hz
    obtain ⟨D,hD,huD⟩ := mem_covered.mp hu
    obtain ⟨E,hE,huE⟩ := mem_covered.mp hz
    have hDL := (mem_sdiff.mp hD).1
    have hNR := (mem_sdiff.mp hD).2
    have hNe : D ≠ ({a,b} : Finset V) := fun h => hNR (h ▸ (by simp [R] : ({a,b} : Finset V) ∈ R))
    have hNf : D ≠ f := fun h => hNR (h.symm ▸ (by simp [R] : f ∈ R))
    rcases mem_insert.mp hE with rfl | hE
    · rcases mem_insert.mp huE with rfl | hEq
      · exact hNe (H.matching.eq_of_mem_both hDL he huD (by simp))
      · have huX := mem_singleton.mp hEq
        exact mem_unused.mp hx (huX ▸ mem_covered.mpr ⟨D,hDL,huD⟩)
    · rw [mem_singleton.mp hE] at huE
      rcases mem_insert.mp huE with rfl | hEq
      · exact hNe (H.matching.eq_of_mem_both hDL he huD (by simp))
      · rw [mem_singleton.mp hEq] at huD
        exact hNf (H.matching.eq_of_mem_both hDL hf huD hcf)
  let Q := (L \ R) ∪ Z
  have hQ := hOld.union_of_disjoint hZ hDs
  have hRC : R.card = 2 := by simp [R,hEf]
  have hZC : Z.card = 2 := by simp [Z,hZa]
  have hDis := packing_disjoint_of_covered_disjoint
    (P := L \ R) (Q := Z) (fun E hE => card_pos.mp (by rw [(hOld.1 E hE).1]; decide)) hDs
  have hQc : Q.card = L.card := by
    rw [card_union_of_disjoint hDis,card_sdiff_of_subset hRsub,hRC,hZC]
    have hh := card_le_card hRsub
    omega
  have hSub : insert B (L ∩ M) ⊆ Q ∩ M := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_inter.mpr ⟨mem_union_right _ (by simp [Z]),hm⟩
    · obtain ⟨hUL,hUM⟩ := mem_inter.mp hu
      refine mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hUL,?_⟩),hUM⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hh
      · exact hNot hUM
      · exact hFnot (mem_singleton.mp hh ▸ hUM)
  have h := card_le_card hSub
  have hBN : B ∉ L ∩ M := fun hB' => by
    have heq := H.matching.eq_of_mem_both he (mem_inter.mp hB').1
      (v := b) (by simp) (by simp [B])
    exact hNot (heq.symm ▸ hm)
  rw [card_insert_of_notMem hBN] at h
  have := H.retain Q hQ hQc
  omega


private theorem Optimal.can_replace_end {F : MatchingFrame g M S} {L : Finset (Finset V)}
    (H : Optimal F L) {a y w : V} (he : ({a,y} : Finset V) ∈ L)
    (hy : y ∈ unused M) (hw : w ∈ unused L) (haw : g.Adj a w) :
    let Q := insert ({a,w} : Finset V) (L.erase {a,y})
    IsPacking 2 g.IsEdge Q ∧ Q.card = L.card ∧ Q ∩ M = L ∩ M ∧
      covered Q = insert w ((covered L).erase y) := by
  let Q := insert ({a,w} : Finset V) (L.erase {a,y})
  have hPack : IsPacking 2 g.IsEdge Q := by
    apply isPacking_insert_erase H.matching (g.isEdge_pair_iff.mpr haw)
    intro z hz hne
    rw [Finset.disjoint_left]
    intro u hu huZ
    rcases mem_insert.mp hu with rfl | hu
    · exact hne (H.matching.eq_of_mem_both hz he huZ (by simp))
    · obtain rfl := mem_singleton.mp hu
      exact mem_unused.mp hw (mem_covered.mpr ⟨z,hz,huZ⟩)
  have hqc : Q.card = L.card := by
    rw [card_insert_of_notMem (fun h => mem_unused.mp hw
      (mem_covered.mpr ⟨_, (mem_erase.mp h).2, by simp⟩)),card_erase_add_one he]
  have hwo : w ∈ unused M := mem_unused.mpr (fun h => mem_unused.mp hw (H.covered_subset h))
  have hNoOld : ({a,y} : Finset V) ∉ M := fun h => mem_unused.mp hy
    (mem_covered.mpr ⟨_,h,by simp⟩)
  have hNoNew : ({a,w} : Finset V) ∉ M := fun h => mem_unused.mp hwo
    (mem_covered.mpr ⟨_,h,by simp⟩)
  have hne : a ≠ y := fun h => by
    have ha : g.Adj a y := g.isEdge_pair_iff.mp (H.matching.1 _ he).2
    exact g.not_adj_diag y (h ▸ ha)
  have haCov : a ∈ covered L := mem_covered.mpr ⟨_,he,by simp⟩
  refine ⟨hPack,hqc,?_,?_⟩
  · ext v
    simp only [mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_,h⟩,hv⟩
      · exact (hNoNew hv).elim
      · exact ⟨h,hv⟩
    · exact fun ⟨hL,hM⟩ => ⟨Or.inr ⟨fun h => hNoOld (h ▸ hM),hL⟩,hM⟩
  · rw [covered_insert,H.matching.covered_erase he]
    ext v
    simp only [mem_union,mem_insert,mem_singleton,mem_sdiff,mem_erase,not_or]
    by_cases hA : v = a
    · subst v
      simp [hne,haCov]
    · by_cases hY : v = y
      · subst v
        have hyNe : y ≠ w := fun h => mem_unused.mp hw
          (mem_covered.mpr ⟨_,he,by simp [h]⟩)
        simp [hA, hyNe]
      · simp [hA,hY]

/-- Every remaining spare vertex has label zero to the old endpoint of an end edge. -/
theorem Optimal.end_spare_zero {F : MatchingFrame g M S} {L : Finset (Finset V)}
    (H : Optimal F L) {a y w : V} (he : ({a,y} : Finset V) ∈ L)
    (hy : y ∈ unused M) (hw : w ∈ unused L) (hwS : w ∈ S) :
    g.label a w = 0 := by
  apply bit_eq_zero_of_ne_one
  intro haw
  have hY : y ∈ covered L := mem_covered.mpr ⟨_,he,by simp⟩
  by_cases hyS : y ∈ S
  · have hAdj : g.Adj a y := g.isEdge_pair_iff.mp (H.matching.1 _ he).2
    exact mem_unused.mp hw ((F.row a y w hyS hwS hAdj haw) ▸ hY)
  · let Q := insert ({a,w} : Finset V) (L.erase {a,y})
    obtain ⟨hQ,hc,heq,hcov⟩ := H.can_replace_end he hy hw haw
    have hEq : covered Q ∩ S = insert w (covered L ∩ S) := by
      rw [hcov]
      ext v
      simp only [mem_inter,mem_insert,mem_erase]
      constructor
      · rintro ⟨rfl | ⟨-,h⟩,hv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h,hv⟩
      · rintro (rfl | ⟨h,hv⟩)
        · exact ⟨Or.inl rfl,hwS⟩
        · exact ⟨Or.inr ⟨fun he => hyS (he ▸ hv), h⟩,hv⟩
    have hs := H.spares Q hQ hc (congrArg card heq)
    rw [hEq,card_insert_of_notMem (fun h => mem_unused.mp hw (mem_inter.mp h).1)] at hs
    omega

/-- The reserved tip has label zero to the old endpoint of an end edge whenever it is free. -/
theorem Optimal.end_tip_zero {F : MatchingFrame g M S} {L : Finset (Finset V)}
    (H : Optimal F L) {a y : V} (m : M) (ha : a ∈ m.val) (he : ({a,y} : Finset V) ∈ L)
    (hy : y ∈ unused M) (hfree : F.tip m ∈ unused L) : g.label a (F.tip m) = 0 := by
  classical
  apply bit_eq_zero_of_ne_one
  intro hAdj
  let w := F.tip m
  change w ∈ unused L at hfree
  have hyS : y ∉ S := fun h =>
    zero_ne_one ((F.isolate m a ha hAdj a ha y h).symm.trans
      (g.isEdge_pair_iff.mp (H.matching.1 _ he).2))
  have hwS : w ∉ S := F.tip_not_spare m
  let Q := insert ({a,w} : Finset V) (L.erase {a,y})
  obtain ⟨hQ,hc,heq,hcov⟩ := H.can_replace_end he hy hfree hAdj
  have hEq : covered Q ∩ S = covered L ∩ S := by
    rw [hcov]
    ext v
    simp only [mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | ⟨-,h⟩,hv⟩
      · exact (hwS hv).elim
      · exact ⟨h,hv⟩
    · exact fun ⟨h,hv⟩ => ⟨Or.inr ⟨fun he => hyS (he ▸ hv),h⟩,hv⟩
  have ht : F.IsTipEdge {a,w} := ⟨m,a,ha,rfl⟩
  have hn : ¬F.IsTipEdge {a,y} := by
    rintro ⟨m',a',ha',heq'⟩
    have hmem : a' ∈ ({a,y} : Finset V) := heq'.symm ▸ (by simp : a' ∈ ({a',F.tip m'} : Finset V))
    have haa : a' = a := (mem_insert.mp hmem).resolve_right (fun h =>
      mem_unused.mp hy (mem_covered.mpr ⟨m',m'.prop,mem_singleton.mp h ▸ ha'⟩))
    subst a'
    have hm : m' = m := Subtype.ext (F.matching.eq_of_mem_both m'.prop m.prop ha' ha)
    subst m'
    have hyM : y ≠ a := fun he => mem_unused.mp hy
      (he.symm ▸ mem_covered.mpr ⟨m,m.prop,ha⟩)
    have hwY : y = w := (mem_insert.mp (heq' ▸ (by simp : y ∈ ({a,y} : Finset V)))).resolve_left hyM |> mem_singleton.mp
    have hyCov : y ∈ covered L := mem_covered.mpr ⟨_,he,by simp⟩
    have hwCov : w ∈ covered L := hwY ▸ hyCov
    exact mem_unused.mp hfree hwCov
  have hr := H.tips Q hQ hc (congrArg card heq) (congrArg card hEq)
  have hfilt : insert ({a,w} : Finset V) (L.filter F.IsTipEdge) ⊆ Q.filter F.IsTipEdge := by
    intro e h
    rcases mem_insert.mp h with rfl | heL
    · exact mem_filter.mpr ⟨mem_insert_self _ _,ht⟩
    · obtain ⟨heL,heT⟩ := mem_filter.mp heL
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h => hn (h ▸ heT),heL⟩),heT⟩
  have hv := card_le_card hfilt
  have hNW : ({a,w} : Finset V) ∉ L.filter F.IsTipEdge := fun h =>
    mem_unused.mp hfree (mem_covered.mpr ⟨{a,w},(mem_filter.mp h).1,by simp⟩)
  rw [card_insert_of_notMem hNW] at hv
  change (Q.filter F.IsTipEdge).card ≤ (L.filter F.IsTipEdge).card at hr
  omega

end BeyondPrimePowers.Birch
