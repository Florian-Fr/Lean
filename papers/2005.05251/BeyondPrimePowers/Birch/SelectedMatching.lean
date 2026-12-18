module

public import BeyondPrimePowers.Birch.Normalization

@[expose] public section

/-!
# The matching selected from a largest triangle packing
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Extend disjoint members of a family by different vertices outside the covered set. -/
theorem IsPacking.complete {r : ℕ} {good good' : Finset V → Prop} {P : Finset (Finset V)}
    (hP : IsPacking r good P) (tip : P → V) (hinj : Function.Injective tip)
    (hfree : ∀ a, tip a ∈ unused P) (hgood : ∀ a, good' (insert (tip a) a.val)) :
    let Q := P.attach.image (fun a => insert (tip a) a.val)
    IsPacking (r + 1) good' Q ∧ Q.card = P.card := by
  let f (a : P) := insert (tip a) a.val
  have hNot (a : P) (b : P) : tip a ∉ b.val := fun hb =>
    mem_unused.mp (hfree a) (mem_covered.mpr ⟨b, b.prop, hb⟩)
  have hDis (a b : P) (hab : a ≠ b) : Disjoint (f a) (f b) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with he | hw
    · exact hab (hinj he)
    · exact hNot a b hw
    · exact hNot b a (he ▸ hv)
    · exact Finset.disjoint_left.mp
        (hP.disjoint a.prop b.prop (fun h => hab (Subtype.ext h))) hv hw
  have hInj : Function.Injective f := by
    intro a b he
    by_contra hne
    have ha : tip a ∈ f a := mem_insert_self _ _
    exact Finset.disjoint_left.mp (hDis a b hne) ha (he ▸ ha)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨a, -, rfl⟩ := mem_image.mp he
    refine ⟨?_, hgood a⟩
    rw [card_insert_of_notMem (hNot a a), (hP.1 a a.prop).1]
  · intro e he e' he' hne
    obtain ⟨a, -, ra⟩ := mem_image.mp he
    obtain ⟨b, -, rb⟩ := mem_image.mp he'
    subst e
    subst e'
    exact hDis a b (fun h => hne (congrArg f h))
  · change (P.attach.image f).card = P.card
    rw [card_image_of_injective _ hInj, card_attach]

omit [Fintype V] in
/-- A representative for each list when every list is at least as large as the index set. -/
theorem exists_distinct_of_card_le_lists {ι : Type*} [Fintype ι] (L : ι → Finset V)
    (h : ∀ i, Fintype.card ι ≤ (L i).card) :
    ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro B
  rcases B.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · exact (card_le_univ B).trans ((h i).trans (card_le_card (subset_biUnion_of_mem L hi)))

/-- The selected matching and its reserved third vertices. -/
structure MatchingFrame (g : EdgeLabel V) (M : Finset (Finset V)) (S : Finset V) where
  matching : IsPacking 2 g.IsEdge M
  spare_card : S.card = 3
  spare_free : S ⊆ unused M
  tip : M → V
  tip_injective : Function.Injective tip
  tip_free : ∀ a, tip a ∈ unused M
  tip_not_spare : ∀ a, tip a ∉ S
  tip_balance : ∀ (e : M) a b, a ∈ e.val → b ∈ e.val → g.label (tip e) a = g.label (tip e) b
  allowed : ∀ (e : M), ∃ r, ∀ x ∈ e.val, ∀ v ∈ S, v ≠ r → g.label x v = 0
  isolate : ∀ (e : M) a, a ∈ e.val → g.Adj a (tip e) →
    ∀ x ∈ e.val, ∀ v ∈ S, g.label x v = 0
  row : ∀ i j k, j ∈ S → k ∈ S → g.Adj i j → g.Adj i k → j = k
  free_independent : ∀ x ∈ unused M, ∀ y ∈ unused M, g.label x y = 0

namespace TriangleChoice

omit [Fintype V]

variable {g : EdgeLabel V} {T S : Finset V} (c : TriangleChoice g T S)

def pair : Finset V := {c.first, c.second}

theorem pair_subset : c.pair ⊆ T := by
  intro x hx
  have hm : x ∈ ({c.first,c.second,c.tip} : Finset V) := by
    simp only [pair, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  exact c.triple_eq.symm ▸ hm

theorem pair_edge : g.IsEdge c.pair := ⟨_, _, rfl, c.adj⟩

theorem tip_mem : c.tip ∈ T := Eq.mpr (congrArg (fun U : Finset V => c.tip ∈ U) c.triple_eq) (by simp)

theorem insert_tip_eq : insert c.tip c.pair = T := by
  apply Eq.trans _ c.triple_eq.symm
  ext x
  simp [pair, or_comm, or_left_comm]

theorem tip_notMem_pair (hT : T.card = 3) : c.tip ∉ c.pair := by
  intro he
  have hc := c.insert_tip_eq
  rw [insert_eq_of_mem he] at hc
  have h₂ := g.card_of_edge c.pair_edge
  rw [hc, hT] at h₂
  contradiction

theorem adj_iff_first_of_mem_pair {a : V} (ha : a ∈ c.pair) :
    g.Adj a c.tip ↔ g.Adj c.tip c.first := by
  change g.label a c.tip = 1 ↔ _
  rw [g.symm a c.tip]
  change g.label c.tip a = 1 ↔ g.label c.tip c.first = 1
  simp only [pair, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · rfl
  · rw [← c.tip_balance]

theorem add_spare_odd {v : V} (hv : v ∈ S) (hne : v ≠ c.exception) :
    g.IsOddTriple (insert v c.pair) := by
  refine ⟨v, c.first, c.second, rfl, ?_⟩
  unfold EdgeLabel.triple
  rw [g.symm v c.first,
    c.off_exception c.first (c.pair_subset (by simp [pair])) v hv hne,
    c.off_exception c.second (c.pair_subset (by simp [pair])) v hv hne]
  simpa only [zero_add, add_zero, EdgeLabel.Adj] using c.adj

end TriangleChoice


omit [Fintype V] in
private theorem selected_pair_disjoint {g : EdgeLabel V} {P : Finset (Finset V)} {S : Finset V}
    (hP : IsPacking 3 g.IsOddTriple P) (c : ∀ T : P, TriangleChoice g T.val S)
    {T T' : P} (hne : T ≠ T') : Disjoint (c T).pair (c T').pair :=
  (hP.disjoint T.prop T'.prop (fun h => hne (Subtype.ext h))).mono
    (c T).pair_subset (c T').pair_subset

omit [Fintype V] in
private theorem selected_pair_injective {g : EdgeLabel V} {P : Finset (Finset V)} {S : Finset V}
    (hP : IsPacking 3 g.IsOddTriple P) (c : ∀ T : P, TriangleChoice g T.val S) :
    Function.Injective (fun T => (c T).pair) := by
  intro T T' h
  by_contra hne
  have hd := selected_pair_disjoint hP c hne
  have hm : (c T).first ∈ (c T).pair := by simp [TriangleChoice.pair]
  change (c T).pair = (c T').pair at h
  exact Finset.disjoint_left.mp hd hm (h ▸ hm)

omit [Fintype V] in
private theorem selected_packing {g : EdgeLabel V} {P R : Finset (Finset V)} {S : Finset V}
    (hP : IsPacking 3 g.IsOddTriple P) (c : ∀ T : P, TriangleChoice g T.val S) (hR : R ⊆ P) :
    let f := fun T : R => (c ⟨T, hR T.prop⟩).pair
    IsPacking 2 g.IsEdge (R.attach.image f) ∧ (R.attach.image f).card = R.card := by
  let f := fun T : R => (c ⟨T, hR T.prop⟩).pair
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨T, -, heq⟩ := mem_image.mp he
    rw [← heq]
    exact ⟨g.card_of_edge (c ⟨T, hR T.prop⟩).pair_edge, (c ⟨T, hR T.prop⟩).pair_edge⟩
  · intro a ha b hb hne
    obtain ⟨T, -, heq⟩ := mem_image.mp ha
    obtain ⟨T', -, hEq⟩ := mem_image.mp hb
    subst a
    subst b
    exact selected_pair_disjoint hP c (fun h => hne (congrArg (fun e : P => (c e).pair) h))
  · change (R.attach.image f).card = R.card
    have hi : Function.Injective f := fun T T' h =>
      Subtype.ext (congrArg (fun a : P => a.val) (selected_pair_injective hP c h))
    rw [card_image_of_injective _ hi, card_attach]

omit [Fintype V] in
private theorem card_le_sdiff_of_supported_subset {g : EdgeLabel V}
    {P R : Finset (Finset V)} {A S : Finset V}
    (hP : IsPacking 3 g.IsOddTriple P) (hR : R ⊆ P)
    (h : ∀ e ∈ R, ∃ x ∈ A \ S, x ∈ e) : R.card ≤ (A \ S).card := by
  have h' (e : R) : ∃ x : ↥(A \ S), x.val ∈ e.val := by
    obtain ⟨x, hx, he⟩ := h e e.prop
    exact ⟨⟨x,hx⟩,he⟩
  choose f hf using h'
  have hfI : Function.Injective f := fun e e' eq => Subtype.ext
    (hP.eq_of_mem_both (hR e.prop) (hR e'.prop) (hf e) (eq.symm ▸ hf e'))
  rw [← Fintype.card_coe R, ← Fintype.card_coe (A \ S)]
  exact Fintype.card_le_of_injective f hfI

private theorem free_independent_selected {g : EdgeLabel V} {P M : Finset (Finset V)} {S : Finset V}
    (hP : IsPacking 3 g.IsOddTriple P) (hMax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card)
    (c : ∀ T : P, TriangleChoice g T.val S)
    (hM : M = P.attach.image fun T => (c T).pair)
    (hSU : S ⊆ unused P) (hSc : S.card = 3)
    (hU : ∀ i ∈ unused P, ∀ j ∈ unused P, g.label i j = 0)
    {x y : V} (hx : x ∈ unused M) (hy : y ∈ unused M) : g.label x y = 0 := by
  classical
  apply bit_eq_zero_of_ne_one
  intro hxy
  have hne : x ≠ y := fun h => g.not_adj_diag y (h ▸ hxy)
  let B : Finset V := {x,y}
  let R := P.filter (fun T => x ∈ T ∨ y ∈ T)
  have hR : R ⊆ P := filter_subset _ _
  have hp (u : V) (hf : u ∈ unused M)
      (T : P) (hT : u ∈ T.val) : u = (c T).tip := by
    have hp' : (c T).pair ∈ M := hM.symm ▸ mem_image.mpr ⟨T, mem_attach _ _, rfl⟩
    have hu' : u ∉ (c T).pair := fun he => mem_unused.mp hf (mem_covered.mpr ⟨_, hp', he⟩)
    rw [← (c T).insert_tip_eq] at hT
    exact (mem_insert.mp hT).resolve_right hu'
  have hzero (u : V) (hf : u ∈ unused M) (z : V) (hz : z ∈ S) :
      g.label u z = 0 := by
    by_cases hu' : u ∈ unused P
    · exact hU u hu' z (hSU hz)
    · obtain ⟨T, hT, hmem⟩ := mem_covered.mp (not_not.mp (by simpa using hu'))
      rw [hp u hf ⟨T, hT⟩ hmem]
      exact (c ⟨T, hT⟩).tip_zero z hz
  have hBcov (u : V) (hu : u ∈ B) : u ∈ covered R ∪ unused P := by
    by_cases hu' : u ∈ unused P
    · exact mem_union_right _ hu'
    · obtain ⟨T, hT, hmem⟩ := mem_covered.mp (not_not.mp (by simpa using hu'))
      exact mem_union_left _ (mem_covered.mpr ⟨T, mem_filter.mpr ⟨hT, by
        rcases mem_insert.mp hu with rfl | hu
        · exact Or.inl hmem
        · rw [mem_singleton.mp hu] at hmem
          exact Or.inr hmem⟩, hmem⟩)
  have hRc : R.card ≤ (B \ S).card := card_le_sdiff_of_supported_subset hP hR (fun T hT => by
    obtain ⟨hT, hxT | hyT⟩ := mem_filter.mp hT
    · exact ⟨x, mem_sdiff.mpr ⟨by simp [B],
        fun h => mem_unused.mp (hSU h) (mem_covered.mpr ⟨T,hT,hxT⟩)⟩, hxT⟩
    · exact ⟨y, mem_sdiff.mpr ⟨by simp [B],
        fun h => mem_unused.mp (hSU h) (mem_covered.mpr ⟨T,hT,hyT⟩)⟩, hyT⟩)
  have hCard : R.card + 1 ≤ (S \ B).card := by
    have ha := card_sdiff_add_card_inter B S
    have hb := card_sdiff_add_card_inter S B
    rw [inter_comm S B] at hb
    have hc : B.card = 2 := by simp [B, hne]
    omega
  let e (T : R) := (c ⟨T, hR T.prop⟩).pair
  let lists (T : R) := (S \ B).erase (c ⟨T, hR T.prop⟩).exception
  obtain ⟨s, hs, hsMem⟩ := exists_distinct_of_card_le_lists lists (fun T => by
    have h' := card_erase_add_one (s := S \ B) (a := (c ⟨T, hR T.prop⟩).exception)
    change Fintype.card R ≤ ((S \ B).erase (c ⟨T, hR T.prop⟩).exception).card
    simp only [Fintype.card_coe]
    by_cases hm : (c ⟨T, hR T.prop⟩).exception ∈ S \ B
    · exact (Nat.le_of_succ_le_succ (hCard.trans (h' hm).ge))
    · simpa [erase_eq_of_notMem hm] using (Nat.le_of_succ_le hCard))
  let usedS := univ.image s
  have hUsed : usedS.card = R.card := by rw [card_image_of_injective _ hs, card_univ, Fintype.card_coe]
  have hlt : usedS.card < (S \ B).card := by omega
  obtain ⟨z, hz, hzUnused⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzS := (mem_sdiff.mp hz).1
  have hzB := (mem_sdiff.mp hz).2
  have hsS (T : R) : s T ∈ S := (mem_sdiff.mp (mem_erase.mp (hsMem T)).2).1
  have hsB (T : R) : s T ∉ B := (mem_sdiff.mp (mem_erase.mp (hsMem T)).2).2
  have hsZ (T : R) : s T ≠ z := fun he => hzUnused (mem_image.mpr ⟨T,mem_univ _,he⟩)
  have heSub (T : R) : e T ⊆ T.val := (c ⟨T, hR T.prop⟩).pair_subset
  let f (T : R) := insert (s T) (e T)
  have hOdd (T) : g.IsOddTriple (f T) :=
    (c ⟨T, hR T.prop⟩).add_spare_odd (hsS T) (mem_erase.mp (hsMem T)).1
  have hSep (T T' : R) (hne : T ≠ T') : Disjoint (f T) (f T') := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with hv | h₂
    · exact hne (hs hv)
    · exact mem_unused.mp (hSU (hsS T)) (mem_covered.mpr ⟨T',hR T'.prop,heSub T' h₂⟩)
    · exact mem_unused.mp (hSU (hsS T')) (mem_covered.mpr ⟨T,hR T.prop,heSub T (hv ▸ h₁)⟩)
    · exact Finset.disjoint_left.mp (hP.disjoint (hR T.prop) (hR T'.prop)
        (fun h => hne (Subtype.ext h))) (heSub T h₁) (heSub T' h₂)
  have hf : Function.Injective f := by
    intro T T' he
    by_contra hne
    have huh : s T ∈ f T := mem_insert_self _ _
    exact Finset.disjoint_left.mp (hSep T T' hne) huh (he ▸ huh)
  let Q := R.attach.image f
  have hQ : IsPacking 3 g.IsOddTriple Q := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨T, -, rfl⟩ := mem_image.mp he
      exact ⟨g.card_of_oddTriple (hOdd T),hOdd T⟩
    · intro a ha b hb hne
      obtain ⟨T, -, rfl⟩ := mem_image.mp ha
      obtain ⟨T', -, rfl⟩ := mem_image.mp hb
      exact hSep T T' (fun he => hne (congrArg f he))
  have hQc : Q.card = R.card := by rw [card_image_of_injective _ hf,card_attach]
  let extra : Finset V := {x,y,z}
  have hExtra : g.IsOddTriple extra := by
    refine ⟨x,y,z,rfl,?_⟩
    unfold EdgeLabel.triple
    rw [hxy, hzero y hy z hzS, g.symm z x,
      hzero x hx z hzS, add_zero, add_zero]
  have hDis : Disjoint extra (covered Q) := by
    rw [Finset.disjoint_left]
    intro v hv hq
    obtain ⟨fT,hfT,hmem⟩ := mem_covered.mp hq
    obtain ⟨T,-,rfl⟩ := mem_image.mp hfT
    rcases mem_insert.mp hmem with h | h
    · simp only [extra, mem_insert, mem_singleton] at hv
      rcases hv with he | he | he
      · exact hsB T (h ▸ (by simp [he, B] : v ∈ B))
      · exact hsB T (h ▸ (by simp [he, B] : v ∈ B))
      · exact hsZ T (h.symm.trans he)
    · have hMPair : e T ∈ M := hM.symm ▸ mem_image.mpr
        ⟨⟨T,hR T.prop⟩,mem_attach _ _,rfl⟩
      simp only [extra, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_unused.mp hx (mem_covered.mpr ⟨_,hMPair,h⟩)
      · exact mem_unused.mp hy (mem_covered.mpr ⟨_,hMPair,h⟩)
      · exact mem_unused.mp (hSU hzS) (mem_covered.mpr ⟨T,hR T.prop,heSub T h⟩)
  have hNew := hQ.insert_of_disjoint (g.card_of_oddTriple hExtra) hExtra hDis
  have hExtraNew : extra ∉ Q := fun h =>
    Finset.disjoint_left.mp hDis (by simp [extra] : x ∈ extra) (mem_covered.mpr ⟨_,h,by simp [extra]⟩)
  have h := hP.card_le_of_local hR hNew (by decide) hMax (by
    rw [covered_insert]
    intro v hv
    rcases mem_union.mp hv with he | hQ'
    · simp only [extra, mem_insert, mem_singleton] at he
      rcases he with he | he | he
      · exact he.symm ▸ hBcov x (by simp [B])
      · exact he.symm ▸ hBcov y (by simp [B])
      · exact he.symm ▸ mem_union_right _ (hSU hzS)
    · obtain ⟨fT,hfT,hmem⟩ := mem_covered.mp hQ'
      obtain ⟨T,-,rfl⟩ := mem_image.mp hfT
      rcases mem_insert.mp hmem with rfl | hV
      · exact mem_union_right _ (hSU (hsS T))
      · exact mem_union_left _ (mem_covered.mpr ⟨T,T.prop,heSub T hV⟩))
  rw [card_insert_of_notMem hExtraNew, hQc] at h
  omega


/-- A maximum triangle packing with at least three unused vertices can be switched and furnished
with a matching frame, with one edge and one reserved tip per triangle. -/
theorem EdgeLabel.exists_matchingFrame (g : EdgeLabel V) {P : Finset (Finset V)}
    (hP : IsPacking 3 g.IsOddTriple P) (hMax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card)
    (hlink : g.NoLinkFiveCycle) (hUnused : 3 ≤ (unused P).card) :
    ∃ (s : V → ZMod 2) (M : Finset (Finset V)) (S : Finset V),
      M.card = P.card ∧ Nonempty (MatchingFrame (g.switch s) M S) := by
  classical
  obtain ⟨S,hSU,hSc⟩ := exists_subset_card_eq hUnused
  obtain ⟨s,hU,hRow⟩ := g.exists_sparse_switch hSc hSU hP hMax
  let G := g.switch s
  have hP' : IsPacking 3 G.IsOddTriple P :=
    ⟨fun e he => ⟨(hP.1 e he).1, (g.switch_isOddTriple s e).mpr (hP.1 e he).2⟩, hP.2⟩
  have hMax' (Q) (hQ : IsPacking 3 G.IsOddTriple Q) : Q.card ≤ P.card :=
    hMax Q ⟨fun e he => ⟨(hQ.1 e he).1, (g.switch_isOddTriple s e).mp (hQ.1 e he).2⟩, hQ.2⟩
  let choice (T : P) : TriangleChoice G T.val S := Classical.choice
    (G.exists_choice T.prop hSc hSU hP' hMax' ((g.switch_noLinkFiveCycle s).mpr hlink)
      (fun x hx y hy => hU x (hSU hx) y (hSU hy)) hRow)
  have hID : P ⊆ P := fun _ h => h
  let M := P.attach.image (fun T : P => (choice T).pair)
  have hPack : IsPacking 2 G.IsEdge M := (selected_packing hP' choice hID).1
  have hCount : M.card = P.card := (selected_packing hP' choice hID).2
  have hSub : covered M ⊆ covered P := by
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_covered.mp hv
    obtain ⟨T, -, rfl⟩ := mem_image.mp he
    exact mem_covered.mpr ⟨T, T.prop, (choice T).pair_subset hv⟩
  have hRep (e : M) : ∃ T : P, (choice T).pair = e.val := by
    obtain ⟨T, -, he⟩ := mem_image.mp e.prop
    exact ⟨T, he⟩
  choose T hT using hRep
  have hDistinct : Function.Injective T := fun e f h =>
    Subtype.ext ((hT e).symm.trans (h ▸ hT f))
  have hTipFree (e : M) : (choice (T e)).tip ∈ unused M := by
    rw [mem_unused]
    intro hv
    obtain ⟨f, hf, hmem⟩ := mem_covered.mp hv
    let f' : M := ⟨f,hf⟩
    have hmem' : (choice (T e)).tip ∈ (T f').val :=
      (choice (T f')).pair_subset ((hT f').symm ▸ hmem)
    have hSame : T e = T f' := Subtype.ext
      (hP'.eq_of_mem_both (T e).prop (T f').prop (choice (T e)).tip_mem hmem')
    have hm : (choice (T e)).tip ∈ (choice (T f')).pair := (hT f').symm ▸ hmem
    rw [← hSame] at hm
    exact (choice (T e)).tip_notMem_pair (hP'.1 (T e) (T e).prop).1 hm
  refine ⟨s,M,S,hCount,⟨hPack,hSc,?_,fun e => (choice (T e)).tip,?_,hTipFree,?_,?_,?_,?_,hRow,?_⟩⟩
  · intro v hv
    exact mem_unused.mpr (fun hm => mem_unused.mp (hSU hv) (hSub hm))
  · intro e f he
    change (choice (T e)).tip = (choice (T f)).tip at he
    have hm : (choice (T e)).tip ∈ (T f).val := he.symm ▸ (choice (T f)).tip_mem
    exact hDistinct (Subtype.ext (hP'.eq_of_mem_both (T e).prop (T f).prop
      (choice (T e)).tip_mem hm))
  · intro e he
    exact mem_unused.mp (hSU he) (mem_covered.mpr ⟨T e, (T e).prop,(choice (T e)).tip_mem⟩)
  · intro e a b ha hb
    have ha' : a ∈ (choice (T e)).pair := (hT e).symm ▸ ha
    have hb' : b ∈ (choice (T e)).pair := (hT e).symm ▸ hb
    simp only [TriangleChoice.pair, mem_insert, mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact (choice (T e)).tip_balance
    · exact (choice (T e)).tip_balance.symm
    · rfl
  · intro e
    exact ⟨(choice (T e)).exception, fun x hx v hv hne =>
      (choice (T e)).off_exception x ((choice (T e)).pair_subset ((hT e).symm ▸ hx)) v hv hne⟩
  · intro e a ha hAdj x hx v hv
    exact (choice (T e)).isolated_if_adj
      (((choice (T e)).adj_iff_first_of_mem_pair ((hT e).symm ▸ ha)).mp hAdj)
      x ((choice (T e)).pair_subset ((hT e).symm ▸ hx)) v hv
  · exact fun _ hi _ hj => free_independent_selected hP' hMax' choice rfl hSU hSc hU hi hj

end BeyondPrimePowers.Birch
