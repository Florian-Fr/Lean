module

public import BeyondPrimePowers.Birch.ComponentLabels
import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Comparing two component labelings

Each point gives a pair of component labels. Two opposite-colored points with no label in
common are exceptional. The matching restriction on the exceptions forces a strong majority.
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V P Q : Type*} [DecidableEq V] [DecidableEq P] [DecidableEq Q]

private def footprint (f : V → P) (g : V → Q) (x : V) : Finset (P ⊕ Q) :=
  {Sum.inl (f x), Sum.inr (g x)}

omit [DecidableEq V] in
private theorem card_footprint (f : V → P) (g : V → Q) (x : V) :
    (footprint f g x).card = 2 := by simp [footprint]

omit [DecidableEq V] in
private theorem footprint_disjoint_iff (f : V → P) (g : V → Q) (x y : V) :
    Disjoint (footprint f g x) (footprint f g y) ↔ f x ≠ f y ∧ g x ≠ g y := by
  simp [footprint, Finset.disjoint_left]

omit [DecidableEq V] in
private theorem card_footprints (f : V → P) (g : V → Q) (W : Finset V) :
    (W.biUnion (footprint f g)).card = (W.image f).card + (W.image g).card := by
  let fp : V → P ⊕ Q := Sum.inl ∘ f
  let fq : V → P ⊕ Q := Sum.inr ∘ g
  have h : W.biUnion (footprint f g) = W.image fp ∪ W.image fq := by
    ext x
    simp only [mem_biUnion,mem_image,mem_union,footprint,mem_insert,mem_singleton,fp,fq,
      Function.comp_apply]
    constructor
    · rintro ⟨v,hv,he | he⟩
      · exact Or.inl ⟨v,hv,he.symm⟩
      · exact Or.inr ⟨v,hv,he.symm⟩
    · rintro (⟨v,hv,he⟩ | ⟨v,hv,he⟩)
      · exact ⟨v,hv,Or.inl he.symm⟩
      · exact ⟨v,hv,Or.inr he.symm⟩
  have hd : Disjoint (W.image fp) (W.image fq) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,-,rfl⟩ := mem_image.mp hx
    obtain ⟨b,-,hh⟩ := mem_image.mp hy
    cases hh
  rw [h,card_union_of_disjoint hd,show W.image fp = (W.image f).image Sum.inl from
    (image_image ..).symm,show W.image fq = (W.image g).image Sum.inr from (image_image ..).symm]
  rw [card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective]

/-- Bounds on the number of labels if each color has two points with disjoint footprints. -/
private theorem two_disjoint_each_color (f : V → P) (g : V → Q) (color : V → Bool)
    (W : Finset V) (lim : ℕ) (hl : lim ≤ 1)
    (hm : ∀ x ∈ W, (W.filter (fun y => color y ≠ color x ∧
      Disjoint (footprint f g y) (footprint f g x))).card ≤ lim)
    (r : Bool → Fin 2 → V) (hr : ∀ b i, r b i ∈ W) (hc : ∀ b i, color (r b i) = b)
    (hsep : ∀ b, Disjoint (footprint f g (r b 0)) (footprint f g (r b 1))) :
    let n := (W.biUnion (footprint f g)).card
    (lim = 0 → n ≤ 4) ∧ (n ≤ 8) ∧ (W.card ≤ 6 → n ≤ 7) := by
  classical
  let F := footprint f g
  let S (b : Bool) := F (r b 0) ∪ F (r b 1)
  let base := S false ∪ S true
  let all := W.biUnion F
  have hS (b) : (S b).card = 4 := by
    rw [card_union_of_disjoint (hsep b),card_footprint,card_footprint]
  have hMember (b i) : F (r b i) ⊆ S b := by
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
  have hbase : base ⊆ all := by
    intro a ha
    rcases mem_union.mp ha with h | h <;> rcases mem_union.mp h with h | h
    · exact mem_biUnion.mpr ⟨_,hr false 0,h⟩
    · exact mem_biUnion.mpr ⟨_,hr false 1,h⟩
    · exact mem_biUnion.mpr ⟨_,hr true 0,h⟩
    · exact mem_biUnion.mpr ⟨_,hr true 1,h⟩
  have hIdx (b) {i j : Fin 2} {x : P ⊕ Q} (hi : x ∈ F (r b i)) (hj : x ∈ F (r b j)) : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (Finset.disjoint_left.mp (hsep b) hi hj).elim
    · exact (Finset.disjoint_left.mp (hsep b) hj hi).elim
    · rfl
  have hrInj : Function.Injective (fun p : Bool × Fin 2 => r p.1 p.2) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have he : b = c := (hc b i).symm.trans ((congrArg color h).trans (hc c j))
    subst c
    change r b i = r b j at h
    exact congrArg (b, ·) (hIdx b (x := Sum.inl (f (r b i)))
      (by simp [F,footprint]) (h ▸ (by simp [F,footprint] : Sum.inl (f (r b i)) ∈ F (r b i))))
  let missed (x : V) := W.filter (fun y => color y ≠ color x ∧ Disjoint (F y) (F x))
  have hmiss (x) (hx : x ∈ W) : (missed x).card ≤ lim := hm x hx
  have hUnique {x y z : V} (hx : x ∈ W) (hy : y ∈ missed x) (hz : z ∈ missed x) : y = z :=
    card_le_one.mp ((hmiss x hx).trans hl) y hy z hz
  let pairs : Finset (Fin 2 × Fin 2) := univ
  let miss := pairs.filter (fun i => Disjoint (F (r false i.1)) (F (r true i.2)))
  let meet := pairs \ miss
  have hMissFst : Set.InjOn Prod.fst (↑miss : Set (Fin 2 × Fin 2)) := by
    rintro ⟨i,j⟩ hi ⟨i',j'⟩ hi' h
    change i = i' at h
    subst i'
    have hJ (k : Fin 2) (h : (i,k) ∈ miss) : r true k ∈ missed (r false i) := by
      exact mem_filter.mpr ⟨hr true k,by simp [hc],(mem_filter.mp h).2.symm⟩
    have he := hUnique (hr false i) (hJ j hi) (hJ j' hi')
    exact congrArg (i, ·) (congrArg Prod.snd (hrInj (a₁ := (true,j)) (a₂ := (true,j')) he))
  have hMissSnd : Set.InjOn Prod.snd (↑miss : Set (Fin 2 × Fin 2)) := by
    rintro ⟨i,j⟩ hi ⟨i',j'⟩ hi' h
    change j = j' at h
    subst j'
    have hI (k : Fin 2) (h : (k,j) ∈ miss) : r false k ∈ missed (r true j) := by
      exact mem_filter.mpr ⟨hr false k,by simp [hc],(mem_filter.mp h).2⟩
    have he := hUnique (hr true j) (hI i hi) (hI i' hi')
    exact congrArg (·, j) (congrArg Prod.snd (hrInj (a₁ := (false,i)) (a₂ := (false,i')) he))
  have hmeetcard : meet.card + miss.card = 4 := by
    exact card_sdiff_add_card_eq_card (show miss ⊆ pairs from filter_subset _ _) |>.trans
      (by simp [pairs,Fintype.card_prod])
  have hMeetBound : meet.card ≤ (S false ∩ S true).card := by
    have hpt (p : meet) : ∃ x, x ∈ F (r false p.val.1) ∧ x ∈ F (r true p.val.2) := by
      have hp := (mem_sdiff.mp p.prop).2
      by_contra! hn
      exact hp (mem_filter.mpr ⟨mem_univ _,Finset.disjoint_left.mpr hn⟩)
    choose pt hpt using hpt
    let fn (p : meet) : ↥(S false ∩ S true) :=
      ⟨pt p,mem_inter.mpr ⟨hMember false _ (hpt p).1,hMember true _ (hpt p).2⟩⟩
    have hi : Function.Injective fn := by
      intro a b hab
      have hh : pt a = pt b := congrArg Subtype.val hab
      exact Subtype.ext (Prod.ext
        (hIdx false (hpt a).1 (hh.symm ▸ (hpt b).1))
        (hIdx true (hpt a).2 (hh.symm ▸ (hpt b).2)))
    have hh := Fintype.card_le_of_injective fn hi
    rwa [Fintype.card_coe,Fintype.card_coe] at hh
  have hBaseBound : base.card ≤ 4 + miss.card := by
    have h := card_union_add_card_inter (S false) (S true)
    rw [hS,hS] at h
    change base.card + _ = _ at h
    omega
  let extra := all \ base
  let R := univ.image (fun p : Bool × Fin 2 => r p.1 p.2)
  have hRW : R ⊆ W := by
    intro x hx
    obtain ⟨⟨b,i⟩,-,rfl⟩ := mem_image.mp hx
    exact hr b i
  have hRC : R.card = 4 := by
    rw [card_image_of_injective _ hrInj]
    simp [Fintype.card_prod]
  have hNewPoint (a : extra) : ∃ x ∈ W, a.val ∈ F x ∧ x ∉ R := by
    obtain ⟨hx,hout⟩ := mem_sdiff.mp a.prop
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp hx
    refine ⟨v,hv,hav,fun hvR => hout ?_⟩
    obtain ⟨⟨b,i⟩,-,rfl⟩ := mem_image.mp hvR
    cases b
    · exact mem_union_left _ (hMember false i hav)
    · exact mem_union_right _ (hMember true i hav)
  choose point hPW hPF hPR using hNewPoint
  have hOld (x) (hx : x ∈ W) :
      ∃ a, a ∈ F x ∧ a ∈ base := by
    let b := !(color x)
    have hCol (i : Fin 2) : color (r b i) ≠ color x := by simp [hc,b]
    have hMeet : ∃ i, ¬ Disjoint (F x) (F (r b i)) := by
      by_contra! hn
      have hh (i : Fin 2) : r b i ∈ missed x :=
        mem_filter.mpr ⟨hr b i,hCol i,(hn i).symm⟩
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (hrInj (a₁ := (b,0)) (a₂ := (b,1)) (hUnique hx (hh 0) (hh 1))))
    obtain ⟨i,hi⟩ := hMeet
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hi
    refine ⟨a,ha,?_⟩
    cases hB : b
    · exact mem_union_left _ (hMember false i (hB ▸ hb))
    · exact mem_union_right _ (hMember true i (hB ▸ hb))
  have hOneNew (x) (hx : x ∈ W) : ((F x) \ base).card ≤ 1 := by
    obtain ⟨a,ha,hb⟩ := hOld x hx
    have hh : 0 < (F x ∩ base).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩
    have h := card_sdiff_add_card_inter (F x) base
    rw [card_footprint] at h
    omega
  have hPointInj : Function.Injective point := by
    intro a b he
    have ha : a.val ∈ F (point a) \ base := mem_sdiff.mpr ⟨hPF a,(mem_sdiff.mp a.prop).2⟩
    have hb : b.val ∈ F (point a) \ base := mem_sdiff.mpr
      ⟨he.symm ▸ hPF b,(mem_sdiff.mp b.prop).2⟩
    exact Subtype.ext (card_le_one.mp (hOneNew _ (hPW a)) _ ha _ hb)
  let unavailable := (miss.image (fun p => (false,p.1))) ∪ (miss.image (fun p => (true,p.2)))
  have hUnC : unavailable.card = 2 * miss.card := by
    have hd : Disjoint (miss.image (fun p => (false,p.1))) (miss.image (fun p => (true,p.2))) := by
      rw [Finset.disjoint_left]
      rintro _ mem₁ mem₂
      obtain ⟨_,_,rfl⟩ := mem_image.mp mem₁
      obtain ⟨_,_,h⟩ := mem_image.mp mem₂
      cases h
    have hf : Set.InjOn (fun p : Fin 2 × Fin 2 => (false,p.1)) ↑miss :=
      fun _ ha _ hb h => hMissFst ha hb (congrArg (Prod.snd : Bool × Fin 2 → Fin 2) h)
    have ht : Set.InjOn (fun p : Fin 2 × Fin 2 => (true,p.2)) ↑miss :=
      fun _ ha _ hb h => hMissSnd ha hb (congrArg (Prod.snd : Bool × Fin 2 → Fin 2) h)
    rw [card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn ht]
    omega
  have hExtraMiss (a : extra) : ∃ b i, point a ∈ missed (r b i) := by
    let b := !(color (point a))
    have hb : color (point a) ≠ b := by simp [b]
    by_contra! hn
    have hh (i : Fin 2) : ¬Disjoint (F (point a)) (F (r b i)) := fun h =>
      hn b i (mem_filter.mpr ⟨hPW a,(hc b i).symm ▸ hb,h⟩)
    obtain ⟨u,hu,hu'⟩ := Finset.not_disjoint_iff.mp (hh 0)
    obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp (hh 1)
    have huB : u ∈ base := by
      cases he : b
      · exact mem_union_left _ (hMember false 0 (he ▸ hu'))
      · exact mem_union_right _ (hMember true 0 (he ▸ hu'))
    have hvB : v ∈ base := by
      cases he : b
      · exact mem_union_left _ (hMember false 1 (he ▸ hv'))
      · exact mem_union_right _ (hMember true 1 (he ▸ hv'))
    have huv : u ≠ v := fun he => Finset.disjoint_left.mp (hsep b) hu' (he.symm ▸ hv')
    have htwo : 2 ≤ (F (point a) ∩ base).card := by
      have hsub : ({u,v} : Finset (P ⊕ Q)) ⊆ F (point a) ∩ base := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact mem_inter.mpr ⟨hu,huB⟩
        · rw [mem_singleton.mp hk]
          exact mem_inter.mpr ⟨hv,hvB⟩
      simpa [huv] using card_le_card hsub
    have hpos : 0 < ((F (point a)) \ base).card :=
      card_pos.mpr ⟨a.val,mem_sdiff.mpr ⟨hPF a,(mem_sdiff.mp a.prop).2⟩⟩
    have h := card_sdiff_add_card_inter (F (point a)) base
    rw [card_footprint] at h
    omega
  choose b i hAt using hExtraMiss
  have hrFree (a : extra) : (b a,i a) ∉ unavailable := by
    intro hm
    rcases mem_union.mp hm with h | h
    · obtain ⟨p,hp,he⟩ := mem_image.mp h
      have hFlip : r false p.1 = r (b a) (i a) := congrArg (fun u : Bool × Fin 2 => r u.1 u.2) he
      have hf : r true p.2 ∈ missed (r false p.1) :=
        mem_filter.mpr ⟨hr true _,by simp [hc],(mem_filter.mp hp).2.symm⟩
      have hn := hUnique (hr false p.1) (hFlip.symm ▸ hAt a) hf
      exact hPR a (mem_image.mpr ⟨(true,p.2),mem_univ _,hn.symm⟩)
    · obtain ⟨p,hp,he⟩ := mem_image.mp h
      have hFlip : r true p.2 = r (b a) (i a) := congrArg (fun u : Bool × Fin 2 => r u.1 u.2) he
      have hf : r false p.1 ∈ missed (r true p.2) :=
        mem_filter.mpr ⟨hr false _,by simp [hc],(mem_filter.mp hp).2⟩
      have hn := hUnique (hr true p.2) (hFlip.symm ▸ hAt a) hf
      exact hPR a (mem_image.mpr ⟨(false,p.1),mem_univ _,hn.symm⟩)
  let av : Finset (Bool × Fin 2) := univ \ unavailable
  let pick (a : extra) : av := ⟨(b a,i a),mem_sdiff.mpr ⟨mem_univ _,hrFree a⟩⟩
  have hPick : Function.Injective pick := by
    intro a a' he
    have hh : r (b a) (i a) = r (b a') (i a') :=
      congrArg (fun u : av => r u.val.1 u.val.2) he
    exact hPointInj (hUnique (hr _ _) (hAt a) (hh.symm ▸ hAt a'))
  have hAvC : av.card + unavailable.card = 4 := by
    exact card_sdiff_add_card_eq_card (subset_univ unavailable) |>.trans
      (by simp [Fintype.card_prod])
  have hExtraC : extra.card + 2 * miss.card ≤ 4 := by
    have h := Fintype.card_le_of_injective pick hPick
    rw [Fintype.card_coe,Fintype.card_coe] at h
    omega
  have hRemC : extra.card ≤ (W \ R).card := by
    let fn (a : extra) : ↥(W \ R) := ⟨point a,mem_sdiff.mpr ⟨hPW a,hPR a⟩⟩
    have h := Fintype.card_le_of_injective fn (fun _ _ he => hPointInj (congrArg Subtype.val he))
    rwa [Fintype.card_coe,Fintype.card_coe] at h
  have hSum : extra.card + base.card = all.card := card_sdiff_add_card_eq_card hbase
  have hWR := card_sdiff_add_card_eq_card hRW
  change (lim = 0 → all.card ≤ 4) ∧ (all.card ≤ 8) ∧ (W.card ≤ 6 → all.card ≤ 7)
  refine ⟨?_,by omega,?_⟩
  · intro he
    have hNone (x) (hx : x ∈ W) : missed x = ∅ :=
      card_eq_zero.mp (by have := hmiss x hx; omega)
    have hMissEmpty : miss = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hh : r true p.2 ∈ missed (r false p.1) :=
        mem_filter.mpr ⟨hr true _,by simp [hc],(mem_filter.mp hp).2.symm⟩
      rw [hNone _ (hr _ _)] at hh
      exact notMem_empty _ hh
    have hExtraEmpty : extra = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      let a' : extra := ⟨a,ha⟩
      have hh := hAt a'
      rw [hNone _ (hr _ _)] at hh
      exact notMem_empty _ hh
    rw [hMissEmpty,card_empty] at hBaseBound
    rw [hExtraEmpty,card_empty] at hSum
    omega
  · intro h
    by_cases hm0 : miss.card = 0
    · omega
    · omega

omit [DecidableEq V] in
/-- A set of points with pairwise intersecting footprints has a common coordinate. -/
private theorem common_coordinate (f : V → P) (g : V → Q) (T : Finset V)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y ∨ g x = g y) (a : V) (ha : a ∈ T) :
    (∀ x ∈ T, f x = f a) ∨ (∀ x ∈ T, g x = g a) := by
  by_cases hf : ∀ x ∈ T, f x = f a
  · exact Or.inl hf
  · push Not at hf
    obtain ⟨b, hb, hba⟩ := hf
    have hg := (h b hb a ha).resolve_left hba
    refine Or.inr fun x hx => ?_
    by_contra hn
    have hxa := (h x hx a ha).resolve_right hn
    have hxb := (h x hx b hb).resolve_right (fun hh => hn (hh.trans hg))
    exact hba (hxb.symm.trans hxa)

/-- If the first label is constant on one color class, the second label is constant there too. -/
private theorem second_label_constant (f : V → P) (g : V → Q) (color : V → Bool)
    (W : Finset V) (q b c lim : ℕ) (hb : b ≤ q - 1) (hq : 2 ≤ q)
    (hl : lim ≤ 1) (hsize : q + 1 + lim + b + c ≤ W.card)
    (hfib : ∀ p, (W.filter (fun x => f x = p)).card ≤ 2 * b + 1)
    (hgib : ∀ p, (W.filter (fun x => g x = p)).card ≤ 2 * c + 1)
    (hm : ∀ x ∈ W, (W.filter (fun y => color y ≠ color x ∧ f y ≠ f x ∧
      g y ≠ g x)).card ≤ lim)
    (k : Bool) (a : V) (ha : a ∈ W) (hka : color a = k)
    (hf : ∀ x ∈ W, color x = k → f x = f a) :
    ∀ x ∈ W, color x = k → g x = g a := by
  intro x hx hkx
  by_contra hgn
  let outside := W.filter (fun y => f y ≠ f a)
  let miss (v : V) := W.filter (fun y => color y ≠ color v ∧ f y ≠ f v ∧ g y ≠ g v)
  have hdiff : ∀ y ∈ outside, color y ≠ k := by
    intro y hy he
    exact (mem_filter.mp hy).2 (hf y (mem_filter.mp hy).1 he)
  have hs : outside ⊆ miss a ∪ miss x := by
    intro y hy
    obtain ⟨hyw, hyf⟩ := mem_filter.mp hy
    by_cases h : g y = g a
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hyw, hkx.symm ▸ hdiff y hy, (hf x hx hkx).symm ▸ hyf, h.symm ▸ Ne.symm hgn⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hyw, hka.symm ▸ hdiff y hy, hyf, h⟩)
  have ho : outside.card ≤ 2 * lim := by
    have h := (card_le_card hs).trans (card_union_le (miss a) (miss x))
    have hma : (miss a).card ≤ lim := hm a ha
    have hmx : (miss x).card ≤ lim := hm x hx
    omega
  have hcOut : outside.card + (W.filter (fun y => f y = f a)).card = W.card := by
    have he : outside = W \ W.filter (fun y => f y = f a) := by
      ext y
      simp only [outside, mem_filter, mem_sdiff]
      tauto
    rw [he]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have hfibA := hfib (f a)
  have hc : c = 0 := by omega
  have hypos : 0 < outside.card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp hypos
  obtain ⟨hyw,hyf⟩ := mem_filter.mp hy
  have hg_ne (z : V) (hz : z ∈ W) (hzy : f z ≠ f y) : g z ≠ g y := by
    intro he
    have hn : (W.filter (fun v => g v = g y)).card ≤ 1 := by simpa [hc] using hgib (g y)
    have hzy' : z = y := card_le_one.mp hn _ (mem_filter.mpr ⟨hz,he⟩)
      _ (mem_filter.mpr ⟨hyw,rfl⟩)
    exact hzy (congrArg f hzy')
  have hma : a ∈ miss y :=
    mem_filter.mpr ⟨ha, hka ▸ (hdiff y hy).symm, hyf.symm, hg_ne a ha hyf.symm⟩
  have hxf : f x ≠ f y := (hf x hx hkx) ▸ hyf.symm
  have hmx : x ∈ miss y :=
    mem_filter.mpr ⟨hx, hkx ▸ (hdiff y hy).symm, hxf, hg_ne x hx hxf⟩
  have hax : a = x := card_le_one.mp ((hm y hyw).trans hl) a hma x hmx
  exact hgn (congrArg g hax.symm)

/-- The two component labelings force agreement outside at most half the combined deficit
budgets. The parameter `lim` distinguishes the two possible local configurations. -/
theorem exists_majority_color (f : V → P) (g : V → Q) (color : V → Bool)
    (W : Finset V) {q b c lim : ℕ} (hq : 2 ≤ q) (hb : b ≤ q - 1) (hc : c ≤ q - 1)
    (hl : lim ≤ 1) (hsize : q + 1 + lim + b + c ≤ W.card) (hmax : W.card ≤ 3 * q)
    (hf : W.card ≤ (W.image f).card + 2 * b) (hg : W.card ≤ (W.image g).card + 2 * c)
    (hfib : ∀ p, (W.filter (fun x => f x = p)).card ≤ 2 * b + 1)
    (hgib : ∀ p, (W.filter (fun x => g x = p)).card ≤ 2 * c + 1)
    (hm : ∀ x ∈ W, (W.filter (fun y => color y ≠ color x ∧ f y ≠ f x ∧
      g y ≠ g x)).card ≤ lim) :
    ∃ k : Bool, 2 * (W.filter (fun x => color x ≠ k)).card ≤ b + c := by
  classical
  let T (k : Bool) := W.filter (fun x => color x = k)
  have hT : ∃ k : Bool, ∀ x ∈ T k, ∀ y ∈ T k, f x = f y ∨ g x = g y := by
    by_contra! hn
    choose x hx y hy hneq using hn
    let r (k : Bool) (i : Fin 2) := if i = 0 then x k else y k
    have hr (k i) : r k i ∈ W := by
      fin_cases i
      · exact (mem_filter.mp (hx k)).1
      · exact (mem_filter.mp (hy k)).1
    have hcol (k i) : color (r k i) = k := by
      fin_cases i
      · exact (mem_filter.mp (hx k)).2
      · exact (mem_filter.mp (hy k)).2
    have hsep (k) : Disjoint (footprint f g (r k 0)) (footprint f g (r k 1)) := by
      simpa [r, footprint_disjoint_iff] using hneq k
    have hex (v) (hv : v ∈ W) :
        (W.filter (fun y => color y ≠ color v ∧
          Disjoint (footprint f g y) (footprint f g v))).card ≤ lim := by
      simpa only [footprint_disjoint_iff] using hm v hv
    obtain ⟨hzero, height, hsix⟩ := two_disjoint_each_color f g color W lim hl hex r hr hcol hsep
    have hcard := card_footprints f g W
    have hlow : 2 * (q + 1 + lim) ≤ (W.biUnion (footprint f g)).card := by omega
    by_cases h0 : lim = 0
    · have := hzero h0
      omega
    · by_cases h2 : q = 2
      · have := hsix (by omega)
        omega
      · omega
  obtain ⟨k,hk⟩ := hT
  by_cases hkEmpty : T k = ∅
  · refine ⟨!k,?_⟩
    have he : W.filter (fun x => color x ≠ !k) = T k := by
      ext x
      simp [T]
    rw [he, hkEmpty, card_empty]
    omega
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hkEmpty
  obtain ⟨haw,hka⟩ := mem_filter.mp ha
  have hboth : (∀ x ∈ T k, f x = f a) ∧ (∀ x ∈ T k, g x = g a) := by
    rcases common_coordinate f g (T k) hk a ha with hF | hG
    · refine ⟨hF,fun x hx => ?_⟩
      exact second_label_constant f g color W q b c lim hb hq hl hsize hfib hgib hm
        k a haw hka (fun y hy he => hF y (mem_filter.mpr ⟨hy,he⟩)) x
        (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · refine ⟨fun x hx => ?_,hG⟩
      have hm' (v) (hv : v ∈ W) :
          (W.filter (fun y => color y ≠ color v ∧ g y ≠ g v ∧ f y ≠ f v)).card ≤ lim := by
        have he : W.filter (fun y => color y ≠ color v ∧ g y ≠ g v ∧ f y ≠ f v) =
            W.filter (fun y => color y ≠ color v ∧ f y ≠ f v ∧ g y ≠ g v) := by
          ext y
          simp only [mem_filter]
          tauto
        rw [he]
        exact hm v hv
      exact second_label_constant g f color W q c b lim hc hq hl (by omega) hgib hfib hm'
        k a haw hka (fun y hy he => hG y (mem_filter.mpr ⟨hy,he⟩)) x
        (mem_filter.mp hx).1 (mem_filter.mp hx).2
  let Uf := W.filter (fun x => f x = f a)
  let Ug := W.filter (fun x => g x = g a)
  have hsub : T k ⊆ Uf ∩ Ug := by
    intro x hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,hboth.1 x hx⟩,
      mem_filter.mpr ⟨(mem_filter.mp hx).1,hboth.2 x hx⟩⟩
  have hout : W \ (Uf ∪ Ug) ⊆ W.filter (fun y => color y ≠ color a ∧
      f y ≠ f a ∧ g y ≠ g a) := by
    intro y hy
    obtain ⟨hyw,hyn⟩ := mem_sdiff.mp hy
    have hyf : f y ≠ f a := fun he => hyn (mem_union_left _ (mem_filter.mpr ⟨hyw,he⟩))
    have hyg : g y ≠ g a := fun he => hyn (mem_union_right _ (mem_filter.mpr ⟨hyw,he⟩))
    have hyc : color y ≠ color a := fun he => hyf (hboth.1 y (mem_filter.mpr ⟨hyw,he.trans hka⟩))
    exact mem_filter.mpr ⟨hyw,hyc,hyf,hyg⟩
  have hW := card_sdiff_add_card_eq_card
    (show Uf ∪ Ug ⊆ W from union_subset (filter_subset _ _) (filter_subset _ _))
  have hOut := (card_le_card hout).trans (hm a haw)
  have hU := card_union_add_card_inter Uf Ug
  have hI := card_le_card hsub
  have hUf : Uf.card ≤ 2 * b + 1 := hfib (f a)
  have hUg : Ug.card ≤ 2 * c + 1 := hgib (g a)
  refine ⟨!k,?_⟩
  have he : W.filter (fun x => color x ≠ !k) = T k := by
    ext x
    simp [T]
  rw [he]
  omega

end BeyondPrimePowers.Birch
