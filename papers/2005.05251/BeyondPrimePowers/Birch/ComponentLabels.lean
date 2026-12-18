module

public import BeyondPrimePowers.Birch.MatchingCompletion
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# Component labels from a matching bound

Tutte's theorem is applied after adjoining a clique of universal vertices.
-/

namespace BeyondPrimePowers.Birch

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Labels constant on the connected components after the deletion of a small vertex set. -/
structure ComponentLabels (g : EdgeLabel V) (q : ℕ) where
  removed : Finset V
  label : V → V
  card_removed : removed.card ≤ q - 1
  edge_compatible : ∀ a b, a ∉ removed → b ∉ removed → g.Adj a b → label a = label b
  deficit : (univ \ removed).card ≤ ((univ \ removed).image label).card +
    2 * (q - 1 - removed.card)

private def augment (g : EdgeLabel V) (q : ℕ) : SimpleGraph (V ⊕ Fin q) where
  Adj
    | .inl v, .inl w => g.Adj v w
    | .inr a, .inr b => a ≠ b
    | _, _ => True
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact (g.adj_symm).mp h | exact h.symm | trivial⟩
  loopless := ⟨by rintro (v | x) <;> first | exact g.not_adj_diag v | exact fun h => h rfl⟩

private theorem no_perfect_augment (g : EdgeLabel V) {q : ℕ}
    (hV : Fintype.card V = 3 * q)
    (hSmall : ∀ K, IsPacking 2 g.IsEdge K → K.card < q)
    (M : (augment g q).Subgraph) : ¬ M.IsPerfectMatching := by
  classical
  intro hM
  have hmate (x) := (Subgraph.isPerfectMatching_iff.mp hM) x
  let mate (x) := (hmate x).choose
  have hadj (x) : M.Adj x (mate x) := (hmate x).choose_spec.1
  have huniq (x y) (h : M.Adj x y) : y = mate x := (hmate x).choose_spec.2 y h
  have hInv (x) : mate (mate x) = x := (huniq _ _ (M.adj_symm (hadj x))).symm
  let A : Finset V := univ.filter (fun x => ∃ y, mate (.inl x) = .inl y)
  have hOther (x : A) : ∃ y, mate (.inl x.val) = .inl y := (mem_filter.mp x.prop).2
  let other (x : A) := (hOther x).choose
  have hSpec (x : A) : mate (.inl x.val) = .inl (other x) := (hOther x).choose_spec
  have hBack (x : A) : mate (.inl (other x)) = .inl x.val := by
    rw [← hSpec x,hInv]
  have hBad (x : ↥(univ \ A)) : ∃ a, mate (.inl x.val) = .inr a := by
    cases h : mate (.inl x.val) with
    | inl y => exact ((mem_sdiff.mp x.prop).2 (mem_filter.mpr ⟨mem_univ _,y,h⟩)).elim
    | inr a => exact ⟨a,rfl⟩
  choose bad hBadSpec using hBad
  have hBadInj : Function.Injective bad := by
    intro x y h
    have hm : mate (.inl x.val) = mate (.inl y.val) := (hBadSpec x).trans ((congrArg Sum.inr h).trans (hBadSpec y).symm)
    have hh := congrArg mate hm
    rw [hInv,hInv] at hh
    exact Subtype.ext (Sum.inl.inj hh)
  have hCard := Fintype.card_le_of_injective bad hBadInj
  rw [Fintype.card_coe,Fintype.card_fin,card_sdiff_of_subset (subset_univ _),card_univ,hV] at hCard
  let pair (x : A) : Finset V := {x.val,other x}
  have he (x : A) : g.IsEdge (pair x) := by
    refine ⟨_,_,rfl,?_⟩
    have hh := M.adj_sub (hadj (Sum.inl x.val))
    rwa [hSpec x] at hh
  have hpair (x : A) (v : V) (hv : v ∈ pair x) :
      ∃ w : V, pair x = {v,w} ∧ mate (.inl v) = .inl w := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨other x,rfl,hSpec x⟩
    · obtain rfl := mem_singleton.mp hv
      exact ⟨x.val,pair_comm _ _,hBack x⟩
  let P := A.attach.image pair
  have hP : IsPacking 2 g.IsEdge P := by
    refine ⟨?_,?_⟩
    · intro e he'
      obtain ⟨x,-,rfl⟩ := mem_image.mp he'
      exact ⟨g.card_of_edge (he x),he x⟩
    · intro e he' f hf' hne
      change Disjoint e f
      obtain ⟨x,-,rfl⟩ := mem_image.mp he'
      obtain ⟨y,-,rfl⟩ := mem_image.mp hf'
      rw [Finset.disjoint_left]
      intro v hv hw
      obtain ⟨x',hxeq,hxSpec⟩ := hpair x v hv
      obtain ⟨y',hyeq,hySpec⟩ := hpair y v hw
      have hh := Sum.inl.inj (hxSpec.symm.trans hySpec)
      exact hne (hxeq.trans (hh.symm ▸ hyeq.symm))
  have hCov : covered P = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨e,he',hvE⟩ := mem_covered.mp hv
      obtain ⟨x,-,rfl⟩ := mem_image.mp he'
      obtain ⟨w,-,h⟩ := hpair x v hvE
      exact mem_filter.mpr ⟨mem_univ _,w,h⟩
    · intro hv
      let x : A := ⟨v,hv⟩
      exact mem_covered.mpr ⟨pair x,mem_image_of_mem _ (mem_attach _ _),by simp [pair,x]⟩
  have hc := hP.card_covered
  rw [hCov] at hc
  have ha := hSmall P hP
  have hb : A.card ≤ Fintype.card V := card_le_univ _
  omega


private theorem tutte_violator_contains_spares (g : EdgeLabel V) (q : ℕ)
    (heven : Even (Nat.card (V ⊕ Fin q))) {D : Set (V ⊕ Fin q)}
    (hD : (augment g q).IsTutteViolator D) (j : Fin q) : Sum.inr j ∈ D := by
  classical
  let G := augment g q
  let R := (⊤ : G.Subgraph).deleteVerts D
  let H := R.coe
  have hVerts : R.verts = Dᶜ := by simp [R, Set.compl_eq_univ_sdiff]
  have hViol : D.ncard < H.oddComponents.ncard := hD
  by_contra hj
  let v : R.verts := ⟨.inr j, hVerts.symm ▸ hj⟩
  have hreach (a : R.verts) : H.Reachable a v := by
    by_cases h : a = v
    · subst a
      exact Reachable.refl _
    · apply Adj.reachable
      rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj,Subgraph.top_adj]
      refine ⟨by simp, (Set.ext_iff.mp hVerts a.val).mp a.prop, by simp, hj,?_⟩
      cases hA : a.val with
      | inl x => trivial
      | inr k => exact fun hk => h (Subtype.ext (hA.trans (congrArg Sum.inr hk)))
  have hSub : Subsingleton H.ConnectedComponent := ⟨fun a b => by
    obtain ⟨a',rfl⟩ := a.exists_rep
    obtain ⟨b',rfl⟩ := b.exists_rep
    exact (ConnectedComponent.sound (hreach a')).trans (ConnectedComponent.sound (hreach b')).symm⟩
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hFew : Nat.card H.ConnectedComponent ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hSub
  have hNum : H.oddComponents.ncard ≤ 1 := (Set.ncard_le_card _).trans hFew
  have hDz : D.ncard = 0 := by omega
  have hOne : H.oddComponents.ncard = 1 := by omega
  have hEq : Nat.card R.verts = Nat.card (V ⊕ Fin q) := by
    rw [Nat.card_coe_set_eq,hVerts,Set.ncard_compl,hDz,Nat.sub_zero]
  have hOdd := (H.odd_ncard_oddComponents).mp (hOne.symm ▸ (by decide : Odd 1))
  change Odd (Nat.card R.verts) at hOdd
  rw [hEq,Nat.odd_iff] at hOdd
  rw [Nat.even_iff] at heven
  omega

/-- A matching bound gives a deletion set and enough distinct component labels. -/
theorem EdgeLabel.exists_componentLabels (g : EdgeLabel V) {q : ℕ}
    (hV : Fintype.card V = 3 * q)
    (hSmall : ∀ K, IsPacking 2 g.IsEdge K → K.card < q) :
    Nonempty (ComponentLabels g q) := by
  classical
  let G := augment g q
  have hTotal : Nat.card (V ⊕ Fin q) = 4 * q := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,hV]
    omega
  have heven : Even (Nat.card (V ⊕ Fin q)) := by rw [hTotal,Nat.even_iff]; omega
  obtain ⟨D,hD⟩ := (G.exists_isTutteViolator (no_perfect_augment g hV hSmall) heven)
  let A := univ.filter (fun x : V => Sum.inl x ∈ D)
  have hA (x) : x ∈ A ↔ Sum.inl x ∈ D := by simp [A]
  have hNew (j : Fin q) : Sum.inr j ∈ D := tutte_violator_contains_spares g q heven hD j
  let R := (⊤ : G.Subgraph).deleteVerts D
  let H := R.coe
  have hVerts : R.verts = Dᶜ := by simp [R, Set.compl_eq_univ_sdiff]
  have hViol : D.ncard < H.oddComponents.ncard := hD
  let incl (x : ↥(univ \ A)) : R.verts :=
    ⟨.inl x.val, hVerts.symm ▸ fun h => (mem_sdiff.mp x.prop).2 ((hA x).mpr h)⟩
  have hIncl : Function.Bijective incl := ⟨fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), by
    intro a
    cases he : a.val with
    | inl x =>
      refine ⟨⟨x, mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩⟩, Subtype.ext he.symm⟩
      exact ((Set.ext_iff.mp hVerts a.val).mp a.prop) (he.symm ▸ (hA x).mp h)
    | inr j =>
      exact (((Set.ext_iff.mp hVerts a.val).mp a.prop) (he.symm ▸ hNew j)).elim⟩
  let E := Equiv.ofBijective incl hIncl
  have hRem : Nat.card R.verts = 3*q - A.card := by
    rw [← Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,
      card_sdiff_of_subset (subset_univ _),card_univ,hV]
  have hAc : A.card ≤ 3*q := by
    have h := card_le_univ A
    omega
  have hDel : D.ncard = q + A.card := by
    have hh := Set.ncard_add_ncard_compl D
    have hRem' := hRem
    rw [Nat.card_coe_set_eq] at hRem'
    rw [← hVerts,hRem',hTotal] at hh
    omega
  have hPare : H.oddComponents.ncard % 2 = (3*q - A.card) % 2 := by
    have hh := H.odd_ncard_oddComponents
    change Odd _ ↔ Odd (Nat.card R.verts) at hh
    rw [hRem,Nat.odd_iff,Nat.odd_iff] at hh
    omega
  have hCC : q + A.card + 2 ≤ Nat.card H.ConnectedComponent := by
    have h1 := Set.ncard_le_card H.oddComponents
    omega
  have hCCupper : Nat.card H.ConnectedComponent ≤ Nat.card R.verts := by
    exact Nat.card_le_card_of_surjective H.connectedComponentMk (fun c : H.ConnectedComponent => c.exists_rep)
  have hBudget : A.card ≤ q - 1 := by omega
  have hRep (c : H.ConnectedComponent) : ∃ v : R.verts, H.connectedComponentMk v = c :=
    c.exists_rep
  choose rep hRep' using hRep
  let key (c : H.ConnectedComponent) : V := (E.symm (rep c)).val
  have hKeyInj : Function.Injective key := fun a b h => by
    have hr := E.symm.injective (Subtype.ext h)
    exact (hRep' a).symm.trans ((congrArg H.connectedComponentMk hr).trans (hRep' b))
  let label (v : V) : V :=
    if hv : v ∈ univ \ A then key (H.connectedComponentMk (E ⟨v,hv⟩)) else v
  have hImage (c : H.ConnectedComponent) : key c ∈ (univ \ A).image label := by
    let u := E.symm (rep c)
    refine mem_image.mpr ⟨u.val,u.prop,?_⟩
    change (if hv : u.val ∈ univ \ A then key (H.connectedComponentMk (E ⟨u.val,hv⟩)) else u.val) = _
    rw [dite_eq_left u.prop]
    change key (H.connectedComponentMk (E (E.symm (rep c)))) = key c
    rw [E.apply_symm_apply,hRep']
  have hCard : Nat.card H.ConnectedComponent ≤ ((univ \ A).image label).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun c => ⟨key c,hImage c⟩)
      (fun a b h => hKeyInj (congrArg (fun e : ↥((univ \ A).image label) => e.val) h))
  refine ⟨⟨A,label,hBudget,?_,?_⟩⟩
  · intro a b ha hb hEdge
    have ha' : a ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,ha⟩
    have hb' : b ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hb⟩
    have hAdj : H.Adj (incl ⟨a,ha'⟩) (incl ⟨b,hb'⟩) := by
      rw [Subgraph.coe_adj,Subgraph.deleteVerts_adj,Subgraph.top_adj]
      exact ⟨by simp,fun h => ha ((hA a).mpr h),by simp,fun h => hb ((hA b).mpr h),hEdge⟩
    change label a = label b
    simp only [label,dite_eq_left ha',dite_eq_left hb']
    exact congrArg key (ConnectedComponent.sound hAdj.reachable)
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,hV]
    omega


/-- Restricting the label function to fewer surviving vertices cannot increase its deficit. -/
theorem ComponentLabels.deficit_on {g : EdgeLabel V} {q : ℕ} (C : ComponentLabels g q)
    {U : Finset V} (hU : U ⊆ univ \ C.removed) :
    U.card ≤ (U.image C.label).card + 2 * (q - 1 - C.removed.card) := by
  let W := univ \ C.removed
  let R := W \ U
  have hd : R.card + U.card = W.card := by
    rw [card_sdiff_of_subset (show U ⊆ W from hU)]
    exact Nat.sub_add_cancel (card_le_card (show U ⊆ W from hU))
  have he : U ∪ R = W := by
    ext x
    simp only [R,mem_union,mem_sdiff]
    by_cases h : x ∈ U
    · have hx : x ∈ W := hU h
      simp [h,hx]
    · simp [h]
  have hi : (W.image C.label).card ≤ (U.image C.label).card + R.card := by
    rw [← he,image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := C.deficit
  change W.card ≤ (W.image C.label).card + _ at h
  omega

/-- Each fiber on a set of surviving vertices has size at most one plus the deficit bound. -/
theorem ComponentLabels.card_fiber_le {g : EdgeLabel V} {q : ℕ} (C : ComponentLabels g q)
    {U : Finset V} (hU : U ⊆ univ \ C.removed) (l : V) :
    (U.filter (fun x => C.label x = l)).card ≤ 2 * (q - 1 - C.removed.card) + 1 := by
  let F := U.filter (fun x => C.label x = l)
  have hF : F ⊆ univ \ C.removed := (filter_subset _ _).trans hU
  have h := C.deficit_on hF
  have hSub : F.image C.label ⊆ {l} := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (mem_filter.mp hv).2
  have hc := card_le_card hSub
  rw [card_singleton] at hc
  change F.card ≤ _
  omega

end BeyondPrimePowers.Birch
