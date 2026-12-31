module

public import TopComb.Evasive.FourFifths.ThreeArithmetic

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths.Three

def cliqueLift {V:Type} (S:Set V) (e:PotentialEdge S) : PotentialEdge V :=
  ⟨Sym2.map Subtype.val e.val,fun h=>e.prop ((Sym2.isDiag_map Subtype.val_injective).mp h)⟩

theorem cliqueLift_inj {V:Type} (S:Set V) : Function.Injective (cliqueLift S) := by
  intro e f h
  obtain ⟨x,y,hxy,rfl⟩:=edge_cases e
  obtain ⟨z,w,hzw,rfl⟩:=edge_cases f
  have he := congrArg Subtype.val h
  simp only [cliqueLift,potentialEdge,Sym2.map_mk,Sym2.eq_iff,Subtype.val_inj] at he
  apply Subtype.ext
  exact Sym2.eq_iff.mpr he

theorem cliqueLift_range {V:Type} (S:Set V) : Set.range (cliqueLift S)=clique S := by
  ext e
  obtain ⟨x,y,hxy,rfl⟩:=edge_cases e
  rw [clique_pair]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨u,v,huv,rfl⟩:=edge_cases e
    have he:=congrArg Subtype.val h
    simp only [cliqueLift,potentialEdge,Sym2.map_mk,Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u.prop,v.prop⟩
    · exact ⟨v.prop,u.prop⟩
  · rintro ⟨hx,hy⟩
    exact ⟨potentialEdge (x:=⟨x,hx⟩) (y:=⟨y,hy⟩) (fun h=>hxy (congrArg Subtype.val h)),rfl⟩

def cliqueLiftEquiv {V:Type} (S:Set V) : PotentialEdge S≃clique S :=
  Equiv.ofBijective (fun x=>⟨cliqueLift S x, (cliqueLift_range S) ▸ Set.mem_range_self x⟩) (by
    constructor
    · intro x y h; exact cliqueLift_inj S (congrArg Subtype.val h)
    · intro y
      have hy : y.val∈Set.range (cliqueLift S) := (cliqueLift_range S).symm ▸ y.prop
      obtain ⟨z,hz⟩:=hy
      exact ⟨z,Subtype.ext hz⟩)

theorem cliqueLiftEquiv_val {V:Type} (S:Set V) (e:PotentialEdge S) :
    (cliqueLiftEquiv S e).val=cliqueLift S e := rfl

theorem liftPerm_commute {V:Type} (S:Set V) [DecidablePred (·∈S)]
    (e:Equiv.Perm S) (x:PotentialEdge S) :
    potentialEdgeEquiv (Equiv.Perm.ofSubtype e) (cliqueLift S x)=
      cliqueLift S (potentialEdgeEquiv e x) := by
  obtain ⟨a,b,_,rfl⟩:=edge_cases x
  apply Subtype.ext
  simp [cliqueLift,coe_potentialEdgeEquiv,Sym2.map_map,Equiv.Perm.ofSubtype_apply_coe]

theorem liftPerm_set {V:Type} (S:Set V) [DecidablePred (·∈S)] (e:Equiv.Perm S) :
    (Equiv.Perm.ofSubtype e) '' S = S := by
  ext x
  obtain ⟨y,rfl⟩:=(Equiv.Perm.ofSubtype e).surjective x
  simp [Equiv.Perm.ofSubtype_apply_mem_iff_mem]

def cliqueRestriction {V:Type} (f:GraphProperty V) (S:Set V) (F:Set (PotentialEdge V))
    (hinv:∀ (e:Equiv.Perm S) [DecidablePred (·∈S)], potentialEdgeEquiv (Equiv.Perm.ofSubtype e) '' F=F)
    (h0:f.value F=false) (h1:f.value (F∪clique S)=true) : GraphProperty S where
  value E:=f.value (F∪cliqueLift S '' E)
  mono := fun _ _ h=>f.mono (Set.union_subset_union_right F (Set.image_mono h))
  invariant e E := by
    classical
    rw [Set.image_image]
    have he : cliqueLift S ∘ potentialEdgeEquiv e =
        potentialEdgeEquiv (Equiv.Perm.ofSubtype e) ∘ cliqueLift S :=
      funext fun x => (liftPerm_commute S e x).symm
    change f.value (F ∪ (cliqueLift S ∘ potentialEdgeEquiv e) '' E) = _
    rw [he]
    change f.value (F∪(fun x=>potentialEdgeEquiv (Equiv.Perm.ofSubtype e) (cliqueLift S x)) '' E)=_
    rw [←Set.image_image (potentialEdgeEquiv (Equiv.Perm.ofSubtype e)) (cliqueLift S) E]
    calc
      _ = f.value (potentialEdgeEquiv (Equiv.Perm.ofSubtype e) '' (F∪cliqueLift S '' E)) := by
        rw [Set.image_union,hinv e]
      _ = _ := f.invariant _ _
  empty := by rw [Set.image_empty,Set.union_empty,h0]
  full := by rw [Set.image_univ,cliqueLift_range,h1]

theorem cliqueRestriction_decides {V:Type} (f:GraphProperty V) {k:ℕ}
    (hf:DecidesWithin f k) (S:Set V) (F:Set (PotentialEdge V))
    (hinv:∀ (e:Equiv.Perm S) [DecidablePred (·∈S)],potentialEdgeEquiv (Equiv.Perm.ofSubtype e) '' F=F)
    (h0:f.value F=false) (h1:f.value (F∪clique S)=true) (hF:Disjoint F (clique S)) :
    DecidesWithin (cliqueRestriction f S F hinv h0 h1) k := by
  obtain ⟨T,hk,hT⟩:=hf
  let T' := restrictTree (clique S) F T
  let T'' := T'.mapQuestions (cliqueLiftEquiv S).symm
  refine ⟨T'',?_ ,?_⟩
  · exact (mapQuestions_depth _ T').le.trans ((restrictTree_depth _ _ _).trans hk)
  · intro E
    change (T'.mapQuestions (cliqueLiftEquiv S).symm).run E=_
    rw [DecisionTree.run_mapQuestions,restrictTree_run,hT]
    change f.value ((F\clique S)∪Subtype.val '' ((cliqueLiftEquiv S).symm ⁻¹' E)) =
      f.value (F∪cliqueLift S '' E)
    rw [sdiff_eq_left.mpr hF]
    congr 2
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(cliqueLiftEquiv S).symm y,hy,?_⟩
      rw [←cliqueLiftEquiv_val,Equiv.apply_symm_apply]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨cliqueLiftEquiv S y,by simpa using hy,rfl⟩

/-- Input to be supplied by the actual equal-five theorem. -/
def EqualFiveInput : Prop :=
  ∀ (V:Type) [Fintype V] (f:GraphProperty V) (d q:ℕ),
    DecidesWithin f d → (∃ p t:ℕ,p.Prime∧0<t∧q=p^t) →
    Fintype.card V=5*q → d<10*q^2 → False

theorem cross_same_card {V:Type} [Finite V] (f:GraphProperty V) {S T:Set V}
    (h:S.ncard=T.ncard) : f.value (cross S Sᶜ)=f.value (cross T Tᶜ) := by
  obtain ⟨e,hST,_⟩ := match_two_sets S ∅ T ∅ (by simp) (by simp) h rfl
  have he := f.invariant e (cross S Sᶜ)
  rw [cross_image,image_compl_equiv,hST] at he
  exact he.symm

theorem boundary_small_of_equal (equalFive:EqualFiveInput) {V:Type} [Fintype V]
    (f:GraphProperty V) {d q:ℕ} (hf:DecidesWithin f d)
    (hq:∃ p t:ℕ,p.Prime∧0<t∧q=p^t)
    (hn:5*q≤Fintype.card V) (hd:d<10*q^2) (S:Set V) (hS:S.ncard≤5*q) :
    f.value (clique S)=false := by
  classical
  obtain ⟨T,hST,hTc⟩ : ∃ T:Set V,S⊆T∧T.ncard=5*q := by
    have hcomp : 5*q-S.ncard ≤ Sᶜ.ncard := by
      rw [Set.ncard_compl,Nat.card_eq_fintype_card]; omega
    obtain ⟨T,hT,_,hc⟩:=Set.exists_subset_ncard_eq hcomp
    have hdj : Disjoint S T := disjoint_left.mpr (fun x hx ht=>hT ht hx)
    exact ⟨S∪T,Set.subset_union_left,by rw [Set.ncard_union_eq hdj,hc]; omega⟩
  by_contra! hh
  have h1 : f.value (clique T)=true := by
    have hmon := f.mono (clique_mono hST)
    cases ht:f.value (clique T)
    · rw [ht] at hmon
      have hs : f.value (clique S)=true := by cases hs:f.value (clique S) <;> simp_all
      rw [hs] at hmon
      exact False.elim ((by decide:¬true≤false) hmon)
    · rfl
  let g := cliqueRestriction f T ∅ (fun _=>Set.image_empty _) f.empty (by simpa using h1)
  have hg := cliqueRestriction_decides f hf T ∅ (fun _=>Set.image_empty _) f.empty (by simpa using h1) (by simp)
  let _ := Fintype.ofFinite T
  have hcard : Fintype.card T=5*q := by rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hTc]
  exact equalFive T g d q hg hq hcard hd

theorem boundary_spanning_cut_of_equal (equalFive:EqualFiveInput) {V:Type} [Fintype V]
    (f:GraphProperty V) {d q r:ℕ} (hf:DecidesWithin f d)
    (hq:∃ p t:ℕ,p.Prime∧0<t∧q=p^t)
    (hn:Fintype.card V=5*q+r) (hr:r≤q) (hd:d<10*q^2) (R:Set V) (hR:R.ncard=r) :
    f.value (cross R Rᶜ)=true := by
  classical
  let S:=Rᶜ
  have hS:S.ncard=5*q := by
    change Rᶜ.ncard=5*q
    rw [Set.ncard_compl,Nat.card_eq_fintype_card,hn,hR]; omega
  have hsmall := boundary_small_of_equal equalFive f.dual hf.dual hq (by omega) hd R (by omega)
  have htrue : f.value (cross R Rᶜ ∪ clique S)=true := by
    have hcompl : (clique R)ᶜ = cross R Rᶜ ∪ clique S := by
      ext e
      obtain ⟨x,y,hxy,rfl⟩:=edge_cases e
      simp only [Set.mem_compl_iff,Set.mem_union,clique_pair,cross_pair,S]
      tauto
    change Bool.not (f.value (clique R)ᶜ)=false at hsmall
    rw [hcompl] at hsmall
    simpa using hsmall
  by_contra! hh
  have hfalse : f.value (cross R Rᶜ)=false := by cases he:f.value (cross R Rᶜ) <;> simp_all
  have hdis : Disjoint (cross R Rᶜ) (clique S) := disjoint_left.mpr (fun e he hh=>by
    obtain ⟨x,y,hxy,rfl⟩:=edge_cases e
    rw [cross_pair] at he
    rw [clique_pair] at hh
    rcases he with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact hh.1 hx
    · exact hh.2 hy)
  have hinv : ∀ (e:Equiv.Perm S) [DecidablePred (·∈S)],potentialEdgeEquiv (Equiv.Perm.ofSubtype e) '' cross R Rᶜ=cross R Rᶜ := by
    intro e _
    have hSimg := liftPerm_set S e
    have hRimg : Equiv.Perm.ofSubtype e '' R = R := by
      have he : Sᶜ=R := by simp [S]
      rw [←he,image_compl_equiv,hSimg]
    rw [cross_image,hRimg,hSimg]
  let g := cliqueRestriction f S (cross R Rᶜ) hinv hfalse htrue
  have hg:=cliqueRestriction_decides f hf S (cross R Rᶜ) hinv hfalse htrue hdis
  let _ := Fintype.ofFinite S
  have hcard : Fintype.card S=5*q := by rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hS]
  exact equalFive S g d q hg hq hcard hd

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.cliqueLift_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cliqueLift_inj
/-- info: 'TopComb.Evasive.FourFifths.Three.cliqueLift_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cliqueLift_range
/-- info: 'TopComb.Evasive.FourFifths.Three.liftPerm_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.liftPerm_commute
/-- info: 'TopComb.Evasive.FourFifths.Three.liftPerm_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.liftPerm_set
/-- info: 'TopComb.Evasive.FourFifths.Three.cliqueRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cliqueRestriction
/-- info: 'TopComb.Evasive.FourFifths.Three.cliqueRestriction_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cliqueRestriction_decides
/-- info: 'TopComb.Evasive.FourFifths.Three.cross_same_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cross_same_card
/-- info: 'TopComb.Evasive.FourFifths.Three.boundary_small_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.boundary_small_of_equal
/-- info: 'TopComb.Evasive.FourFifths.Three.boundary_spanning_cut_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.boundary_spanning_cut_of_equal
