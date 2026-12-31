module

public import TopComb.Evasive.FourFifths.BlockGeometry
public import TopComb.Evasive.FourFifths.MarkedCyclicEuler
public import TopComb.Evasive.FourFifths.MarkedEulerCertBase
public import TopComb.Evasive.FourFifths.ThreeRestriction
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
open Set Finset TopComb TopComb.EvasiveProperties TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths

namespace Blocks

section Coloring
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem translation_color {δ : A} (hδ : δ≠0) :
    ∃ c : A→Fin 5, ∀ x,c (x+δ)≠c x := by
  classical
  have h : ∀ W : Finset A, ∃ c : A→Fin 5, ∀ x, x∈W → x+δ∈W → c (x+δ)≠c x := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact ⟨fun _=>0,by simp⟩
    | insert a W haW ih =>
      obtain ⟨c,hc⟩:=ih
      have hc' : ∀ (x y : Fin 5), ∃ z : Fin 5,z≠x ∧ z≠y := by decide
      obtain ⟨z,hz1,hz2⟩:=hc' (c (a+δ)) (c (a-δ))
      refine ⟨Function.update c a z,?_⟩
      intro x hx hxδ
      by_cases hxa:x=a
      · subst x
        rw [Function.update_self,Function.update_of_ne (by intro h; exact hδ (by
          have hi:=congrArg (fun x=>x-a) h; simpa [add_sub_cancel_left] using hi))]
        exact Ne.symm hz1
      · by_cases hxδa:x+δ=a
        · have hx' : x=a-δ := eq_sub_iff_add_eq.mpr hxδa
          rw [hxδa,Function.update_self,Function.update_of_ne hxa,hx']
          exact hz2
        · rw [Function.update_of_ne hxδa,Function.update_of_ne hxa]
          exact hc x (Finset.mem_of_mem_insert_of_ne hx hxa)
            (Finset.mem_of_mem_insert_of_ne hxδ hxδa)
  obtain ⟨c,hc⟩ := h Finset.univ
  exact ⟨c,fun x=>hc x (Finset.mem_univ _) (Finset.mem_univ _)⟩

def shear (c : A→Fin 5) : Equiv.Perm (Vtx A Empty) :=
  Equiv.sumCongr
    { toFun := fun x => (x.1+c x.2,x.2)
      invFun := fun x => (x.1-c x.2,x.2)
      left_inv := by rintro ⟨i,x⟩; simp
      right_inv := by rintro ⟨i,x⟩; simp }
    (Equiv.refl Empty)

theorem shear_adj (S : Finset A) (δ : A) (c : A→Fin 5)
    (hc : ∀ x,c (x+δ)≠c x) (x y : Vtx A Empty)
    (hxy : blockAdj (insert δ S : Finset A) ∅ ∅ x y) :
    blockAdj (S:Set A) Finset.univ ∅ (shear c x) (shear c y) := by
  classical
  rcases x with ⟨i,a⟩|r
  · rcases y with ⟨j,b⟩|s
    · have hij:i=j := by
        by_contra h
        rw [blockAdj,dite_eq_left h] at hxy
        exact Finset.notMem_empty _ hxy
      subst j
      change blockAdj (R:=Empty) (S:Set A) Finset.univ ∅ (.inl (i+c a,a)) (.inl (i+c b,b))
      by_cases h : i+c a≠i+c b
      · rw [blockAdj,dite_eq_left h]
        exact Finset.mem_univ _
      · have hcol : c a=c b := add_left_cancel (not_ne_iff.mp h)
        rw [blockAdj,dite_eq_right h]
        simp only [blockAdj,ne_eq,not_true_eq_false,dite_false,Finset.coe_insert,Set.mem_insert_iff] at hxy
        refine ⟨hxy.1,?_⟩
        rcases hxy.2 with (hba|hba)|(hab|hab)
        · have eq : b=a+δ := by rw [←hba]; abel
          rw [eq] at hcol
          exact False.elim (hc a hcol.symm)
        · exact Or.inl hba
        · have eq : a=b+δ := by rw [←hab]; abel
          rw [eq] at hcol
          exact False.elim (hc b hcol)
        · exact Or.inr hab
    · exact s.elim
  · exact r.elim

theorem difference_step (f : GraphProperty (Vtx A Empty)) (S : Finset A) (δ : A) :
    blockValue f (↑(insert δ S)) ∅ ∅ ≤ blockValue f (↑S) Finset.univ ∅ := by
  classical
  by_cases hd:δ=0
  · subst δ
    apply f.mono
    intro e he
    obtain ⟨x,y,hxy,rfl⟩:=exists_edge_endpoints e
    rcases x with ⟨i,a⟩|r
    · rcases y with ⟨j,b⟩|s
      · change blockAdj (R:=Empty) (↑(insert (0:A) S)) ∅ ∅ (.inl (i,a)) (.inl (j,b)) at he
        change blockAdj (R:=Empty) (S:Set A) Finset.univ ∅ (.inl (i,a)) (.inl (j,b))
        by_cases h:i≠j
        · rw [blockAdj,dite_eq_left h]; exact Finset.mem_univ _
        · rw [blockAdj,dite_eq_right h] at he ⊢
          simp only [Finset.coe_insert,Set.mem_insert_iff,sub_eq_zero] at he
          refine ⟨he.1,?_⟩
          rcases he.2 with (hba|hba)|(hab|hab)
          · exact False.elim (he.1 hba.symm)
          · exact Or.inl hba
          · exact False.elim (he.1 hab)
          · exact Or.inr hab
      · exact s.elim
    · exact r.elim
  · obtain ⟨c,hc⟩:=translation_color hd
    have hh : potentialEdgeEquiv (shear c) '' blockEdges (↑(insert δ S)) ∅ ∅ ⊆
        blockEdges (R:=Empty) (↑S) Finset.univ ∅ := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,y,hxy,rfl⟩:=exists_edge_endpoints z
      rw [potentialEdgeEquiv_potentialEdge]
      exact shear_adj S δ c hc x y hz
    have hm := f.mono hh
    rw [f.invariant] at hm
    exact hm

theorem blockValue_empty (f : GraphProperty (Vtx A Empty)) :
    blockValue f ∅ ∅ ∅=false := by
  have he : blockEdges (R:=Empty) (∅:Set A) ∅ ∅=∅ := by
    ext e
    obtain ⟨x,y,h,rfl⟩:=exists_edge_endpoints e
    rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
    · change blockAdj (R:=Empty) (∅:Set A) ∅ ∅ (.inl (i,a)) (.inl (j,b)) ↔ False
      by_cases hh:i≠j <;> simp [blockAdj,hh]
    · exact s.elim
    · exact r.elim
    · exact r.elim
  change f.value _=false
  rw [he,f.empty]

theorem blockValue_full (f : GraphProperty (Vtx A Empty)) :
    blockValue f Set.univ Finset.univ ∅=true := by
  have he : blockEdges (R:=Empty) (Set.univ:Set A) Finset.univ ∅=Set.univ := by
    ext e
    obtain ⟨x,y,h,rfl⟩:=exists_edge_endpoints e
    rcases x with ⟨i,a⟩|r <;> rcases y with ⟨j,b⟩|s
    · change blockAdj (R:=Empty) (Set.univ:Set A) Finset.univ ∅ (.inl (i,a)) (.inl (j,b)) ↔ True
      by_cases hh:i≠j
      · rw [blockAdj,dite_eq_left hh]; simp
      · have hij : i=j := not_ne_iff.mp hh
        subst j
        rw [blockAdj,dite_eq_right hh]
        have hab : a≠b := fun e=>h (e ▸ rfl)
        simp [hab]
    · exact s.elim
    · exact r.elim
    · exact r.elim
  change f.value _=true
  rw [he,f.full]


end Coloring

def cycleA : Finset E := graph 665
def cycleB : Finset E := graph 358

def cyclePerm : Equiv.Perm (Fin 5) :=
  ⟨fun i=>i+1,fun i=>i-1,by decide,by decide⟩

def doublePerm : Equiv.Perm (Fin 5) :=
  ⟨fun i=>2*i,fun i=>3*i,by decide,by decide⟩

def cycleOrbits : Finset (Finset E) := {cycleA,cycleB}

theorem cycleOrbits_spec : orbitPerm cyclePerm cycleOrbits := by
  have h : OrbitListValid cyclePerm [665,358] := by decide
  exact orbitPerm_of_bdd (orbitPermBdd_of_list h)

theorem cycleDouble : cycleA.map (potentialEdgeEquiv doublePerm).toEmbedding=cycleB := by decide
theorem cycleUnion : cycleA∪cycleB=Finset.univ := by decide
theorem cycleAB_ne : cycleA≠cycleB := by decide
theorem cyclePowerset : cycleOrbits.powerset={∅,{cycleA},{cycleB},cycleOrbits} := by decide

theorem cycleEulerEval (u : Finset E→Bool) (hne:u cycleA=u cycleB)
    (he:u ∅=false) (hu:u Finset.univ=true) :
    ¬(∑ J ∈ cycleOrbits.powerset,(-1:ℤ)^J.card *
      (if u (J.biUnion id) then 1 else 0)=0) := by
  intro h
  rw [cyclePowerset] at h
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_singleton] at h
  have hc : cycleOrbits.card=2 := by decide
  have hb : cycleOrbits.biUnion id=Finset.univ := by decide
  have hA : ({cycleA}:Finset (Finset E)).biUnion id=cycleA := by decide
  have hB : ({cycleB}:Finset (Finset E)).biUnion id=cycleB := by decide
  rw [hA,hB,←hne] at h
  cases hca:u cycleA <;> norm_num [hca,hc,hb,he,hu] at h




theorem equal_blocks {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {f : GraphProperty (Vtx A Empty)} {d : ℕ} (hf : DecidesWithin f d)
    (hd : d<10*(Fintype.card A)^2) {p t : ℕ} [Fact p.Prime]
    (hA : Fintype.card A=p^t) : False := by
  classical
  have hconst : ∀ (S : Finset A), blockValue f ↑S ∅ ∅=blockValue f ↑S Finset.univ ∅ := by
    intro S
    let u := fun H : Finset E => blockValue f ↑S H ∅
    have hm : ∀ H H' : Finset E,H⊆H'→u H=true→u H'=true := by
      intro H H' h htrue
      have hm' : u H≤u H' := f.mono (blockEdges_mono (Set.Subset.rfl) h (Finset.Subset.rfl))
      rw [htrue] at hm'
      cases h' : u H' <;> simp_all
      exact False.elim ((by decide : ¬ true ≤ false) hm')
    change u ∅=u Finset.univ
    by_cases h0:u ∅=false
    · by_cases h1:u Finset.univ=true
      · have hD := block_modDisk hf hd hA (↑S) ∅ h0
        have hEq : u cycleA=u cycleB := by
          have hi := blockValue_invariant f (↑S) cycleA ∅ doublePerm
          rw [cycleDouble,Finset.map_empty] at hi
          exact hi.symm
        have hi : ∀ H : Finset E,u (H.map (potentialEdgeEquiv cyclePerm).toEmbedding)=u H := by
          intro H
          simpa only [Finset.map_empty] using blockValue_invariant f (↑S) H ∅ cyclePerm
        exact False.elim (cycleEulerEval u hEq h0 h1 (markedCyclicEuler u hm h0 hD cyclePerm cycleOrbits hi cycleOrbits_spec))
      · cases hu:u Finset.univ <;> simp_all
    · have he:u ∅=true := by cases hh:u ∅ <;> simp_all
      rw [he,hm ∅ Finset.univ (empty_subset _) he]
  have hz : ∀ S : Finset A, blockValue f ↑S ∅ ∅=false := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using blockValue_empty f
    | insert δ S _ ih =>
      have h := difference_step f S δ
      rw [←hconst S,ih] at h
      cases hs : blockValue f ↑(insert δ S) ∅ ∅ <;> simp_all
      exact False.elim ((by decide : ¬ true ≤ false) h)
  have heq := (hconst Finset.univ).symm.trans (hz Finset.univ)
  have hfalse : blockValue f Set.univ Finset.univ ∅=false := by simpa using heq
  rw [blockValue_full] at hfalse
  contradiction

theorem equal_five_cards : Three.EqualFiveInput := by
  intro V _ f d q hf hq hn hd
  obtain ⟨p,t,hp,ht,hq⟩ := hq
  have hq0 : q≠0 := by rw [hq]; exact pow_ne_zero _ hp.ne_zero
  let : NeZero q := ⟨hq0⟩
  let : Fact p.Prime := ⟨hp⟩
  let e : Vtx (ZMod q) Empty ≃ V := Fintype.equivOfCardEq (by simp [Vtx,hn,ZMod.card])
  exact equal_blocks (hf.transfer e) (by simpa [ZMod.card] using hd) (by simpa [ZMod.card] using hq)

end Blocks
end TopComb.Evasive.FourFifths

/-- info: 'TopComb.Evasive.FourFifths.Blocks.translation_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.translation_color

/-- info: 'TopComb.Evasive.FourFifths.Blocks.difference_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.difference_step

/-- info: 'TopComb.Evasive.FourFifths.Blocks.cycleOrbits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.cycleOrbits_spec

/-- info: 'TopComb.Evasive.FourFifths.Blocks.cycleEulerEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.cycleEulerEval

/-- info: 'TopComb.Evasive.FourFifths.Blocks.equal_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.equal_blocks

/-- info: 'TopComb.Evasive.FourFifths.Blocks.equal_five_cards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.equal_five_cards
