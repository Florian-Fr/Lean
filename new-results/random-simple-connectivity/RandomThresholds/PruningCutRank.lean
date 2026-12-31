import RandomThresholds.PruningHangingForest

/-! Actual touched-vertex Euler difference of the pruned cut graph:
deleting a hanging edge and its leaf removes exactly one edge and
one touched vertex, without disconnecting the remaining touched
graph. This is the exact graph-only input to closed seam χ. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E]
variable (X : TriComplex V E F)

def cutTouched (A : Finset E) : Finset V :=
  A.biUnion (fun e => {X.endpoint e false,X.endpoint e true})

theorem cutTouched_iff (A : Finset E) (v : V) :
    v∈X.cutTouched A ↔ ∃ e∈A,∃ b, X.endpoint e b=v := by
  constructor
  · intro h
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h|h
    · exact ⟨e,he,false,h.symm⟩
    · exact ⟨e,he,true,h.symm⟩
  · rintro ⟨e,he,b,rfl⟩
    exact mem_biUnion.mpr ⟨e,he,by cases b <;> simp⟩

def CutConnected (A : Finset E) : Prop :=
  ∀ v∈X.cutTouched A, ∀ w∈X.cutTouched A,
    ∃ p : List (Dart E), X.Walk v w p ∧ ∀ d∈p, d.1∈A

theorem walk_start_touched {A : Finset E} {a b : V} {w : List (Dart E)}
    (hw : X.Walk a b w) (he : ∀ d∈w, d.1∈A) (h : a≠b) : a∈X.cutTouched A := by
  cases hw with
  | nil => exact (h rfl).elim
  | cons d hw => exact (X.cutTouched_iff A _).mpr ⟨d.1,he d (by simp),d.2,rfl⟩

/-- Project a walk away from a hanging leaf, literally omitting its
unique edge whenever traversed. All other original darts survive. -/
theorem erase_leaf_walk {A : Finset E} {e : E} {v : V} {k : Bool}
    (hv : X.endpoint e k=v)
    (hleaf : ∀ g∈A, ∀ b, X.endpoint g b=v → g=e)
    {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) (he : ∀ d∈w,d.1∈A) :
    let π := fun x => if x=v then X.endpoint e (!k) else x
    ∃ q : List (Dart E), X.Walk (π a) (π b) q ∧ ∀ d∈q, d.1∈A.erase e := by
  let z := X.endpoint e (!k)
  let π : V→V := fun x => if x=v then z else x
  have hz : z≠v := by
    rw [← hv]
    cases k
    · exact (X.endpoint_ne e).symm
    · exact X.endpoint_ne e
  have hπv : π v=z := by simp [π]
  have hπz : π z=z := by simp [π]
  change ∃ q : List (Dart E), X.Walk (π a) (π b) q ∧ ∀ d∈q, d.1∈A.erase e
  induction hw with
  | nil => exact ⟨[],.nil _,by simp⟩
  | cons d hw ih =>
    obtain ⟨q,hq,hqA⟩ := ih (fun f hf => he f (by simp [hf]))
    have hd := he d (by simp)
    by_cases hde : d.1=e
    · have hsame : π (X.start d)=π (X.finish d) := by
        rcases d with ⟨f,c⟩
        change f = e at hde
        subst f
        cases c <;> cases k <;> simp_all [π,z,start,finish,Dart.rev]
      change X.Walk (π (X.finish d)) (π _) q at hq
      exact ⟨q,hsame.symm ▸ hq,hqA⟩
    · have hstart : X.start d≠v := fun h => hde (hleaf d.1 hd d.2 h)
      have hfinish : X.finish d≠v := fun h => hde (hleaf d.1 hd (!d.2) h)
      have hs : π (X.start d)=X.start d := by simp [π,hstart]
      have hf : π (X.finish d)=X.finish d := by simp [π,hfinish]
      change X.Walk (π (X.finish d)) (π _) q at hq
      rw [hf] at hq
      have hq' := hq
      refine ⟨d::q,hs.symm ▸ Walk.cons d hq',?_⟩
      intro f hf'
      rcases List.mem_cons.mp hf' with rfl|hf'
      · exact mem_erase.mpr ⟨hde,hd⟩
      · exact hqA f hf'

/-- Removing a hanging leaf preserves connectedness of the remaining
actual touched vertices. -/
theorem erase_leaf_connected {A : Finset E} {e : E} {v : V} {k : Bool}
    (hv : X.endpoint e k=v)
    (hleaf : ∀ g∈A, ∀ b, X.endpoint g b=v → g=e)
    (hc : X.CutConnected A) : X.CutConnected (A.erase e) := by
  intro a ha b hb
  have ha' : a≠v := by
    intro h
    obtain ⟨g,hg,j,hj⟩ := (X.cutTouched_iff _ _).mp ha
    exact (mem_erase.mp hg).1 (hleaf g (mem_erase.mp hg).2 j (hj.trans h))
  have hb' : b≠v := by
    intro h
    obtain ⟨g,hg,j,hj⟩ := (X.cutTouched_iff _ _).mp hb
    exact (mem_erase.mp hg).1 (hleaf g (mem_erase.mp hg).2 j (hj.trans h))
  have hsub : X.cutTouched (A.erase e) ⊆ X.cutTouched A :=
    biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  obtain ⟨w,hw,he⟩ := hc a (hsub ha) b (hsub hb)
  obtain ⟨q,hq,hqe⟩ := X.erase_leaf_walk hv hleaf hw he
  exact ⟨q,by simpa [ha',hb'] using hq,hqe⟩

/-- If a connected cut graph is not exhausted by deleting one leaf,
its other endpoint remains touched. -/
theorem erase_leaf_other_touched {A : Finset E} {e : E} {v : V} {k : Bool}
    (hv : X.endpoint e k=v) (he : e∈A)
    (hleaf : ∀ g∈A, ∀ b, X.endpoint g b=v → g=e)
    (hc : X.CutConnected A) (hne : (A.erase e).Nonempty) :
    X.endpoint e (!k)∈X.cutTouched (A.erase e) := by
  let z := X.endpoint e (!k)
  have hz : z≠v := by
    rw [← hv]
    cases k
    · exact (X.endpoint_ne e).symm
    · exact X.endpoint_ne e
  by_contra hn
  obtain ⟨g,hg⟩ := hne
  let x := X.endpoint g false
  have hx : x∈X.cutTouched (A.erase e) := (X.cutTouched_iff _ _).mpr ⟨g,hg,false,rfl⟩
  have hxv : x≠v := fun h => (mem_erase.mp hg).1 (hleaf g (mem_erase.mp hg).2 false h)
  have hxz : x≠z := fun h => hn (show z∈X.cutTouched (A.erase e) by rw [← h]; exact hx)
  have hz' : z∈X.cutTouched A := (X.cutTouched_iff _ _).mpr ⟨e,he,!k,rfl⟩
  have hx' : x∈X.cutTouched A := (X.cutTouched_iff _ _).mpr ⟨g,(mem_erase.mp hg).2,false,rfl⟩
  obtain ⟨w,hw,hwa⟩ := hc z hz' x hx'
  obtain ⟨q,hq,hqe⟩ := X.erase_leaf_walk hv hleaf hw hwa
  have hq' : X.Walk z x q := by simpa [← show z = X.endpoint e !k from rfl,hz,hxv] using hq
  exact hn (X.walk_start_touched hq' hqe hxz.symm)

/-- Exactly one touched vertex is removed, and exactly one original
edge is removed, provided the remaining edge set is nonempty. -/
theorem erase_leaf_touched_eq {A : Finset E} {e : E} {v : V} {k : Bool}
    (hv : X.endpoint e k=v) (he : e∈A)
    (hleaf : ∀ g∈A, ∀ b, X.endpoint g b=v → g=e)
    (hc : X.CutConnected A) (hne : (A.erase e).Nonempty) :
    X.cutTouched (A.erase e) = (X.cutTouched A).erase v := by
  have ho := X.erase_leaf_other_touched hv he hleaf hc hne
  ext x
  constructor
  · intro hx
    obtain ⟨g,hg,j,hj⟩ := (X.cutTouched_iff _ _).mp hx
    refine mem_erase.mpr ⟨fun h => (mem_erase.mp hg).1 (hleaf g (mem_erase.mp hg).2 j (hj.trans h)),?_⟩
    exact (X.cutTouched_iff _ _).mpr ⟨g,(mem_erase.mp hg).2,j,hj⟩
  · intro hx
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    obtain ⟨g,hg,j,hj⟩ := (X.cutTouched_iff _ _).mp hx
    by_cases hge : g=e
    · subst g
      have hj' : j≠k := by intro h; subst j; exact hn (hj.symm.trans hv)
      have hj'' : j=(!k) := by cases j <;> cases k <;> simp_all
      rw [hj''] at hj
      exact hj ▸ ho
    · exact (X.cutTouched_iff _ _).mpr ⟨g,mem_erase.mpr ⟨hge,hg⟩,j,hj⟩

theorem erase_leaf_rank {A : Finset E} {e : E} {v : V} {k : Bool}
    (hv : X.endpoint e k=v) (he : e∈A)
    (hleaf : ∀ g∈A, ∀ b, X.endpoint g b=v → g=e)
    (hc : X.CutConnected A) (hne : (A.erase e).Nonempty) :
    ((A.erase e).card:ℤ)-(X.cutTouched (A.erase e)).card =
      (A.card:ℤ)-(X.cutTouched A).card := by
  rw [X.erase_leaf_touched_eq hv he hleaf hc hne]
  have hmem : v∈X.cutTouched A := (X.cutTouched_iff _ _).mpr ⟨e,he,k,hv⟩
  have h₁ := card_erase_add_one he
  have h₂ := card_erase_add_one hmem
  omega

#print axioms erase_leaf_connected
#print axioms erase_leaf_rank
end
end RandomThresholds.TriComplex

namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E]
variable {X : TriComplex V E F} {R : Finset V} {L : ℕ} {H : X.RootDistanceHyp R L}

theorem RootForestPaths.roleEdges_cut_rank (P : RootForestPaths X R L H)
    (T A : Finset E) (hA : T \ X.rootForestEdges R L H ⊆ A)
    (hQ : P.roleEdges A ⊆ T∪A) (hne : (P.roleEdges A).Nonempty)
    (hc : X.CutConnected (T∪A)) :
    ((P.roleEdges A).card:ℤ)-(X.cutTouched (P.roleEdges A)).card =
      ((T∪A).card:ℤ)-(X.cutTouched (T∪A)).card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hs : T ⊆ P.roleEdges A
    · have heq : P.roleEdges A=T∪A := le_antisymm hQ (union_subset hs (fun _ he => P.roleEdges_contains A he))
      rw [heq]
    · have hm : (T \ P.roleEdges A).Nonempty := by
        obtain ⟨e,he,hn⟩ := not_subset.mp hs
        exact ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩
      obtain ⟨v,hv,ht,ha⟩ := P.exists_hanging_leaf T A hA hm
      let e := X.parentEdge R L H v
      have heT : e∈T := (mem_sdiff.mp hv).1
      have heQ : e∉P.roleEdges A := (mem_sdiff.mp hv).2
      have heA : e∉A := fun h => heQ (P.roleEdges_contains A h)
      have hE : e∈T∪A := mem_union_left _ heT
      have heq : T.erase e ∪ A = (T∪A).erase e := by
        ext f
        simp only [mem_union,mem_erase]
        constructor
        · rintro (⟨hn,ht⟩|ha)
          · exact ⟨hn,Or.inl ht⟩
          · exact ⟨fun h=>heA (h ▸ ha),Or.inr ha⟩
        · rintro ⟨hn,ht|ha⟩
          · exact Or.inl ⟨hn,ht⟩
          · exact Or.inr ha
      have hQ' : P.roleEdges A ⊆ (T∪A).erase e := fun f hf =>
        mem_erase.mpr ⟨fun h => heQ (h ▸ hf),hQ hf⟩
      have hne' : ((T∪A).erase e).Nonempty := hne.mono hQ'
      have hleaf : ∀ f∈T∪A, ∀ b, X.endpoint f b=v.1 → f=e := by
        intro f hf b hb
        rcases mem_union.mp hf with hf|hf
        · exact ht f hf b hb
        · exact (ha f hf b hb).elim
      have hv' : X.endpoint e (X.parentDart R L H v).2=v.1 := X.parentDart_start R L H v
      have hconn := X.erase_leaf_connected hv' hleaf hc
      have hr := X.erase_leaf_rank hv' hE hleaf hc hne'
      have hA' : T.erase e \ X.rootForestEdges R L H ⊆ A := by
        intro f hf
        exact hA (mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hf).1).2,(mem_sdiff.mp hf).2⟩)
      rw [← heq] at hQ' hconn hr
      exact (ih (T.erase e) (erase_ssubset heT) hA' hQ' hconn).trans hr

theorem cutGraph_connected_of_spanning (T A : Finset E)
    (hc : (X.graphSelect (fun e : {e : E // e∈T} => e.1)).GraphConnected) :
    X.CutConnected (T∪A) ∧ ((T∪A).Nonempty → X.cutTouched (T∪A)=univ) := by
  let Y := X.graphSelect (fun e : {e : E // e∈T} => e.1)
  have hpath (a b : V) : ∃ w : List (Dart E), X.Walk a b w ∧ ∀ d∈w,d.1∈T∪A := by
    obtain ⟨w,hw⟩ := hc a b
    have h {x z : V} {p : List (Dart {e : E // e∈T})} (hp : Y.Walk x z p) :
        X.Walk x z (p.map fun d => (d.1.1,d.2)) := by
      induction hp with
      | nil => exact .nil _
      | cons d _ ih => exact .cons (d.1.1,d.2) ih
    refine ⟨w.map fun d=>(d.1.1,d.2),h hw,?_⟩
    intro d hd
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hd
    exact mem_union_left _ f.1.2
  refine ⟨fun a _ b _ => hpath a b,?_⟩
  intro hne
  obtain ⟨e,he⟩ := hne
  ext a
  simp only [mem_univ,iff_true]
  have hdiff : ∃ b, a≠X.endpoint e b := by
    by_cases h : a=X.endpoint e false
    · exact ⟨true,fun hn => X.endpoint_ne e (h.symm.trans hn)⟩
    · exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := hdiff
  obtain ⟨w,hw,hwe⟩ := hpath a (X.endpoint e b)
  exact X.walk_start_touched hw hwe hb

theorem RootForestPaths.roleEdges_spanning_rank (P : RootForestPaths X R L H)
    (T A : Finset E) (hF : X.rootForestEdges R L H ⊆ T)
    (hA : T \ X.rootForestEdges R L H ⊆ A)
    (hne : (P.roleEdges A).Nonempty)
    (hc : (X.graphSelect (fun e : {e : E // e∈T} => e.1)).GraphConnected) :
    ((P.roleEdges A).card:ℤ)-(X.cutTouched (P.roleEdges A)).card =
      ((T∪A).card:ℤ)-Fintype.card V := by
  have hQ : P.roleEdges A ⊆ T∪A := by
    intro e he
    obtain ⟨f,hf,he⟩ := mem_biUnion.mp he
    rcases mem_insert.mp he with rfl|he
    · exact mem_union_right _ hf
    · rcases mem_union.mp he with he|he
      · exact mem_union_left _ (hF (P.pathEdges_subset _ he))
      · exact mem_union_left _ (hF (P.pathEdges_subset _ he))
  have hconn := X.cutGraph_connected_of_spanning T A hc
  rw [P.roleEdges_cut_rank T A hA hQ hne hconn.1,hconn.2 (hne.mono hQ),card_univ]

#print axioms RootForestPaths.roleEdges_spanning_rank
end
end RandomThresholds.TriComplex
