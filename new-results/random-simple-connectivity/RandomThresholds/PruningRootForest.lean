import RandomThresholds.TopologyTestForest
import RandomThresholds.TopologyMorphism

/-! Actual nearest-root forest in a finite triangular multigraph.
The chosen parent edges are literal original edge labels and their
mod-two boundary columns are independent. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E]

variable (R : Finset V) (L : ℕ)
def RootDistanceHyp : Prop :=
  ∀ v : V, ∃ r ∈ R, ∃ w : List (Dart E), X.Walk v r w ∧ w.length ≤ L

variable (H : X.RootDistanceHyp R L)
include H in
theorem rootDistance_exists (v : V) :
    ∃ n : ℕ, ∃ r ∈ R, ∃ w : List (Dart E), X.Walk v r w ∧ w.length=n := by
  obtain ⟨r,hr,w,hw,_⟩ := H v
  exact ⟨w.length,r,hr,w,hw,rfl⟩

def rootDistance (v : V) : ℕ := by
  classical
  exact Nat.find (X.rootDistance_exists R L H v)

theorem rootDistance_spec (v : V) :
    ∃ r ∈ R, ∃ w : List (Dart E), X.Walk v r w ∧ w.length=X.rootDistance R L H v := by
  classical
  exact Nat.find_spec (X.rootDistance_exists R L H v)

theorem rootDistance_min (v r : V) (hr : r ∈ R) (w : List (Dart E)) (hw : X.Walk v r w) :
    X.rootDistance R L H v ≤ w.length :=
  by classical exact Nat.find_min' (X.rootDistance_exists R L H v) ⟨r,hr,w,hw,rfl⟩

theorem rootDistance_le (v : V) : X.rootDistance R L H v ≤ L := by
  obtain ⟨r,hr,w,hw,hle⟩ := H v
  exact (X.rootDistance_min R L H v r hr w hw).trans hle

theorem rootDistance_zero_iff (v : V) : X.rootDistance R L H v = 0 ↔ v ∈ R := by
  constructor
  · intro hz
    obtain ⟨r,hr,w,hw,hlen⟩ := X.rootDistance_spec R L H v
    have hnil : w=[] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst w
    exact (Walk.nil_eq X hw).symm ▸ hr
  · intro hr
    exact Nat.eq_zero_of_le_zero (X.rootDistance_min R L H v v hr [] (.nil _))

abbrev NonRoot := {v : V // v ∉ R}

theorem exists_parentDart (v : NonRoot R) :
    ∃ d : Dart E, X.start d=v.1 ∧ X.rootDistance R L H (X.finish d)+1=X.rootDistance R L H v.1 := by
  obtain ⟨r,hr,w,hw,hlen⟩ := X.rootDistance_spec R L H v.1
  have hp : 0 < X.rootDistance R L H v.1 :=
    Nat.pos_of_ne_zero (fun h => v.2 ((X.rootDistance_zero_iff R L H v.1).mp h))
  cases w with
  | nil => simp at hlen; omega
  | cons d w =>
    have ⟨hs,hw'⟩ := Walk.cons_data X hw
    have hle := X.rootDistance_min R L H (X.finish d) r hr w hw'
    have hlen' : w.length+1 = X.rootDistance R L H v.1 := hlen
    obtain ⟨r',hr',q,hq,hqlen⟩ := X.rootDistance_spec R L H (X.finish d)
    have hwalk : X.Walk v.1 r' (d::q) := hs ▸ Walk.cons d hq
    have hle' := X.rootDistance_min R L H v.1 r' hr' (d::q) hwalk
    simp only [List.length_cons,hqlen] at hle'
    exact ⟨d,hs,by omega⟩

def parentDart (v : NonRoot R) : Dart E := Classical.choose (X.exists_parentDart R L H v)

theorem parentDart_start (v : NonRoot R) : X.start (X.parentDart R L H v)=v.1 :=
  (Classical.choose_spec (X.exists_parentDart R L H v)).1

theorem parentDart_depth (v : NonRoot R) :
    X.rootDistance R L H (X.finish (X.parentDart R L H v))+1=X.rootDistance R L H v.1 :=
  (Classical.choose_spec (X.exists_parentDart R L H v)).2

def parentEdge (v : NonRoot R) : E := (X.parentDart R L H v).1

theorem parentEdge_injective : Function.Injective (X.parentEdge R L H) := by
  intro v w h
  let a := X.parentDart R L H v
  let b := X.parentDart R L H w
  change a.1=b.1 at h
  have ha := X.parentDart_start R L H v
  have hb := X.parentDart_start R L H w
  change X.start a=v.1 at ha
  change X.start b=w.1 at hb
  by_cases he : a.2=b.2
  · exact Subtype.ext (ha.symm.trans ((congrArg X.start (Prod.ext h he)).trans hb))
  · have hrev : a=b.rev := Prod.ext h (by change a.2 = !b.2; cases ha : a.2 <;> cases hb : b.2 <;> simp_all)
    have h₁ := X.parentDart_depth R L H v
    have h₂ := X.parentDart_depth R L H w
    change X.rootDistance R L H (X.finish a)+1=X.rootDistance R L H v.1 at h₁
    change X.rootDistance R L H (X.finish b)+1=X.rootDistance R L H w.1 at h₂
    rw [hrev,X.finish_rev,hb] at h₁
    rw [hrev,X.start_rev] at ha
    rw [ha] at h₂
    omega

def rootForestEdges : Finset E := univ.image (X.parentEdge R L H)

theorem rootForestEdges_card : (X.rootForestEdges R L H).card + R.card=Fintype.card V := by
  classical
  rw [rootForestEdges,card_image_of_injective _ (X.parentEdge_injective R L H),card_univ]
  have h := Fintype.card_subtype_compl (fun v => v∈R)
  change Fintype.card (NonRoot R) = Fintype.card V-Fintype.card {v : V // v∈R} at h
  rw [Fintype.card_coe] at h
  have hr := card_le_univ R
  omega

theorem rootForest_walk (v : V) :
    ∃ r ∈ R, ∃ w : List (Dart E), X.Walk v r w ∧
      w.length=X.rootDistance R L H v ∧ ∀ d ∈ w, d.1∈X.rootForestEdges R L H := by
  induction hn : X.rootDistance R L H v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v∈R
    · exact ⟨v,h,[],.nil _,by simpa only [List.length_nil,← hn] using ((X.rootDistance_zero_iff R L H v).mpr h).symm,by simp⟩
    · let t : NonRoot R := ⟨v,h⟩
      let d := X.parentDart R L H t
      have hd := X.parentDart_depth R L H t
      have hs := X.parentDart_start R L H t
      have hd' : X.rootDistance R L H (X.finish d)<n := by change X.rootDistance R L H (X.finish d)+1=X.rootDistance R L H v at hd; omega
      obtain ⟨r,hr,w,hw,hlen,he⟩ := ih _ hd' _ rfl
      change X.start d = v at hs
      refine ⟨r,hr,d::w,?_,?_ ,?_⟩
      · rw [← hs]; exact Walk.cons d hw
      · exact congrArg (fun k => k+1) hlen |>.trans (hd.trans hn)
      · intro e he'
        rcases List.mem_cons.mp he' with rfl|he'
        · exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
        · exact he e he'


theorem parentEdge_boundary_self (v : NonRoot R) :
    X.edgeBoundary (K:=ZMod 2) (X.parentEdge R L H v) v.1=1 := by
  let d := X.parentDart R L H v
  have hs : X.start d = v.1 := X.parentDart_start R L H v
  have hf : X.finish d ≠ v.1 := by rw [← hs]; exact (X.start_ne_finish d).symm
  change X.edgeBoundary (K:=ZMod 2) d.1 v.1=1
  rcases d with ⟨e,b⟩
  cases b <;> simp [start,finish,Dart.rev] at hs hf
  · simp [edgeBoundary,hs,hf]
  · simp [edgeBoundary,hs,hf]

theorem parentEdge_boundary_other (v : NonRoot R) (x : V)
    (hx : x≠v.1) (hy : x≠X.finish (X.parentDart R L H v)) :
    X.edgeBoundary (K:=ZMod 2) (X.parentEdge R L H v) x=0 := by
  let d := X.parentDart R L H v
  have hs : X.start d = v.1 := X.parentDart_start R L H v
  change x ≠ X.finish d at hy
  rw [← hs] at hx
  change X.edgeBoundary (K:=ZMod 2) d.1 x=0
  rcases d with ⟨e,b⟩
  cases b <;> simp [start,finish,Dart.rev] at hx hy <;>
    simp [edgeBoundary,hx,hy]

/-- A nonzero mod-two linear dependence has a maximal-depth
nonzero parent coefficient. Its vertex row cannot be cancelled by
any child (which would have strictly greater depth). -/
theorem parent_columns_independent :
    LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ X.parentEdge R L H) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg v
  by_contra hv
  let A := univ.filter (fun x : NonRoot R => g x ≠ 0)
  have ha : A.Nonempty := ⟨v,by simp [A,hv]⟩
  obtain ⟨u,hu,huMax⟩ := A.exists_max_image (fun x => X.rootDistance R L H x.1) ha
  have hgu : g u≠0 := (mem_filter.mp hu).2
  have Hrow : ∑ x, g x * X.edgeBoundary (K:=ZMod 2) (X.parentEdge R L H x) u.1 = 0 := by
    have hh := congrArg (fun f : V → ZMod 2 => f u.1) hg
    change (∑ x, g x • X.edgeBoundary (K:=ZMod 2) (X.parentEdge R L H x)) u.1 = 0 at hh
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  rw [sum_eq_single u] at Hrow
  · rw [X.parentEdge_boundary_self R L H u,mul_one] at Hrow
    exact hgu Hrow
  · intro x hx hxu
    by_cases hzero : g x=0
    · simp [hzero]
    · have hm : X.rootDistance R L H x.1 ≤ X.rootDistance R L H u.1 :=
        huMax x (mem_filter.mpr ⟨hx,hzero⟩)
      have hfinish : u.1 ≠ X.finish (X.parentDart R L H x) := by
        intro he
        have hp := X.parentDart_depth R L H x
        rw [← he] at hp
        omega
      have hne : u.1 ≠ x.1 := fun h => hxu (Subtype.ext h.symm)
      rw [X.parentEdge_boundary_other R L H x u.1 hne hfinish,mul_zero]
  · simp

theorem rootForest_independent :
    LinearIndepOn (ZMod 2) (X.edgeBoundary (K:=ZMod 2)) (X.rootForestEdges R L H : Set E) := by
  classical
  let I := {e : E // e ∈ X.rootForestEdges R L H}
  let f : NonRoot R ≃ I := Equiv.ofBijective (fun v => ⟨X.parentEdge R L H v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩)
    ⟨fun v w h => X.parentEdge_injective R L H (congrArg Subtype.val h),
      fun e => by obtain ⟨v,_,hv⟩ := mem_image.mp e.2; exact ⟨v,Subtype.ext hv⟩⟩
  change LinearIndependent (ZMod 2) (fun e : I => X.edgeBoundary (K:=ZMod 2) e.1)
  have h := (X.parent_columns_independent R L H).comp f.symm f.symm.injective
  convert h using 1
  funext e
  exact congrArg (X.edgeBoundary (K:=ZMod 2)) (congrArg Subtype.val (f.apply_symm_apply e)).symm


/-- The actual forest can be extended to a connected independent
test tree of original edge labels; exactly |R|-1 labels are added.
This uses the linear matroid extension theorem and exact graph rank,
so parallel original edges never get silently identified. -/
theorem rootForest_extend (hc : X.GraphConnected) [Nonempty V] :
    ∃ T : Finset E,
      X.rootForestEdges R L H ⊆ T ∧
      (X.graphSelect (fun e : {e : E // e∈T} => e.1)).GraphConnected ∧
      (letI : Fintype {e : E // e∈T} := Fintype.ofFinite _
       ((X.graphSelect (fun e : {e : E // e∈T} => e.1)).boundary1 (K:=ZMod 2)).ker = ⊥) ∧
      (T \ X.rootForestEdges R L H).card + 1=R.card := by
  classical
  let S := X.rootForestEdges R L H
  obtain ⟨b,_,hb,hspan,hind⟩ := exists_linearIndepOn_extension
    (v:=X.edgeBoundary (K:=ZMod 2)) (X.rootForest_independent R L H)
    (Set.subset_univ (S : Set E))
  let T : Finset E := b.toFinset
  have hT : (T : Set E)=b := Set.coe_toFinset _
  have hsub : S⊆T := by
    intro e he
    exact Set.mem_toFinset.mpr (hb he)
  let I := {e : E // e∈T}
  letI : Fintype I := Fintype.ofFinite _
  let Y := X.graphSelect (fun e : I => e.1)
  have hli : LinearIndependent (ZMod 2) (fun e : I => X.edgeBoundary (K:=ZMod 2) e.1) := by
    have h : LinearIndepOn (ZMod 2) (X.edgeBoundary (K:=ZMod 2)) (T : Set E) := hT.symm ▸ hind
    exact h
  have hk : (Y.boundary1 (K:=ZMod 2)).ker=⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro u v hv
    funext e
    exact (Fintype.linearIndependent_iffₛ.mp hli u v hv) e
  have hsp : Submodule.span (ZMod 2) (Set.range (X.edgeBoundary (K:=ZMod 2) ∘ (fun e : I => e.1))) =
      Submodule.span (ZMod 2) (Set.range (X.edgeBoundary (K:=ZMod 2))) := by
    have he : Set.range (X.edgeBoundary (K:=ZMod 2) ∘ (fun e : I => e.1)) =
      X.edgeBoundary (K:=ZMod 2) '' b := by
      ext x
      constructor
      · rintro ⟨e,rfl⟩
        exact ⟨e.1,hT ▸ e.2,rfl⟩
      · rintro ⟨e,he,rfl⟩
        exact ⟨⟨e,Set.mem_toFinset.mpr he⟩,rfl⟩
    rw [he]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact hspan ⟨e,Set.mem_univ _,rfl⟩
  have hsame := X.graphSelect_same_components (fun e : I => e.1)
    (X.graphSelect_range_same (fun e : I => e.1) hsp)
  have hYclass (a b : V) : Y.graphClass a=Y.graphClass b := by
    obtain ⟨w,hw⟩ := hc a b
    exact Quotient.sound ((hsame a b).mpr (Quotient.exact (X.walk_graphClass hw)))
  have hconn : Y.GraphConnected := by
    intro a b
    let c := Y.graphClass a
    obtain ⟨w,hw⟩ := Y.topologyGraphComponent_connected c ⟨a,rfl⟩ ⟨b,(hYclass a b).symm⟩
    have h {x z : Y.GraphVertex c} {w : List (Dart (Y.GraphEdge c))}
        (hw : (Y.graphComponent c).Walk x z w) : Y.Walk x.1 z.1 (w.map fun d => (d.1.1,d.2)) := by
      induction hw with
      | nil => exact .nil _
      | cons d h ih => exact .cons (d.1.1,d.2) ih
    exact ⟨_,h hw⟩
  letI : Fintype Y.GraphClass := Fintype.ofSurjective (Quotient.mk Y.graphSetoid) Quotient.mk_surjective
  have hclass : Fintype.card Y.GraphClass=1 := by
    haveI : Subsingleton Y.GraphClass := ⟨fun a b => by
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact hYclass a b⟩
    letI : Nonempty Y.GraphClass := ⟨Y.graphClass (Classical.choice inferInstance)⟩
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,fun _ => Subsingleton.elim _ _⟩
  have hr := Y.graphRank_eq_kernel
  rw [hk,finrank_bot] at hr
  unfold graphRank at hr
  simp only [← Nat.card_eq_fintype_card] at hr hclass
  rw [hclass] at hr
  have hcardI : Nat.card I=T.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe T
  rw [hcardI] at hr
  rw [Nat.card_eq_fintype_card] at hr
  have hS := X.rootForestEdges_card R L H
  have hdiff := card_sdiff_add_card_eq_card hsub
  refine ⟨T,hsub,hconn,hk,?_⟩
  change (T \ S).card+1=R.card
  change S.card+R.card=Fintype.card V at hS
  omega


/-- Fix one short actual rooted word for every vertex. These words
share the same genuine forest edge labels. -/
structure RootForestPaths where
  root : V → V
  word : V → List (Dart E)
  root_mem : ∀ v, root v∈R
  walk : ∀ v, X.Walk v (root v) (word v)
  length_le : ∀ v, (word v).length ≤ L
  length_eq : ∀ v, (word v).length = X.rootDistance R L H v
  inForest : ∀ v d, d ∈ word v → d.1 ∈ X.rootForestEdges R L H

noncomputable def chooseRootForestPaths : RootForestPaths X R L H := by
  have h (v : V) := X.rootForest_walk R L H v
  choose r hr w hw hlen hmem using h
  exact ⟨r,w,hr,hw,fun v => (hlen v).trans_le (X.rootDistance_le R L H v),hlen,hmem⟩

variable {X R L H}
def RootForestPaths.pathEdges (P : RootForestPaths X R L H) (v : V) : Finset E :=
  ((P.word v).map Prod.fst).toFinset

theorem RootForestPaths.pathEdges_card (P : RootForestPaths X R L H) (v : V) :
    (P.pathEdges v).card ≤ L := by
  exact (List.toFinset_card_le _).trans (by simpa using P.length_le v)

theorem RootForestPaths.pathEdges_subset (P : RootForestPaths X R L H) (v : V) :
    P.pathEdges v ⊆ X.rootForestEdges R L H := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact P.inForest v d hd

/-- Union each chosen edge with the two short actual root paths from
its endpoints; this is the exact finite role support used by cuts. -/
def RootForestPaths.roleEdges (P : RootForestPaths X R L H) (A : Finset E) : Finset E :=
  A.biUnion (fun e => insert e (P.pathEdges (X.endpoint e false) ∪ P.pathEdges (X.endpoint e true)))

theorem RootForestPaths.roleEdges_card (P : RootForestPaths X R L H) (A : Finset E) :
    (P.roleEdges A).card ≤ (2*L+1)*A.card := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _e∈A, (2*L+1) := by
      apply sum_le_sum
      intro e he
      have hc := Finset.card_insert_le e (P.pathEdges (X.endpoint e false) ∪ P.pathEdges (X.endpoint e true))
      have hu := Finset.card_union_le (P.pathEdges (X.endpoint e false)) (P.pathEdges (X.endpoint e true))
      have h₁ := P.pathEdges_card (X.endpoint e false)
      have h₂ := P.pathEdges_card (X.endpoint e true)
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem RootForestPaths.roleEdges_contains (P : RootForestPaths X R L H) (A : Finset E)
    {e : E} (he : e∈A) : e∈P.roleEdges A :=
  mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩

theorem RootForestPaths.roleEdges_path (P : RootForestPaths X R L H) (A : Finset E)
    {e : E} (he : e∈A) (b : Bool) : P.pathEdges (X.endpoint e b) ⊆ P.roleEdges A := by
  intro d hd
  apply mem_biUnion.mpr
  refine ⟨e,he,mem_insert_of_mem ?_⟩
  cases b
  · exact mem_union_left _ hd
  · exact mem_union_right _ hd

#print axioms RootForestPaths.roleEdges_card
#print axioms rootForest_extend
#print axioms rootForest_independent
#print axioms rootForest_walk
#print axioms rootForestEdges_card
end
end RandomThresholds.TriComplex
