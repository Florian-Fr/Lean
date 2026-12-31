import RandomThresholds.TopologyVertexMorphism
import RandomThresholds.TopologyLocal
import RandomThresholds.TopologyInverse

/-! Rooted path classes inside contracted vertex fibers. A coherent fiber
path system is precisely the datum needed to lift a faithful digon
quotient without losing fundamental-group information. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F C : Type*} (X : TriComplex V E F) (cls : V → C)
variable [LinearOrder C]

/-- The legs end at each original vertex, starting at the representative
of its contracted class. Internal edges agree with these legs. -/
structure FiberPathSystem where
  rep : C → V
  rep_cls : ∀ c, cls (rep c) = c
  leg : ∀ v : V, X.WordClass (rep (cls v)) v
  coherent : ∀ d : Dart E, cls (X.start d) = cls (X.finish d) →
    HEq ((leg (X.start d)).comp (WordClass.ofDart d)) (leg (X.finish d))

/-- The genuine quotient map on all typed actual path classes. -/
def projectClass {a b : V} : X.WordClass a b → (X.digonQuotient cls).WordClass (cls a) (cls b) :=
  Quotient.lift (fun u => WordClass.mk (X.project_walk cls u.2))
    (fun _ _ h => WordClass.sound (X.project_pathRel cls h))

@[simp] theorem projectClass_id (a : V) :
    X.projectClass cls (WordClass.id a) = WordClass.id (cls a) := rfl

@[simp] theorem projectClass_comp {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    X.projectClass cls (u.comp v) = (X.projectClass cls u).comp (X.projectClass cls v) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk ((X.digonQuotient cls).edgeWordSetoid (cls a) (cls c))
        ⟨X.projectWord cls (u.1++v.1),_⟩ =
          Quotient.mk _ ⟨X.projectWord cls u.1 ++ X.projectWord cls v.1,_⟩
      congr 1
      exact Subtype.ext (X.projectWord_append cls u.1 v.1)

/-- All loops supported on a contracted fiber are already null in the
original actual triangular complex. This does not require their
nullhomotopies to stay in the fiber. -/
def FibersNull : Prop :=
  ∀ (a : V) (w : List (Dart E)), X.Walk a a w →
    (∀ d ∈ w, cls (X.start d) = cls (X.finish d)) → X.PathRel a a w []

theorem internal_reverse {w : List (Dart E)}
    (h : ∀ d ∈ w, cls (X.start d) = cls (X.finish d)) :
    ∀ d ∈ reverseWord w, cls (X.start d) = cls (X.finish d) := by
  intro d hd
  unfold reverseWord at hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  rw [List.mem_reverse] at he
  simpa only [X.start_rev,X.finish_rev] using (h e he).symm

theorem internal_class_unique (hnull : X.FibersNull cls)
    {a b : V} {u v : List (Dart E)}
    (hu : X.Walk a b u) (hv : X.Walk a b v)
    (hiu : ∀ d ∈ u, cls (X.start d) = cls (X.finish d))
    (hiv : ∀ d ∈ v, cls (X.start d) = cls (X.finish d)) :
    WordClass.mk hu = WordClass.mk hv := by
  have hwalk := hu.append (Walk.reverse X hv)
  have hi : ∀ d ∈ u ++ reverseWord v, cls (X.start d) = cls (X.finish d) := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hiu d hd
    · exact X.internal_reverse cls hiv d hd
  have hrel := hnull a _ hwalk hi
  have hh : (WordClass.mk hu).comp (WordClass.mk hv).inv = WordClass.id a :=
    WordClass.sound hrel
  have hh' := congrArg (fun z => z.comp (WordClass.mk hv)) hh
  rw [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id,WordClass.id_comp] at hh'
  exact hh'

/-- A coherent fiber path system exists whenever fibers are connected,
surjectively labeled, and their actual internal loops contract. -/
noncomputable def FiberPathSystem.ofConnectedNull (hsurj : Function.Surjective cls)
    (hconn : X.ConnectedFibers cls) (hnull : X.FibersNull cls) : X.FiberPathSystem cls := by
  let rep := Function.surjInv hsurj
  have hrep (c : C) : cls (rep c) = c := Function.rightInverse_surjInv hsurj c
  have hpath (v : V) : ∃ w : List (Dart E), X.Walk (rep (cls v)) v w ∧
      ∀ d ∈ w, cls (X.start d) = cls (X.finish d) :=
    hconn (rep (cls v)) v (hrep _)
  let word (v : V) := Classical.choose (hpath v)
  have hwalk (v : V) : X.Walk (rep (cls v)) v (word v) := (Classical.choose_spec (hpath v)).1
  have hi (v : V) : ∀ d ∈ word v, cls (X.start d) = cls (X.finish d) :=
    (Classical.choose_spec (hpath v)).2
  refine ⟨rep,hrep,fun v => WordClass.mk (hwalk v),?_⟩
  intro d hd
  have hroot : rep (cls (X.start d)) = rep (cls (X.finish d)) := congrArg rep hd
  have haux {a b c : V} (hab : a = b) {u v : List (Dart E)}
      (hu : X.Walk a c u) (hv : X.Walk b c v)
      (hiu : ∀ k ∈ u, cls (X.start k) = cls (X.finish k))
      (hiv : ∀ k ∈ v, cls (X.start k) = cls (X.finish k)) :
      HEq (WordClass.mk hu) (WordClass.mk hv) := by
    subst b
    exact heq_of_eq (X.internal_class_unique cls hnull hu hv hiu hiv)
  exact haux hroot ((hwalk (X.start d)).append (Walk.single d)) (hwalk (X.finish d)) (by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hi _ k hk
    · simp only [List.mem_singleton] at hk
      rwa [hk]) (hi _)

namespace FiberPathSystem

variable {X cls} (p : X.FiberPathSystem cls)

def rootClass {a b : V} (u : X.WordClass a b) :
    X.WordClass (p.rep (cls a)) (p.rep (cls b)) :=
  ((p.leg a).comp u).comp (p.leg b).inv

def rootDart (d : Dart E) : X.WordClass (p.rep (cls (X.start d))) (p.rep (cls (X.finish d))) :=
  p.rootClass (WordClass.ofDart d)

@[simp] theorem rootClass_id (v : V) : p.rootClass (WordClass.id (X := X) v) = WordClass.id _ := by
  unfold rootClass
  rw [WordClass.comp_id, WordClass.comp_inv]

theorem rootClass_comp {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    p.rootClass (u.comp v) = (p.rootClass u).comp (p.rootClass v) := by
  unfold rootClass
  simp only [WordClass.comp_assoc]
  rw [← WordClass.comp_assoc (p.leg b).inv, WordClass.inv_comp, WordClass.id_comp]

theorem rootClass_inv {a b : V} (u : X.WordClass a b) :
    p.rootClass u.inv = (p.rootClass u).inv := by
  unfold rootClass
  rw [WordClass.inv_comp_distrib, WordClass.inv_comp_distrib, WordClass.inv_inv, WordClass.comp_assoc]

theorem rootDart_rev (d : Dart E) : HEq (p.rootDart d.rev) (p.rootDart d).inv := by
  rcases d with ⟨e,b⟩
  cases b
  all_goals
    apply heq_of_eq
    exact p.rootClass_inv (WordClass.ofDart _)

theorem rootDart_internal (d : Dart E) (h : cls (X.start d) = cls (X.finish d)) :
    HEq (p.rootDart d) (WordClass.id (X := X) (p.rep (cls (X.start d)))) := by
  have hh := p.coherent d h
  have haux {a b v : V} (ha : a = b) {u : X.WordClass a v} {z : X.WordClass b v}
      (hu : HEq u z) : HEq (u.comp z.inv) (WordClass.id (X := X) a) := by
    subst b
    rw [eq_of_heq hu]
    exact heq_of_eq (WordClass.comp_inv z)
  exact haux (congrArg p.rep h) hh

/-- An all-internal walk remains in one class. -/
theorem internal_walk_class {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hi : ∀ d ∈ w, cls (X.start d) = cls (X.finish d)) : cls a = cls b := by
  induction hw with
  | nil => rfl
  | cons d hp ih =>
    exact (hi d (by simp)).trans (ih (fun e he => hi e (List.mem_cons_of_mem _ he)))

theorem rootClass_internal {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hi : ∀ d ∈ w, cls (X.start d) = cls (X.finish d)) :
    HEq (p.rootClass (WordClass.mk hw)) (WordClass.id (X := X) (p.rep (cls a))) := by
  induction hw with
  | nil => exact heq_of_eq (p.rootClass_id _)
  | cons d hp ih =>
    have hd := hi d (by simp)
    have hrest := ih (fun e he => hi e (List.mem_cons_of_mem _ he))
    have heq := internal_walk_class (X:=X) (cls:=cls) hp (fun e he => hi e (List.mem_cons_of_mem _ he))
    change HEq (p.rootClass ((WordClass.ofDart d).comp (WordClass.mk hp))) _
    rw [p.rootClass_comp]
    have haux {a b c : V} (hab : a = b) (hbc : b = c)
        {u : X.WordClass a b} {v : X.WordClass b c}
        (hu : HEq u (WordClass.id (X := X) a)) (hv : HEq v (WordClass.id (X := X) b)) :
        HEq (u.comp v) (WordClass.id (X := X) a) := by
      subst b
      subst c
      rw [eq_of_heq hu, eq_of_heq hv, WordClass.id_comp]
    exact haux (congrArg p.rep hd) (congrArg p.rep heq) (p.rootDart_internal d hd) hrest

/-- Any two corners with the same contracted label can be connected by
an internal path contained in the genuine triangle. -/
theorem corner_internal_walk (f : F) (i j : Fin 3)
    (h : cls (X.corner f i) = cls (X.corner f j)) :
    ∃ w : List (Dart E), X.Walk (X.corner f i) (X.corner f j) w ∧
      (∀ d ∈ w, ∃ k : Fin 3, d.1 = (X.boundary f k).1) ∧
      (∀ d ∈ w, cls (X.start d) = cls (X.finish d)) := by
  by_cases hij : i = j
  · subst j
    exact ⟨[],.nil _,by simp,by simp⟩
  by_cases hs : j = i+1
  · subst j
    refine ⟨[X.boundary f i], X.corner_finish f i ▸ Walk.single _, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      exact ⟨i,rfl⟩
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      rw [X.corner_finish f i]
      exact h
  · have ht : i = j+1 := by
      have hcases : ∀ i j : Fin 3, i = j ∨ j = i+1 ∨ i = j+1 := by decide
      rcases hcases i j with hh | hh | hh
      · exact (hij hh).elim
      · exact (hs hh).elim
      · exact hh
    subst i
    have hw : X.Walk (X.corner f (j+1)) (X.corner f j) [(X.boundary f j).rev] := by
      have hwalk := Walk.single (X := X) ((X.boundary f j).rev)
      rw [X.start_rev,X.finish_rev,X.corner_finish] at hwalk
      exact hwalk
    refine ⟨_,hw,?_,?_⟩
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      exact ⟨j,rfl⟩
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      rw [X.start_rev,X.finish_rev,X.corner_finish]
      exact h

/-- Any two oriented sides of the same triangle with the same ordered
pair of contracted labels induce equal rooted classes. This is the
actual digon compatibility statement. -/
theorem rootDart_same_face (f : F) (d e : Dart E)
    (hd : ∃ i : Fin 3, d.1 = (X.boundary f i).1)
    (he : ∃ i : Fin 3, e.1 = (X.boundary f i).1)
    (hs : cls (X.start d) = cls (X.start e))
    (ht : cls (X.finish d) = cls (X.finish e)) :
    HEq (p.rootDart d) (p.rootDart e) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := X.corners_of_dart f d hd
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := X.corners_of_dart f e he
  have hc1 : cls (X.corner f i) = cls (X.corner f k) := by simpa [← hi,← hk] using hs
  have hc2 : cls (X.corner f l) = cls (X.corner f j) := by simpa [← hj,← hl] using ht.symm
  obtain ⟨u,hu,hsideu,hintu⟩ := corner_internal_walk (X:=X) (cls:=cls) f i k hc1
  obtain ⟨v,hv,hsidev,hintv⟩ := corner_internal_walk (X:=X) (cls:=cls) f l j hc2
  have hu' : X.Walk (X.start d) (X.start e) u := by rwa [hi,hk]
  have hv' : X.Walk (X.finish e) (X.finish d) v := by rwa [hl,hj]
  let w := (hu'.append (Walk.single e)).append hv'
  have hside : ∀ z ∈ u ++ [e] ++ v, ∃ m : Fin 3, z.1 = (X.boundary f m).1 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact hsideu z hz
      · simp only [List.mem_singleton] at hz
        subst z
        exact he
    · exact hsidev z hz
  have hde : WordClass.ofDart (X := X) d = WordClass.mk w := by
    have hstarts := (X.corners_of_dart f d hd).1
    have hfinish := (X.corners_of_dart f d hd).2
    exact (X.face_walk_class f (Walk.single d)
      (fun z hz => by simpa only [List.mem_singleton.mp hz] using hd) hstarts hfinish).trans
      (X.face_walk_class f w hside hstarts hfinish).symm
  unfold rootDart
  rw [hde]
  change HEq (p.rootClass (((WordClass.mk hu').comp (WordClass.ofDart e)).comp (WordClass.mk hv'))) _
  rw [p.rootClass_comp,p.rootClass_comp]
  have haux {a b c d : V} (hab : a = b) (hcd : c = d)
      {u : X.WordClass a b} {v : X.WordClass b c} {w : X.WordClass c d}
      (hu : HEq u (WordClass.id (X := X) a)) (hw : HEq w (WordClass.id (X := X) c)) :
      HEq ((u.comp v).comp w) v := by
    subst b
    subst d
    rw [eq_of_heq hu,eq_of_heq hw,WordClass.id_comp,WordClass.comp_id]
  exact haux (congrArg p.rep hs) (congrArg p.rep ht.symm)
    (p.rootClass_internal hu' hintu) (p.rootClass_internal hv' hintv)


/-- Orient a crossing edge from its lower class to its higher class. -/
def canonDart (e : X.CrossEdge cls) : Dart E :=
  (e.1, if cls (X.endpoint e.1 false) < cls (X.endpoint e.1 true) then false else true)

theorem canonDart_start (e : X.CrossEdge cls) :
    cls (X.start (canonDart (X:=X) (cls:=cls) e)) = X.crossLow cls e := by
  rcases lt_or_gt_of_ne e.2 with h | h
  · simp [canonDart,start,crossLow,h,h.le]
  · simp [canonDart,start,crossLow,not_lt_of_ge h.le,h.le]

theorem canonDart_finish (e : X.CrossEdge cls) :
    cls (X.finish (canonDart (X:=X) (cls:=cls) e)) = X.crossHigh cls e := by
  rcases lt_or_gt_of_ne e.2 with h | h
  · simp [canonDart,start,finish,Dart.rev,crossHigh,h,h.le]
  · simp [canonDart,start,finish,Dart.rev,crossHigh,not_lt_of_ge h.le,h.le]

/-- Rooted lift of a crossing edge in canonical direction. -/
def crossingRoot (e : X.CrossEdge cls) : X.WordClass (p.rep (X.crossLow cls e))
    (p.rep (X.crossHigh cls e)) :=
  cast (congrArg₂ (fun u v => X.WordClass (p.rep u) (p.rep v))
      (canonDart_start e) (canonDart_finish e)) (p.rootDart (canonDart e))

theorem crossingRoot_heq (e : X.CrossEdge cls) :
    HEq (p.crossingRoot e) (p.rootDart (canonDart e)) := cast_heq _ _

theorem crossingRoot_digonAdj {e e' : X.CrossEdge cls} (h : X.digonAdj cls e e') :
    HEq (p.crossingRoot e) (p.crossingRoot e') := by
  obtain ⟨hl,hh,f,i,j,k,_,_,_,hi,hj,_⟩ := h
  have hs : cls (X.start (canonDart e)) = cls (X.start (canonDart e')) := by
    exact (canonDart_start e).trans (hl.trans (canonDart_start e').symm)
  have ht : cls (X.finish (canonDart e)) = cls (X.finish (canonDart e')) := by
    exact (canonDart_finish e).trans (hh.trans (canonDart_finish e').symm)
  exact (p.crossingRoot_heq e).trans
    ((p.rootDart_same_face f (canonDart e) (canonDart e') ⟨i,hi.symm⟩ ⟨j,hj.symm⟩ hs ht).trans
      (p.crossingRoot_heq e').symm)

theorem crossingRoot_digonEquiv {e e' : X.CrossEdge cls} (h : (X.digonSetoid cls).r e e') :
    HEq (p.crossingRoot e) (p.crossingRoot e') := by
  induction h with
  | rel _ _ h => exact p.crossingRoot_digonAdj h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The rooted class descends to the genuine digon equivalence quotient,
not an arbitrary parallel-edge quotient. -/
def foldedRoot (q : X.FoldedEdge cls) :
    X.WordClass (p.rep (X.foldedLow cls q)) (p.rep (X.foldedHigh cls q)) :=
  Quotient.hrecOn q p.crossingRoot (fun _ _ h => p.crossingRoot_digonEquiv h)

def foldedDartRoot (d : Dart (X.FoldedEdge cls)) :
    X.WordClass (p.rep ((X.digonQuotient cls).start d)) (p.rep ((X.digonQuotient cls).finish d)) :=
  match d with
  | (q,false) => p.foldedRoot q
  | (q,true) => (p.foldedRoot q).inv

theorem foldedDartRoot_rev (d : Dart (X.FoldedEdge cls)) :
    HEq (p.foldedDartRoot d.rev) (p.foldedDartRoot d).inv := by
  rcases d with ⟨q,b⟩
  cases b
  · rfl
  · exact heq_of_eq (WordClass.inv_inv _).symm

/-- A crossing original dart maps to the same rooted class as its genuine
digon-quotient image, in the correct orientation. -/
theorem foldedDartRoot_foldDart (d : Dart E) (hd : cls (X.start d) ≠ cls (X.finish d)) :
    HEq (p.foldedDartRoot (X.foldDart cls d hd)) (p.rootDart d) := by
  rcases d with ⟨e,b⟩
  cases b
  · rcases lt_or_gt_of_ne hd with h | h
    · have h' : cls (X.endpoint e false) < cls (X.endpoint e true) := h
      have hq : X.foldDart cls (e,false) hd = (X.foldEdge cls (X.crossOfDart cls (e,false) hd),false) := by
        simp [foldDart,start,finish,Dart.rev,h']
      rw [hq]
      have hr := p.crossingRoot_heq (X.crossOfDart cls (e,false) hd)
      change HEq (p.crossingRoot _) _
      have heq : canonDart (X.crossOfDart cls (e,false) hd) = (e,false) := by
        change (e, if cls (X.endpoint e false) < cls (X.endpoint e true) then false else true) = _
        rw [ite_eq_left h']
      rwa [heq] at hr
    · have h' : cls (X.endpoint e true) < cls (X.endpoint e false) := h
      have hq : X.foldDart cls (e,false) hd = (X.foldEdge cls (X.crossOfDart cls (e,false) hd),true) := by
        simp [foldDart,start,finish,Dart.rev,not_lt_of_ge h'.le]
      rw [hq]
      have hr := p.crossingRoot_heq (X.crossOfDart cls (e,false) hd)
      have hr' : HEq (p.crossingRoot (X.crossOfDart cls (e,false) hd)) (p.rootDart (e,true)) := by
        have heq : canonDart (X.crossOfDart cls (e,false) hd) = (e,true) := by
          change (e, if cls (X.endpoint e false) < cls (X.endpoint e true) then false else true) = _
          rw [ite_eq_right (not_lt_of_ge h'.le)]
        rwa [heq] at hr
      have haux {a b c d : V} (ha : a = c) (hb : b = d)
          {u : X.WordClass a b} {v : X.WordClass c d} (he : HEq u v) : HEq u.inv v.inv := by
        subst c; subst d
        exact heq_of_eq (congrArg WordClass.inv (eq_of_heq he))
      change HEq (p.crossingRoot (X.crossOfDart cls (e,false) hd)).inv _
      have ha : p.rep (X.crossLow cls (X.crossOfDart cls (e,false) hd)) =
          p.rep (cls (X.start (e,true))) := by simp [crossLow,crossOfDart,start,min_eq_right h'.le]
      have hb : p.rep (X.crossHigh cls (X.crossOfDart cls (e,false) hd)) =
          p.rep (cls (X.finish (e,true))) := by simp [crossHigh,crossOfDart,start,finish,Dart.rev,max_eq_left h'.le]
      exact (haux ha hb hr').trans (p.rootDart_rev (e,true)).symm
  · rcases lt_or_gt_of_ne hd with h | h
    · have h' : cls (X.endpoint e true) < cls (X.endpoint e false) := h
      have hq : X.foldDart cls (e,true) hd = (X.foldEdge cls (X.crossOfDart cls (e,true) hd),false) := by
        simp [foldDart,start,finish,Dart.rev,h']
      rw [hq]
      have hr := p.crossingRoot_heq (X.crossOfDart cls (e,true) hd)
      change HEq (p.crossingRoot _) _
      have heq : canonDart (X.crossOfDart cls (e,true) hd) = (e,true) := by
        change (e, if cls (X.endpoint e false) < cls (X.endpoint e true) then false else true) = _
        rw [ite_eq_right (not_lt_of_ge h'.le)]
      rwa [heq] at hr
    · have h' : cls (X.endpoint e false) < cls (X.endpoint e true) := h
      have hq : X.foldDart cls (e,true) hd = (X.foldEdge cls (X.crossOfDart cls (e,true) hd),true) := by
        simp [foldDart,start,finish,Dart.rev,not_lt_of_ge h'.le]
      rw [hq]
      have hr := p.crossingRoot_heq (X.crossOfDart cls (e,true) hd)
      have hr' : HEq (p.crossingRoot (X.crossOfDart cls (e,true) hd)) (p.rootDart (e,false)) := by
        have heq : canonDart (X.crossOfDart cls (e,true) hd) = (e,false) := by
          change (e, if cls (X.endpoint e false) < cls (X.endpoint e true) then false else true) = _
          rw [ite_eq_left h']
        rwa [heq] at hr
      have haux {a b c d : V} (ha : a = c) (hb : b = d)
          {u : X.WordClass a b} {v : X.WordClass c d} (he : HEq u v) : HEq u.inv v.inv := by
        subst c; subst d
        exact heq_of_eq (congrArg WordClass.inv (eq_of_heq he))
      change HEq (p.crossingRoot (X.crossOfDart cls (e,true) hd)).inv _
      have ha : p.rep (X.crossLow cls (X.crossOfDart cls (e,true) hd)) =
          p.rep (cls (X.start (e,false))) := by simp [crossLow,crossOfDart,start,min_eq_left h'.le]
      have hb : p.rep (X.crossHigh cls (X.crossOfDart cls (e,true) hd)) =
          p.rep (cls (X.finish (e,false))) := by simp [crossHigh,crossOfDart,start,finish,Dart.rev,max_eq_right h'.le]
      exact (haux ha hb hr').trans (p.rootDart_rev (e,false)).symm


theorem rootClass_transport_heq {a b c : V} (h : b = c) (u : X.WordClass a b) :
    HEq (p.rootClass (h ▸ u)) (p.rootClass u) := by subst c; rfl

theorem rootSide_heq (f : F) (i : Fin 3) :
    HEq (p.rootClass (X.sideClass f i)) (p.rootDart (X.boundary f i)) := by
  unfold sideClass rootDart
  have haux (a b c : V) (h : b = c) (w : List (Dart E)) (hw : X.Walk a b w) :
      HEq (p.rootClass (WordClass.mk (h ▸ hw))) (p.rootClass (WordClass.mk hw)) := by
    subst c
    rfl
  exact haux _ _ _ (X.corner_finish f i) _ (Walk.single _)

/-- Coherent folded lifts respect every quotient spur. -/
theorem foldedRoot_spur (d : Dart (X.FoldedEdge cls)) :
    (X.digonQuotient cls).evalMappedWord X p.rep p.foldedDartRoot [d,d.rev]
      (Walk.spur (X := X.digonQuotient cls) d) =
      WordClass.id (p.rep ((X.digonQuotient cls).start d)) := by
  rcases d with ⟨q,b⟩
  cases b
  · change (p.foldedRoot q).comp ((p.foldedRoot q).inv.comp (WordClass.id _)) = _
    exact (congrArg (fun z => (p.foldedRoot q).comp z) (WordClass.comp_id _)).trans
      (WordClass.comp_inv _)
  · change ((p.foldedRoot q).inv).comp ((p.foldedRoot q).comp (WordClass.id _)) = _
    exact (congrArg (fun z => (p.foldedRoot q).inv.comp z) (WordClass.comp_id _)).trans
      (WordClass.inv_comp _)

/-- Each actual quotient trigon side has the rooted class of the
corresponding original actual side. -/
theorem foldedRoot_side_heq (f : X.Trigon cls) (i : Fin 3) :
    HEq ((X.digonQuotient cls).evalMappedSide X p.rep p.foldedDartRoot f i)
      (p.rootClass (X.sideClass f.1 i)) := by
  have h := (X.digonQuotient cls).evalMappedSide_heq X p.rep p.foldedDartRoot f i
  have h' := p.foldedDartRoot_foldDart (X.boundary f.1 i) (X.trigon_cross cls f i)
  exact h.trans (h'.trans (p.rootSide_heq f.1 i).symm)

theorem comp_heq {a b c a' b' c' : V} (ha : a = a') (hb : b = b') (hc : c = c')
    {u : X.WordClass a b} {v : X.WordClass b c}
    {u' : X.WordClass a' b'} {v' : X.WordClass b' c'}
    (hu : HEq u u') (hv : HEq v v') : HEq (u.comp v) (u'.comp v') := by
  subst a'
  subst b'
  subst c'
  exact heq_of_eq (congrArg₂ WordClass.comp (eq_of_heq hu) (eq_of_heq hv))

/-- The folded lifts respect every genuine surviving trigon relator,
by the actual original triangle relation. -/
theorem foldedRoot_triangle (f : X.Trigon cls) :
    (X.digonQuotient cls).evalMappedWord X p.rep p.foldedDartRoot
      ((X.digonQuotient cls).faceWord f) ((X.digonQuotient cls).faceWord_walk f) =
      WordClass.id (p.rep ((X.digonQuotient cls).start ((X.digonQuotient cls).boundary f 0))) := by
  rw [(X.digonQuotient cls).evalMappedFace_eq]
  have hc (i : Fin 3) : p.rep ((X.digonQuotient cls).corner f i) =
      p.rep (cls (X.corner f.1 i)) := congrArg p.rep (X.trigon_start cls f i)
  have h01 := comp_heq (X:=X) (hc 0) (hc 1) (hc 2)
    (p.foldedRoot_side_heq f 0) (p.foldedRoot_side_heq f 1)
  have h012 := comp_heq (X:=X) (hc 0) (hc 2) (hc 0) h01 (p.foldedRoot_side_heq f 2)
  apply eq_of_heq
  refine h012.trans ?_
  rw [← p.rootClass_comp, ← p.rootClass_comp, X.sideClass_cycle, p.rootClass_id]
  have haux {a b : V} (h : a = b) :
      HEq (WordClass.id (X := X) a) (WordClass.id (X := X) b) := by subst b; rfl
  exact haux (hc 0).symm

/-- The genuine quotient presentation lifts under a coherent choice of
fiber legs. -/
def liftMorphism : (X.digonQuotient cls).VertexWordMorphism X p.rep where
  dart := p.foldedDartRoot
  spur := p.foldedRoot_spur
  triangle := p.foldedRoot_triangle


/-- Re-lifting a projected actual dart recovers its original class,
conjugated by the coherent fiber legs. -/
theorem lift_project_dart (d : Dart E) :
    p.liftMorphism.mapClass (X.projectClass cls (WordClass.ofDart (X := X) d)) =
      p.rootDart d := by
  let Q := X.digonQuotient cls
  change Q.evalMappedWord X p.rep p.foldedDartRoot (X.projectWord cls [d])
    (X.project_walk cls (Walk.single d)) = _
  by_cases hi : cls (X.start d) = cls (X.finish d)
  · have hword : X.projectWord cls [d] = [] := by simp [X.projectDart_of_internal cls d hi]
    have haux (a b : C) (w : List (Dart (X.FoldedEdge cls))) (hw : Q.Walk a b w)
        (h : w = []) : HEq (Q.evalMappedWord X p.rep p.foldedDartRoot w hw)
          (WordClass.id (X := X) (p.rep a)) := by
      subst w
      have he := Walk.nil_eq Q hw
      subst b
      rfl
    exact eq_of_heq ((haux _ _ _ _ hword).trans (p.rootDart_internal d hi).symm)
  · have hword : X.projectWord cls [d] = [X.foldDart cls d hi] := by
      simp [X.projectDart_of_crossing cls d hi]
    have haux (a b : C) (w : List (Dart (X.FoldedEdge cls))) (hw : Q.Walk a b w)
        (z : Dart (X.FoldedEdge cls)) (h : w = [z]) :
        HEq (Q.evalMappedWord X p.rep p.foldedDartRoot w hw) (p.foldedDartRoot z) := by
      subst w
      have hs := Walk.cons_data Q hw
      have ht := Walk.nil_eq Q hs.2
      have ha := hs.1
      subst a
      subst b
      exact heq_of_eq (Q.evalMappedWord_single X p.rep p.foldedDartRoot z)
    exact eq_of_heq ((haux _ _ _ _ _ hword).trans (p.foldedDartRoot_foldDart d hi))

/-- The re-lifted projected path class is the original path class,
with the chosen legs on the two ends. -/
theorem lift_project_class {a b : V} (u : X.WordClass a b) :
    p.liftMorphism.mapClass (X.projectClass cls u) = p.rootClass u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    obtain ⟨w,hw⟩ := u
    change p.liftMorphism.mapClass (X.projectClass cls (WordClass.mk hw)) = p.rootClass (WordClass.mk hw)
    induction hw with
    | nil =>
      change p.liftMorphism.mapClass (X.projectClass cls (WordClass.id _)) = p.rootClass (WordClass.id _)
      rw [X.projectClass_id,p.liftMorphism.mapClass_id,p.rootClass_id]
    | cons d hp ih =>
      change p.liftMorphism.mapClass (X.projectClass cls ((WordClass.ofDart d).comp (WordClass.mk hp))) =
        p.rootClass ((WordClass.ofDart d).comp (WordClass.mk hp))
      rw [X.projectClass_comp,p.liftMorphism.mapClass_comp,p.lift_project_dart,ih,p.rootClass_comp]
      rfl

theorem rootClass_injective (a b : V) :
    Function.Injective (p.rootClass (a:=a) (b:=b)) := by
  intro u v h
  unfold rootClass at h
  have h₁ := congrArg (fun z => z.comp (p.leg b)) h
  rw [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id,WordClass.comp_assoc,
      WordClass.inv_comp,WordClass.comp_id] at h₁
  have h₂ := congrArg (fun z => (p.leg a).inv.comp z) h₁
  rw [← WordClass.comp_assoc,WordClass.inv_comp,WordClass.id_comp,
      ← WordClass.comp_assoc,WordClass.inv_comp,WordClass.id_comp] at h₂
  exact h₂

include p in
/-- Under coherent fiber legs, the faithful digon quotient loses no
actual path-class information. -/
theorem projectClass_injective (a b : V) : Function.Injective (X.projectClass cls (a:=a) (b:=b)) := by
  intro u v huv
  apply p.rootClass_injective a b
  exact (p.lift_project_class u).symm.trans
    ((congrArg p.liftMorphism.mapClass huv).trans (p.lift_project_class v))

include p in
theorem projectLoopHom_injective (a : V) : Function.Injective (X.projectLoopHom cls a) := by
  intro u v h
  apply (X.loopWordEquiv a).injective
  apply p.projectClass_injective a a
  have hcomm (w : X.EdgeLoopClass a) :
      (X.digonQuotient cls).loopWordEquiv (cls a) (X.projectLoopHom cls a w) =
        X.projectClass cls (X.loopWordEquiv a w) := by
    induction w using Quotient.inductionOn with
    | _ w => rfl
  have hh := congrArg ((X.digonQuotient cls).loopWordEquiv (cls a)) h
  exact (hcomm u).symm.trans (hh.trans (hcomm v))

/-- Coherent connected fibers give an actual based fundamental-group
isomorphism, not merely surjectivity of the quotient. -/
noncomputable def digonLoopEquiv (hconn : X.ConnectedFibers cls) (a : V) :
    X.EdgeLoopClass a ≃* (X.digonQuotient cls).EdgeLoopClass (cls a) :=
  MulEquiv.ofBijective (X.projectLoopHom cls a)
    ⟨p.projectLoopHom_injective a,X.projectLoopHom_surjective cls hconn a⟩

noncomputable def digonRealizationEquiv [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [DecidableEq (X.FoldedEdge cls)] [DecidableEq (X.Trigon cls)]
    (hconn : X.ConnectedFibers cls) (a : V) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) ≃*
    FundamentalGroup (AbstractSimplicialComplex.Realization (X.digonQuotient cls).barycentric)
      (AbstractSimplicialComplex.vertex (X.digonQuotient cls).barycentric (.vertex (cls a))) :=
  (X.realizationLoopEquiv a).symm.trans ((p.digonLoopEquiv hconn a).trans
    ((X.digonQuotient cls).realizationLoopEquiv (cls a)))

end FiberPathSystem

/-- In particular, faithful digon contraction of connected, internally
null fibers preserves the actual topological fundamental group. -/
noncomputable def digonRealizationEquiv_of_connectedNull
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [DecidableEq (X.FoldedEdge cls)] [DecidableEq (X.Trigon cls)]
    (hsurj : Function.Surjective cls) (hconn : X.ConnectedFibers cls)
    (hnull : X.FibersNull cls) (a : V) :=
  (FiberPathSystem.ofConnectedNull X cls hsurj hconn hnull).digonRealizationEquiv hconn a

end TriComplex
end RandomThresholds
