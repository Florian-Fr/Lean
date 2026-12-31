import RandomThresholds.TopologyFanDegree

/-! The actual germ links after selective fan triangulation. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (Q : Set E) (R : Set F)
open Classical

/-- Actual germ at an old vertex, traversing either its unchanged edge
or the half-edge emanating from that vertex. -/
noncomputable def fanOldGerm (d : Dart E) : Dart (X.FanEdge Q R) :=
  if h : d.1 ∈ Q then (.inr (.inl (⟨d.1,h⟩,d.2)),false)
  else (.inl ⟨d.1,h⟩,d.2)

theorem fanOldGerm_start (d : Dart E) :
    (X.fanSubdivision Q R).start (X.fanOldGerm Q R d) = .inl (X.start d) := by
  unfold fanOldGerm
  split <;> rfl

theorem fanSegment_corner_eq_oldGerm (f : X.AffectedFace Q R) (i : Fin 3) :
    X.fanSegment Q R f (.inl i) = X.fanOldGerm Q R (X.boundary f.1 i) := by
  by_cases h : (X.boundary f.1 i).1 ∈ Q <;> simp [fanSegment,fanOldGerm,h]

theorem fanSegment_prev_corner_eq_oldGerm (f : X.AffectedFace Q R) (i : Fin 3) :
    (X.fanSegment Q R f (X.fanPrev Q R f (.inl (i+1)))).rev =
      X.fanOldGerm Q R (X.boundary f.1 i).rev := by
  have h' : i+1+2 = i := by fin_cases i <;> decide
  by_cases h : (X.boundary f.1 i).1 ∈ Q
  · simp [fanPrev,h',h,fanSegment,fanOldGerm,Dart.rev]
  · simp [fanPrev,h',h,fanSegment,fanOldGerm,Dart.rev]

/-- Two actual outgoing germs at the start of a fan segment, including
its incident radial, have the same normalized link class. -/
theorem fan_link_start_radial (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).linkAdj (.inr (.inr ⟨f,r⟩),true) (X.fanSegment Q R f r) := by
  exact ⟨.inr ⟨f,r⟩,2,rfl,rfl⟩

theorem fan_link_end_radial (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).linkAdj (X.fanSegment Q R f r).rev
      (.inr (.inr ⟨f,X.fanNext Q R f r⟩),true) := by
  exact ⟨.inr ⟨f,r⟩,0,rfl,rfl⟩

/-- Original corner identifications survive via direct unchanged
triangle corners or two genuine corner edges at the private-center fan. -/
theorem fanOldGerm_linkAdj {a b : Dart E} (h : X.linkAdj a b) :
    (X.fanSubdivision Q R).linkSetoid.r (X.fanOldGerm Q R a) (X.fanOldGerm Q R b) := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  by_cases hf : f ∈ R ∨ ∃ i, (X.boundary f i).1 ∈ Q
  · let g : X.AffectedFace Q R := ⟨f,hf⟩
    let r : X.FanRole Q R g := .inl (i+1)
    have h1 := X.fan_link_end_radial Q R g (X.fanPrev Q R g r)
    rw [X.fanNext_prev] at h1
    have h2 := X.fan_link_start_radial Q R g r
    have H : (X.fanSubdivision Q R).linkSetoid.r
        (X.fanSegment Q R g (X.fanPrev Q R g r)).rev (X.fanSegment Q R g r) :=
      .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
    rw [show (X.fanSegment Q R g (X.fanPrev Q R g r)).rev = X.fanOldGerm Q R (X.boundary f i).rev
      from X.fanSegment_prev_corner_eq_oldGerm Q R g i,
      show X.fanSegment Q R g r = X.fanOldGerm Q R (X.boundary f (i+1)) from X.fanSegment_corner_eq_oldGerm Q R g (i+1)] at H
    exact H
  · let g : X.UnaffectedFace Q R := ⟨f,hf⟩
    have ha : (X.boundary f i).1 ∉ Q := fun h => hf (Or.inr ⟨i,h⟩)
    have hb : (X.boundary f (i+1)).1 ∉ Q := fun h => hf (Or.inr ⟨i+1,h⟩)
    apply Relation.EqvGen.rel
    refine ⟨.inl g,i,?_,?_⟩
    · simp [fanOldGerm,ha,fanSubdivision,fanFaceBoundary,oldFaceBoundary,g,Dart.rev]
    · simp [fanOldGerm,hb,fanSubdivision,fanFaceBoundary,oldFaceBoundary,g]

theorem fanOldGerm_linkEqv {a b : Dart E} (h : X.linkSetoid.r a b) :
    (X.fanSubdivision Q R).linkSetoid.r (X.fanOldGerm Q R a) (X.fanOldGerm Q R b) := by
  induction h with
  | rel a b h => exact X.fanOldGerm_linkAdj Q R h
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Every actual germ at an old vertex is connected in its fan link to
the lifted germ of some original incident edge. -/
theorem fan_old_vertex_germ_lift (d : Dart (X.FanEdge Q R)) (v : V)
    (hd : (X.fanSubdivision Q R).start d = .inl v) :
    ∃ e : Dart E, X.start e = v ∧
      (X.fanSubdivision Q R).linkSetoid.r d (X.fanOldGerm Q R e) := by
  rcases d with ⟨e,s⟩
  rcases e with e | (⟨e,b⟩ | ⟨f,r⟩)
  · refine ⟨(e.1,s),Sum.inl.inj hd,?_⟩
    have H : X.fanOldGerm Q R (e.1,s) = (.inl e,s) := by simp [fanOldGerm,e.2]
    rw [H]
  · cases s
    · refine ⟨(e.1,b),Sum.inl.inj hd,?_⟩
      have H : X.fanOldGerm Q R (e.1,b) = (.inr (.inl (e,b)),false) := by simp [fanOldGerm,e.2]
      rw [H]
    · cases hd
  · cases s
    · cases hd
    · cases r with
      | inl i =>
        refine ⟨X.boundary f.1 i,Sum.inl.inj hd,?_⟩
        rw [← X.fanSegment_corner_eq_oldGerm Q R f i]
        exact .rel _ _ (X.fan_link_start_radial Q R f (.inl i))
      | inr i => cases hd

theorem fan_old_vertex_links (hconn : ∀ a b : Dart E, X.start a = X.start b → X.linkSetoid.r a b)
    (a b : Dart (X.FanEdge Q R)) (v : V)
    (ha : (X.fanSubdivision Q R).start a = .inl v)
    (hb : (X.fanSubdivision Q R).start b = .inl v) :
    (X.fanSubdivision Q R).linkSetoid.r a b := by
  obtain ⟨a',ha',hA⟩ := X.fan_old_vertex_germ_lift Q R a v ha
  obtain ⟨b',hb',hB⟩ := X.fan_old_vertex_germ_lift Q R b v hb
  exact .trans _ _ _ hA (.trans _ _ _ (X.fanOldGerm_linkEqv Q R (hconn a' b' (ha'.trans hb'.symm))) (.symm _ _ hB))

/-- The midpoint of a truly occurring selected edge has its two
half-edge germs joined through any original incident face's radial. -/
theorem fan_midpoint_halves (e : MidEdge Q) (he : ∃ f i, (X.boundary f i).1 = e.1) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inl (e,false)),true) (.inr (.inl (e,true)),true) := by
  obtain ⟨f,i,hi⟩ := he
  have hQ : (X.boundary f i).1 ∈ Q := hi ▸ e.2
  let g : X.AffectedFace Q R := ⟨f,Or.inr ⟨i,hQ⟩⟩
  let t : X.FanRole Q R g := .inr ⟨i,hQ⟩
  have hn : X.fanNext Q R g (.inl i) = t := by simp [fanNext,g,hQ,t]
  have h1 := X.fan_link_end_radial Q R g (.inl i)
  rw [hn] at h1
  have h2 := X.fan_link_start_radial Q R g t
  have H : (X.fanSubdivision Q R).linkSetoid.r
    (X.fanSegment Q R g (.inl i)).rev (X.fanSegment Q R g t) := .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)
  have hM : (⟨(X.boundary f i).1,hQ⟩ : MidEdge Q) = e := Subtype.ext hi
  have H' : (X.fanSubdivision Q R).linkSetoid.r
    (.inr (.inl (e,(X.boundary f i).2)),true) (.inr (.inl (e,!(X.boundary f i).2)),true) := by
    simpa [fanSegment,g,t,hQ,hM,Dart.rev] using H
  cases hs : (X.boundary f i).2
  · simpa [hs] using H'
  · rw [hs] at H'
    exact .symm _ _ H'

/-- Any actual midpoint germ connects to one of the original edge's
two split halves. -/
theorem fan_midpoint_germ_lift (e : MidEdge Q) (d : Dart (X.FanEdge Q R))
    (hd : (X.fanSubdivision Q R).start d = .inr (.inl e)) :
    ∃ b : Bool, (X.fanSubdivision Q R).linkSetoid.r d (.inr (.inl (e,b)),true) := by
  rcases d with ⟨d,s⟩
  rcases d with d|(⟨d,b⟩|⟨f,r⟩)
  · cases hd
  · cases s
    · cases hd
    · have H : d = e := Sum.inl.inj (Sum.inr.inj hd)
      subst d
      exact ⟨b,.refl _⟩
  · cases s
    · cases hd
    · cases r with
      | inl i => cases hd
      | inr i =>
        have H : (⟨(X.boundary f.1 i.1).1,i.2⟩ : MidEdge Q) = e := Sum.inl.inj (Sum.inr.inj hd)
        refine ⟨!(X.boundary f.1 i.1).2,?_⟩
        have h := X.fan_link_start_radial Q R f (.inr i)
        exact .rel _ _ (by simpa [fanSegment,H] using h)

theorem fan_midpoint_links (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (e : MidEdge Q) (a b : Dart (X.FanEdge Q R))
    (ha : (X.fanSubdivision Q R).start a = .inr (.inl e))
    (hb : (X.fanSubdivision Q R).start b = .inr (.inl e)) :
    (X.fanSubdivision Q R).linkSetoid.r a b := by
  obtain ⟨s,hs⟩ := X.fan_midpoint_germ_lift Q R e a ha
  obtain ⟨t,ht⟩ := X.fan_midpoint_germ_lift Q R e b hb
  have H : (X.fanSubdivision Q R).linkSetoid.r (.inr (.inl (e,s)),true) (.inr (.inl (e,t)),true) := by
    cases s <;> cases t
    · exact .refl _
    · exact X.fan_midpoint_halves Q R e (he e.1)
    · exact .symm _ _ (X.fan_midpoint_halves Q R e (he e.1))
    · exact .refl _
  exact .trans _ _ _ hs (.trans _ _ _ H (.symm _ _ ht))

/-- Actual center radial germs follow the polygon's true next roles. -/
theorem fan_center_next (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inr ⟨f,r⟩),false)
      (.inr (.inr ⟨f,X.fanNext Q R f r⟩),false) := by
  exact .symm _ _ (.rel _ _ ⟨.inr ⟨f,r⟩,1,rfl,rfl⟩)

theorem fan_center_corner_next (f : X.AffectedFace Q R) (i : Fin 3) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inr ⟨f,.inl i⟩),false)
      (.inr (.inr ⟨f,.inl (i+1)⟩),false) := by
  by_cases h : (X.boundary f.1 i).1 ∈ Q
  · have H := X.fan_center_next Q R f (.inl i)
    simp only [fanNext,dite_eq_left h] at H
    exact .trans _ _ _ H (X.fan_center_next Q R f (.inr ⟨i,h⟩))
  · simpa [fanNext,h] using X.fan_center_next Q R f (.inl i)

theorem fan_center_corner_connected (f : X.AffectedFace Q R) (i : Fin 3) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inr ⟨f,.inl 0⟩),false)
      (.inr (.inr ⟨f,.inl i⟩),false) := by
  fin_cases i
  · exact .refl _
  · exact X.fan_center_corner_next Q R f 0
  · exact .trans _ _ _ (X.fan_center_corner_next Q R f 0) (X.fan_center_corner_next Q R f 1)

theorem fan_center_role_connected (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inr ⟨f,.inl 0⟩),false)
      (.inr (.inr ⟨f,r⟩),false) := by
  cases r with
  | inl i => exact X.fan_center_corner_connected Q R f i
  | inr i =>
    apply Relation.EqvGen.trans _ _ _ (X.fan_center_corner_connected Q R f i.1)
    have H := X.fan_center_next Q R f (.inl i.1)
    simp only [fanNext,dite_eq_left i.2] at H
    exact H

theorem fan_center_germ_lift (f : X.AffectedFace Q R) (d : Dart (X.FanEdge Q R))
    (hd : (X.fanSubdivision Q R).start d = .inr (.inr f)) :
    (X.fanSubdivision Q R).linkSetoid.r (.inr (.inr ⟨f,.inl 0⟩),false) d := by
  rcases d with ⟨d,s⟩
  rcases d with e|(⟨e,b⟩|⟨g,r⟩)
  · cases hd
  · cases s <;> cases hd
  · cases s
    · have H : g = f := Sum.inr.inj (Sum.inr.inj hd)
      subst g
      exact X.fan_center_role_connected Q R f r
    · exact (X.fanRole_ne_center Q R g f r hd).elim

/-- A connected original vertex-link structure stays genuinely
normalized after fan subdivision; every original and every auxiliary
vertex has its own connected actual germ link. -/
theorem fan_connected_germs
    (hconn : ∀ a b : Dart E, X.start a = X.start b → X.linkSetoid.r a b)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    ∀ a b : Dart (X.FanEdge Q R), (X.fanSubdivision Q R).start a = (X.fanSubdivision Q R).start b →
      (X.fanSubdivision Q R).linkSetoid.r a b := by
  intro a b H
  rcases hs : (X.fanSubdivision Q R).start a with v | (e|f)
  · exact X.fan_old_vertex_links Q R hconn a b v hs (H.symm.trans hs)
  · exact X.fan_midpoint_links Q R he e a b hs (H.symm.trans hs)
  · exact .trans _ _ _ (.symm _ _ (X.fan_center_germ_lift Q R f a hs))
      (X.fan_center_germ_lift Q R f b (H.symm.trans hs))

end TriComplex
end RandomThresholds
