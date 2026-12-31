import RandomThresholds.TopologyCapMap

/-! Genuine face-dual components of a pure triangular multigraph after
vertex-link normalization: vertices, edges and faces decompose together. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)

def faceSetoid : Setoid F where
  r := Relation.EqvGen X.FaceAdj
  iseqv := ⟨Relation.EqvGen.refl,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev SheetClass := Quotient X.faceSetoid

def faceClass (f : F) : X.SheetClass := Quotient.mk _ f

theorem faceClass_adj (e : E) {f g : F} (hf : X.incident e f) (hg : X.incident e g) :
    X.faceClass f = X.faceClass g := Quotient.sound (.rel _ _ ⟨e,hf,hg⟩)

variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)

noncomputable def edgeClass (e : E) : X.SheetClass :=
  X.faceClass (Classical.choose (he e))

theorem edgeClass_eq (f : F) (i : Fin 3) :
    X.edgeClass he (X.boundary f i).1 = X.faceClass f := by
  let e := (X.boundary f i).1
  obtain ⟨j,hj⟩ := Classical.choose_spec (he e)
  exact X.faceClass_adj e ⟨j,hj⟩ ⟨i,rfl⟩

theorem dartClasses_eq {a b : Dart E} (h : X.linkSetoid.r a b) :
    X.edgeClass he a.1 = X.edgeClass he b.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨f,i,rfl,rfl⟩ := h
    exact (X.edgeClass_eq he f i).trans (X.edgeClass_eq he f (i+1)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def vertexClass : X.NormalVertex → X.SheetClass :=
  Quotient.lift (fun d => X.edgeClass he d.1) (fun _ _ h => X.dartClasses_eq he h)

@[simp] theorem vertexClass_endpoint (e : E) (b : Bool) :
    X.vertexClass he (X.normalEndpoint e b) = X.edgeClass he e := rfl

abbrev SheetVertex (c : X.SheetClass) := {v : X.NormalVertex // X.vertexClass he v = c}
abbrev SheetEdge (c : X.SheetClass) := {e : E // X.edgeClass he e = c}
abbrev SheetFace (c : X.SheetClass) := {f : F // X.faceClass f = c}

noncomputable def sheetEndpoint {c : X.SheetClass} (e : X.SheetEdge he c) (b : Bool) :
    X.SheetVertex he c := ⟨X.normalEndpoint e.1 b,e.2⟩

noncomputable def sheetBoundary {c : X.SheetClass} (f : X.SheetFace c) (i : Fin 3) :
    Dart (X.SheetEdge he c) :=
  (⟨(X.boundary f.1 i).1,(X.edgeClass_eq he f.1 i).trans f.2⟩,(X.boundary f.1 i).2)

/-- Actual component: both edges and normalized vertices are restricted,
not just a collection of faces with unrelated isolated vertices. -/
noncomputable def sheet (c : X.SheetClass) :
    TriComplex (X.SheetVertex he c) (X.SheetEdge he c) (X.SheetFace c) where
  endpoint := X.sheetEndpoint he
  endpoint_ne e h := X.normalize.endpoint_ne e.1 (congrArg Subtype.val h)
  boundary := X.sheetBoundary he
  cyclic f i := Subtype.ext (X.normalize.cyclic f.1 i)
  edge_inj f _i _j h := X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f _i _j h := X.normalize.corner_inj f.1 (congrArg Subtype.val h)

theorem sheet_every_edge {c : X.SheetClass} (e : X.SheetEdge he c) :
    ∃ f : X.SheetFace c, ∃ i, ((X.sheet he c).boundary f i).1 = e := by
  obtain ⟨f,i,h⟩ := he e.1
  have hc : X.faceClass f = c := (X.edgeClass_eq he f i).symm.trans (h ▸ e.2)
  exact ⟨⟨f,hc⟩,i,Subtype.ext h⟩

theorem sheet_every_vertex {c : X.SheetClass} (v : X.SheetVertex he c) :
    ∃ e : X.SheetEdge he c, ∃ b, (X.sheet he c).endpoint e b = v := by
  obtain ⟨d,hd⟩ := Quotient.exists_rep v.1
  have hc : X.edgeClass he d.1 = c := (congrArg (X.vertexClass he) hd).trans v.2
  exact ⟨⟨d.1,hc⟩,d.2,Subtype.ext hd⟩

theorem sheet_incident {c : X.SheetClass} (e : X.SheetEdge he c) (f : X.SheetFace c) :
    (X.sheet he c).incident e f ↔ X.incident e.1 f.1 := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,Subtype.ext hi⟩

theorem incident_class {e : E} {f : F} (h : X.incident e f) :
    X.edgeClass he e = X.faceClass f := by
  obtain ⟨i,hi⟩ := h
  rw [← hi]
  exact X.edgeClass_eq he f i

theorem sheet_dualConnected (c : X.SheetClass) : (X.sheet he c).DualConnected := by
  obtain ⟨f₀,hf₀⟩ := Quotient.exists_rep c
  have h (f g : F) (r : Relation.EqvGen X.FaceAdj f g) (hf : X.faceClass f = c) :
      ∃ hg : X.faceClass g = c,
        Relation.EqvGen (X.sheet he c).FaceAdj ⟨f,hf⟩ ⟨g,hg⟩ := by
    induction r with
    | rel a b h =>
      obtain ⟨e,ha,hb⟩ := h
      have hc := (X.incident_class he ha).trans hf
      exact ⟨(X.incident_class he hb).symm.trans hc,.rel _ _
        ⟨⟨e,hc⟩,(X.sheet_incident he _ _).mpr ha,(X.sheet_incident he _ _).mpr hb⟩⟩
    | refl => exact ⟨hf,.refl _⟩
    | symm a b h ih =>
      have hb : X.faceClass a = c :=
        (Quotient.sound h : X.faceClass a = X.faceClass b).trans hf
      obtain ⟨_,hh⟩ := ih hb
      exact ⟨hb,.symm _ _ hh⟩
    | trans a b d h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hb,hb'⟩ := ih₁ hf
      obtain ⟨hd,hd'⟩ := ih₂ hb
      exact ⟨hd,.trans _ _ _ hb' hd'⟩
  refine ⟨⟨⟨f₀,hf₀⟩⟩,?_⟩
  intro f g
  have r : Relation.EqvGen X.FaceAdj f.1 g.1 := Quotient.exact (f.2.trans g.2.symm)
  exact (h f.1 g.1 r f.2).2

/-- Every normalized link relation restricts to the same actual face-dual
component. -/
theorem sheet_linkEquiv {c : X.SheetClass} (d e : Dart (X.SheetEdge he c))
    (h : (X.sheet he c).start d = (X.sheet he c).start e) :
    (X.sheet he c).linkSetoid.r d e := by
  let lift (d : Dart E) (hd : X.edgeClass he d.1 = c) : Dart (X.SheetEdge he c) :=
    (⟨d.1,hd⟩,d.2)
  have haux (d e : Dart E) (r : X.linkSetoid.r d e) (hd : X.edgeClass he d.1 = c) :
      ∃ heq : X.edgeClass he e.1 = c, (X.sheet he c).linkSetoid.r (lift d hd) (lift e heq) := by
    induction r with
    | rel a b h =>
      obtain ⟨f,i,rfl,rfl⟩ := h
      have hf : X.faceClass f = c := (X.edgeClass_eq he f i).symm.trans hd
      have hb : X.edgeClass he (X.boundary f (i+1)).1 = c := (X.edgeClass_eq he f (i+1)).trans hf
      exact ⟨hb,.rel _ _ ⟨⟨f,hf⟩,i,rfl,rfl⟩⟩
    | refl => exact ⟨hd,.refl _⟩
    | symm a b h ih =>
      have ha := (X.dartClasses_eq he h).trans hd
      obtain ⟨_,hr⟩ := ih ha
      exact ⟨ha,.symm _ _ hr⟩
    | trans a b z h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hb,hr⟩ := ih₁ hd
      obtain ⟨hz,hr'⟩ := ih₂ hb
      exact ⟨hz,.trans _ _ _ hr hr'⟩
  have r : X.linkSetoid.r (d.1.1,d.2) (e.1.1,e.2) :=
    Quotient.exact (congrArg Subtype.val h)
  exact (haux _ _ r d.1.2).2

section ConnectedLinks
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable {A B C : Type*} (Z : TriComplex A B C)
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem linkAdj_reach_actual {d e : Dart B} (h : Z.linkAdj d e) :
    Z.LinkReach (.vertex (Z.start d)) (.edge d.1) (.edge e.1) := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  have h1 : Z.LinkReach (.vertex (Z.start ((Z.boundary f i).rev))) (.edge (Z.boundary f i).1) (.face f) :=
    Relation.ReflTransGen.single (Z.link_vertex_at_edgeFace f i (!(Z.boundary f i).2))
  have h2 : Z.LinkReach (.vertex (Z.start (Z.boundary f (i+1)))) (.face f) (.edge (Z.boundary f (i+1)).1) :=
    Relation.ReflTransGen.single (by rw [Finset.pair_comm]; exact Z.link_vertex_at_edgeFace f (i+1) (Z.boundary f (i+1)).2)
  have h : Z.start ((Z.boundary f i).rev) = Z.start (Z.boundary f (i+1)) := Z.cyclic f i
  rw [← h] at h2
  exact h1.trans h2

theorem linkEqv_reach_actual {d e : Dart B} (h : Z.linkSetoid.r d e) :
    Z.LinkReach (.vertex (Z.start d)) (.edge d.1) (.edge e.1) := by
  induction h with
  | rel d e h => exact Z.linkAdj_reach_actual h
  | refl => exact .refl
  | symm d e h ih =>
    rw [Z.linkEquiv_endpoint h] at ih
    exact LinkReach.symm Z ih
  | trans d e k h₁ h₂ ih₁ ih₂ =>
    rw [← Z.linkEquiv_endpoint h₁] at ih₂
    exact ih₁.trans ih₂

/-- If the actual corner equivalence connects all edge germs at a vertex,
the true barycentric link is connected. -/
theorem vertex_link_connected_of_eqv
    (he' : ∀ e : B, ∃ f i, (Z.boundary f i).1 = e)
    (hv' : ∀ v : A, ∃ e b, Z.endpoint e b = v)
    (hconn : ∀ d e : Dart B, Z.start d = Z.start e → Z.linkSetoid.r d e) (v : A) :
    IsConnectedComplex (Z.baryLink (.vertex v)) := by
  obtain ⟨e,b,hd⟩ := hv' v
  let d : Dart B := (e,b)
  have hd' : Z.start d = v := hd
  let a : Cell A B C := .edge d.1
  have ha : ({a} : Finset (Cell A B C)) ∈ Z.baryLink (.vertex v) := by
    apply (mem_link_singleton (by simp)).mpr
    obtain ⟨s,hs,hv'',he''⟩ := Z.flag_edge d.1 d.2
    refine ⟨by simp [a],?_⟩
    apply (Z.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces hs).2
    · change insert (.vertex v) {a} ⊆ s
      rw [← hd']
      exact Finset.insert_subset_iff.mpr ⟨hv'',Finset.singleton_subset_iff.mpr he''⟩
    · simp
  have hreach (u : Cell A B C)
      (hu : ({u} : Finset (Cell A B C)) ∈ Z.baryLink (.vertex v)) :
      Z.LinkReach (.vertex v) a u := by
    obtain ⟨hne,f,i,b,hv'',hu'⟩ := Z.link_vertex_fullFlag he' hv' (.vertex v) u hu
    simp [fullFlag] at hv''
    have hq : Z.start ((Z.boundary f i).1,b) = v := hv''.symm
    have hh := Z.linkEqv_reach_actual (hconn d ((Z.boundary f i).1,b) (hd'.trans hq.symm))
    rw [hd'] at hh
    simp only [fullFlag,Finset.mem_insert,Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    · exact (hne (congrArg Cell.vertex hv''.symm)).elim
    · exact hh
    · have hh' : Z.LinkReach (.vertex v) (.edge (Z.boundary f i).1) (.face f) := by
        rw [← hq]
        exact Relation.ReflTransGen.single (Z.link_vertex_at_edgeFace f i b)
      exact hh.trans hh'
  exact ⟨⟨a,ha⟩,fun x y hx hy => (LinkReach.symm Z (hreach x hx)).trans (hreach y hy)⟩

end ConnectedLinks

open TopComb.TriangulatedSurfaces PreAbstractSimplicialComplex TopComb.Pseudomanifold in
theorem sheet_connected_links {c : X.SheetClass}
    [DecidableEq (X.SheetVertex he c)] [DecidableEq (X.SheetEdge he c)] [DecidableEq (X.SheetFace c)] :
    ∀ v, IsConnectedComplex ((X.sheet he c).baryLink (.vertex v)) :=
  (X.sheet he c).vertex_link_connected_of_eqv (X.sheet_every_edge he)
    (X.sheet_every_vertex he) (X.sheet_linkEquiv he)

/-- Graph connectivity from genuine face-dual connectivity and purity. -/
theorem graphConnected_of_dual {A B C : Type*} (Z : TriComplex A B C)
    (he' : ∀ e : B, ∃ f i, (Z.boundary f i).1 = e)
    (hv' : ∀ v : A, ∃ e b, Z.endpoint e b = v)
    (hdual : Z.DualConnected) : Z.GraphConnected := by
  classical
  let R (a b : A) := ∃ p, Z.Walk a b p
  have hrefl (a : A) : R a a := ⟨[],.nil _⟩
  have hsymm {a b : A} (h : R a b) : R b a := by
    obtain ⟨p,hp⟩ := h
    exact ⟨reverseWord p,Walk.reverse Z hp⟩
  have htrans {a b c : A} (h : R a b) (k : R b c) : R a c := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p++q,hp.append hq⟩
  have hside (f : C) (i : Fin 3) : R (Z.corner f i) (Z.corner f (i+1)) :=
    ⟨[Z.boundary f i],Z.corner_finish f i ▸ Walk.single (Z.boundary f i)⟩
  have hcorner (f : C) (i j : Fin 3) : R (Z.corner f i) (Z.corner f j) := by
    fin_cases i <;> fin_cases j <;> first | exact hrefl _ | exact hside _ _ |
      exact hsymm (hside _ _)
  have hpoint (f : C) (i : Fin 3) (b : Bool) : R (Z.endpoint (Z.boundary f i).1 b) (Z.corner f 0) := by
    obtain ⟨j,hj⟩ := Z.corner_of_side f i b
    rw [show Z.endpoint (Z.boundary f i).1 b = Z.corner f j from hj]
    exact hcorner f j 0
  have hface (f g : C) (h : Relation.EqvGen Z.FaceAdj f g) : R (Z.corner f 0) (Z.corner g 0) := by
    induction h with
    | rel f g h =>
      obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := h
      have h₁ := hpoint f i false
      have h₂ := hpoint g j false
      rw [hi] at h₁; rw [hj] at h₂
      exact htrans (hsymm h₁) h₂
    | refl => exact hrefl _
    | symm _ _ _ ih => exact hsymm ih
    | trans _ _ _ _ _ ih ih' => exact htrans ih ih'
  intro a b
  obtain ⟨e,s,hs⟩ := hv' a
  obtain ⟨f,i,hi⟩ := he' e
  obtain ⟨e',t,ht⟩ := hv' b
  obtain ⟨g,j,hj⟩ := he' e'
  have h₁ := hpoint f i s
  have h₂ := hpoint g j t
  rw [hi,hs] at h₁; rw [hj,ht] at h₂
  exact htrans (htrans h₁ (hface f g (hdual.2 f g))) (hsymm h₂)

theorem sheet_graphConnected (c : X.SheetClass) : (X.sheet he c).GraphConnected :=
  (X.sheet he c).graphConnected_of_dual (X.sheet_every_edge he)
    (X.sheet_every_vertex he) (X.sheet_dualConnected he c)

theorem card_fibers {A B : Type*} [Fintype A] [Fintype B] (f : A → B)
      [∀ b : B, Fintype {a // f a = b}] :
      (∑ b : B, Fintype.card {a // f a = b}) = Fintype.card A := by
  let e : (Σ b : B, {a // f a = b}) ≃ A := {
    toFun := fun a => a.2.1
    invFun := fun a => ⟨f a,⟨a,rfl⟩⟩
    left_inv := by rintro ⟨b,a,ha⟩; subst b; rfl
    right_inv := fun _ => rfl }
  exact Fintype.card_sigma.symm.trans (Fintype.card_congr e)

section Counts
variable [Fintype F] [Fintype E] [Fintype X.NormalVertex]
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetEdge he c) := Fintype.ofFinite _
noncomputable local instance (c : X.SheetClass) : Fintype (X.SheetVertex he c) := Fintype.ofFinite _
noncomputable local instance : Fintype X.SheetClass := Fintype.ofFinite _

theorem sheet_degree {c : X.SheetClass} (e : X.SheetEdge he c) :
    (X.sheet he c).degree e = X.degree e.1 := by
  classical
  let P := {f : X.SheetFace c // (X.sheet he c).incident e f}
  let Q := {f : F // X.incident e.1 f}
  let φ : P ≃ Q := {
    toFun := fun f => ⟨f.1.1,(X.sheet_incident he e f.1).mp f.2⟩
    invFun := fun f => ⟨⟨f.1,(X.incident_class he f.2).symm.trans e.2⟩,
      (X.sheet_incident he e _).mpr f.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa [P,Q,Fintype.card_subtype,degree] using Fintype.card_congr φ

/-- All normalized vertices, edges, and faces partition into their actual
sheet classes, with exact additivity of Euler characteristic. -/
theorem sheet_chi_sum :
    ∑ c : X.SheetClass, (X.sheet he c).chi = X.normalize.chi := by
  classical
  have hv := card_fibers (X.vertexClass he)
  have he' := card_fibers (X.edgeClass he)
  have hf := card_fibers X.faceClass
  simp only [chi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Nat.cast_sum, hv, he',hf]

end Counts
end TriComplex
end RandomThresholds
