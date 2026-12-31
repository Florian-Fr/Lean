import RandomThresholds.TopologyBoundary
import RandomThresholds.TopologyVertexMorphism
import RandomThresholds.TopologyDiskCollapse

/-! Boundary coning of a genuine triangular multigraph, retaining parallel edge
identities. Each connected boundary component gets its own vertex. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F) [Fintype F]

abbrev BoundaryEdge := {e : E // X.degree e = 1}
abbrev BoundaryVertex := {v : V // ∃ e : X.BoundaryEdge, ∃ b, X.endpoint e.1 b = v}

def boundaryEndpoint (e : X.BoundaryEdge) (b : Bool) : X.BoundaryVertex :=
  ⟨X.endpoint e.1 b,e,b,rfl⟩

theorem boundaryEndpoint_ne (e : X.BoundaryEdge) :
    X.boundaryEndpoint e false ≠ X.boundaryEndpoint e true :=
  fun h => X.endpoint_ne e.1 (congrArg Subtype.val h)

def boundaryAdj (v w : X.BoundaryVertex) : Prop :=
  ∃ e : X.BoundaryEdge, v = X.boundaryEndpoint e false ∧ w = X.boundaryEndpoint e true

def boundarySetoid : Setoid X.BoundaryVertex where
  r := Relation.EqvGen X.boundaryAdj
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

abbrev BoundaryComponent := Quotient X.boundarySetoid

def component (v : X.BoundaryVertex) : X.BoundaryComponent := Quotient.mk _ v

theorem component_edge (e : X.BoundaryEdge) :
    X.component (X.boundaryEndpoint e false) = X.component (X.boundaryEndpoint e true) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩)

abbrev CappedVertex := V ⊕ X.BoundaryComponent
abbrev CappedEdge := E ⊕ X.BoundaryVertex
abbrev CappedFace := F ⊕ X.BoundaryEdge

def cappedEndpoint : X.CappedEdge → Bool → X.CappedVertex
  | .inl e,b => .inl (X.endpoint e b)
  | .inr v,false => .inl v.1
  | .inr v,true => .inr (X.component v)

theorem cappedEndpoint_ne (e : X.CappedEdge) :
    X.cappedEndpoint e false ≠ X.cappedEndpoint e true := by
  cases e with
  | inl e => exact fun h => X.endpoint_ne e (Sum.inl.inj h)
  | inr v => simp [cappedEndpoint]

def capBoundary (e : X.BoundaryEdge) (i : Fin 3) : Dart X.CappedEdge :=
    Fin.cases (.inl e.1,false) (fun j =>
    Fin.cases (.inr (X.boundaryEndpoint e true),false)
      (fun _ => (.inr (X.boundaryEndpoint e false),true)) j) i

def cappedBoundary : X.CappedFace → Fin 3 → Dart X.CappedEdge
  | .inl f,i => (.inl (X.boundary f i).1,(X.boundary f i).2)
  | .inr e,i => X.capBoundary e i

theorem capped_cyclic (f : X.CappedFace) (i : Fin 3) :
    X.cappedEndpoint (X.cappedBoundary f i).1 (!(X.cappedBoundary f i).2) =
      X.cappedEndpoint (X.cappedBoundary f (i+1)).1 (X.cappedBoundary f (i+1)).2 := by
  rcases f with f | e
  · exact congrArg Sum.inl (X.cyclic f i)
  · fin_cases i
    · rfl
    · exact congrArg Sum.inr (X.component_edge e).symm
    · rfl

theorem capped_edge_inj (f : X.CappedFace) :
    Function.Injective (fun i => (X.cappedBoundary f i).1) := by
  rcases f with f | e
  · intro i j h
    exact X.edge_inj f (Sum.inl.inj h)
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; exact X.boundaryEndpoint_ne e (Sum.inr.inj h)) |
      (exfalso; exact X.boundaryEndpoint_ne e (Sum.inr.inj h.symm)) |
      cases h

theorem capped_corner_inj (f : X.CappedFace) :
    Function.Injective (fun i => X.cappedEndpoint (X.cappedBoundary f i).1
      (X.cappedBoundary f i).2) := by
  rcases f with f | e
  · intro i j h
    exact X.corner_inj f (Sum.inl.inj h)
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; exact X.endpoint_ne e.1 (Sum.inl.inj h)) |
      (exfalso; exact X.endpoint_ne e.1 (Sum.inl.inj h.symm)) |
      cases h

/-- Actual coning along all degree-one edges of the sheet. -/
def capped : TriComplex X.CappedVertex X.CappedEdge X.CappedFace where
  endpoint := X.cappedEndpoint
  endpoint_ne := X.cappedEndpoint_ne
  boundary := X.cappedBoundary
  cyclic := X.capped_cyclic
  edge_inj := X.capped_edge_inj
  corner_inj := X.capped_corner_inj

theorem capped_orig_incident (e : E) (f : F) :
    X.capped.incident (.inl e) (.inl f) ↔ X.incident e f := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,Sum.inl.inj hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg Sum.inl hi⟩

theorem capped_cap_incident (e : E) (f : X.BoundaryEdge) :
    X.capped.incident (.inl e) (.inr f) ↔ f.1 = e := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Sum.inl.inj hi
    · cases hi
    · cases hi
  · intro h
    exact ⟨0,congrArg Sum.inl h⟩

theorem capped_radial_orig (v : X.BoundaryVertex) (f : F) :
    ¬ X.capped.incident (.inr v) (.inl f) := by
  rintro ⟨i,hi⟩
  cases hi

theorem capped_radial_cap (v : X.BoundaryVertex) (e : X.BoundaryEdge) :
    X.capped.incident (.inr v) (.inr e) ↔ ∃ b, X.endpoint e.1 b = v.1 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · cases hi
    · exact ⟨true,congrArg Subtype.val (Sum.inr.inj hi)⟩
    · exact ⟨false,congrArg Subtype.val (Sum.inr.inj hi)⟩
  · rintro ⟨b,hb⟩
    cases b
    · exact ⟨2,congrArg Sum.inr (Subtype.ext hb)⟩
    · exact ⟨1,congrArg Sum.inr (Subtype.ext hb)⟩

theorem capped_dualConnected (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hd : X.DualConnected) : X.capped.DualConnected := by
  obtain ⟨⟨f₀⟩,hconn⟩ := hd
  have h (f g : F) : Relation.EqvGen X.capped.FaceAdj (.inl f) (.inl g) := by
    have hfg := hconn f g
    induction hfg with
    | rel a b hab =>
      obtain ⟨e,h₁,h₂⟩ := hab
      exact .rel _ _ ⟨.inl e,(X.capped_orig_incident e a).mpr h₁,
        (X.capped_orig_incident e b).mpr h₂⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have hr (f : X.CappedFace) : Relation.EqvGen X.capped.FaceAdj (.inl f₀) f := by
    cases f with
    | inl f => exact h f₀ f
    | inr e =>
      obtain ⟨f,i,hi⟩ := he e.1
      exact .trans _ _ _ (h f₀ f) (.rel _ _ ⟨.inl e.1,
        (X.capped_orig_incident e.1 f).mpr ⟨i,hi⟩,
        (X.capped_cap_incident e.1 e).mpr rfl⟩)
  exact ⟨⟨.inl f₀⟩,fun f g => .trans _ _ _ (.symm _ _ (hr f)) (hr g)⟩

theorem capped_walk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.capped.Walk (.inl a) (.inl b) (w.map (fun d => (Sum.inl d.1,d.2))) := by
  induction h with
  | nil => exact .nil _
  | cons d h ih => exact .cons (Sum.inl d.1,d.2) ih

theorem capped_graphConnected (hc : X.GraphConnected) : X.capped.GraphConnected := by
  intro a b
  have h (a b : V) : ∃ w, X.capped.Walk (.inl a) (.inl b) w := by
    obtain ⟨w,hw⟩ := hc a b
    exact ⟨_,X.capped_walk hw⟩
  have h' (c : X.BoundaryComponent) : ∃ v : X.BoundaryVertex, X.component v = c :=
    Quotient.exists_rep c
  cases a with
  | inl a =>
    cases b with
    | inl b => exact h a b
    | inr b =>
      obtain ⟨v,rfl⟩ := h' b
      obtain ⟨w,hw⟩ := h a v.1
      exact ⟨_,hw.append (Walk.single (X:=X.capped) (.inr v,false))⟩
  | inr a =>
    obtain ⟨v,rfl⟩ := h' a
    cases b with
    | inl b =>
      obtain ⟨w,hw⟩ := h v.1 b
      exact ⟨_,(Walk.single (X:=X.capped) (.inr v,true)).append hw⟩
    | inr b =>
      obtain ⟨u,rfl⟩ := h' b
      obtain ⟨w,hw⟩ := h v.1 u.1
      exact ⟨_,((Walk.single (X:=X.capped) (.inr v,true)).append hw).append
        (Walk.single (X:=X.capped) (.inr u,false))⟩

section Counts
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable [Fintype V] [Fintype E]

noncomputable local instance : Fintype X.BoundaryVertex := Fintype.ofFinite _
noncomputable local instance : Fintype X.BoundaryEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.BoundaryComponent := Fintype.ofFinite _

/-- A capped original edge acquires exactly one triangle if it was free. -/
theorem capped_orig_degree (e : E) :
    X.capped.degree (.inl e) = X.degree e + if X.degree e = 1 then 1 else 0 := by
  classical
  let P := {f : F // X.incident e f}
  let Q := {f : X.BoundaryEdge // f.1 = e}
  let R := {f : X.CappedFace // X.capped.incident (.inl e) f}
  let φ : R ≃ P ⊕ Q := {
    toFun f := match f with
      | ⟨.inl g,h⟩ => .inl ⟨g,(X.capped_orig_incident e g).mp h⟩
      | ⟨.inr g,h⟩ => .inr ⟨g,(X.capped_cap_incident e g).mp h⟩
    invFun f := match f with
      | .inl g => ⟨.inl g.1,(X.capped_orig_incident e g.1).mpr g.2⟩
      | .inr g => ⟨.inr g.1,(X.capped_cap_incident e g.1).mpr g.2⟩
    left_inv := by rintro ⟨g,h⟩; cases g <;> rfl
    right_inv := by intro g; cases g <;> rfl }
  have hR := Fintype.card_congr φ
  rw [Fintype.card_sum] at hR
  have hQ : Fintype.card Q = if X.degree e = 1 then 1 else 0 := by
    by_cases h : X.degree e = 1
    · let q : Q := ⟨⟨e,h⟩,rfl⟩
      have : Unique Q := ⟨⟨q⟩,fun z => Subtype.ext (Subtype.ext z.2)⟩
      rw [Fintype.card_unique,ite_eq_left h]
    · have : IsEmpty Q := ⟨fun z => h (z.2 ▸ z.1.2)⟩
      rw [Fintype.card_of_isEmpty,ite_eq_right h]
  rw [hQ] at hR
  simpa [R,P,Fintype.card_subtype,degree] using hR

/-- The number of triangles on a radial edge equals the number of actual
degree-one edges touching its original endpoint. -/
theorem capped_radial_degree (v : X.BoundaryVertex) [DecidablePred (fun e : E => X.degree e = 1 ∧ ∃ b, X.endpoint e b = v.1)] :
    X.capped.degree (.inr v) = (Finset.univ.filter (fun e : E => X.degree e = 1 ∧
      ∃ b, X.endpoint e b = v.1)).card := by
  classical
  let R := {f : X.CappedFace // X.capped.incident (.inr v) f}
  let P := {e : E // X.degree e = 1 ∧ ∃ b, X.endpoint e b = v.1}
  let φ : R ≃ P := {
    toFun f := match f with
      | ⟨.inl g,h⟩ => False.elim (X.capped_radial_orig v g h)
      | ⟨.inr g,h⟩ => ⟨g.1,g.2,(X.capped_radial_cap v g).mp h⟩
    invFun e := ⟨.inr ⟨e.1,e.2.1⟩,(X.capped_radial_cap v ⟨e.1,e.2.1⟩).mpr e.2.2⟩
    left_inv := by
      rintro ⟨f,h⟩
      cases f with
      | inl f => exact False.elim (X.capped_radial_orig v f h)
      | inr e => rfl
    right_inv := by intro e; rfl }
  simpa [P,R,Fintype.card_subtype,degree] using Fintype.card_congr φ

/-- Capping a weak degree-one/two sheet with connected links closes every
edge with genuine degree two. -/
theorem capped_degree_two
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v))) :
    ∀ e : X.CappedEdge, X.capped.degree e = 2 := by
  classical
  intro e
  cases e with
  | inl e =>
    rw [X.capped_orig_degree e]
    rcases hd e with h | h <;> simp [h]
  | inr v =>
    rw [X.capped_radial_degree v]
    have h := X.boundary_degree he hv hd v.1 (hc v.1)
    rcases h with h | h
    · obtain ⟨e,b,hb⟩ := v.2
      have hm : e.1 ∈ Finset.univ.filter (fun e : E => X.degree e = 1 ∧
          ∃ b, X.endpoint e b = v.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2,b,hb⟩
      have hp := Finset.card_pos.mpr ⟨_,hm⟩
      omega
    · exact h
/-- Exact cardinality equality of boundary edge and boundary vertex sets.
This does not assume that the boundary graph is simple. -/
theorem boundary_card_eq
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v))) :
    Fintype.card X.BoundaryEdge = Fintype.card X.BoundaryVertex := by
  classical
  let P (v : X.BoundaryVertex) := {e : X.BoundaryEdge // ∃ b, X.endpoint e.1 b = v.1}
  have hP (v : X.BoundaryVertex) : Fintype.card (P v) = 2 := by
    let Q := {e : E // X.degree e = 1 ∧ ∃ b, X.endpoint e b = v.1}
    let φ : P v ≃ Q := {
      toFun := fun e => ⟨e.1.1,e.1.2,e.2⟩
      invFun := fun e => ⟨⟨e.1,e.2.1⟩,e.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr φ]
    have H := X.capped_degree_two he hv hd hc (.inr v)
    rw [X.capped_radial_degree v] at H
    simpa [Q,Fintype.card_subtype] using H
  let φ : (X.BoundaryEdge × Bool) ≃ (Σ v : X.BoundaryVertex, P v) := {
    toFun := fun q => ⟨X.boundaryEndpoint q.1 q.2,⟨q.1,q.2,rfl⟩⟩
    invFun := fun q => ⟨q.2.1,Classical.choose q.2.2⟩
    left_inv := by
      intro q
      apply Prod.ext
      · rfl
      · exact X.endpoint_injective q.1.1 (Classical.choose_spec
          (show ∃ b, X.endpoint q.1.1 b = X.endpoint q.1.1 q.2 from ⟨q.2,rfl⟩))
    right_inv := by
      intro q
      have h : X.boundaryEndpoint q.2.1 (Classical.choose q.2.2) = q.1 :=
        Subtype.ext (Classical.choose_spec q.2.2)
      apply Sigma.ext h
      apply (Subtype.heq_iff_coe_eq (fun x => by
        change (∃ b, X.endpoint x.1 b = (X.boundaryEndpoint q.2.1 (Classical.choose q.2.2)).1) ↔ _
        rw [h])).mpr
      rfl }
  have h := Fintype.card_congr φ
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,hP,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h

/-- Adding one cap per connected boundary component increases Euler
characteristic by exactly the number of components. -/
theorem capped_euler
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v))) :
    X.capped.chi = X.chi + (Fintype.card X.BoundaryComponent : ℤ) := by
  have h := X.boundary_card_eq he hv hd hc
  simp only [chi,Fintype.card_sum,Nat.cast_add]
  exact by omega
/-- A genus-zero normalized weak sheet, after actual boundary capping and
deletion of any one actual triangle, has trivial based word group. -/
theorem capped_puncture_trivial
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (hg : X.GraphConnected) (hdual : X.DualConnected)
    (hχ : X.chi + (Fintype.card X.BoundaryComponent : ℤ) = 2)
    (f : X.CappedFace) (a : X.CappedVertex) :
    Subsingleton ((X.capped.restrictFaces {g | g ≠ f}).EdgeLoopClass a) := by
  classical
  apply X.capped.punctured_sphere_trivial (X.capped_graphConnected hg)
    (X.capped_dualConnected he hdual) (fun e => le_of_eq (X.capped_degree_two he hv hd hc e))
  rw [X.capped_euler he hv hd hc,hχ]

end Counts

end TriComplex
end RandomThresholds
