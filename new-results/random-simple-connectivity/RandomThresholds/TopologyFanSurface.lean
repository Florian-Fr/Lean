import RandomThresholds.TopologyFanLinks

/-! The genuine fan triangulation preserves face-dual connectivity and
normalized surface structure, not just Euler counts. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (Q : Set E) (R : Set F)
variable [Fintype F] [DecidableEq F]
open Classical
noncomputable local instance : Fintype (X.AffectedFace Q R) :=
  Fintype.ofInjective (fun f : X.AffectedFace Q R => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace Q R) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace Q R => f.1) Subtype.val_injective
noncomputable local instance (f : X.AffectedFace Q R) : Fintype (X.FanRole Q R f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.FanFace Q R) := Fintype.ofFinite _

/-- Adjacent actual fan triangles share the private radial at their
common polygon role. -/
theorem fanFace_adj_next (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).FaceAdj (.inr ⟨f,r⟩) (.inr ⟨f,X.fanNext Q R f r⟩) :=
  ⟨.inr (.inr ⟨f,X.fanNext Q R f r⟩),⟨1,rfl⟩,⟨2,rfl⟩⟩

theorem fanFace_corner_next (f : X.AffectedFace Q R) (i : Fin 3) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj (.inr ⟨f,.inl i⟩) (.inr ⟨f,.inl (i+1)⟩) := by
  by_cases h : (X.boundary f.1 i).1 ∈ Q
  · have H := X.fanFace_adj_next Q R f (.inl i)
    simp only [fanNext,dite_eq_left h] at H
    exact .trans _ _ _ (.rel _ _ H) (.rel _ _ (X.fanFace_adj_next Q R f (.inr ⟨i,h⟩)))
  · have H := X.fanFace_adj_next Q R f (.inl i)
    simp only [fanNext,dite_eq_right h] at H
    exact .rel _ _ H

theorem fanFace_corner_connected (f : X.AffectedFace Q R) (i : Fin 3) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj (.inr ⟨f,.inl 0⟩) (.inr ⟨f,.inl i⟩) := by
  fin_cases i
  · exact .refl _
  · exact X.fanFace_corner_next Q R f 0
  · exact .trans _ _ _ (X.fanFace_corner_next Q R f 0) (X.fanFace_corner_next Q R f 1)

theorem fanFace_role_connected (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj (.inr ⟨f,.inl 0⟩) (.inr ⟨f,r⟩) := by
  cases r with
  | inl i => exact X.fanFace_corner_connected Q R f i
  | inr i =>
    have H := X.fanFace_adj_next Q R f (.inl i.1)
    simp only [fanNext,dite_eq_left i.2] at H
    exact .trans _ _ _ (X.fanFace_corner_connected Q R f i.1) (.rel _ _ H)

/-- Any two actual child triangles of one original face are connected
inside that face's subdivision. -/
theorem fanFace_fiber_connected (a b : X.FanFace Q R)
    (h : X.fanFaceOriginal Q R a = X.fanFaceOriginal Q R b) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj a b := by
  rcases a with a|⟨a,r⟩ <;> rcases b with b|⟨b,s⟩
  · have H : a = b := Subtype.ext h
    subst b
    exact .refl _
  · change a.1 = b.1 at h
    exact (a.2 (h.symm ▸ b.2)).elim
  · change a.1 = b.1 at h
    exact (b.2 (h ▸ a.2)).elim
  · have H : a = b := Subtype.ext h
    subst b
    exact .trans _ _ _ (.symm _ _ (X.fanFace_role_connected Q R a r)) (X.fanFace_role_connected Q R a s)

noncomputable def fanFaceRepresentative (f : F) : X.FanFace Q R :=
  if h : f ∈ R ∨ ∃ i, (X.boundary f i).1 ∈ Q then .inr ⟨⟨f,h⟩,.inl 0⟩ else .inl ⟨f,h⟩

theorem fanFaceRepresentative_original (f : F) :
    X.fanFaceOriginal Q R (X.fanFaceRepresentative Q R f) = f := by
  unfold fanFaceRepresentative
  split <;> rfl

/-- Every original face adjacency lifts through an actual retained edge
or one original selected half-edge, using exact incidence transfer. -/
theorem fanFace_original_adj (f g : F) (h : X.FaceAdj f g) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj (X.fanFaceRepresentative Q R f)
      (X.fanFaceRepresentative Q R g) := by
  obtain ⟨e,hf,hg⟩ := h
  let d : X.FanEdge Q R := if he : e ∈ Q then .inr (.inl (⟨e,he⟩,false)) else .inl ⟨e,he⟩
  have hd : X.fanEdgeOriginal Q R d = some e := by dsimp only [d]; split <;> rfl
  obtain ⟨f',hf',hf_inc⟩ := X.fan_boundary_incident_exists Q R d e hd f hf
  obtain ⟨g',hg',hg_inc⟩ := X.fan_boundary_incident_exists Q R d e hd g hg
  exact .trans _ _ _ (X.fanFace_fiber_connected Q R _ _ ((X.fanFaceRepresentative_original Q R f).trans hf'.symm))
    (.trans _ _ _ (.rel _ _ ⟨d,hf_inc,hg_inc⟩)
      (X.fanFace_fiber_connected Q R _ _ (hg'.trans (X.fanFaceRepresentative_original Q R g).symm)))

theorem fanFace_original_eqv {f g : F} (h : Relation.EqvGen X.FaceAdj f g) :
    Relation.EqvGen (X.fanSubdivision Q R).FaceAdj (X.fanFaceRepresentative Q R f)
      (X.fanFaceRepresentative Q R g) := by
  induction h with
  | rel f g h => exact X.fanFace_original_adj Q R f g h
  | refl f => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem fan_dual_connected (h : X.DualConnected) :
    (X.fanSubdivision Q R).DualConnected := by
  refine ⟨⟨X.fanFaceRepresentative Q R (Classical.choice h.1)⟩,?_⟩
  intro a b
  let f := X.fanFaceOriginal Q R a
  let g := X.fanFaceOriginal Q R b
  exact .trans _ _ _ (X.fanFace_fiber_connected Q R _ _ (X.fanFaceRepresentative_original Q R f).symm)
    (.trans _ _ _ (X.fanFace_original_eqv Q R (h.2 f g))
      (X.fanFace_fiber_connected Q R _ _ (X.fanFaceRepresentative_original Q R g)))

/-- Every actual fan vertex is incident to an edge, provided the old
vertices were. -/
theorem fan_every_vertex (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (v : X.FanVertex Q R) : ∃ e b, (X.fanSubdivision Q R).endpoint e b = v := by
  rcases v with v|(e|f)
  · obtain ⟨e,b,h⟩ := hv v
    let d := X.fanOldGerm Q R (e,b)
    refine ⟨d.1,d.2,?_⟩
    exact (X.fanOldGerm_start Q R (e,b)).trans (congrArg Sum.inl h)
  · exact ⟨.inr (.inl (e,false)),true,rfl⟩
  · exact ⟨.inr (.inr ⟨f,.inl 0⟩),false,rfl⟩

theorem fan_every_edge (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e) :
    ∀ e : X.FanEdge Q R, ∃ f i, ((X.fanSubdivision Q R).boundary f i).1 = e := by
  intro d
  rcases d with e|(⟨e,b⟩|⟨f,r⟩)
  · obtain ⟨f,i,hi⟩ := he e.1
    obtain ⟨g,hg,hi'⟩ := X.fan_boundary_incident_exists Q R (.inl e) e.1 rfl f ⟨i,hi⟩
    exact ⟨g,hi'⟩
  · obtain ⟨f,i,hi⟩ := he e.1
    obtain ⟨g,hg,hi'⟩ := X.fan_boundary_incident_exists Q R (.inr (.inl (e,b))) e.1 rfl f ⟨i,hi⟩
    exact ⟨g,hi'⟩
  · exact ⟨.inr ⟨f,r⟩,2,rfl⟩

theorem fan_graph_connected (h : X.DualConnected)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    (X.fanSubdivision Q R).GraphConnected :=
  (X.fanSubdivision Q R).graphConnected_of_dual (X.fan_every_edge Q R he)
    (X.fan_every_vertex Q R hv) (X.fan_dual_connected Q R h)

end TriComplex
end RandomThresholds
