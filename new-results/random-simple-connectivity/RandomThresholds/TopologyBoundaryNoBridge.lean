import RandomThresholds.TopologyIncidence

/-! On an actual degree-two boundary graph, removing any one boundary
edge does not disconnect its component. Parallel two-edge boundary
cycles are included. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]

def boundaryAdjAway (e₀ : X.BoundaryEdge) (v w : X.BoundaryVertex) : Prop :=
  ∃ e : X.BoundaryEdge, e ≠ e₀ ∧ v = X.boundaryEndpoint e false ∧ w = X.boundaryEndpoint e true

abbrev boundaryAway (e₀ : X.BoundaryEdge) := Relation.EqvGen (X.boundaryAdjAway e₀)

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

noncomputable local instance : Fintype X.BoundaryEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.BoundaryVertex := Fintype.ofFinite _

/-- Every actual boundary vertex has two incident boundary edges. -/
theorem boundary_incident_card_two
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (v : X.BoundaryVertex) [DecidablePred (fun e : X.BoundaryEdge => ∃ b, X.boundaryEndpoint e b = v)] :
    (Finset.univ.filter (fun e : X.BoundaryEdge => ∃ b, X.boundaryEndpoint e b = v)).card = 2 := by
  classical
  let P := {e : X.BoundaryEdge // ∃ b, X.boundaryEndpoint e b = v}
  let Q := {e : E // X.degree e = 1 ∧ ∃ b, X.endpoint e b = v.1}
  let φ : P ≃ Q := {
    toFun := fun e => ⟨e.1.1,e.1.2,by obtain ⟨b,h⟩ := e.2; exact ⟨b,congrArg Subtype.val h⟩⟩
    invFun := fun e => ⟨⟨e.1,e.2.1⟩,by obtain ⟨b,h⟩ := e.2.2; exact ⟨b,Subtype.ext h⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have H := X.capped_degree_two he hv hd hc (.inr v)
  rw [X.capped_radial_degree v] at H
  have hcard := Fintype.card_congr φ
  simp only [P,Q,Fintype.card_subtype] at hcard
  exact hcard.trans H

/-- The actual boundary cycle has no cut edge. Double-count endpoint
incidences in the component reached after deleting a proposed cut edge. -/
theorem boundary_edge_not_bridge
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (e₀ : X.BoundaryEdge) :
    X.boundaryAway e₀ (X.boundaryEndpoint e₀ false) (X.boundaryEndpoint e₀ true) := by
  classical
  by_contra hn
  let S : X.BoundaryVertex → Prop := X.boundaryAway e₀ (X.boundaryEndpoint e₀ false)
  have h0 : S (X.boundaryEndpoint e₀ false) := .refl _
  have h1 : ¬ S (X.boundaryEndpoint e₀ true) := hn
  have hsame (e : X.BoundaryEdge) (h : e ≠ e₀) :
      S (X.boundaryEndpoint e false) ↔ S (X.boundaryEndpoint e true) := by
    have H : X.boundaryAway e₀ (X.boundaryEndpoint e false) (X.boundaryEndpoint e true) :=
      .rel _ _ ⟨e,h,rfl,rfl⟩
    exact ⟨fun h => .trans _ _ _ h H,fun h => .trans _ _ _ h (.symm _ _ H)⟩
  let A (v : X.BoundaryVertex) (e : X.BoundaryEdge) : ZMod 2 :=
    if S v ∧ ∃ b, X.boundaryEndpoint e b = v then 1 else 0
  have hrow (v : X.BoundaryVertex) : (∑ e : X.BoundaryEdge, A v e) = 0 := by
    by_cases h : S v
    · simp only [A,h,true_and,← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul,X.boundary_incident_card_two he hv hd hc v]
      decide
    · simp [A,h]
  have hcol (e : X.BoundaryEdge) :
      (∑ v : X.BoundaryVertex, A v e) = if e = e₀ then 1 else 0 := by
    have hsplit (v : X.BoundaryVertex) :
      A v e = (if S v ∧ X.boundaryEndpoint e false = v then 1 else 0) +
        (if S v ∧ X.boundaryEndpoint e true = v then 1 else 0) := by
      by_cases h : S v
      · by_cases h₁ : X.boundaryEndpoint e false = v
        · have h₂ : X.boundaryEndpoint e true ≠ v := fun h₂ =>
            X.boundaryEndpoint_ne e (h₁.trans h₂.symm)
          simp [A,h,h₁,h₂]
        · by_cases h₂ : X.boundaryEndpoint e true = v
          · simp [A,h,h₁,h₂]
          · simp [A,h,h₁,h₂]
      · simp [A,h]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have H (b : Bool) :
      (∑ v : X.BoundaryVertex, if S v ∧ X.boundaryEndpoint e b = v then (1:ZMod 2) else 0) =
        if S (X.boundaryEndpoint e b) then 1 else 0 := by
      rw [Finset.sum_eq_single (X.boundaryEndpoint e b)]
      · simp
      · intro v _ hv; simp [eq_comm,hv]
      · simp
    rw [H false,H true]
    by_cases h : e = e₀
    · subst e; simp [h0,h1]
    · by_cases h' : S (X.boundaryEndpoint e false)
      · have h'' := (hsame e h).mp h'
        simp [h,h',h'']
        decide
      · have h'' : ¬ S (X.boundaryEndpoint e true) := fun H => h' ((hsame e h).mpr H)
        simp [h,h',h'']
  have H : (∑ v : X.BoundaryVertex, ∑ e : X.BoundaryEdge, A v e) = 0 := by simp [hrow]
  rw [Finset.sum_comm] at H
  simp_rw [hcol] at H
  rw [Finset.sum_ite_eq'] at H
  simp at H

/-- All boundary vertices in one original boundary component remain
connected by genuine sides other than the one deleted side. -/
theorem boundaryAway_of_component
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (e₀ : X.BoundaryEdge) (v w : X.BoundaryVertex)
    (h : X.component v = X.component w) : X.boundaryAway e₀ v w := by
  classical
  have H : Relation.EqvGen X.boundaryAdj v w := Quotient.exact h
  clear h
  induction H with
  | rel a b h =>
    obtain ⟨e,rfl,rfl⟩ := h
    by_cases h : e = e₀
    · subst e; exact X.boundary_edge_not_bridge he hv hd hc e₀
    · exact .rel _ _ ⟨e,h,rfl,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A concrete alternate degree-one walk avoiding the distinguished side. -/
theorem boundaryAway_walk
    (e₀ : X.BoundaryEdge) (v w : X.BoundaryVertex)
    (h : X.boundaryAway e₀ v w) :
    ∃ p : List (Dart E), X.Walk v.1 w.1 p ∧
      ∀ d ∈ p, X.degree d.1 = 1 ∧ d.1 ≠ e₀.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨e,h,rfl,rfl⟩ := h
    exact ⟨[(e.1,false)],Walk.single (X:=X) (e.1,false),
      fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨e.2,fun he => h (Subtype.ext he)⟩⟩
  | refl => exact ⟨[],.nil _,by simp⟩
  | symm a b h ih =>
    obtain ⟨p,hp,hi⟩ := ih
    refine ⟨reverseWord p,Walk.reverse _ hp,?_⟩
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact hi e (List.mem_reverse.mp he)
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p,hp,hi⟩ := ih₁
    obtain ⟨q,hq,hj⟩ := ih₂
    exact ⟨p++q,hp.append hq,fun d hd => (List.mem_append.mp hd).elim (hi d) (hj d)⟩

end TriComplex
end RandomThresholds
