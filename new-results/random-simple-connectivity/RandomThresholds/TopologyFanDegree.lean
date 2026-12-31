import RandomThresholds.TopologyFanSimple

/-! Actual incidence degrees of selective fan subdivisions. -/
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

def fanFaceOriginal : X.FanFace Q R → F
  | .inl f => f.1
  | .inr ⟨f,_⟩ => f.1

/-- Original label of a polygon boundary segment. Radials are private
new edges and do not project to an original edge. -/
def fanEdgeOriginal : X.FanEdge Q R → Option E
  | .inl e => some e.1
  | .inr (.inl (e,_)) => some e.1
  | .inr (.inr _) => none

theorem fanSegment_original (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanEdgeOriginal Q R (X.fanSegment Q R f r).1 =
      some (X.boundary f.1 (X.roleIndex Q R f r)).1 := by
  cases r with
  | inl i =>
    by_cases h : (X.boundary f.1 i).1 ∈ Q <;> simp [fanSegment,fanEdgeOriginal,roleIndex,h]
  | inr i => rfl

/-- An original-boundary edge can occur in a fan triangle only as the
unique segment (its other two edges are private radials). -/
theorem fan_boundary_incident_new (f : X.AffectedFace Q R) (r : X.FanRole Q R f)
    (e : X.FanEdge Q R) (he : (X.fanEdgeOriginal Q R e).isSome) :
    (X.fanSubdivision Q R).incident e (.inr ⟨f,r⟩) ↔ (X.fanSegment Q R f r).1 = e := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact hi
    · have H := congrArg (X.fanEdgeOriginal Q R) hi
      change none = X.fanEdgeOriginal Q R e at H
      rw [← H] at he
      contradiction
    · have H := congrArg (X.fanEdgeOriginal Q R) hi
      change none = X.fanEdgeOriginal Q R e at H
      rw [← H] at he
      contradiction
  · intro H
    exact ⟨0,H⟩

theorem fan_boundary_original_incident (e : X.FanEdge Q R) (d : E)
    (he : X.fanEdgeOriginal Q R e = some d) (f : X.FanFace Q R)
    (hf : (X.fanSubdivision Q R).incident e f) : X.incident d (X.fanFaceOriginal Q R f) := by
  cases f with
  | inl f =>
    obtain ⟨i,hi⟩ := hf
    have H := congrArg (X.fanEdgeOriginal Q R) hi
    change some (X.boundary f.1 i).1 = X.fanEdgeOriginal Q R e at H
    rw [he] at H
    exact ⟨i,Option.some.inj H⟩
  | inr f =>
    rcases f with ⟨f,r⟩
    have hs : (X.fanEdgeOriginal Q R e).isSome := by rw [he]; rfl
    have H := (X.fan_boundary_incident_new Q R f r e hs).mp hf
    have HH := congrArg (X.fanEdgeOriginal Q R) H
    rw [X.fanSegment_original Q R,he] at HH
    exact ⟨X.roleIndex Q R f r,Option.some.inj HH⟩

/-- Each original face incident to a retained edge or to a selected
half-edge has an actual unique incident triangle in the fan model. -/
theorem fan_boundary_incident_exists (e : X.FanEdge Q R) (d : E)
    (he : X.fanEdgeOriginal Q R e = some d) (f : F) (hf : X.incident d f) :
    ∃ g : X.FanFace Q R, X.fanFaceOriginal Q R g = f ∧ (X.fanSubdivision Q R).incident e g := by
  classical
  obtain ⟨i,hi⟩ := hf
  by_cases h : f ∈ R ∨ ∃ j, (X.boundary f j).1 ∈ Q
  · let g : X.AffectedFace Q R := ⟨f,h⟩
    have hs : (X.fanEdgeOriginal Q R e).isSome := by rw [he]; rfl
    rcases e with e | (⟨e,s⟩ | ⟨ϕ,r⟩)
    · have he' : e.1 = (X.boundary f i).1 := (Option.some.inj he).trans hi.symm
      refine ⟨.inr ⟨g,.inl i⟩,rfl,(X.fan_boundary_incident_new Q R g (.inl i) _ hs).mpr ?_⟩
      have hQ : (X.boundary f i).1 ∉ Q := he' ▸ e.2
      have H : (⟨(X.boundary f i).1,hQ⟩ : OldEdge Q) = e := Subtype.ext he'.symm
      simp [fanSegment,g,hQ,H]
    · have he' : e.1 = (X.boundary f i).1 := (Option.some.inj he).trans hi.symm
      have hQ : (X.boundary f i).1 ∈ Q := he' ▸ e.2
      by_cases hdir : s = (X.boundary f i).2
      · refine ⟨.inr ⟨g,.inl i⟩,rfl,(X.fan_boundary_incident_new Q R g (.inl i) _ hs).mpr ?_⟩
        have H : (⟨(X.boundary f i).1,hQ⟩ : MidEdge Q) = e := Subtype.ext he'.symm
        simp [fanSegment,g,hQ,H,hdir]
      · refine ⟨.inr ⟨g,.inr ⟨i,hQ⟩⟩,rfl,(X.fan_boundary_incident_new Q R g (.inr ⟨i,hQ⟩) _ hs).mpr ?_⟩
        change (Sum.inr (Sum.inl (⟨(X.boundary f i).1,hQ⟩,!(X.boundary f i).2)) : X.FanEdge Q R) = _
        have Hdir : (!(X.boundary f i).2) = s := by
          cases s <;> cases H : (X.boundary f i).2 <;> simp_all
        exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Subtype.ext he'.symm) Hdir))
    · cases he
  · let g : X.UnaffectedFace Q R := ⟨f,h⟩
    rcases e with e | (⟨e,s⟩ | ⟨ϕ,r⟩)
    · refine ⟨.inl g,rfl,⟨i,?_⟩⟩
      exact congrArg Sum.inl (Subtype.ext (hi.trans (Option.some.inj he).symm))
    · have he' : e.1 = (X.boundary f i).1 := (Option.some.inj he).trans hi.symm
      exact (h (Or.inr ⟨i,he' ▸ e.2⟩)).elim
    · cases he

theorem fan_boundary_incident_unique (e : X.FanEdge Q R) (d : E)
    (he : X.fanEdgeOriginal Q R e = some d) (f g : X.FanFace Q R)
    (hfg : X.fanFaceOriginal Q R f = X.fanFaceOriginal Q R g)
    (hf : (X.fanSubdivision Q R).incident e f)
    (hg : (X.fanSubdivision Q R).incident e g) : f = g := by
  rcases f with f|⟨f,r⟩ <;> rcases g with g|⟨g,s⟩
  · exact congrArg Sum.inl (Subtype.ext hfg)
  · have H : f.1 = g.1 := hfg
    exact (f.2 (H.symm ▸ g.2)).elim
  · have H : f.1 = g.1 := hfg
    exact (g.2 (H ▸ f.2)).elim
  · have H : f = g := Subtype.ext hfg
    subst g
    have hs : (X.fanEdgeOriginal Q R e).isSome := by rw [he]; rfl
    have Hf := (X.fan_boundary_incident_new Q R f r e hs).mp hf
    have Hg := (X.fan_boundary_incident_new Q R f s e hs).mp hg
    have Hr := X.fanSegment_injective Q R f (Hf.trans Hg.symm)
    subst s
    rfl

/-- Every retained or midpoint half-edge has exactly its original
incidence degree, including free boundary edges. -/
theorem fan_boundary_degree (e : X.FanEdge Q R) (d : E) (he : X.fanEdgeOriginal Q R e = some d) :
    (X.fanSubdivision Q R).degree e = X.degree d := by
  classical
  let A := {f : X.FanFace Q R // (X.fanSubdivision Q R).incident e f}
  let B := {f : F // X.incident d f}
  let m (f : A) : B := ⟨X.fanFaceOriginal Q R f.1,X.fan_boundary_original_incident Q R e d he f.1 f.2⟩
  have hm : Function.Bijective m := by
    constructor
    · intro f g H
      exact Subtype.ext (X.fan_boundary_incident_unique Q R e d he f.1 g.1 (congrArg Subtype.val H) f.2 g.2)
    · intro f
      obtain ⟨g,hg,hi⟩ := X.fan_boundary_incident_exists Q R e d he f.1 f.2
      exact ⟨⟨g,hi⟩,Subtype.ext hg⟩
  let : Fintype A := Subtype.fintype _
  let : Fintype B := Subtype.fintype _
  have H := Fintype.card_congr (Equiv.ofBijective m hm)
  have HA : Fintype.card A = (X.fanSubdivision Q R).degree e := by
    unfold degree
    exact Fintype.card_of_subtype _ (fun f => by simp)
  have HB : Fintype.card B = X.degree d := by
    unfold degree
    exact Fintype.card_of_subtype _ (fun f => by simp)
  exact HA.symm.trans (H.trans HB)

/-- The private radial at a polygon role is in exactly the two fan
triangles starting at that role and its unique predecessor. -/
theorem fan_radial_incident (f : X.AffectedFace Q R) (r : X.FanRole Q R f) (g : X.FanFace Q R) :
    (X.fanSubdivision Q R).incident (.inr (.inr ⟨f,r⟩)) g ↔
      g = .inr ⟨f,r⟩ ∨ g = .inr ⟨f,X.fanPrev Q R f r⟩ := by
  rcases g with g|⟨g,s⟩
  · constructor
    · rintro ⟨i,hi⟩
      cases hi
    · rintro (h|h) <;> cases h
  · constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact (X.fanSegment_not_radial Q R g s f r hi).elim
      · change (Sum.inr (Sum.inr ⟨g,X.fanNext Q R g s⟩) : X.FanEdge Q R) = _ at hi
        have H := Sum.inr.inj (Sum.inr.inj hi)
        have hgf := (Sigma.mk.inj_iff.mp H).1
        subst g
        have hnext : X.fanNext Q R f s = r := eq_of_heq (Sigma.mk.inj_iff.mp H).2
        have hs : s = X.fanPrev Q R f r := by rw [← hnext,X.fanPrev_next]
        exact Or.inr (congrArg Sum.inr (congrArg (fun t => (⟨f,t⟩ : Σ f : X.AffectedFace Q R,X.FanRole Q R f)) hs))
      · exact Or.inl (congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hi)))
    · rintro (h|h)
      · rw [h]
        exact ⟨2,rfl⟩
      · rw [h]
        refine ⟨1,?_⟩
        change (Sum.inr (Sum.inr ⟨f,X.fanNext Q R f (X.fanPrev Q R f r)⟩) : X.FanEdge Q R) = _
        rw [X.fanNext_prev]

theorem fan_radial_degree (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    (X.fanSubdivision Q R).degree (.inr (.inr ⟨f,r⟩)) = 2 := by
  classical
  unfold degree
  simp only [X.fan_radial_incident Q R f r]
  have hne : (.inr ⟨f,r⟩ : X.FanFace Q R) ≠ .inr ⟨f,X.fanPrev Q R f r⟩ := by
    intro H
    have hr := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj H)).2
    have HH := congrArg (X.fanNext Q R f) hr
    rw [X.fanNext_prev] at HH
    exact X.fanNext_ne Q R f r HH
  have H : Finset.univ.filter (fun g : X.FanFace Q R => g = .inr ⟨f,r⟩ ∨ g = .inr ⟨f,X.fanPrev Q R f r⟩) =
    {.inr ⟨f,r⟩,.inr ⟨f,X.fanPrev Q R f r⟩} := by ext g; simp
  rw [H]
  simp [hne]

/-- Surface degree-one/two type is preserved, and all private radials
are interior degree-two edges. -/
theorem fan_preserves_surface_degrees (h : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2) :
    ∀ e : X.FanEdge Q R, (X.fanSubdivision Q R).degree e = 1 ∨ (X.fanSubdivision Q R).degree e = 2 := by
  intro e
  rcases e with e|(⟨e,b⟩|⟨f,r⟩)
  · rw [X.fan_boundary_degree Q R _ e.1 rfl]; exact h e.1
  · rw [X.fan_boundary_degree Q R _ e.1 rfl]; exact h e.1
  · exact Or.inr (X.fan_radial_degree Q R f r)

end TriComplex
end RandomThresholds
