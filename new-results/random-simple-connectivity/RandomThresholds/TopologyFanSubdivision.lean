import RandomThresholds.TopologySeamCoherence

/-! Selective genuine midpoint subdivision and private-face-center fan
triangulation of triangular multigraphs. All unaffected original
triangles remain unchanged. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable (Q : Set E) (R : Set F)
open Classical

abbrev MidEdge := {e : E // e ∈ Q}
abbrev OldEdge := {e : E // e ∉ Q}

/-- Affected faces are exactly those inciding to a midpoint edge, plus
any explicitly requested private-center repair faces. -/
def AffectedFace := {f : F // f ∈ R ∨ ∃ i, (X.boundary f i).1 ∈ Q}
def UnaffectedFace := {f : F // ¬ (f ∈ R ∨ ∃ i, (X.boundary f i).1 ∈ Q)}

abbrev FanVertex := V ⊕ (MidEdge Q ⊕ X.AffectedFace Q R)

/-- Polygon boundary roles in an affected actual triangular face:
its three original corners and any selected side midpoints. -/
abbrev FanRole (f : X.AffectedFace Q R) :=
  Fin 3 ⊕ {i : Fin 3 // (X.boundary f.1 i).1 ∈ Q}

def roleIndex (f : X.AffectedFace Q R) : X.FanRole Q R f → Fin 3
  | .inl i => i
  | .inr i => i.1

def fanRoleVertex (f : X.AffectedFace Q R) : X.FanRole Q R f → X.FanVertex Q R
  | .inl i => .inl (X.start (X.boundary f.1 i))
  | .inr i => .inr (.inl ⟨(X.boundary f.1 i.1).1,i.2⟩)

noncomputable def fanNext (f : X.AffectedFace Q R) : X.FanRole Q R f → X.FanRole Q R f
  | .inl i =>
    if h : (X.boundary f.1 i).1 ∈ Q then .inr ⟨i,h⟩ else .inl (i+1)
  | .inr i => .inl (i.1+1)

theorem fanRoleVertex_injective (f : X.AffectedFace Q R) :
    Function.Injective (X.fanRoleVertex Q R f) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (X.corner_inj f.1 (Sum.inl.inj h))
    | inr j => cases h
  | inr i =>
    cases b with
    | inl j => cases h
    | inr j =>
      exact congrArg Sum.inr (Subtype.ext (X.edge_inj f.1
        (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h)))))

theorem fanNext_ne (f : X.AffectedFace Q R) (a : X.FanRole Q R f) :
    X.fanNext Q R f a ≠ a := by
  cases a with
  | inl i =>
    by_cases h : (X.boundary f.1 i).1 ∈ Q
    · simp [fanNext,h]
    · have hn : i+1 ≠ i := by fin_cases i <;> decide
      simp [fanNext,h,hn]
  | inr i => simp [fanNext]

/-- Every polygon role has exactly one predecessor. -/
noncomputable def fanPrev (f : X.AffectedFace Q R) : X.FanRole Q R f → X.FanRole Q R f
  | .inl i =>
    if h : (X.boundary f.1 (i+2)).1 ∈ Q then .inr ⟨i+2,h⟩ else .inl (i+2)
  | .inr i => .inl i.1

theorem fanNext_prev (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanNext Q R f (X.fanPrev Q R f r) = r := by
  cases r with
  | inl i =>
    have he : i+2+1 = i := by fin_cases i <;> decide
    by_cases h : (X.boundary f.1 (i+2)).1 ∈ Q
    · simp [fanPrev,h,fanNext,he]
    · simp [fanPrev,h,fanNext,he]
  | inr i => simp [fanPrev,fanNext,i.2]

theorem fanPrev_next (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanPrev Q R f (X.fanNext Q R f r) = r := by
  cases r with
  | inl i =>
    have he : i+1+2 = i := by fin_cases i <;> decide
    by_cases h : (X.boundary f.1 i).1 ∈ Q
    · simp [fanNext,h,fanPrev]
    · simp [fanNext,h,fanPrev,he]
  | inr i =>
    have he : ∀ j : Fin 3, j+1+2 = j := by decide
    simp [fanNext,fanPrev,he,i.2]

abbrev FanEdge := OldEdge Q ⊕ ((MidEdge Q × Bool) ⊕ (Σ f : X.AffectedFace Q R, X.FanRole Q R f))
abbrev FanFace := X.UnaffectedFace Q R ⊕ (Σ f : X.AffectedFace Q R, X.FanRole Q R f)

def fanEndpoint : X.FanEdge Q R → Bool → X.FanVertex Q R
  | .inl e,b => .inl (X.endpoint e.1 b)
  | .inr (.inl (e,s)),false => .inl (X.endpoint e.1 s)
  | .inr (.inl (e,_)),true => .inr (.inl e)
  | .inr (.inr ⟨f,_⟩),false => .inr (.inr f)
  | .inr (.inr ⟨f,r⟩),true => X.fanRoleVertex Q R f r

theorem fanEndpoint_ne (e : X.FanEdge Q R) :
    X.fanEndpoint Q R e false ≠ X.fanEndpoint Q R e true := by
  rcases e with e | (⟨e,s⟩ | ⟨f,r⟩)
  · exact fun h => X.endpoint_ne _ (Sum.inl.inj h)
  · intro h; cases h
  · cases r <;> intro h <;> cases h

/-- Oriented actual segment starting at a polygon boundary role. -/
noncomputable def fanSegment (f : X.AffectedFace Q R) : X.FanRole Q R f → Dart (X.FanEdge Q R)
  | .inl i =>
    if h : (X.boundary f.1 i).1 ∈ Q then
      (.inr (.inl (⟨(X.boundary f.1 i).1,h⟩,(X.boundary f.1 i).2)),false)
    else (.inl ⟨(X.boundary f.1 i).1,h⟩,(X.boundary f.1 i).2)
  | .inr i =>
    (.inr (.inl (⟨(X.boundary f.1 i.1).1,i.2⟩,!(X.boundary f.1 i.1).2)),true)

theorem fanSegment_start (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanEndpoint Q R (X.fanSegment Q R f r).1 (X.fanSegment Q R f r).2 =
      X.fanRoleVertex Q R f r := by
  cases r with
  | inl i =>
    by_cases h : (X.boundary f.1 i).1 ∈ Q <;> simp [fanSegment,h,fanEndpoint,fanRoleVertex,start]
  | inr i => rfl

theorem fanSegment_finish (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanEndpoint Q R (X.fanSegment Q R f r).1 (!(X.fanSegment Q R f r).2) =
      X.fanRoleVertex Q R f (X.fanNext Q R f r) := by
  cases r with
  | inl i =>
    by_cases h : (X.boundary f.1 i).1 ∈ Q
    · simp [fanSegment,fanNext,h,fanEndpoint,fanRoleVertex]
    · simp only [fanSegment,fanNext,dite_eq_right h,fanEndpoint,fanRoleVertex]
      exact congrArg Sum.inl (X.cyclic f.1 i)
  | inr i =>
    exact congrArg Sum.inl (X.cyclic f.1 i.1)

def oldFaceBoundary (f : X.UnaffectedFace Q R) (i : Fin 3) : Dart (X.FanEdge Q R) :=
  (.inl ⟨(X.boundary f.1 i).1,fun h => f.2 (Or.inr ⟨i,h⟩)⟩,(X.boundary f.1 i).2)

/-- Fan triangle is the actual oriented polygon segment, radial edge
from its endpoint to the private center, then radial edge from that
center to its start. -/
noncomputable def fanFaceBoundary : X.FanFace Q R → Fin 3 → Dart (X.FanEdge Q R)
  | .inl f,i => X.oldFaceBoundary Q R f i
  | .inr ⟨f,r⟩,i =>
    if i = 0 then X.fanSegment Q R f r
    else if i = 1 then (.inr (.inr ⟨f,X.fanNext Q R f r⟩),true)
    else (.inr (.inr ⟨f,r⟩),false)

theorem fanFace_cyclic (f : X.FanFace Q R) (i : Fin 3) :
    X.fanEndpoint Q R (X.fanFaceBoundary Q R f i).1 (!(X.fanFaceBoundary Q R f i).2) =
      X.fanEndpoint Q R (X.fanFaceBoundary Q R f (i+1)).1 (X.fanFaceBoundary Q R f (i+1)).2 := by
  rcases f with f|⟨f,r⟩
  · exact congrArg Sum.inl (X.cyclic f.1 i)
  · fin_cases i
    · exact X.fanSegment_finish Q R f r
    · rfl
    · exact (X.fanSegment_start Q R f r).symm

theorem fanSegment_not_radial (f : X.AffectedFace Q R) (r : X.FanRole Q R f)
    (g : X.AffectedFace Q R) (s : X.FanRole Q R g) :
    (X.fanSegment Q R f r).1 ≠ .inr (.inr ⟨g,s⟩) := by
  cases r with
  | inl i =>
    by_cases h : (X.boundary f.1 i).1 ∈ Q <;> simp [fanSegment,h]
  | inr i => simp [fanSegment]

theorem fanFace_edge_inj (f : X.FanFace Q R) :
    Function.Injective (fun i => (X.fanFaceBoundary Q R f i).1) := by
  rcases f with f|⟨f,r⟩
  · intro i j H
    exact X.edge_inj f.1 (congrArg Subtype.val (Sum.inl.inj H))
  · have h01 : (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 0).1 ≠
        (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 1).1 :=
      X.fanSegment_not_radial Q R f r f (X.fanNext Q R f r)
    have h02 : (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 0).1 ≠
        (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 2).1 :=
      X.fanSegment_not_radial Q R f r f r
    have h12 : (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 1).1 ≠
        (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) 2).1 := by
      intro H
      change (Sum.inr (Sum.inr ⟨f,X.fanNext Q R f r⟩) : X.FanEdge Q R) = Sum.inr (Sum.inr ⟨f,r⟩) at H
      exact X.fanNext_ne Q R f r (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj H))).2)
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (h01 H).elim
    · exact (h02 H).elim
    · exact (h01 H.symm).elim
    · exact (h12 H).elim
    · exact (h02 H.symm).elim
    · exact (h12 H.symm).elim

theorem fanRole_not_center (f : X.AffectedFace Q R) (r : X.FanRole Q R f) :
    X.fanRoleVertex Q R f r ≠ .inr (.inr f) := by
  cases r <;> simp [fanRoleVertex]

theorem fanFace_corner_inj (f : X.FanFace Q R) :
    Function.Injective (fun i => X.fanEndpoint Q R (X.fanFaceBoundary Q R f i).1 (X.fanFaceBoundary Q R f i).2) := by
  rcases f with f|⟨f,r⟩
  · intro i j H
    exact X.corner_inj f.1 (Sum.inl.inj H)
  · let c (i : Fin 3) := X.fanEndpoint Q R (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) i).1
        (X.fanFaceBoundary Q R (.inr ⟨f,r⟩) i).2
    have h0 : c 0 = X.fanRoleVertex Q R f r := X.fanSegment_start Q R f r
    have h1 : c 1 = X.fanRoleVertex Q R f (X.fanNext Q R f r) := rfl
    have h2 : c 2 = .inr (.inr f) := rfl
    have h01 : c 0 ≠ c 1 := by
      rw [h0,h1]
      exact fun H => X.fanNext_ne Q R f r ((X.fanRoleVertex_injective Q R f H).symm)
    have h02 : c 0 ≠ c 2 := by rw [h0,h2]; exact X.fanRole_not_center Q R f r
    have h12 : c 1 ≠ c 2 := by rw [h1,h2]; exact X.fanRole_not_center Q R f _
    change Function.Injective c
    intro i j H
    fin_cases i <;> fin_cases j <;> try rfl
    · exact (h01 H).elim
    · exact (h02 H).elim
    · exact (h01 H.symm).elim
    · exact (h12 H).elim
    · exact (h02 H.symm).elim
    · exact (h12 H.symm).elim

/-- Literal regular triangular-cell fan subdivision. -/
noncomputable def fanSubdivision : TriComplex (X.FanVertex Q R) (X.FanEdge Q R) (X.FanFace Q R) where
  endpoint := X.fanEndpoint Q R
  endpoint_ne := X.fanEndpoint_ne Q R
  boundary := X.fanFaceBoundary Q R
  cyclic := X.fanFace_cyclic Q R
  edge_inj := X.fanFace_edge_inj Q R
  corner_inj := X.fanFace_corner_inj Q R

end TriComplex
end RandomThresholds
