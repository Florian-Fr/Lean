import RandomThresholds.TopologyHalfSlab

/-! Genuine fan triangulation of the half-integer BFS contour. Each
new triangle retains an old vertex; all of its old vertices lie in the
same slab. The only edges separating slabs are midpoint-center radials. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (r : V) (k : ℕ) (i : Fin k)

abbrev HalfFanV := X.FanVertex (X.halfSlabEdges r k i) ∅
abbrev HalfFanE := X.FanEdge (X.halfSlabEdges r k i) ∅
abbrev HalfFanF := X.FanFace (X.halfSlabEdges r k i) ∅
noncomputable abbrev halfFan := X.fanSubdivision (X.halfSlabEdges r k i) (∅ : Set F)

def halfFanOldVertex : X.HalfFanF r k i → V
  | .inl f => X.corner f.1 0
  | .inr ⟨f,.inl j⟩ => X.corner f.1 j
  | .inr ⟨f,.inr j⟩ => X.corner f.1 (j.1+1)

noncomputable def halfFanFaceSlab (f : X.HalfFanF r k i) : ℕ :=
  X.vertexSlab r k i (X.halfFanOldVertex r k i f)

theorem halfFanOldVertex_corner (f : X.HalfFanF r k i) :
    ∃ j, (X.halfFan r k i).corner f j = Sum.inl (X.halfFanOldVertex r k i f) := by
  rcases f with f|⟨f,p⟩
  · exact ⟨0,rfl⟩
  · rcases p with j|j
    · refine ⟨0,?_⟩
      exact X.fanSegment_start (X.halfSlabEdges r k i) ∅ f (.inl j)
    · exact ⟨1,rfl⟩

/-- Every actual old vertex on a fan triangle has the triangle's slab
label, with no ambiguity at crossing-edge midpoints. -/
theorem halfFanFaceSlab_old_corner (f : X.HalfFanF r k i) (j : Fin 3) (v : V)
    (hv : (X.halfFan r k i).corner f j = Sum.inl v) :
    X.halfFanFaceSlab r k i f = X.vertexSlab r k i v := by
  let Q := X.halfSlabEdges r k i
  rcases f with f|⟨f,p⟩
  · have hi (t : Fin 3) : X.vertexSlab r k i (X.corner f.1 t) =
        X.vertexSlab r k i (X.corner f.1 (t+1)) := by
      by_contra hn
      exact f.2 (Or.inr ⟨t,(X.corner_cross_iff r k i f.1 t).mpr hn⟩)
    have h0 := hi 0
    have h1 := hi 1
    change Sum.inl (X.corner f.1 j) = Sum.inl v at hv
    rw [← Sum.inl.inj hv]
    change X.vertexSlab r k i (X.corner f.1 0) = X.vertexSlab r k i (X.corner f.1 j)
    fin_cases j
    · rfl
    · exact h0
    · exact h0.trans h1
  · have h0 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 0 = X.fanRoleVertex Q ∅ f p :=
      X.fanSegment_start Q ∅ f p
    have h1 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 1 =
        X.fanRoleVertex Q ∅ f (X.fanNext Q ∅ f p) := rfl
    have h2 : (X.halfFan r k i).corner (.inr ⟨f,p⟩) 2 = Sum.inr (Sum.inr f) := rfl
    rcases p with p|p
    · fin_cases j
      · have hv := h0.symm.trans hv
        change Sum.inl (X.corner f.1 p) = Sum.inl v at hv
        rw [← Sum.inl.inj hv]; rfl
      · have hv := h1.symm.trans hv
        by_cases hq : (X.boundary f.1 p).1 ∈ Q
        · simp [fanNext,hq,fanRoleVertex] at hv
        · simp only [fanNext,dite_eq_right hq,fanRoleVertex] at hv
          have he : X.corner f.1 (p+1) = v := Sum.inl.inj hv
          rw [← he]
          change X.vertexSlab r k i (X.corner f.1 p) = X.vertexSlab r k i (X.corner f.1 (p+1))
          by_contra h
          exact hq ((X.corner_cross_iff r k i f.1 p).mpr h)
      · have hv := h2.symm.trans hv
        cases hv
    · fin_cases j
      · have hv := h0.symm.trans hv
        cases hv
      · have hv := h1.symm.trans hv
        change Sum.inl (X.corner f.1 (p.1+1)) = Sum.inl v at hv
        rw [← Sum.inl.inj hv]; rfl
      · have hv := h2.symm.trans hv
        cases hv

/-- Literal midpoint-center contour edge set (two per crossed face). -/
def halfContour : Set (X.HalfFanE r k i) :=
  {e | ∃ (f : X.AffectedFace (X.halfSlabEdges r k i) ∅)
      (p : {j : Fin 3 // (X.boundary f.1 j).1 ∈ X.halfSlabEdges r k i}),
    e = .inr (.inr ⟨f,.inr p⟩)}

theorem halfContour_radial_midpoint (f : X.AffectedFace (X.halfSlabEdges r k i) ∅)
    (p : {j : Fin 3 // (X.boundary f.1 j).1 ∈ X.halfSlabEdges r k i}) :
    (Sum.inr (Sum.inr ⟨f,.inr p⟩) : X.HalfFanE r k i) ∈ X.halfContour r k i :=
  ⟨f,p,rfl⟩

theorem halfFan_nonContour_has_old_endpoint (e : X.HalfFanE r k i)
    (he : e ∉ X.halfContour r k i) :
    ∃ b v, (X.halfFan r k i).endpoint e b = Sum.inl v := by
  rcases e with e | (⟨e,s⟩ | ⟨f,p⟩)
  · exact ⟨false,_,rfl⟩
  · exact ⟨false,_,rfl⟩
  · rcases p with p|p
    · exact ⟨true,_,rfl⟩
    · exact (he (X.halfContour_radial_midpoint r k i f p)).elim

/-- Both endpoints of an actual side of a triangle occur as actual
corners. -/
theorem endpoint_incident_is_corner {A B C : Type} (Y : TriComplex A B C)
    (e : B) (b : Bool) (f : C) (hf : Y.incident e f) :
    ∃ j, Y.corner f j = Y.endpoint e b := by
  obtain ⟨j,hj⟩ := hf
  by_cases h : (Y.boundary f j).2 = b
  · exact ⟨j,by simp only [corner,start,hj,h]⟩
  · refine ⟨j+1,?_⟩
    rw [← Y.corner_finish_eq_next f j]
    have h' : (!(Y.boundary f j).2) = b := by
      cases b <;> cases he : (Y.boundary f j).2 <;> simp_all
    change Y.endpoint (Y.boundary f j).1 (!(Y.boundary f j).2) = Y.endpoint e b
    rw [hj,h']

theorem halfFan_nonContour_incident_slab (e : X.HalfFanE r k i)
    (he : e ∉ X.halfContour r k i) (f g : X.HalfFanF r k i)
    (hf : (X.halfFan r k i).incident e f) (hg : (X.halfFan r k i).incident e g) :
    X.halfFanFaceSlab r k i f = X.halfFanFaceSlab r k i g := by
  obtain ⟨b,v,hv⟩ := X.halfFan_nonContour_has_old_endpoint r k i e he
  obtain ⟨j,hj⟩ := (X.halfFan r k i).endpoint_incident_is_corner e b f hf
  obtain ⟨l,hl⟩ := (X.halfFan r k i).endpoint_incident_is_corner e b g hg
  exact (X.halfFanFaceSlab_old_corner r k i f j v (hj.trans hv)).trans
    (X.halfFanFaceSlab_old_corner r k i g l v (hl.trans hv)).symm

end TriComplex
end RandomThresholds
