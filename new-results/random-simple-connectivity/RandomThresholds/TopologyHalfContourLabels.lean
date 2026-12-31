import RandomThresholds.TopologyHalfCutLabels

/-! A contour edge joins two vertices with exactly the same two slab
labels. On each side of such an edge, precisely one actual fan face
has the specified slab label. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)

include hc in
theorem halfContour_endpoint_levels (e : X.HalfFanE r k i) (he : e ∈ X.halfContour r k i) :
    X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint e false) =
      X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint e true) := by
  classical
  obtain ⟨f,p,rfl⟩ := he
  let a : X.HalfMid r k i := ⟨(X.boundary f.1 p.1).1,p.2⟩
  change X.halfFanVertexLevels r k i (.inr (.inr f)) =
    X.halfFanVertexLevels r k i (.inr (.inl a))
  apply Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
  · change ({X.vertexSlab r k i (X.endpoint a.1 false), X.vertexSlab r k i (X.endpoint a.1 true)} : Finset ℕ) ⊆
      Finset.univ.image (fun j : Fin 3 => X.vertexSlab r k i (X.corner f.1 j))
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    have H (b : Bool) : X.vertexSlab r k i (X.endpoint a.1 b) ∈
        Finset.univ.image (fun j : Fin 3 => X.vertexSlab r k i (X.corner f.1 j)) := by
      obtain ⟨j,hj⟩ := X.endpoint_incident_is_corner a.1 b f.1 ⟨p.1,rfl⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (X.vertexSlab r k i) hj⟩
    rcases hs with rfl|rfl
    · exact H false
    · exact H true
  · rw [X.halfMid_labels_card r k i a,X.halfAffected_labels_card hc r k i f]

variable [Fintype F] [DecidableEq F]
/-- The two actual face incidences on a contour edge have different slab
labels; their labels exhaust the endpoint label set. -/
theorem halfContour_incident_label_unique (e : X.HalfFanE r k i) (he : e ∈ X.halfContour r k i)
    (s : ℕ) (hs : s ∈ X.halfFanVertexLevels r k i ((X.halfFan r k i).endpoint e true)) :
    ∃! f : X.HalfFanF r k i, (X.halfFan r k i).incident e f ∧ X.halfFanFaceSlab r k i f = s := by
  classical
  obtain ⟨f,p,rfl⟩ := he
  let Q := X.halfSlabEdges r k i
  let e : X.HalfFanE r k i := .inr (.inr ⟨f,.inr p⟩)
  let a : X.HalfFanF r k i := .inr ⟨f,.inl p.1⟩
  let b : X.HalfFanF r k i := .inr ⟨f,.inr p⟩
  have hinc (g : X.HalfFanF r k i) : (X.halfFan r k i).incident e g ↔ g=b ∨ g=a :=
    X.fan_radial_incident Q ∅ f (.inr p) g
  have hne : X.halfFanFaceSlab r k i a ≠ X.halfFanFaceSlab r k i b :=
    (X.corner_cross_iff r k i f.1 p.1).mp p.2
  change s ∈ ({X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 false),
    X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 true)} : Finset ℕ) at hs
  have hpair : ({X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 false),
      X.vertexSlab r k i (X.endpoint (X.boundary f.1 p.1).1 true)} : Finset ℕ) =
      {X.halfFanFaceSlab r k i a,X.halfFanFaceSlab r k i b} := by
    change _ = {X.vertexSlab r k i (X.corner f.1 p.1),X.vertexSlab r k i (X.corner f.1 (p.1+1))}
    rw [← X.corner_finish_eq_next]
    change _ = {X.vertexSlab r k i (X.start (X.boundary f.1 p.1)),
      X.vertexSlab r k i (X.finish (X.boundary f.1 p.1))}
    rcases h : X.boundary f.1 p.1 with ⟨u,c⟩
    cases c
    · rfl
    · exact Finset.pair_comm _ _
  rw [hpair] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs|hs
  · refine ⟨a,⟨(hinc a).mpr (Or.inr rfl),hs.symm⟩,?_⟩
    intro g hg
    rcases (hinc g).mp hg.1 with h|h
    · rw [h,hs] at hg
      exact (hne hg.2.symm).elim
    · exact h
  · refine ⟨b,⟨(hinc b).mpr (Or.inl rfl),hs.symm⟩,?_⟩
    intro g hg
    rcases (hinc g).mp hg.1 with h|h
    · exact h
    · rw [h,hs] at hg
      exact (hne hg.2).elim

end TriComplex
end RandomThresholds
