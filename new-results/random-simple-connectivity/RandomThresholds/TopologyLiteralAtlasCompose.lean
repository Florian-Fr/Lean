import RandomThresholds.TopologyLiteralAtlas

/-! Exact composition of literal sphere atlases across a family of
actual parent surfaces, including lost-face and auxiliary charges. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Classical
namespace LiteralSphereAtlas
variable {I L A : Type} [Fintype I] [DecidableEq L] {V F : I→Type}
variable [∀ i, DecidableEq (V i)]
variable (test : A→Finset L) (parent : ∀ i,F i→Finset (V i))
variable (T : ∀ i,LiteralSphereAtlas (parent i))
variable (lab : ∀ i,V i→L) (origin : ∀ i,F i→Option A) (lost : Set A)

def mergedLost : Set A := {a | a∈lost ∨ ∃ i f,f∈(T i).lost ∧ origin i f=some a}

noncomputable def merge
    (hgood : ∀ i f a,origin i f=some a→(parent i f).image (lab i)=test a)
    (hcover : ∀ a,a∉lost→∃ i f,origin i f=some a) : LiteralSphereAtlas test where
  Index := Σ i : I,(T i).Index
  Vertex c := (T c.1).Vertex c.2
  Edge c := (T c.1).Edge c.2
  Face c := (T c.1).Face c.2
  finiteIndex := by
    let : ∀ i,Finite (T i).Index := fun i => (T i).finiteIndex
    infer_instance
  finiteVertex c := (T c.1).finiteVertex c.2
  finiteEdge c := (T c.1).finiteEdge c.2
  finiteFace c := (T c.1).finiteFace c.2
  cells c := (T c.1).cells c.2
  lab c v := lab c.1 ((T c.1).lab c.2 v)
  original c f := ((T c.1).original c.2 f).bind (origin c.1)
  lost := mergedLost parent T origin lost
  simpleEdges c := (T c.1).simpleEdges c.2
  simpleFaces c := (T c.1).simpleFaces c.2
  sphere c := (T c.1).sphere c.2
  good := by
    intro c f a h
    rcases hF : (T c.1).original c.2 f with b|b
    · rw [hF] at h
      contradiction
    · rw [hF] at h
      have hh : origin c.1 b=some a := h
      have hP := (T c.1).good c.2 f b hF
      have hParent := hgood c.1 b a hh
      rw [← hParent,← hP]
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨(T c.1).lab c.2 v,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨w,hw,rfl⟩
  cover := by
    intro a ha
    obtain ⟨i,p,hp⟩ := hcover a (fun h => ha (Or.inl h))
    have hnot : p∉(T i).lost := fun h => ha (Or.inr ⟨i,p,h,hp⟩)
    obtain ⟨j,f,hf⟩ := (T i).cover p hnot
    refine ⟨⟨i,j⟩,f,?_⟩
    change ((T i).original j f).bind (origin i)=some a
    rw [hf]
    exact hp

variable (hgood : ∀ i f a,origin i f=some a→(parent i f).image (lab i)=test a)
variable (hcover : ∀ a,a∉lost→∃ i f,origin i f=some a)

theorem mergedLost_count [Finite A] [∀ i,Finite (F i)] :
    Nat.card (mergedLost parent T origin lost)≤Nat.card lost+∑ i,Nat.card (T i).lost := by
  classical
  let B := lost ⊕ (Σ i : I,(T i).lost)
  let label : B→Option A := fun u => match u with
    | .inl a => some a.1
    | .inr ⟨i,f⟩ => origin i f.1
  let inj (a : mergedLost parent T origin lost) : B :=
    if h : a.1∈lost then .inl ⟨a.1,h⟩ else
      let H := a.2.resolve_left h
      let i := Classical.choose H
      let f := Classical.choose (Classical.choose_spec H)
      .inr ⟨i,⟨f,(Classical.choose_spec (Classical.choose_spec H)).1⟩⟩
  have hI (a : mergedLost parent T origin lost) : label (inj a)=some a.1 := by
    unfold inj
    split
    · rfl
    · rename_i h
      exact (Classical.choose_spec (Classical.choose_spec (a.2.resolve_left h))).2
  have hi : Function.Injective inj := fun a b h => Subtype.ext
    (Option.some.inj ((hI a).symm.trans ((congrArg label h).trans (hI b))))
  have H := Nat.card_le_card_of_injective inj hi
  change Nat.card (mergedLost parent T origin lost)≤Nat.card (lost ⊕ (Σ i : I,(T i).lost)) at H
  rw [Nat.card_sum,Nat.card_sigma] at H
  exact H

theorem merged_vertex_count :
    (merge test parent T lab origin lost hgood hcover).vertexCount test =
      ∑ i,(T i).vertexCount (parent i) := by
  let U := merge test parent T lab origin lost hgood hcover
  let e : (U.Roles test) ≃ (Σ i : I,(T i).Roles (parent i)) :=
    { toFun := fun u => ⟨u.1.1,⟨u.1.2,u.2⟩⟩
      invFun := fun u => ⟨⟨u.1,u.2.1⟩,u.2.2⟩
      left_inv := by rintro ⟨⟨i,j⟩,v⟩; rfl
      right_inv := by rintro ⟨i,⟨j,v⟩⟩; rfl }
  let : ∀ i : I, Finite ((T i).Roles (parent i)) := fun i => by
    let : Finite (T i).Index := (T i).finiteIndex
    let : ∀ j,Finite ((T i).Vertex j) := (T i).finiteVertex
    infer_instance
  exact (Nat.card_congr e).trans Nat.card_sigma

theorem merged_face_count :
    (merge test parent T lab origin lost hgood hcover).faceCount test =
      ∑ i,(T i).faceCount (parent i) := by
  let U := merge test parent T lab origin lost hgood hcover
  let e : (U.Facets test) ≃ (Σ i : I,(T i).Facets (parent i)) :=
    { toFun := fun u => ⟨u.1.1,⟨u.1.2,u.2⟩⟩
      invFun := fun u => ⟨⟨u.1,u.2.1⟩,u.2.2⟩
      left_inv := by rintro ⟨⟨i,j⟩,v⟩; rfl
      right_inv := by rintro ⟨i,⟨j,v⟩⟩; rfl }
  let : ∀ i : I, Finite ((T i).Facets (parent i)) := fun i => by
    let : Finite (T i).Index := (T i).finiteIndex
    let : ∀ j,Finite ((T i).Face j) := (T i).finiteFace
    infer_instance
  exact (Nat.card_congr e).trans Nat.card_sigma

theorem merged_labelRange (hRange : ∀ i,(T i).labelRange (parent i)=Set.univ) :
    (merge test parent T lab origin lost hgood hcover).labelRange test=
      Set.range (fun u : Σ i : I,V i => lab u.1 u.2) := by
  ext a
  constructor
  · rintro ⟨⟨⟨i,j⟩,v⟩,rfl⟩
    exact ⟨⟨i,(T i).lab j v⟩,rfl⟩
  · rintro ⟨⟨i,v⟩,rfl⟩
    have hv : v∈(T i).labelRange (parent i) := by rw [hRange]; trivial
    obtain ⟨⟨j,w⟩,hw⟩ := hv
    refine ⟨⟨⟨i,j⟩,w⟩,?_⟩
    exact congrArg (lab i) hw

end LiteralSphereAtlas
end RandomThresholds
