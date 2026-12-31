import RandomThresholds.TopologyLiteralAtlas

/-! Every exceptional original triangle is explicitly erased from a
literal atlas (and recorded as lost). The actual sphere geometry and
label roles remain unchanged. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Classical
namespace LiteralSphereAtlas
variable {L A : Type} [DecidableEq L] (test : A→Finset L) (T : LiteralSphereAtlas test)
variable (bad : Set A)

noncomputable def sanitize : LiteralSphereAtlas test where
  Index := T.Index
  Vertex := T.Vertex
  Edge := T.Edge
  Face := T.Face
  finiteIndex := T.finiteIndex
  finiteVertex := T.finiteVertex
  finiteEdge := T.finiteEdge
  finiteFace := T.finiteFace
  cells := T.cells
  lab := T.lab
  original i f := (T.original i f).bind (fun a=>if a∈bad then none else some a)
  lost := T.lost ∪ bad
  simpleEdges := T.simpleEdges
  simpleFaces := T.simpleFaces
  sphere := T.sphere
  good := by
    intro i f a h
    rcases hF : T.original i f with b|b
    · rw [hF] at h
      contradiction
    · rw [hF] at h
      simp only [Option.bind_some] at h
      split at h
      · contradiction
      · exact T.good i f a (hF.trans h)
  cover := by
    intro a ha
    obtain ⟨i,f,hf⟩ := T.cover a (fun h=>ha (Or.inl h))
    refine ⟨i,f,?_⟩
    rw [hf]
    exact ite_eq_right (fun h=>ha (Or.inr h))

theorem sanitize_origin_not_bad (i : T.Index) (f : T.Face i) (a : A)
    (h : (T.sanitize test bad).original i f=some a) : a∉bad := by
  change (T.original i f).bind (fun b=>if b∈bad then none else some b)=some a at h
  rcases hF : T.original i f with b|b
  · rw [hF] at h
    contradiction
  · rw [hF] at h
    simp only [Option.bind_some] at h
    split at h
    · contradiction
    · rename_i hb
      have H := Option.some.inj h
      rwa [← H]

theorem sanitize_vertexCount : (T.sanitize test bad).vertexCount test=T.vertexCount test := rfl
theorem sanitize_faceCount : (T.sanitize test bad).faceCount test=T.faceCount test := rfl
theorem sanitize_labelRange : (T.sanitize test bad).labelRange test=T.labelRange test := rfl
theorem sanitize_lost_count [Finite A] :
    Nat.card (T.sanitize test bad).lost ≤ Nat.card T.lost+Nat.card bad := by
  change Nat.card (T.lost ∪ bad : Set A)≤_
  simp only [Nat.card_coe_set_eq]
  exact Set.ncard_union_le _ _

end LiteralSphereAtlas
end RandomThresholds
