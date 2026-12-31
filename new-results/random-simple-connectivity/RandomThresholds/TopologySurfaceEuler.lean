import RandomThresholds.TopologySurface

/-! Exact face counts of the multigraph cell subdivision. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

variable {V E F : Type*} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F]

def Cell.equivSum : Cell V E F ≃ (V ⊕ E ⊕ F) where
  toFun
    | .vertex v => .inl v
    | .edge e => .inr (.inl e)
    | .face f => .inr (.inr f)
  invFun
    | .inl v => .vertex v
    | .inr (.inl e) => .edge e
    | .inr (.inr f) => .face f
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with a | b | c <;> rfl

instance : Fintype (Cell V E F) := Fintype.ofEquiv _ Cell.equivSum.symm

theorem cell_card :
    Fintype.card (Cell V E F) = Fintype.card V + Fintype.card E + Fintype.card F := by
  rw [Fintype.card_congr (Cell.equivSum (V:=V) (E:=E) (F:=F))]
  simp [Nat.add_assoc]

/-- Distinct full 1-flags, parameterized by their three types. -/
abbrev EdgeFlagIndex := (E × Bool) ⊕ (F × Fin 3) ⊕ (F × Fin 3)

def anyEdgeFlag : EdgeFlagIndex (E:=E) (F:=F) → Finset (Cell V E F)
  | .inl (e,b) => X.edgeFlag e b
  | .inr (.inl (f,i)) => {.edge (X.boundary f i).1, .face f}
  | .inr (.inr (f,i)) => {.vertex (X.corner f i), .face f}

theorem anyEdgeFlag_injective : Function.Injective X.anyEdgeFlag := by
  intro x y h
  rcases x with ⟨e,b⟩ | ⟨f,i⟩ | ⟨f,i⟩ <;>
    rcases y with ⟨g,c⟩ | ⟨g,j⟩ | ⟨g,j⟩
  · change X.edgeFlag e b = X.edgeFlag g c at h
    have he : Cell.edge e ∈ X.edgeFlag g c := h ▸ by simp [edgeFlag]
    simp [edgeFlag] at he
    subst g
    have hb : Cell.vertex (X.endpoint e b) ∈ X.edgeFlag e c := h ▸ by simp [edgeFlag]
    simp [edgeFlag] at hb
    have hbc := X.endpoint_injective _ hb
    subst c
    rfl
  · have hf : Cell.face g ∈ X.anyEdgeFlag (.inl (e,b)) := h.symm ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag,edgeFlag] at hf
  · have hf : Cell.face g ∈ X.anyEdgeFlag (.inl (e,b)) := h.symm ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag,edgeFlag] at hf
  · have hf : Cell.face f ∈ X.anyEdgeFlag (.inl (g,c)) := h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag,edgeFlag] at hf
  · have hf : Cell.face f ∈ X.anyEdgeFlag (.inr (.inl (g,j))) := h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hf
    subst g
    have hi : Cell.edge (X.boundary f i).1 ∈ X.anyEdgeFlag (.inr (.inl (f,j))) :=
      h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hi
    have hij := X.edge_inj f hi
    subst j
    rfl
  · have hf : Cell.edge (X.boundary f i).1 ∈ X.anyEdgeFlag (.inr (.inr (g,j))) :=
      h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hf
  · have hf : Cell.face f ∈ X.anyEdgeFlag (.inl (g,c)) := h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag,edgeFlag] at hf
  · have hf : Cell.vertex (X.corner f i) ∈ X.anyEdgeFlag (.inr (.inl (g,j))) :=
      h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hf
  · have hf : Cell.face f ∈ X.anyEdgeFlag (.inr (.inr (g,j))) := h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hf
    subst g
    have hi : Cell.vertex (X.corner f i) ∈ X.anyEdgeFlag (.inr (.inr (f,j))) :=
      h ▸ by simp [anyEdgeFlag]
    simp [anyEdgeFlag] at hi
    have hij := X.corner_injective f hi
    subst j
    rfl

theorem anyEdgeFlag_card (q : EdgeFlagIndex (E:=E) (F:=F)) :
    (X.anyEdgeFlag q).card = 2 := by
  rcases q with ⟨e,b⟩ | ⟨f,i⟩ | ⟨f,i⟩ <;> simp [anyEdgeFlag]

theorem anyEdgeFlag_face (q : EdgeFlagIndex (E:=E) (F:=F)) :
    X.anyEdgeFlag q ∈ X.barycentric := by
  rcases q with ⟨e,b⟩ | ⟨f,i⟩ | ⟨f,i⟩
  · exact X.flag_mem _ (Or.inr (Or.inl ⟨e,b,rfl⟩)) (by simp [anyEdgeFlag,edgeFlag])
  · apply (X.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces
      (X.fullFlag_face f i false)).2
    all_goals simp [anyEdgeFlag,fullFlag]
  · apply (X.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces
      (X.fullFlag_face f i (X.boundary f i).2)).2
    all_goals simp [anyEdgeFlag,fullFlag,corner,start]

variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)

theorem barycentric_faceCount_zero :
    X.barycentric.toPreAbstractSimplicialComplex.faceCount 0 =
      Fintype.card V + Fintype.card E + Fintype.card F := by
  have hset : {s : Finset (Cell V E F) | s ∈ X.barycentric.toPreAbstractSimplicialComplex ∧
      s.card = 0 + 1} = Set.range (fun c : Cell V E F => ({c} : Finset _)) := by
    ext s
    constructor
    · rintro ⟨_,hs⟩
      obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨X.barycentric.singleton_mem c,by simp⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, hset, Set.ncard_range_of_injective]
  · rw [Nat.card_eq_fintype_card]
    exact cell_card (V:=V) (E:=E) (F:=F)
  · intro a b h
    simpa using h

include he hv in
theorem barycentric_faceCount_one :
    X.barycentric.toPreAbstractSimplicialComplex.faceCount 1 =
      2 * Fintype.card E + 6 * Fintype.card F := by
  have hset : {s : Finset (Cell V E F) | s ∈ X.barycentric.toPreAbstractSimplicialComplex ∧
      s.card = 1+1} = Set.range X.anyEdgeFlag := by
    ext s
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases X.edge_types he hv s hmem hcard with ⟨e,b,rfl⟩ | ⟨f,i,rfl⟩ | ⟨f,i,rfl⟩
      · exact ⟨.inl (e,b),rfl⟩
      · exact ⟨.inr (.inl (f,i)),rfl⟩
      · exact ⟨.inr (.inr (f,i)),rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨X.anyEdgeFlag_face q,X.anyEdgeFlag_card q⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, hset, Set.ncard_range_of_injective X.anyEdgeFlag_injective]
  rw [Nat.card_eq_fintype_card]
  simp [EdgeFlagIndex]
  omega

include he hv in
theorem barycentric_faceCount_two :
    X.barycentric.toPreAbstractSimplicialComplex.faceCount 2 = 6 * Fintype.card F := by
  have hset : {s : Finset (Cell V E F) | s ∈ X.barycentric.toPreAbstractSimplicialComplex ∧
      s.card = 2+1} = Set.range (fun q : F×Fin 3×Bool => X.fullFlag q.1 q.2.1 q.2.2) := by
    ext s
    constructor
    · rintro ⟨hmem,hcard⟩
      obtain ⟨f,i,b,rfl⟩ := X.fullFlag_of_card_three he hv s hmem hcard
      exact ⟨(f,i,b),rfl⟩
    · rintro ⟨⟨f,i,b⟩,rfl⟩
      exact ⟨X.fullFlag_face f i b,X.fullFlag_card f i b⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, hset, Set.ncard_range_of_injective X.fullFlag_injective]
  rw [Nat.card_eq_fintype_card]
  simp
  omega

include he hv in
/-- Exact Euler preservation under genuine barycentric subdivision,
including distinct parallel edges and repeated triangular boundaries. -/
theorem barycentric_eulerChar :
    X.barycentric.toPreAbstractSimplicialComplex.eulerChar = X.chi := by
  classical
  rw [PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount (Set.toFinite _) (d := 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [X.barycentric_faceCount_zero, X.barycentric_faceCount_one he hv,
      X.barycentric_faceCount_two he hv]
    push_cast
    simp only [chi]
    ring
  · intro s hs
    obtain ⟨f,i,b,hsub⟩ := X.face_subset_fullFlag he hv s hs
    exact (Finset.card_le_card hsub).trans_eq (X.fullFlag_card f i b)


/-- The actual dual graph adjacency, through a common edge identity. -/
def FaceAdj (f g : F) : Prop := ∃ e : E, X.incident e f ∧ X.incident e g

def DualConnected : Prop := Nonempty F ∧ ∀ f g : F, Relation.EqvGen X.FaceAdj f g

abbrev BaryReach (a b : Cell V E F) :=
  Relation.ReflTransGen (fun c d => ({c,d} : Finset (Cell V E F)) ∈
    X.barycentric.toPreAbstractSimplicialComplex) a b

theorem BaryReach.symm {a b : Cell V E F} (h : X.BaryReach a b) : X.BaryReach b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (by rwa [Finset.pair_comm])).trans ih

theorem edgePair_mem_of_isEdge {a b : Cell V E F} (h : X.barycentric.IsEdge a b) :
    ({a,b} : Finset (Cell V E F)) ∈ X.barycentric.toPreAbstractSimplicialComplex := by
  obtain ⟨s,hs,ha,hb⟩ := h
  exact (X.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces hs).2
    (by simp [Finset.insert_subset_iff,ha,hb]) (by simp)

theorem dualFace_reach {f g : F} (h : Relation.EqvGen X.FaceAdj f g) :
    X.BaryReach (.face f) (.face g) := by
  induction h with
  | rel f g h =>
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := h
    have h1 : X.BaryReach (.face f) (.edge e) := by
      rw [← hi]
      exact Relation.ReflTransGen.single (X.edgePair_mem_of_isEdge
        (X.flag_triangle f i false).isEdge₂₃.symm)
    have h2 : X.BaryReach (.edge e) (.face g) := by
      rw [← hj]
      exact Relation.ReflTransGen.single (X.edgePair_mem_of_isEdge
        (X.flag_triangle g j false).isEdge₂₃)
    exact h1.trans h2
  | refl => exact .refl
  | symm _ _ _ ih => exact BaryReach.symm X ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include he hv in
/-- Dual connectivity gives connectivity of the actual subdivision,
when every original edge and vertex belongs to a triangle. -/
theorem barycentric_connected (hc : X.DualConnected) :
    IsConnectedComplex X.barycentric.toPreAbstractSimplicialComplex := by
  obtain ⟨⟨f0⟩,hc⟩ := hc
  have hreach (c : Cell V E F) : X.BaryReach c (.face f0) := by
    cases c with
    | face f => exact X.dualFace_reach (hc f f0)
    | edge e =>
      obtain ⟨f,i,hi⟩ := he e
      have h1 : X.BaryReach (.edge e) (.face f) := by
        rw [← hi]
        exact Relation.ReflTransGen.single (X.edgePair_mem_of_isEdge
          (X.flag_triangle f i false).isEdge₂₃)
      exact h1.trans (X.dualFace_reach (hc f f0))
    | vertex v =>
      obtain ⟨e,b,rfl⟩ := hv v
      obtain ⟨f,i,h⟩ := he e
      have h1 : X.BaryReach (.vertex (X.endpoint e b)) (.face f) := by
        rw [← h]
        exact Relation.ReflTransGen.single (X.edgePair_mem_of_isEdge
          (X.flag_triangle f i b).isEdge₁₃)
      exact h1.trans (X.dualFace_reach (hc f f0))
  exact ⟨⟨.face f0,X.barycentric.singleton_mem _⟩,
    fun x y _ _ => (hreach x).trans (BaryReach.symm X (hreach y))⟩

theorem normalize_dualConnected (hc : X.DualConnected) : X.normalize.DualConnected := hc

end TriComplex
end RandomThresholds
