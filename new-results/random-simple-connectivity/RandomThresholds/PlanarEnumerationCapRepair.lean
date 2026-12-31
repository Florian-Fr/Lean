import RandomThresholds.TopologyFanSimple
import RandomThresholds.TopologyCap
namespace RandomThresholds
namespace TriComplex
open Finset Classical
noncomputable section
variable {V E F : Type} (X : TriComplex V E F) [Fintype F] (Q : Set E)

noncomputable def seamCapped := (X.seamCut Q).normalize.capped

/-- Repair precisely the new seam copies and cap radial edges, never
an uncut original edge. -/
def capRepairEdges : Set ((X.seamCut Q).normalize.CappedEdge) := {e | match e with
  | .inl (.inl _) => False
  | _ => True}

/-- Private center repair for the new cap triangles. -/
def capRepairFaces : Set ((X.seamCut Q).normalize.CappedFace) := {f | match f with
  | .inl _ => False
  | .inr _ => True}

noncomputable def cappedParentVertex : (X.seamCut Q).normalize.CappedVertex → Option V
  | .inl v => some ((X.seamCut Q).normalProjection v)
  | .inr _ => none

/-- The normalized old face has exactly its original parent vertex
set under the old-vertex projection, regardless of seam cuts. -/
theorem cap_parent_face_set (f : F) :
    ((X.seamCapped Q).faceVertexSet (.inl f)).image (X.cappedParentVertex Q) =
      (X.faceVertexSet f).image some := by
  classical
  have hc (i : Fin 3) :
      X.cappedParentVertex Q ((X.seamCapped Q).corner (.inl f) i)=some (X.corner f i) := by
    change some ((X.seamCut Q).normalProjection ((X.seamCut Q).normalEndpoint
      (X.seamSide Q f i) (X.boundary f i).2)) = some (X.corner f i)
    rw [project_normalEndpoint]
    change some (X.endpoint (X.seamProjection Q (X.seamSide Q f i)) (X.boundary f i).2)=_
    rw [seamProjection_side]
    rfl
  ext x
  simp only [faceVertexSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,⟨i,rfl⟩,h⟩
    exact ⟨X.corner f i,⟨i,rfl⟩,(hc i).symm.trans h⟩
  · rintro ⟨v,⟨i,rfl⟩,h⟩
    exact ⟨(X.seamCapped Q).corner (.inl f) i,⟨i,rfl⟩,(hc i).trans h⟩

/-- The retained old edges of the capped seam cut are simple, if the
parent complex had simple edges. Their endpoint projections recover
the unique original parent edge. -/
theorem cap_repair_kept_simple (hX : X.SimpleEdges) :
    ∀ a b : (X.seamCut Q).normalize.CappedEdge, a∉X.capRepairEdges Q → b∉X.capRepairEdges Q →
      (X.seamCapped Q).ParallelEndpoints a b → a=b := by
  intro a b ha hb hp
  rcases a with a|a <;> rcases b with b|b
  all_goals try exact False.elim (ha (by trivial))
  all_goals try exact False.elim (hb (by trivial))
  rcases a with a|a <;> rcases b with b|b
  all_goals try exact False.elim (ha (by trivial))
  all_goals try exact False.elim (hb (by trivial))
  apply congrArg Sum.inl
  apply congrArg Sum.inl
  apply Subtype.ext
  apply hX
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨congrArg (X.seamCut Q).normalProjection (Sum.inl.inj h1),
      congrArg (X.seamCut Q).normalProjection (Sum.inl.inj h2)⟩
  · exact Or.inr ⟨congrArg (X.seamCut Q).normalProjection (Sum.inl.inj h1),
      congrArg (X.seamCut Q).normalProjection (Sum.inl.inj h2)⟩

/-- Unaffected old triangles in the capped seam cut have distinct
vertex sets because their parent triangles did. -/
theorem cap_repair_kept_faces_simple (hX : X.SimpleFaces) :
    Function.Injective (fun f : (X.seamCapped Q).UnaffectedFace (X.capRepairEdges Q) (X.capRepairFaces Q) =>
      (X.seamCapped Q).faceVertexSet f.val) := by
  classical
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  rcases a with a|a <;> rcases b with b|b
  all_goals try exact False.elim (ha (Or.inl (by trivial)))
  all_goals try exact False.elim (hb (Or.inl (by trivial)))
  apply Subtype.ext
  apply congrArg Sum.inl
  apply hX
  have he := congrArg (fun f => f.image (X.cappedParentVertex Q)) h
  change ((X.seamCapped Q).faceVertexSet (.inl a)).image (X.cappedParentVertex Q) = ((X.seamCapped Q).faceVertexSet (.inl b)).image (X.cappedParentVertex Q) at he
  rw [X.cap_parent_face_set Q a,X.cap_parent_face_set Q b] at he
  exact Finset.image_injective (Option.some_injective V) he

/-- After any seam cut of a simple triangular complex, capping and
repairing the newly introduced edges/faces yields literal simple
triangles and simple edges. -/
theorem cap_repair_simple (hE : X.SimpleEdges) (hF : X.SimpleFaces) :
    let Y := X.seamCapped Q
    let Z := Y.fanSubdivision (X.capRepairEdges Q) (X.capRepairFaces Q)
    Z.SimpleEdges ∧ Z.SimpleFaces := by
  exact ⟨(X.seamCapped Q).fan_simple_edges _ _ (X.cap_repair_kept_simple Q hE),
    (X.seamCapped Q).fan_simple_faces _ _ (X.cap_repair_kept_simple Q hE) (X.cap_repair_kept_faces_simple Q hF)⟩

#print axioms cap_repair_simple

/-- Every selected repair edge is either a cut-side copy, or a new
cap radial. -/
noncomputable def capRepairEdgeEquiv :
    (X.capRepairEdges Q) ≃ (X.SeamSideCopy Q ⊕ (X.seamCut Q).normalize.BoundaryVertex) where
  toFun a := by
    rcases a with ⟨a,ha⟩
    rcases a with a|a
    · rcases a with a|a
      · exact False.elim ha
      · exact .inl a
    · exact .inr a
  invFun a := match a with
    | .inl e => ⟨.inl (.inr e),trivial⟩
    | .inr v => ⟨.inr v,trivial⟩
  left_inv := by
    rintro ⟨a,ha⟩
    rcases a with (a|a)|a
    · exact False.elim ha
    · rfl
    · rfl
  right_inv := by intro a; cases a <;> rfl

noncomputable def capRepairFaceEquiv :
    (X.capRepairFaces Q) ≃ (X.seamCut Q).normalize.BoundaryEdge where
  toFun f := by
    rcases f with ⟨f,hf⟩
    rcases f with f|f
    · exact False.elim hf
    · exact f
  invFun f := ⟨.inr f,trivial⟩
  left_inv := by rintro ⟨f,hf⟩; rcases f with f|f; exact False.elim hf; rfl
  right_inv := by intro f; rfl

/-- For a cut in which every uncut original edge has degree two, the
new boundary edges are exactly the cut-side copies. -/
noncomputable def capBoundaryCopyEquiv (hq : ∀ e : E, e∉Q → X.degree e=2) :
    (X.seamCut Q).normalize.BoundaryEdge ≃ X.SeamSideCopy Q where
  toFun a := by
    rcases a with ⟨a,ha⟩
    rcases a with a|a
    · have he := X.seamCut_normalized_degree Q (.inl a)
      rw [X.seamCut_uncut_degree Q a,hq a.1 a.2] at he
      exact False.elim (by omega)
    · exact a
  invFun a := ⟨.inr a,by rw [X.seamCut_normalized_degree Q,X.seamCut_copy_degree Q]⟩
  left_inv := by
    rintro ⟨a,ha⟩
    rcases a with a|a
    · have he := X.seamCut_normalized_degree Q (.inl a)
      rw [X.seamCut_uncut_degree Q a,hq a.1 a.2] at he
      exact False.elim (by omega)
    · rfl
  right_inv := by intro a; rfl

variable [Finite E]

/-- At most two boundary vertices per actual boundary edge; this bound
does not assume that the boundary vertices are already simple. -/
theorem boundary_vertices_le_twice (Y : TriComplex V E F) :
    Nat.card Y.BoundaryVertex≤2*Nat.card Y.BoundaryEdge := by
  let f : Y.BoundaryEdge×Bool→Y.BoundaryVertex :=
    fun eb => Y.boundaryEndpoint eb.1 eb.2
  have hf : Function.Surjective f := by
    rintro ⟨v,e,b,he⟩
    exact ⟨(e,b),Subtype.ext he⟩
  have hh := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hh
  omega

noncomputable local instance planarCapRepairFintype1 : Fintype (X.seamCut Q).NormalVertex := by
  let : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
  exact Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance planarCapRepairFintype2 : Fintype (X.seamCut Q).normalize.BoundaryComponent := by
  let : Fintype (X.seamCut Q).normalize.BoundaryVertex := Fintype.ofFinite _
  exact Fintype.ofSurjective (Quotient.mk (X.seamCut Q).normalize.boundarySetoid) Quotient.mk_surjective
noncomputable local instance planarCapRepairFintype3 : Fintype (X.seamCut Q).normalize.CappedVertex := Fintype.ofFinite _
noncomputable local instance planarCapRepairFintype4 : Fintype (X.seamCut Q).normalize.CappedEdge := Fintype.ofFinite _
noncomputable local instance planarCapRepairFintype5 : Fintype (X.seamCut Q).normalize.CappedFace := Fintype.ofFinite _

/-- The total number of selected repairs is linear in the number of
actual cut-side incidences. -/
theorem cap_repair_budget (hq : ∀ e : E, e∉Q → X.degree e=2) :
    Nat.card (X.capRepairEdges Q) ≤ 3*Nat.card (X.SeamSideCopy Q) ∧
    Nat.card (X.capRepairFaces Q) = Nat.card (X.SeamSideCopy Q) := by
  have he := Nat.card_congr (X.capRepairEdgeEquiv Q)
  have hf := Nat.card_congr (X.capRepairFaceEquiv Q)
  have hb := Nat.card_congr (X.capBoundaryCopyEquiv Q hq)
  have hv := boundary_vertices_le_twice (X.seamCut Q).normalize
  rw [Nat.card_sum] at he
  omega

/-- The actual second simplex repair adds at most ten vertex roles and
42 marked fan triangles per cut-side incidence (conservative bounds). -/
theorem cap_repair_overhead (hq : ∀ e : E, e∉Q → X.degree e=2)
    (hd : ∀ e, (X.seamCapped Q).degree e≤2) :
    let Y := X.seamCapped Q
    Nat.card (Y.FanVertex (X.capRepairEdges Q) (X.capRepairFaces Q)) ≤
      Nat.card ((X.seamCut Q).normalize.CappedVertex)+10*Nat.card (X.SeamSideCopy Q) ∧
    Nat.card (Σ f : Y.AffectedFace (X.capRepairEdges Q) (X.capRepairFaces Q),
      Y.FanRole (X.capRepairEdges Q) (X.capRepairFaces Q) f) ≤ 42*Nat.card (X.SeamSideCopy Q) := by
  have hh := X.cap_repair_budget Q hq
  have he := (X.seamCapped Q).fan_small_mark_overhead (X.capRepairEdges Q) (X.capRepairFaces Q) hd
  omega

#print axioms cap_repair_budget
#print axioms cap_repair_overhead
end
end TriComplex
end RandomThresholds
