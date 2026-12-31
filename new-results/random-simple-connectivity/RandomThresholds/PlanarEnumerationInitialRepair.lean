import RandomThresholds.PlanarEnumerationCapSimple
import RandomThresholds.PlanarEnumerationCapRepair
namespace RandomThresholds
namespace TriComplex
open Finset Classical
noncomputable section
variable {V E F : Type} (X : TriComplex V E F) [Fintype F]

/-- Repair every boundary edge of the normalized singular sheet and
every radial edge of its new cap. Uncut nonboundary edges survive. -/
def initialRepairEdges : Set X.CappedEdge := {e | match e with
  | .inl a => X.degree a=1
  | .inr _ => True}

def initialRepairFaces : Set X.CappedFace := {f | match f with
  | .inl _ => False
  | .inr _ => True}

def initialRepairLost : Set F := {f | ∃ i, X.degree (X.boundary f i).1=1}

/-- The remaining old faces have exactly their original face identities;
every cap face is marked, and old faces are repaired iff they touch
an actual boundary edge. -/
theorem initialRepair_affected_old (f : F) :
    ((Sum.inl f:X.CappedFace)∈
      {f | f∈X.initialRepairFaces ∨ ∃ i, (X.capped.boundary f i).1∈X.initialRepairEdges}) ↔ f∈X.initialRepairLost := by
  change (False ∨ ∃ i, X.degree (X.boundary f i).1=1) ↔ _
  simp only [false_or]
  rfl

/-- Simple nonboundary old edges and distinct genuine old face vertex
sets suffice for an actual literal simple capped fan. Boundary edge
copies and all cap radials are given private midpoints. -/
theorem initialRepair_simple
    (hE : ∀ a b : E, X.degree a≠1 → X.degree b≠1 → X.ParallelEndpoints a b → a=b)
    (hF : X.SimpleFaces) :
    let Y := X.capped.fanSubdivision X.initialRepairEdges X.initialRepairFaces
    Y.SimpleEdges ∧ Y.SimpleFaces := by
  have hkeep : ∀ a b : X.CappedEdge, a∉X.initialRepairEdges → b∉X.initialRepairEdges →
      X.capped.ParallelEndpoints a b → a=b := by
    intro a b ha hb hp
    rcases a with a|a <;> rcases b with b|b
    all_goals try exact False.elim (ha trivial)
    all_goals try exact False.elim (hb trivial)
    apply congrArg Sum.inl
    apply hE a b ha hb
    rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
    · exact Or.inr ⟨Sum.inl.inj h1,Sum.inl.inj h2⟩
  have hface : Function.Injective (fun f : X.capped.UnaffectedFace X.initialRepairEdges X.initialRepairFaces =>
      X.capped.faceVertexSet f.val) := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    rcases a with a|a <;> rcases b with b|b
    all_goals try exact False.elim (ha (Or.inl trivial))
    all_goals try exact False.elim (hb (Or.inl trivial))
    apply Subtype.ext
    apply congrArg Sum.inl
    apply hF
    change X.capped.faceVertexSet (.inl a)=X.capped.faceVertexSet (.inl b) at h
    rw [capped_old_face_set,capped_old_face_set] at h
    exact Finset.image_injective Sum.inl_injective h
  exact ⟨X.capped.fan_simple_edges _ _ hkeep,X.capped.fan_simple_faces _ _ hkeep hface⟩

/-- Original face identities remain injective if their original vertex
labels are injective as face sets, even if some distinct chart vertices
have the same original label. -/
theorem initialRepair_simple_from_face_labels {B : Type} [DecidableEq B] (lab : V→B)
    (hE : ∀ a b : E, X.degree a≠1 → X.degree b≠1 → X.ParallelEndpoints a b → a=b)
    (hF : Function.Injective (fun f : F => (X.faceVertexSet f).image lab)) :
    let Y := X.capped.fanSubdivision X.initialRepairEdges X.initialRepairFaces
    Y.SimpleEdges ∧ Y.SimpleFaces :=
  X.initialRepair_simple hE (fun _ _ h => hF (congrArg (fun f => f.image lab) h))

def initialRepairParent :
    X.capped.FanVertex X.initialRepairEdges X.initialRepairFaces→Option V
  | .inl (.inl v) => some v
  | _ => none

/-- Original vertices persist even in fully repaired parent faces. -/
theorem initialRepairParent_surj_some (v : V) :
    ∃ u, X.initialRepairParent u=some v := ⟨Sum.inl (Sum.inl v),rfl⟩

noncomputable def initialRepairLabels {B : Type} (lab : V→B) (v0 : V) :
    X.capped.FanVertex X.initialRepairEdges X.initialRepairFaces→B :=
  fun u => ((X.initialRepairParent u).map lab).getD (lab v0)

theorem initialRepairLabels_range {B : Type} (lab : V→B) (v0 : V) :
    Set.range (X.initialRepairLabels lab v0)=Set.range lab := by
  ext b
  constructor
  · rintro ⟨u,rfl⟩
    unfold initialRepairLabels
    rcases h : X.initialRepairParent u with _|v
    · exact ⟨v0,by simp⟩
    · exact ⟨v,by simp⟩
  · rintro ⟨v,rfl⟩
    exact ⟨Sum.inl (Sum.inl v),rfl⟩

noncomputable def oldInitialRepairFace (f : {g : F // g∉X.initialRepairLost}) :
    X.capped.UnaffectedFace X.initialRepairEdges X.initialRepairFaces :=
  ⟨.inl f.val,fun h => f.property ((X.initialRepair_affected_old f.val).mp h)⟩

noncomputable def initialRepairOldEquiv :
    X.capped.UnaffectedFace X.initialRepairEdges X.initialRepairFaces ≃
      {g : F // g∉X.initialRepairLost} where
  toFun := fun f => by
    rcases f with ⟨f,hf⟩
    rcases f with f|f
    · exact ⟨f,fun h => hf ((X.initialRepair_affected_old f).mpr h)⟩
    · exact False.elim (hf (Or.inl trivial))
  invFun := X.oldInitialRepairFace
  left_inv := by
    rintro ⟨f,hf⟩
    rcases f with f|f
    · rfl
    · exact False.elim (hf (Or.inl trivial))
  right_inv := by intro f; rfl

/-- Literal unchanged triangles preserve their entire original triangle
label set through the initial cap repair. -/
theorem initialRepairLabels_old_face {B : Type} [DecidableEq B] (lab : V→B) (v0 : V)
    (f : {g : F // g∉X.initialRepairLost}) :
    let Z := X.capped.fanSubdivision X.initialRepairEdges X.initialRepairFaces
    (Z.faceVertexSet (.inl (X.oldInitialRepairFace f))).image (X.initialRepairLabels lab v0) =
      (X.faceVertexSet f.val).image lab := by
  classical
  dsimp only
  rw [X.capped.fanFaceVertexSet_old]
  rw [show (X.oldInitialRepairFace f).val=Sum.inl f.val from rfl]
  rw [X.capped_old_face_set]
  ext b
  simp only [mem_image]
  constructor
  · rintro ⟨u,⟨v,⟨w,hw,rfl⟩,rfl⟩,h⟩
    exact ⟨w,hw,h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨Sum.inl (Sum.inl v),⟨Sum.inl v,⟨v,hv,rfl⟩,rfl⟩,h⟩

/-- A repaired old face charges to one of its boundary sides. -/
theorem initialRepairLost_card : Nat.card X.initialRepairLost≤Nat.card {p : F×Fin 3 // X.degree (X.boundary p.1 p.2).1=1} := by
  let f : X.initialRepairLost→{p : F×Fin 3 // X.degree (X.boundary p.1 p.2).1=1} :=
    fun a => ⟨(a.val,Classical.choose a.property),Classical.choose_spec a.property⟩
  exact Nat.card_le_card_of_injective f (fun a b h => Subtype.ext
    (congrArg (fun p : {p : F×Fin 3 // X.degree (X.boundary p.1 p.2).1=1} => p.val.1) h))

#print axioms initialRepair_simple_from_face_labels
#print axioms initialRepairLabels_range
#print axioms initialRepairLabels_old_face
#print axioms initialRepairLost_card

noncomputable def initialRepairEdgeEquiv :
    X.initialRepairEdges ≃ (X.BoundaryEdge ⊕ X.BoundaryVertex) where
  toFun a := by
    rcases a with ⟨a,ha⟩
    rcases a with a|a
    · exact .inl ⟨a,ha⟩
    · exact .inr a
  invFun a := match a with
    | .inl e => ⟨.inl e.val,e.property⟩
    | .inr v => ⟨.inr v,trivial⟩
  left_inv := by rintro ⟨a,ha⟩; cases a <;> rfl
  right_inv := by intro a; cases a <;> rfl

noncomputable def initialRepairFaceEquiv : X.initialRepairFaces ≃ X.BoundaryEdge where
  toFun f := by
    rcases f with ⟨f,hf⟩
    rcases f with f|f
    · exact False.elim hf
    · exact f
  invFun f := ⟨.inr f,trivial⟩
  left_inv := by rintro ⟨f,hf⟩; cases f; exact False.elim hf; rfl
  right_inv := by intro f; rfl

/-- Distinct repaired old faces charge to distinct boundary edges,
because an actual degree-one side belongs to a unique old face. -/
theorem initialRepairLost_le_boundary [Finite E] : Nat.card X.initialRepairLost≤Nat.card X.BoundaryEdge := by
  classical
  let f (a : X.initialRepairLost) : X.BoundaryEdge :=
    ⟨(X.boundary a.val (Classical.choose a.property)).1,Classical.choose_spec a.property⟩
  apply Nat.card_le_card_of_injective f
  intro a b h
  apply Subtype.ext
  have ha : X.incident (f a).val a.val := ⟨Classical.choose a.property,rfl⟩
  have hb : X.incident (f a).val b.val := by
    rw [h]
    exact ⟨Classical.choose b.property,rfl⟩
  have hd := (f a).property
  change (univ.filter (fun t : F => X.incident (f a).val t)).card=1 at hd
  obtain ⟨c,hc⟩ := card_eq_one.mp hd
  have h1 : a.val∈univ.filter (fun t : F => X.incident (f a).val t) := mem_filter.mpr ⟨mem_univ _,ha⟩
  have h2 : b.val∈univ.filter (fun t : F => X.incident (f a).val t) := mem_filter.mpr ⟨mem_univ _,hb⟩
  rw [hc] at h1 h2
  exact (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm

variable [Finite V] [Finite E]

theorem initialRepair_budget :
    Nat.card X.initialRepairEdges≤3*Nat.card X.BoundaryEdge ∧
      Nat.card X.initialRepairFaces=Nat.card X.BoundaryEdge := by
  have he := Nat.card_congr X.initialRepairEdgeEquiv
  rw [Nat.card_sum] at he
  have hf := Nat.card_congr X.initialRepairFaceEquiv
  have hv := X.boundary_vertices_le_twice
  omega

noncomputable local instance planarInitialRepairFintype1 : Fintype X.BoundaryComponent := by
  let : Fintype X.BoundaryVertex := Fintype.ofFinite _
  exact Fintype.ofSurjective (Quotient.mk X.boundarySetoid) Quotient.mk_surjective
noncomputable local instance planarInitialRepairFintype2 : Fintype X.CappedVertex := Fintype.ofFinite _
noncomputable local instance planarInitialRepairFintype3 : Fintype X.CappedEdge := Fintype.ofFinite _
noncomputable local instance planarInitialRepairFintype4 : Fintype X.CappedFace := Fintype.ofFinite _

/-- The initial cap fan adds at most ten vertex roles beyond the cap,
42 marked triangles, and loses at most one parent face per actual
boundary edge. -/
theorem initialRepair_overhead (hd : ∀ e, X.capped.degree e≤2) :
    Nat.card (X.capped.FanVertex X.initialRepairEdges X.initialRepairFaces) ≤
      Nat.card X.CappedVertex+10*Nat.card X.BoundaryEdge ∧
    Nat.card (Σ f : X.capped.AffectedFace X.initialRepairEdges X.initialRepairFaces,
      X.capped.FanRole X.initialRepairEdges X.initialRepairFaces f) ≤ 42*Nat.card X.BoundaryEdge ∧
    Nat.card X.initialRepairLost≤Nat.card X.BoundaryEdge := by
  have hh := X.initialRepair_budget
  have he := X.capped.fan_small_mark_overhead X.initialRepairEdges X.initialRepairFaces hd
  exact ⟨by omega,by omega,X.initialRepairLost_le_boundary⟩

#print axioms initialRepairLost_le_boundary
#print axioms initialRepair_overhead
end
end TriComplex
end RandomThresholds
