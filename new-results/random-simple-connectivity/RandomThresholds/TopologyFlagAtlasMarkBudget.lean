import RandomThresholds.ModelLiteralAtlases
import RandomThresholds.PruningLiteralAtlasAdapter

/-! Actual quotient-label coverage and protected mark budget for the
literal flag atlas. Original graph labels and quotient class labels
are distinct; marking repeated quotient labels charges exactly q. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset Classical TriComplex AbstractSimplicialComplex

variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flagLiftFaceTest_projection (f : FlagQFace G P) :
    (flagLiftFaceTest G P f).image P.classLabel=originalTriangleTest (FlagQK G P) f := by
  simp only [flagLiftFaceTest,image_insert,image_singleton]
  rw [(flagFaceLift G P f).aclass,(flagFaceLift G P f).bclass,(flagFaceLift G P f).cclass]
  rfl

theorem flagTestLabels_projected :
    (flagTestLabels G P S).image P.classLabel=(FlagQX G P).supportLabels (↑S : Set (FlagQFace G P)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,hvt⟩ := mem_biUnion.mp hv
    obtain ⟨b,hb⟩ := flagRoleEndpoint_covers G P S ⟨t,ht⟩ v hvt
    apply ((FlagQX G P).supportLabels_mem_iff _ _).mpr
    refine ⟨flagTestProj G P S ⟨t,ht⟩,b,?_⟩
    rw [← hb]
    exact (flagRoleEndpoint_cls G P S ⟨t,ht⟩ b).symm
  · intro hu
    obtain ⟨e,b,hb⟩ := ((FlagQX G P).supportLabels_mem_iff _ _).mp hu
    let t := flagTestRep G P S e
    let v := flagRoleEndpoint G P S t b
    have hv : v∈flagTestLabels G P S := mem_biUnion.mpr ⟨t.val,t.property,flagRoleEndpoint_mem G P S t b⟩
    refine mem_image.mpr ⟨v,hv,?_⟩
    have hcls := flagRoleEndpoint_cls G P S t b
    rw [flagTestRep_spec] at hcls
    exact hcls.trans hb

variable (T : LiteralSphereAtlas (fun f : (↑S : Set (FlagQFace G P)) => flagLiftFaceTest G P f.val))
variable (hRange : T.labelRange _=↑(flagTestLabels G P S))
noncomputable local instance flagAtlasIndexFintype : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance flagAtlasVertexFintype : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance flagAtlasEdgeFintype : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
noncomputable local instance flagAtlasFaceFintype : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance flagAtlasIndexDecEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance flagAtlasVertexDecEq : ∀ i,DecidableEq (T.Vertex i) := fun _=>Classical.decEq _

open PlanarEnumeration

include hRange in
theorem flagLiteral_projected_distinct_roles :
    ((sheetVertices (literalSheet _ T)).image (literalProjectedLabel _ T P.classLabel)).card =
      ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card := by
  classical
  rw [literalSheet_projected_roles]
  rw [← flagTestLabels_projected G P S]
  congr 1
  ext u
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨v,rfl⟩
    have hMem : T.lab v.1 v.2 ∈ T.labelRange _ := ⟨v,rfl⟩
    rw [hRange] at hMem
    exact ⟨T.lab v.1 v.2,hMem,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    have hMem : v∈T.labelRange _ := by rw [hRange]; exact hv
    obtain ⟨w,hw⟩ := hMem
    exact ⟨w,congrArg P.classLabel hw⟩

include hRange in
theorem flagLiteral_protected_mark_budget
    (R : ℕ) (j : ℕ)
    (hV : T.vertexCount _≤((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card+
      21200*nearSurfaceRoleBound ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card R)
    (hAux : T.auxCount _≤78000*nearSurfaceRoleBound ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card R)
    (hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card R) :
    (literalAux _ T).card +
      2*((sheetVertices (literalSheet _ T)).card -
         ((sheetVertices (literalSheet _ T)).image (literalProjectedLabel _ T P.classLabel)).card) +
      3*(literalLost _ T Subtype.val).card+j ≤
      126000*nearSurfaceRoleBound ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card R+j := by
  have hR := flagLiteral_projected_distinct_roles G P S T hRange
  have hVC := literalSheet_vertexCount _ T
  have hAC := literalSheet_auxCount _ T
  have hLC := literalLost_count _ T Subtype.val
  omega

end RandomThresholds
