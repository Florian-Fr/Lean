import RandomThresholds.FlagSeamAtlas
import RandomThresholds.TopologyAtlasDefects
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex
variable {n : ℕ}

section Flag
variable (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance modelLiteralAtlasesLocal1 : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal2 : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal3 : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flag_seam_label_range :
    Set.range (FlagSeamLab G P S)=↑(flagTestLabels G P S) := by
  rw [(FlagSupport G P S).normalizedActualLabel_range (flagSideLabels G P S) (flagMismatchSeams G P S)
    ((FlagQX G P).support_every_edge _) (flagMismatchSeams_coherent G P S)
    (fun f => flagLiftFaceTest G P f.val) (flag_seam_face_test G P S)]
  ext v
  constructor
  · rintro ⟨f,hv⟩
    let L := flagFaceLift G P f.val
    have hm : v∈({L.a,L.b,L.c}:Finset (Fin n)) := hv
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact mem_biUnion.mpr ⟨s(L.a,L.b),mem_biUnion.mpr ⟨f.val,f.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩
    · exact mem_biUnion.mpr ⟨s(L.a,L.b),mem_biUnion.mpr ⟨f.val,f.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩
    · exact mem_biUnion.mpr ⟨s(L.a,L.c),mem_biUnion.mpr ⟨f.val,f.property,by simp [FlagFaceLift.tests,L]⟩,by simp [Sym2.toFinset_mk_eq]⟩
  · intro hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    obtain ⟨f,hf,ht'⟩ := mem_biUnion.mp ht
    let L := flagFaceLift G P f
    change t∈L.tests G P at ht'
    refine ⟨⟨f,hf⟩,?_⟩
    change v∈({L.a,L.b,L.c}:Finset (Fin n))
    simp only [FlagFaceLift.tests,mem_insert,mem_singleton] at ht'
    rcases ht' with rfl|rfl|rfl <;> simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv ⊢
    all_goals tauto

/-- The exact flag original-lift geometric atlas, with true labels and
actual sharp quantitative role/face budgets. -/
theorem flag_literal_atlas (q R : ℕ) (hc : (FlagSupport G P S).DualConnected)
    (h : (FlagSupport G P S).AtlasDefectBounds (flagMismatchSeams G P S) q R) :
    ∃ U : LiteralSphereAtlas (fun f : (↑S : Set (FlagQFace G P)) => flagLiftFaceTest G P f.val),
      U.vertexCount _≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount _≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount _≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange _=↑(flagTestLabels G P S) := by
  obtain ⟨U,hV,hF,hLost,hAux,hRange⟩ :=
    (FlagSupport G P S).atlas_of_defect_bounds (flagMismatchSeams G P S)
      ((FlagQX G P).support_every_edge _) (flagMismatchSeams_uncut G P S)
      (FlagSeamLab G P S) (fun f => flagLiftFaceTest G P f.val)
      (flag_seam_face_test G P S)
      ((flagLiftFaceTest_inj G P).comp Subtype.val_injective)
      (flag_seam_nonboundary_simple G P S) q R hc h
  exact ⟨U,hV,hF,hLost,hAux,hRange.trans (flag_seam_label_range G P S)⟩

end Flag

section LM
variable (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n)) (S : Finset (LMTrigon Y P))
noncomputable local instance modelLiteralAtlasesLocal4 : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance modelLiteralAtlasesLocal5 : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal6 : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal7 : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal8 : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance modelLiteralAtlasesLocal9 : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _

def lmTrigonLabels : Finset (Fin n) := (S.image (lmTrigonTest Y P)).biUnion id

theorem lm_seam_label_range :
    Set.range (LMSeamLab Y P S)=↑(lmTrigonLabels Y P S) := by
  rw [(LMSupport Y P S).normalizedActualLabel_range (LMSideLabels Y P S) (LMSeams Y P S)
    ((LMQ Y P).support_every_edge _) ((LMX Y).faithfulMismatchSeams_coherent P.classLabel _)
    (fun f => lmTrigonTest Y P f.val) (lm_seam_face_test Y P S)]
  ext v
  constructor
  · rintro ⟨f,hf⟩
    exact mem_biUnion.mpr ⟨lmTrigonTest Y P f.val,mem_image.mpr ⟨f.val,f.property,rfl⟩,hf⟩
  · intro hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact ⟨⟨f,hf⟩,hv⟩

/-- The actual faithful LM geometric atlas of trigon cells, preserving
their original triangle labels and charging all singular geometry. -/
theorem lm_literal_atlas (q R : ℕ) (hc : (LMSupport Y P S).DualConnected)
    (h : (LMSupport Y P S).AtlasDefectBounds (LMSeams Y P S) q R) :
    ∃ U : LiteralSphereAtlas (fun f : (↑S : Set (LMTrigon Y P)) => lmTrigonTest Y P f.val),
      U.vertexCount _≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount _≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount _≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange _=↑(lmTrigonLabels Y P S) := by
  obtain ⟨U,hV,hF,hLost,hAux,hRange⟩ :=
    (LMSupport Y P S).atlas_of_defect_bounds (LMSeams Y P S)
      ((LMQ Y P).support_every_edge _) ((LMX Y).faithfulMismatchSeams_uncut_degree P.classLabel _)
      (LMSeamLab Y P S) (fun f => lmTrigonTest Y P f.val)
      (lm_seam_face_test Y P S)
      ((lmTrigonTest_injective Y P).comp Subtype.val_injective)
      (lm_seam_nonboundary_simple Y P S) q R hc h
  exact ⟨U,hV,hF,hLost,hAux,hRange.trans (lm_seam_label_range Y P S)⟩
end LM
end RandomThresholds
