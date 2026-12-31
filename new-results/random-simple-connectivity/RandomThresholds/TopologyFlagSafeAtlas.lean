import RandomThresholds.TopologyFlagAtlasRegimes
import RandomThresholds.TopologyExceptionalAtlas

/-! Actual safe flag atlas: every exceptional original triangle is
explicitly marked; every surviving unmarked original face has all
three sides of degree two. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset Classical TriComplex AbstractSimplicialComplex
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance safeFlagSFintype : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance safeFlagEFintype : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance safeFlagVFintype : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

structure FlagSafeAtlasWitness (R : ℕ) extends FlagAtlasWitness G P S R where
  safeFace : ∀ i f a,atlas.original i f=some a→∀ j,
    ((FlagSupport G P S).boundary a j).1∉flagMismatchSeams G P S ∧
      (FlagSupport G P S).degree ((FlagSupport G P S).boundary a j).1=2

theorem flag_safe_atlas_witness_of_defects (R : ℕ) (hc : (FlagSupport G P S).DualConnected)
    (h : (FlagSupport G P S).AtlasDefectBounds (flagMismatchSeams G P S) (flagSupportQ G P S) R) :
    Nonempty (FlagSafeAtlasWitness G P S R) := by
  obtain ⟨U,hV,hF,hLost,hAux,hRange,hSafe⟩ :=
    (FlagSupport G P S).literal_atlas_exceptional_sanitized (flagMismatchSeams G P S)
      ((FlagQX G P).support_every_edge _) (flagMismatchSeams_uncut G P S)
      (FlagSeamLab G P S) (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val)
      (flag_seam_face_test G P S) ((flagLiftFaceTest_inj G P).comp Subtype.val_injective)
      (flag_seam_nonboundary_simple G P S) (flagSupportQ G P S) R hc h
  have hMark : U.auxCount _+2*(U.vertexCount _-flagSupportQ G P S)+3*Nat.card U.lost≤
      126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by omega
  exact ⟨⟨⟨U,hV,hF,hLost,hAux,hRange.trans (flag_seam_label_range G P S),hMark⟩,hSafe⟩⟩

theorem flag_actual_strict_safe_atlas (j H : ℕ)
    (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hStrict : 3*Nat.card (FlagSupport G P S).NormalVertex≤Nat.card (FlagSupportEdge G P S)+2)
    (hm : ((flagActualTests G P S).card : ℤ)=3*(flagSupportQ G P S : ℤ)-3+H) :
    Nonempty (FlagSafeAtlasWitness G P S (H+j+8)) := by
  apply flag_safe_atlas_witness_of_defects G P S _ hc
  exact (FlagSupport G P S).flag_strict_atlas_parameters (flagMismatchSeams G P S)
    (flagSupportQ G P S) j H (flagActualTests G P S).card (flag_support_pure_degree G P S)
    (flag_support_label_le G P S) hχ hd hStrict (flag_atlas_actual_test_budget G P S) hm

theorem flag_actual_rounded_margin_safe_atlas (j H : ℕ) (η : ℝ)
    (hη0 : 0≤η) (hη1 : η≤1) (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hMargin : (3-η)*(Nat.card (FlagSupport G P S).NormalVertex : ℝ)≤Nat.card (FlagSupportEdge G P S))
    (hm : (flagActualTests G P S).card=⌈(3-η)*flagSupportQ G P S⌉₊+H) :
    Nonempty (FlagSafeAtlasWitness G P S (2*H+⌈η*flagSupportQ G P S⌉₊+j+6)) := by
  apply flag_safe_atlas_witness_of_defects G P S _ hc
  exact (FlagSupport G P S).flag_rounded_margin_atlas_parameters (flagMismatchSeams G P S)
    (flagSupportQ G P S) j H (flagActualTests G P S).card η hη0 hη1
    (flag_support_pure_degree G P S) (flag_support_label_le G P S) hχ hd hMargin
    (flag_atlas_actual_test_budget G P S) hm

theorem flag_actual_small_boundary_safe_atlas (j H : ℕ)
    (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤1)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hm : ((flagActualTests G P S).card : ℤ)=3*(flagSupportQ G P S : ℤ)-j-3+H) :
    Nonempty (FlagSafeAtlasWitness G P S (H+j+1)) := by
  apply flag_safe_atlas_witness_of_defects G P S _ hc
  apply (FlagSupport G P S).flag_small_boundary_atlas_parameters (flagMismatchSeams G P S)
    (flagSupportQ G P S) j H (flag_support_pure_degree G P S)
    (flag_support_label_le G P S) hχ hd
  have h := flag_atlas_actual_test_budget G P S
  change (Nat.card (FlagSupportEdge G P S) : ℤ)-3*flagSupportQ G P S+j+3+
    Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S))≤H
  omega

end RandomThresholds
