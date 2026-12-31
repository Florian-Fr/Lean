import RandomThresholds.TopologyFlagAtlasMarkBudget
import RandomThresholds.TopologyAtlasRegimes

/-! Actual flag near-margin and small-boundary witnesses fed directly
to the literal atlas geometry and quotient protected-mark budget. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open Finset Classical TriComplex AbstractSimplicialComplex

variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance flagRegimeSFintype : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance flagRegimeEFintype : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance flagRegimeVFintype : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

noncomputable abbrev flagSupportQ : ℕ := ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card

theorem flag_support_pure_degree (e : FlagSupportEdge G P S) : 1≤(FlagSupport G P S).degree e := by
  obtain ⟨f,j,hj⟩ := (FlagQX G P).support_every_edge (↑S : Set (FlagQFace G P)) e
  unfold TriComplex.degree
  apply Finset.card_pos.mpr
  exact ⟨f,mem_filter.mpr ⟨mem_univ _,⟨j,hj⟩⟩⟩

theorem flag_support_label_le : flagSupportQ G P S≤Nat.card (FlagSupport G P S).NormalVertex :=
  (FlagQX G P).supportLabels_le_normalized (↑S : Set (FlagQFace G P))

theorem flag_atlas_actual_test_budget :
    Nat.card (FlagSupportEdge G P S)+
      Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S)) ≤
      (flagActualTests G P S).card := by
  have H := flagActualTests_count_ge_edges G P S
  have H' := flag_seam_mismatch_charge G P S
  change Nat.card (FlagSupportEdge G P S)≤(flagActualTests G P S).card at H
  change Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S))≤(flagActualTests G P S).card-Nat.card (FlagSupportEdge G P S) at H'
  omega

/-- Genuine literal atlas witness plus the exact q-based protected
mark cost. The projected label identity is separately proved. -/
structure FlagAtlasWitness (R : ℕ) where
  atlas : LiteralSphereAtlas (fun f : (↑S : Set (FlagQFace G P)) => flagLiftFaceTest G P f.val)
  vertex_bound : atlas.vertexCount _≤flagSupportQ G P S+21200*nearSurfaceRoleBound (flagSupportQ G P S) R
  face_bound : atlas.faceCount _≤2*flagSupportQ G P S+76000*nearSurfaceRoleBound (flagSupportQ G P S) R
  lost_bound : Nat.card atlas.lost≤1800*nearSurfaceRoleBound (flagSupportQ G P S) R
  aux_bound : atlas.auxCount _≤78000*nearSurfaceRoleBound (flagSupportQ G P S) R
  label_range : atlas.labelRange _=↑(flagTestLabels G P S)
  protected_mark_bound : atlas.auxCount _+2*(atlas.vertexCount _-flagSupportQ G P S)+3*Nat.card atlas.lost≤
    126000*nearSurfaceRoleBound (flagSupportQ G P S) R

theorem flag_atlas_witness_of_defects (R : ℕ) (hc : (FlagSupport G P S).DualConnected)
    (h : (FlagSupport G P S).AtlasDefectBounds (flagMismatchSeams G P S) (flagSupportQ G P S) R) :
    Nonempty (FlagAtlasWitness G P S R) := by
  obtain ⟨T,hV,hF,hL,hA,hRange⟩ := flag_literal_atlas G P S (flagSupportQ G P S) R hc h
  refine ⟨⟨T,hV,hF,hL,hA,hRange,?_⟩⟩
  omega

/-- Direct actual near-surface flag margin witness. -/
theorem flag_actual_rounded_margin_atlas (j H : ℕ) (η : ℝ)
    (hη0 : 0≤η) (hη1 : η≤1) (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤2)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hMargin : (3-η)*(Nat.card (FlagSupport G P S).NormalVertex : ℝ)≤Nat.card (FlagSupportEdge G P S))
    (hm : (flagActualTests G P S).card=⌈(3-η)*flagSupportQ G P S⌉₊+H) :
    Nonempty (FlagAtlasWitness G P S (2*H+⌈η*flagSupportQ G P S⌉₊+j+6)) := by
  apply flag_atlas_witness_of_defects G P S _ hc
  exact (FlagSupport G P S).flag_rounded_margin_atlas_parameters (flagMismatchSeams G P S)
    (flagSupportQ G P S) j H (flagActualTests G P S).card η hη0 hη1
    (flag_support_pure_degree G P S) (flag_support_label_le G P S) hχ hd hMargin
    (flag_atlas_actual_test_budget G P S) hm

/-- Direct actual flag small-boundary witness, with the excess measured
in original independent edge tests. This includes minimum-support
rooted square fills when j=4 and chi≤1. -/
theorem flag_actual_small_boundary_atlas (j H : ℕ)
    (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤1)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hm : ((flagActualTests G P S).card : ℤ)=3*(flagSupportQ G P S : ℤ)-j-3+H) :
    Nonempty (FlagAtlasWitness G P S (H+j+1)) := by
  apply flag_atlas_witness_of_defects G P S _ hc
  apply (FlagSupport G P S).flag_small_boundary_atlas_parameters (flagMismatchSeams G P S)
    (flagSupportQ G P S) j H (flag_support_pure_degree G P S)
    (flag_support_label_le G P S) hχ hd
  have h := flag_atlas_actual_test_budget G P S
  change (Nat.card (FlagSupportEdge G P S) : ℤ)-3*flagSupportQ G P S+j+3+
    Nat.card ((FlagSupport G P S).ExtraSeams (flagMismatchSeams G P S))≤H
  omega

end RandomThresholds
