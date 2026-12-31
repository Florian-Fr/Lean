import RandomThresholds.ModelLiteralAtlases
import RandomThresholds.TopologyAtlasEuler
import RandomThresholds.ActualCandidateAtlas
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P))
noncomputable local instance lmAtlasFiniteFold : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance lmAtlasFintypeFold : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance lmAtlasFintypeTrigon : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance lmAtlasFintypeSupportFace : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
noncomputable local instance lmAtlasFintypeSupportEdge : Fintype ((LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _
noncomputable local instance lmAtlasFintypeSupportVertex : Fintype ((LMQ Y P).SupportVertex (↑S : Set (LMTrigon Y P))) := Fintype.ofFinite _

/-- Original test vertices include all the trigon labels; additional labels
can only come from the genuine paid digon tests. -/
theorem lm_literal_total_labels :
    ((lmActualTests Y P S D).biUnion id)=
      lmTrigonLabels Y P S ∪ (D.image (lmDigonTest Y P)).biUnion id := by
  unfold lmActualTests lmTrigonLabels
  ext v
  constructor
  · intro hv
    obtain ⟨f,hf,hv⟩ := mem_biUnion.mp hv
    rcases mem_union.mp hf with hf|hf
    · exact mem_union_left _ (mem_biUnion.mpr ⟨f,hf,hv⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f,hf,hv⟩)
  · intro hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨f,hf,hv⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨f,mem_union_left _ hf,hv⟩
    · obtain ⟨f,hf,hv⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨f,mem_union_right _ hf,hv⟩

theorem lm_literal_extra_roles_le :
    (((lmActualTests Y P S D).biUnion id)\lmTrigonLabels Y P S).card≤3*D.card := by
  rw [lm_literal_total_labels Y P S D]
  have hs : ((lmTrigonLabels Y P S ∪ (D.image (lmDigonTest Y P)).biUnion id)\lmTrigonLabels Y P S)
      ⊆ (D.image (lmDigonTest Y P)).biUnion id := by
    intro v hv
    rcases mem_union.mp (mem_sdiff.mp hv).1 with h|h
    · exact ((mem_sdiff.mp hv).2 h).elim
    · exact h
  calc
    _≤_ := card_le_card hs
    _≤∑ f∈D.image (lmDigonTest Y P),f.card := card_biUnion_le
    _=∑ _f∈D.image (lmDigonTest Y P),3 := by
      apply sum_congr rfl
      intro f hf
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
      exact lmDigonTest_card Y P a
    _=3*(D.image (lmDigonTest Y P)).card := by simp [mul_comm]
    _≤_ := Nat.mul_le_mul_left 3 card_image_le

/-- Atlas for any true LM pure support with a witnessed actual extra-seam
budget, in the small-boundary (including rooted triangle) regime. -/
theorem lm_actual_small_boundary_atlas (q j H : ℕ)
    (hq : q=((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P))).card)
    (hc : (LMSupport Y P S).DualConnected) (hχ : (LMSupport Y P S).normalizedChi≤1)
    (hd : (LMSupport Y P S).freeEdges.card≤j)
    (hseam : Nat.card ((LMSupport Y P S).ExtraSeams (LMSeams Y P S))≤D.card)
    (hH : (S.card:ℤ)+D.card-2*q+j+2≤H) :
    let R := 3*H+j+1
    ∃ U : LiteralSphereAtlas (fun f : (↑S : Set (LMTrigon Y P))=>lmTrigonTest Y P f.val),
      U.vertexCount _≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount _≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount _≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange _=↑(lmTrigonLabels Y P S) := by
  let X := LMSupport Y P S
  have hp : ∀ e,1≤X.degree e := by
    intro e
    obtain ⟨f,i,hi⟩ := (LMQ Y P).support_every_edge _ e
    unfold TriComplex.degree
    exact Finset.card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩⟩
  have hk : q≤Nat.card X.NormalVertex := by rw [hq]; exact (LMQ Y P).supportLabels_le_normalized _
  change Nat.card (X.ExtraSeams (LMSeams Y P S))≤D.card at hseam
  have hf : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  have hh : (Nat.card (↑S : Set (LMTrigon Y P)):ℤ)-2*q+j+2+Nat.card (X.ExtraSeams (LMSeams Y P S))≤H := by
    rw [hf]
    omega
  exact lm_literal_atlas Y P S q _ hc (X.lm_small_boundary_atlas_parameters (LMSeams Y P S) q j H hp hk hχ hd hh)

/-- Atlas in the strict merger or near-surface regime. -/
theorem lm_actual_margin_atlas (q j H J : ℕ)
    (hq : q=((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P))).card)
    (hc : (LMSupport Y P S).DualConnected) (hχ : (LMSupport Y P S).normalizedChi≤2)
    (hd : (LMSupport Y P S).freeEdges.card≤j)
    (hseam : Nat.card ((LMSupport Y P S).ExtraSeams (LMSeams Y P S))≤D.card)
    (hlo : 2*Nat.card (LMSupport Y P S).NormalVertex≤S.card+J)
    (hhi : S.card+D.card≤2*q+H) :
    let R := 3*(H+J)+j+6
    ∃ U : LiteralSphereAtlas (fun f : (↑S : Set (LMTrigon Y P))=>lmTrigonTest Y P f.val),
      U.vertexCount _≤q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount _≤2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost≤1800*nearSurfaceRoleBound q R ∧
      U.auxCount _≤78000*nearSurfaceRoleBound q R ∧
      U.labelRange _=↑(lmTrigonLabels Y P S) := by
  let X := LMSupport Y P S
  have hp : ∀ e,1≤X.degree e := by
    intro e
    obtain ⟨f,i,hi⟩ := (LMQ Y P).support_every_edge _ e
    unfold TriComplex.degree
    exact Finset.card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩⟩⟩
  have hk : q≤Nat.card X.NormalVertex := by rw [hq]; exact (LMQ Y P).supportLabels_le_normalized _
  change Nat.card (X.ExtraSeams (LMSeams Y P S))≤D.card at hseam
  have hf : Nat.card (↑S : Set (LMTrigon Y P))=S.card := by simp
  change 2*Nat.card X.NormalVertex≤S.card+J at hlo
  have hl : 2*Nat.card X.NormalVertex≤Nat.card (↑S : Set (LMTrigon Y P))+J := by rwa [hf]
  have hh : Nat.card (↑S : Set (LMTrigon Y P))+Nat.card (X.ExtraSeams (LMSeams Y P S))≤2*q+H := by
    rw [hf]; omega
  exact lm_literal_atlas Y P S q _ hc (X.lm_margin_atlas_parameters (LMSeams Y P S) q j H J hp hk hχ hd hl hh)

end RandomThresholds
