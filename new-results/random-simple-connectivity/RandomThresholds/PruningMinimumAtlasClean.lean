import RandomThresholds.PruningLiteralMinimumMarks
import RandomThresholds.PruningFinitePureComponent
import RandomThresholds.LocalGlobalMinimumBridge
import RandomThresholds.LocalGlobalAmbientCompression

namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
open PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance MinimumAtlasCleanLocalInst1 : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance MinimumAtlasCleanLocalInst2 : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable (U : Finset (Fin n)) (T : FaceState ((FlagQX G P).vertexChart U).incident)
variable [Fintype (ChartV U)] [Fintype ((FlagQX G P).ChartE U)] [Fintype ((FlagQX G P).ChartF U)]
variable [Nonempty (ChartV U)] [Nonempty ((FlagQX G P).ChartE U)]
variable (c : PureClass ((FlagQX G P).vertexChart U) T)

abbrev minFinSupport := relabelPureFaces (chartFinRelabel (FlagQK G P) U).symm T c

theorem minFinSupport_ambient :
    (↑(finFlagPureFaces G P U (minFinSupport G P U T c)) : Set (FlagQFace G P)) =
      ambientPureFaceSet (FlagQX G P) U T c := by
  ext f
  change f∈finFlagPureFaces G P U _ ↔ _
  unfold finFlagPureFaces ambientPureFaceSet TriComplex.chartFaceImage stateFaceImage pureFaceSet
  constructor
  · intro hf
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨z,hz,he⟩ := (relabelPureFaces_mem _ T c d).mp hd
    refine ⟨z.1,⟨z,hz,rfl⟩,?_⟩
    rw [← he]
    change z.1.1 = ((chartFinRelabel (FlagQK G P) U).face
      ((chartFinRelabel (FlagQK G P) U).symm.face z.1)).1
    rw [show (chartFinRelabel (FlagQK G P) U).symm.face = (chartFinRelabel (FlagQK G P) U).face.symm from rfl,
      Equiv.apply_symm_apply]
  · rintro ⟨d,⟨z,hz,rfl⟩,rfl⟩
    let y := (chartFinRelabel (FlagQK G P) U).symm.face z.1
    refine mem_image.mpr ⟨y,(relabelPureFaces_mem _ T c _).mpr ⟨z,hz,rfl⟩,?_⟩
    change ((chartFinRelabel (FlagQK G P) U).face y).1=z.1.1
    exact congrArg Subtype.val ((chartFinRelabel (FlagQK G P) U).face.apply_symm_apply z.1)


variable [Nonempty (Fin n)] [Nonempty (OriginalEdge (FlagQK G P))]
/-- Every literal atlas with precisely the original support's test labels
has marked irreducible leaves, with the minimum-word mark allowance. -/
def FlagMinimumCleanFinite (S : Finset (FlagQFace G P)) (j : ℕ) : Prop :=
  letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
  ∀ A : LiteralSphereAtlas (fun f : ↑S => flagLiftFaceTest G P f.1),
    A.labelRange _ = ↑(flagTestLabels G P S) →
    letI : Fintype A.Index := @Fintype.ofFinite _ A.finiteIndex
    letI : ∀ i,Fintype (A.Vertex i) := fun i=>@Fintype.ofFinite _ (A.finiteVertex i)
    letI : DecidableEq A.Index := Classical.decEq _
    letI : LinearOrder (Sigma A.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    ∃ marks : Finset (A.Index×Finset (Sigma A.Vertex)),
      literalAux _ A⊆marks ∧
      (∀ p∈marks,p.2∈literalSheet _ A p.1 ∧ p.2.card=3) ∧
      (∀ i r trees,Represents (literalSheet _ A i) r trees → LeavesHit (sheetMarks marks i) trees) ∧
      marks.card≤QuotientClean.literalMarkedBudget _ A P.classLabel+2*j

def FlagMinimumClean (S : Set (FlagQFace G P)) (j : ℕ) : Prop :=
  letI : Fintype S := Fintype.ofFinite _
  FlagMinimumCleanFinite G P S.toFinset j

variable {a : ChartV U} {w : List (Dart ((FlagQX G P).ChartE U))}
theorem minimum_clean_finite (hT : MinimalNullState ((FlagQX G P).vertexChart U) a w T) :
    FlagMinimumCleanFinite G P (finFlagPureFaces G P U (minFinSupport G P U T c)) (w.length+1) := by
  classical
  let C := minFinSupport G P U T c
  let S := finFlagPureFaces G P U C
  let g := (chartFinRelabel (FlagQK G P) U).symm
  let N := hT.toMinimumNullState.relabel g
  letI : Nonempty (Fin U.card) := ⟨g.vertex a⟩
  intro A hA
  letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
  letI : Fintype A.Index := @Fintype.ofFinite _ A.finiteIndex
  letI : ∀ i,Fintype (A.Vertex i) := fun i=>@Fintype.ofFinite _ (A.finiteVertex i)
  letI : ∀ i,Fintype (A.Face i) := fun i=>@Fintype.ofFinite _ (A.finiteFace i)
  letI : DecidableEq A.Index := Classical.decEq _
  letI : LinearOrder (Sigma A.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let test := fun f : ↑S => flagLiftFaceTest G P f.1
  let π := finFlagPureFaceBack G P U C
  let φ := finFlagOriginalLabel P U
  have hC : C⊆N.state.faces := relabelPureFaces_subset g T c
  have hAdj : ∀ f ∈ C, ∀ h ∈ N.state.faces, ∀ e,
      (FinFlagX G P U).incident e f → (FinFlagX G P U).incident e h → h ∈ C :=
    relabelPureFaces_adjacency g T c
  have hProj : ∀ f : ↑S,(test f).image φ=originalTriangleTest (FinFlagK G P U) (π f) :=
    finFlagPure_face_project G P U C
  have hOld : ∀ f : ↑S,π f∈C := fun f=>(finFlagPureFaceBack_spec G P U C f).1
  have hCover : ∀ f ∈ C, ∃ v : ↑S,π v=f := finFlagPureFaceBack_surj G P U C
  have hOrig : ∀ f : ↑S,test f∈G.cliqueComplex := fun f=>finFlagLiftFaceTest_mem G P f.1
  have hCap : ∀ s : Finset (Fin n),s∈G.cliqueComplex →
      (↑s : Set (Fin n))⊆A.labelRange test → s.image φ∈FinFlagK G P U := by
    intro s hs hsub
    apply finFlagPure_cap_transfer G P U C s hs
    intro v hv
    have hh := hsub hv
    rw [hA] at hh
    exact hh
  obtain ⟨marks,hma,hmr,hmhit,hmb⟩ :=
    QuotientClean.literalAtlas_component_minimum_marks G test A N C hC hAdj φ π hProj hOld hCover hOrig hCap
  refine ⟨marks,hma,hmr,hmhit,?_⟩
  have hcard : ((sheetVertices (literalSheet test A)).image
      (literalProjectedLabel test A φ)).card =
      ((sheetVertices (literalSheet test A)).image (literalProjectedLabel test A P.classLabel)).card := by
    rw [← card_image_of_injective _ (chartFinEmbedding U).injective,image_image]
    apply congrArg Finset.card
    apply image_congr
    intro x hx
    -- only the roles of genuine atlas vertices occur; all labels are in its range.
    change chartFinEmbedding U (φ (literalLabel test A x)) = P.classLabel (literalLabel test A x)
    apply finFlagOriginalLabel_spec
    apply finFlagPureTestLabel_class_mem G P U C
    have hh : literalLabel test A x ∈ A.labelRange test := by exact ⟨x.2,rfl⟩
    rw [hA] at hh
    exact hh
  change marks.card ≤ QuotientClean.literalMarkedBudget test A P.classLabel+2*(w.length+1)
  unfold QuotientClean.literalMarkedBudget at hmb ⊢
  rw [← hcard]
  rw [List.length_map] at hmb
  omega

omit [Fintype (ChartV U)] [Fintype ((FlagQX G P).ChartE U)] [Fintype ((FlagQX G P).ChartF U)]
  [Nonempty (ChartV U)] [Nonempty ((FlagQX G P).ChartE U)] in
theorem flag_localMinimumCleanBound (r M : ℕ) :
    LocalMinimumCleanBound (FlagQX G P) r M (FlagMinimumClean G P) := by
  classical
  intro U hU a w hw T hT c
  letI : Nonempty (ChartV U) := ⟨a⟩
  letI : Nonempty ((FlagQX G P).ChartE U) := by
    obtain ⟨f,_⟩ := Quotient.mk_surjective c
    exact ⟨((FlagQX G P).vertexChart U).boundary f.1 0 |>.1⟩
  have hfin := minimum_clean_finite G P U T c hT
  unfold FlagMinimumClean
  letI : Fintype (ambientPureFaceSet (FlagQX G P) U T c) := Fintype.ofFinite _
  have heq := minFinSupport_ambient G P U T c
  have heq' : (ambientPureFaceSet (FlagQX G P) U T c).toFinset =
      finFlagPureFaces G P U (minFinSupport G P U T c) := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    exact heq.symm
  rw [heq']
  exact hfin

#print axioms flag_localMinimumCleanBound
#print axioms minFinSupport_ambient
#print axioms minimum_clean_finite
end
end RandomThresholds.Pruning
