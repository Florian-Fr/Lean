import RandomThresholds.LowerFinalAssembly
import RandomThresholds.FlagQuotient
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex TopComb.RandomGraph LocalGlobal Pruning
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n : ℕ}
variable (K : AbstractSimplicialComplex (Fin n))
/-- The genuine loop in the geometric realization is the image of this simplicial edge path. -/
def triangleEdgePath (v : Fin 3→Fin n)
    (he : ∀ i : Fin 3,K.IsEdge (v i) (v ⟨(i.1+1)%3,by omega⟩)) :
    K.EdgePath (v 0) (v 0) :=
  .cons (he 0) (.cons (he 1) (.cons (he 2) .nil))

theorem triangleEdgePath_wordClass (v : Fin 3→Fin n) (hv : Function.Injective v)
    (he : ∀ i : Fin 3,K.IsEdge (v i) (v ⟨(i.1+1)%3,by omega⟩)) :
    originalPathClass K (triangleEdgePath K v he) =
      WordClass.mk (originalTriangleCycle K v hv he).walk := by
  have h01 : v 0 ≠ v 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (hv h)
  have h12 : v 1 ≠ v 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (hv h)
  have h20 : v 2 ≠ v 0 := fun h => (by decide : (2:Fin 3) ≠ 0) (hv h)
  simp only [triangleEdgePath,originalPathClass,WordClass.comp_id]
  rw [originalStep_distinct K h01,originalStep_distinct K h12,originalStep_distinct K h20]
  simp only [WordClass.comp_mk]
  rfl

/-- Every null cyclic representative is counted. The class is in the actual
fundamental group of the geometric realization, not the quotient. -/
def ActualNullTriangle (Y : Set (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  S∈triangleRoots n ∧ S∉Y ∧
  ∃ (v : Fin 3→Fin n) (hv : Function.Injective v)
    (he : ∀ i : Fin 3,K.IsEdge (v i) (v ⟨(i.1+1)%3,by omega⟩)),
    (∀ i,v i∈S) ∧
    K.edgePathGroupMulEquivFundamentalGroup (v 0) (EdgePathClass.mk (triangleEdgePath K v he))=1

/-- The analogous actual null square loop. The caller supplies the induced
square requirement separately; allowing additional cyclic representatives
in the predicate only strengthens a nonnull assertion. -/
def ActualNullSquare (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ C : FlagSquareData G.cliqueComplex,(∀ i,C.vertices i∈S) ∧
    G.cliqueComplex.edgePathGroupMulEquivFundamentalGroup (C.vertices 0)
      (EdgePathClass.mk (squareEdgePath _ C.vertices C.edges))=1

theorem lm_actual_null_root_certificate (Y : Set (Finset (Fin n))) (β : ℝ)
    (P : MergePartition (Fin n)) (hP : LMGoodTerminal β Y P)
    (a : LowerMetricParameters) (ha : a.LMOK (localChartCutoff n))
    (hnear : LMNearSurfaceCodeExcluded Y P (localChartCutoff n) a.q0 a.R a.ε)
    (hsmall : LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) a.B)
    (S : Finset (Fin n)) (hD : Disjoint S (partitionExceptionalLabels P))
    (hnull : ActualNullTriangle Y S) :
    Y∈lmActualRootEvent (fun n Y=>lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
      (strictClassCutoff β) (fun _=>a.lmRootSize) n S := by
  obtain ⟨hS,hAbsent,v,hv,he,hvS,hN⟩:=hnull
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  let C := originalTriangleCycle K v hv he
  have hC : ∀ i,C.vertices i∈S := hvS
  have hi := root_class_injective K P C S hC hD
  let e := K.edgePathGroupMulEquivFundamentalGroup (v 0)
  have hE : e (EdgePathClass.mk (triangleEdgePath K v he))=e (EdgePathClass.id (v 0)) := by
    rw [show EdgePathClass.id (v 0)=1 from rfl,map_one]
    exact hN
  have hW := congrArg (actualToWordClass K) (e.injective hE)
  change originalPathClass K (triangleEdgePath K v he)=WordClass.id (v 0) at hW
  rw [triangleEdgePath_wordClass K v hv he] at hW
  have hproj := C.project_null P.classLabel hi hW
  have hfill := lm_good_terminal_root_compress β Y P hP a ha hnear hsmall C hi hproj
  exact ⟨hS,hAbsent,P,hP.1.1,hP.1.2.1,hD,C,hC,hi,
    actualRootCertificate_of_null_smallFill K C P hi _ hproj hfill⟩

theorem flag_actual_null_root_project (G : SimpleGraph (Fin n))
    (P : MergePartition (Fin n)) (C : FlagSquareData G.cliqueComplex)
    (hi : Function.Injective (P.classLabel ∘ C.vertices))
    (hN : G.cliqueComplex.edgePathGroupMulEquivFundamentalGroup (C.vertices 0)
      (EdgePathClass.mk (squareEdgePath _ C.vertices C.edges))=1) :
      WordClass.mk ((C.project _ P.classLabel hi).cycle _).walk=
      WordClass.id ((C.project _ P.classLabel hi).cycle _).base := by
  let K := G.cliqueComplex
  let L := actualFlagQuotient K P.classLabel
  let SP := C.project K P.classLabel hi
  let f := actualFlagQuotient_map K P.classLabel
  let p := squareEdgePath K C.vertices C.edges
  let e := K.edgePathGroupMulEquivFundamentalGroup (C.vertices 0)
  have hE : e (EdgePathClass.mk p)=e (EdgePathClass.id (C.vertices 0)) := by
    rw [show EdgePathClass.id (C.vertices 0)=1 from rfl,map_one]
    exact hN
  have H := congrArg (f.edgePathClass) (e.injective hE)
  rw [f.edgePathClass_mk] at H
  have hId : f.edgePathClass (EdgePathClass.id (C.vertices 0)) = EdgePathClass.id (P.classLabel (C.vertices 0)) := rfl
  rw [hId] at H
  have H' := congrArg (actualToWordClass L) H
  change originalPathClass L (f.edgePath p) = WordClass.id (P.classLabel (C.vertices 0)) at H'
  change originalPathClass L (squareEdgePath L SP.vertices SP.edges) = WordClass.id (SP.vertices 0) at H'
  rw [squareEdgePath_wordClass L SP.vertices SP.injective SP.edges] at H'
  exact H'
#print axioms triangleEdgePath_wordClass
#print axioms lm_actual_null_root_certificate
#print axioms flag_actual_null_root_project
end
end RandomThresholds
