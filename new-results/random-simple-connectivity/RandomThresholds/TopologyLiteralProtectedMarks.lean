import RandomThresholds.PruningLiteralAtlasAdapter
import RandomThresholds.PlanarEnumerationProtectedMarks
import RandomThresholds.PruningLeafMarkBudget

/-! Actual protected marks for a literal original-label sphere atlas
projected to a genuine quotient simplicial complex. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace RandomThresholds.PlanarEnumeration
open Finset Classical TriComplex AbstractSimplicialComplex PreAbstractSimplicialComplex
variable {L B : Type} [DecidableEq L] [DecidableEq B] [Fintype B]
variable (test : B→Finset L) (T : LiteralSphereAtlas test)
noncomputable local instance litProtectIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance litProtectVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance litProtectFace : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance litProtectIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance litProtectOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
variable (φ : L→Fin n) (π : B→OriginalTriangle K)
variable (hProj : ∀ a,(test a).image φ=originalTriangleTest K (π a))

noncomputable def literalProtectedLabels : Finset (Fin n) :=
    (literalLost test T π).biUnion (originalTriangleTest K)

theorem literalProtectedLabels_bound : (literalProtectedLabels test T K π).card≤3*Nat.card T.lost := by
  unfold literalProtectedLabels
  have h := card_biUnion_le (s:=literalLost test T π) (t:=originalTriangleTest K)
  simp only [originalTriangleTest_card,sum_const_nat (fun _ _ => rfl)] at h
  have hL := literalLost_count test T π
  omega

include hProj in
theorem literalAtlas_protectedMarks :
    ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
      literalAux test T⊆M ∧
      (∀ jf∈M,jf.2∈literalSheet test T jf.1 ∧ jf.2.card=3) ∧
      (∀ i,CleanLeafRoles K (literalSheet test T i) (sheetMarks M i)
        (fun v=>literalProjectedLabel test T φ (i,v))) ∧
      (∀ iv∈sheetVertices (literalSheet test T),
        literalProjectedLabel test T φ iv∈literalProtectedLabels test T K π →
        ∃ f∈sheetMarks M iv.1,f∈literalSheet test T iv.1 ∧ f.card=3 ∧ iv.2∈f) ∧
      M.card≤(literalAux test T).card + 2*((sheetVertices (literalSheet test T)).card -
        ((sheetVertices (literalSheet test T)).image (literalProjectedLabel test T φ)).card)+3*Nat.card T.lost := by
  classical
  let C := literalSheet test T
  let lab := literalProjectedLabel test T φ
  let aux := literalAux test T
  let prot := literalProtectedLabels test T K π
  have hS (i : T.Index) : @IsCombinatorialSphere (Sigma T.Vertex) LinearOrder.toDecidableEq (C i) 2 := by
    have H := literalSheet_sphere test T i
    convert H using 1
  have haux (i g) (hg : g∈C i) (hc : g.card=3) (hn : (i,g)∉aux) :
      (g.image (fun v=>lab (i,v))).card=3 ∧ g.image (fun v=>lab (i,v))∈K := by
    obtain ⟨a,ha⟩ := literalSheet_projected_unmarked test T φ π (originalTriangleTest K) hProj i g hg hc hn
    rw [ha]
    exact ⟨originalTriangleTest_card K (π a),originalTriangleTest_mem K (π a)⟩
  have hauxOrig := literalSheet_aux_actual test T
  obtain ⟨M0,hM0,hM0orig,hRoles,hdup,hbudget⟩ :=
    global_clean_marks_exists K C hS aux lab haux hauxOrig
  obtain ⟨M,hM,hMorig,hMdup,hProtect,hB⟩ :=
    protect_sheet_labels C hS lab M0 prot hM0orig hdup
  have hR0 (i : T.Index) : CleanLeafRoles K (C i) (sheetMarks M i) (fun v=>lab (i,v)) := by
    refine ⟨?_,?_⟩
    · intro v hv u hu hn he
      obtain ⟨f,hf,hrest⟩ := (hRoles i).duplicate_mark v hv u hu hn he
      exact ⟨f,(mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hf)),hrest⟩
    · intro f hf hc hn
      exact (hRoles i).unmarked_face f hf hc (fun hm=>hn ((mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hm))))
  rw [sum_sheetMarks_card] at hbudget
  have hL := literalProtectedLabels_bound test T K π
  change prot.card≤3*Nat.card T.lost at hL
  refine ⟨M,hM0.trans hM,hMorig,hR0,hProtect,?_⟩
  change M.card≤aux.card+2*((sheetVertices C).card-((sheetVertices C).image lab).card)+3*Nat.card T.lost
  omega

end RandomThresholds.PlanarEnumeration
