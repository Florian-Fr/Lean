import RandomThresholds.TopologyFlagSmallBoundaryCode
import RandomThresholds.PlanarEnumerationMod2Catalogue
import RandomThresholds.PruningQuotientCap

/-! Genuine actual mod-two minimum support charts admit true projected
caps, because their coherent original lifts lie in the original flag
graph, not because the quotient is flag. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex AbstractSimplicialComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
noncomputable local instance mod2FlagCodeEdge : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
noncomputable local instance mod2FlagCodeFace : Fintype (FlagQFace G P) := Fintype.ofFinite _
variable {x : FlagQFace G P→ZMod 2} {z : OriginalEdge (FlagQK G P)→ZMod 2}

theorem flag_lift_test_mem_clique (f : FlagQFace G P) : flagLiftFaceTest G P f∈G.cliqueComplex := by
  let L := flagFaceLift G P f
  obtain ⟨t,ht,ha,hb,hc⟩ := G.cliqueComplex.isTriangle_iff.mp L.triangle
  exact (G.cliqueComplex.isRelLowerSet_faces ht).2 (by
    change ({L.a,L.b,L.c}:Finset (Fin n))⊆t
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb,hc⟩) (by unfold flagLiftFaceTest; simp)

variable (S : Finset (FlagQFace G P))
noncomputable local instance mod2FlagSupportFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance mod2FlagSupportEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance mod2FlagSupportVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _
variable (T : LiteralSphereAtlas (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
noncomputable local instance mod2FlagAtlasIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance mod2FlagAtlasVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance mod2FlagAtlasIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance mod2FlagAtlasOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem flag_mod2_atlas_mark_chooser
    (N : (FlagQX G P).IsMinimumMod2Fill z x) (hS : S=mod2FillSupport x)
    (hRange : T.labelRange _=↑(flagTestLabels G P S)) {R : ℕ}
    (hV : T.vertexCount _≤flagSupportQ G P S+21200*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (hAux : T.auxCount _≤78000*nearSurfaceRoleBound (flagSupportQ G P S) R)
    (_hLost : Nat.card T.lost≤1800*nearSurfaceRoleBound (flagSupportQ G P S) R) :
    ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
      (∀ p∈M,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) ∧
      (∀ i r trees,Represents (literalSheet _ T i) r trees→LeavesHit (sheetMarks M i) trees) ∧
      M.card≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by
  let lab := literalProjectedLabel _ T P.classLabel
  have hProj (a : (↑S : Set (FlagQFace G P))) :=
    flagLiftFaceTest_projection G P a.val
  have haux : ∀ i f,f∈literalSheet _ T i → f.card=3 → (i,f)∉literalAux _ T →
      ∃ F∈mod2FillSupport x,originalTriangleTest (FlagQK G P) F=f.image (fun v=>lab (i,v)) := by
    intro i f hf hf3 hn
    obtain ⟨a,he⟩ := literalSheet_projected_unmarked _ T P.classLabel Subtype.val
      (originalTriangleTest (FlagQK G P)) hProj i f hf hf3 hn
    exact ⟨a.val,hS ▸ a.property,he.symm⟩
  have hCap : ∀ i r tree, Represents (literalSheet _ T i) r tree → ∀ b, LeafIn b tree →
      (∀ f∈b.sphere, f.card=3 → (i,f)∉literalAux _ T) →
      Set.InjOn (fun v=>lab (i,v)) b.sphere.vertices →
      (∀ e∈b.sphere, e.card=2 → e.image (fun v=>lab (i,v))∈FlagQK G P) →
      b.root.image (fun v=>lab (i,v))∈FlagQK G P := by
    intro i r tree htree b hb hclean _ _
    apply clean_actual_quotient_cap G P.classLabel (fun v=>literalLabel _ T (i,v)) htree hb
    · intro f hf hf3 hn
      exact hclean f hf hf3 ((mem_sheetMarks _ _ _).mp hn)
    · intro f hf hf3 hn
      obtain ⟨a,he⟩ := literalSheet_unmarked_original _ T i f hf hf3
        (fun h=>hn ((mem_sheetMarks _ _ _).mpr h))
      rw [he]
      exact flag_lift_test_mem_clique G P a.val
  obtain ⟨M,_,hOrig,hHit,hBudget⟩ := mod2_marked_sheet_familyK N (literalSheet _ T)
    (fun i=>QuotientClean.sphere_change_decEq (literalSheet_sphere _ T i)) lab
    (literalAux _ T) (literalSheet_aux_actual _ T) haux hCap
  rw [sum_sheetMarks_card] at hBudget
  have hQ := flagLiteral_projected_distinct_roles G P S T hRange
  have hCount := literalSheet_vertexCount _ T
  have hA := literalSheet_auxCount _ T
  change ((sheetVertices (literalSheet _ T)).image lab).card=flagSupportQ G P S at hQ
  exact ⟨M,hOrig,hHit,by omega⟩

theorem flag_mod2_minimum_marked_code
    (N : (FlagQX G P).IsMinimumMod2Fill z x) (hS : S=mod2FillSupport x)
    (j H : ℕ)
    (hc : (FlagSupport G P S).DualConnected)
    (hχ : (FlagSupport G P S).normalizedChi≤1)
    (hd : (FlagSupport G P S).freeEdges.card≤j)
    (hm : ((flagActualTests G P S).card : ℤ)=3*(flagSupportQ G P S : ℤ)-j-3+H) :
    ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      (126000*nearSurfaceRoleBound (flagSupportQ G P S) (H+j+1)),
    ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val) := by
  obtain ⟨U⟩ := flag_actual_small_boundary_safe_atlas G P S j H hc hχ hd hm
  have hχ' : (FlagSupport G P S).normalizedChi≤2 := hχ.trans (by decide)
  apply U.bounded_marked_code_chooser G P S (by omega) j (by omega) hχ' hd _ le_rfl
  intro r trees htree
  obtain ⟨M,hOrig,hHit,hBudget⟩ := flag_mod2_atlas_mark_chooser G P S U.atlas N hS
    U.label_range U.vertex_bound U.aux_bound U.lost_bound
  exact ⟨M,hOrig,fun i=>hHit i (r i) (trees i) (htree i),hBudget⟩

end
end RandomThresholds
