import RandomThresholds.ActualMergerProbability
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
abbrev FlagQK := actualFlagQuotient G.cliqueComplex P.classLabel
abbrev FlagQX := originalTriComplex (FlagQK G P)
abbrev FlagQFace := OriginalTriangle (FlagQK G P)

/-- Each actual image-quotient face has a chosen tested original graph
triangle, with an explicit original label for each corner. -/
structure FlagFaceLift (f : FlagQFace G P) where
  a : Fin n
  b : Fin n
  c : Fin n
  triangle : G.cliqueComplex.IsTriangle a b c
  aclass : P.classLabel a=f.val.1
  bclass : P.classLabel b=f.val.2.1
  cclass : P.classLabel c=f.val.2.2

def flagFaceLift (f : FlagQFace G P) : FlagFaceLift G P f := by
  apply Classical.choice
  obtain ⟨u,v,w,ht,hu,hv,hw⟩ :=
    actualFlagQuotient_triangle_lift G.cliqueComplex P.classLabel f.property.1.ne f.property.2.2
  exact ⟨⟨u,v,w,ht,hu,hv,hw⟩⟩

def FlagFaceLift.tests {f : FlagQFace G P} (L : FlagFaceLift G P f) : Finset (Sym2 (Fin n)) :=
  {s(L.a,L.b),s(L.b,L.c),s(L.a,L.c)}

theorem FlagFaceLift.class_ne {f : FlagQFace G P} (L : FlagFaceLift G P f) :
    P.classLabel L.a ≠ P.classLabel L.b ∧ P.classLabel L.b ≠ P.classLabel L.c ∧
      P.classLabel L.a ≠ P.classLabel L.c := by
  rw [L.aclass,L.bclass,L.cclass]
  exact ⟨f.property.1.ne,f.property.2.1.ne,(f.property.1.trans f.property.2.1).ne⟩

theorem FlagFaceLift.tests_realized {f : FlagQFace G P} (L : FlagFaceLift G P f) :
    ∀ e∈L.tests G P, e∈G.edgeSet := by
  have h := L.class_ne G P
  intro e he
  simp only [FlagFaceLift.tests,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact (mem_edgeSet G).mpr ((clique_isEdge_iff G).mp L.triangle.isEdge₁₂ |>.resolve_left
      (fun h' => h.1 (congrArg P.classLabel h')))
  · exact (mem_edgeSet G).mpr ((clique_isEdge_iff G).mp L.triangle.isEdge₂₃ |>.resolve_left
      (fun h' => h.2.1 (congrArg P.classLabel h')))
  · exact (mem_edgeSet G).mpr ((clique_isEdge_iff G).mp L.triangle.isEdge₁₃ |>.resolve_left
      (fun h' => h.2.2 (congrArg P.classLabel h')))

theorem FlagFaceLift.tests_map {f : FlagQFace G P} (L : FlagFaceLift G P f) :
    (L.tests G P).image (Sym2.map P.classLabel) =
      (univ : Finset (Fin 3)).image (fun i =>
        originalEdgeTest (FlagQK G P) ((FlagQX G P).boundary f i).1) := by
  rw [FlagFaceLift.tests]
  simp only [image_insert,image_singleton,Sym2.map_mk,L.aclass,L.bclass,L.cclass]
  ext e
  simp only [mem_insert,mem_singleton,mem_image,mem_univ,true_and]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Distinct original graph edge tests, taking the union over all actual
chosen trigon lifts. No assumption that adjacent quotient faces use the
same actual edge representative is made. -/
def flagActualTests (S : Finset (FlagQFace G P)) : Finset (Sym2 (Fin n)) :=
  S.biUnion fun f => (flagFaceLift G P f).tests G P

theorem flagActualTests_realized (S : Finset (FlagQFace G P)) :
    ∀ e∈flagActualTests G P S,e∈G.edgeSet := by
  intro e he
  obtain ⟨f,_,hf⟩ := mem_biUnion.mp he
  exact (flagFaceLift G P f).tests_realized G P e hf

theorem flagActualTests_notDiag (S : Finset (FlagQFace G P)) :
    ∀ e∈flagActualTests G P S,¬e.IsDiag := by
  intro e he
  exact SimpleGraph.not_isDiag_of_mem_edgeSet G (flagActualTests_realized G P S e he)

/-- Each distinct quotient support edge has an original tested representative,
even if several original edge tests project to it. -/
theorem flagActualTests_quotient_edges_covered (S : Finset (FlagQFace G P))
    (e : (FlagQX G P).SupportEdge (↑S : Set (FlagQFace G P))) :
    originalEdgeTest (FlagQK G P) e.val ∈ (flagActualTests G P S).image (Sym2.map P.classLabel) := by
  obtain ⟨f,hf,i,hi⟩ := e.property
  rw [← hi]
  have hm : originalEdgeTest (FlagQK G P) ((FlagQX G P).boundary f i).1 ∈
      ((flagFaceLift G P f).tests G P).image (Sym2.map P.classLabel) := by
    rw [(flagFaceLift G P f).tests_map G P]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨f,hf,ha⟩,ha'⟩

theorem flagActualTests_count_ge_edges (S : Finset (FlagQFace G P)) :
    Nat.card ((FlagQX G P).SupportEdge (↑S : Set (FlagQFace G P))) ≤ (flagActualTests G P S).card := by
  let T := (flagActualTests G P S).image (Sym2.map P.classLabel)
  let f : (FlagQX G P).SupportEdge (↑S : Set (FlagQFace G P)) → {e // e∈T} :=
    fun e => ⟨originalEdgeTest (FlagQK G P) e.val, flagActualTests_quotient_edges_covered G P S e⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (originalEdgeTest_injective (FlagQK G P) (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective f hf).trans (by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact card_image_le)

theorem flagLift_corner_mem_support (S : Set (FlagQFace G P)) (f : S) (i : Fin 3) :
    (FlagQX G P).start ((FlagQX G P).boundary f.val i) ∈ (FlagQX G P).supportLabels S :=
  ((FlagQX G P).supportLabels_mem_iff S _).mpr
    ⟨⟨_,f.val,f.property,i,rfl⟩,((FlagQX G P).boundary f.val i).2,rfl⟩

theorem flagLift_edge_support_inside (S : Set (FlagQFace G P)) (f : S)
    (L : FlagFaceLift G P f.val)
    {e : Sym2 (Fin n)} (he : e∈L.tests G P) {v : Fin n} (hv : v∈e.toFinset) :
    P.classLabel v ∈ (FlagQX G P).supportLabels S := by
  have ha : P.classLabel L.a ∈ (FlagQX G P).supportLabels S :=
    L.aclass.symm ▸ flagLift_corner_mem_support G P S f 0
  have hb : P.classLabel L.b ∈ (FlagQX G P).supportLabels S :=
    L.bclass.symm ▸ flagLift_corner_mem_support G P S f 1
  have hc : P.classLabel L.c ∈ (FlagQX G P).supportLabels S :=
    L.cclass.symm ▸ flagLift_corner_mem_support G P S f 2
  simp only [FlagFaceLift.tests,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
  · rcases hv with rfl|rfl
    · exact ha
    · exact hb
  · rcases hv with rfl|rfl
    · exact hb
    · exact hc
  · rcases hv with rfl|rfl
    · exact ha
    · exact hc

theorem flagLift_edge_crosses {f : FlagQFace G P} (L : FlagFaceLift G P f)
    {e : Sym2 (Fin n)} (he : e∈L.tests G P)
    (A : Finset (Fin n)) (hA : A∈P.blocks) :
    ¬ e.toFinset ⊆ A := by
  intro h
  have H (u v : Fin n) (hu : u∈A) (hv : v∈A) : P.classLabel u=P.classLabel v :=
    (P.classLabel_eq_iff u v).mpr ((P.block_unique hA hu).trans (P.block_unique hA hv).symm)
  have hc := L.class_ne G P
  simp only [FlagFaceLift.tests,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact hc.1 (H _ _ (h (by simp [Sym2.toFinset_mk_eq])) (h (by simp [Sym2.toFinset_mk_eq])))
  · exact hc.2.1 (H _ _ (h (by simp [Sym2.toFinset_mk_eq])) (h (by simp [Sym2.toFinset_mk_eq])))
  · exact hc.2.2 (H _ _ (h (by simp [Sym2.toFinset_mk_eq])) (h (by simp [Sym2.toFinset_mk_eq])))

/-- Actual original flag test locality and non-overlap at a merge node,
with all distinct edge representatives retained. -/
theorem flagActualTests_local_crossing (S : Finset (FlagQFace G P)) :
    let F := P.blocksUsed ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P)))
    ∀ e∈flagActualTests G P S,e.toFinset⊆mergeUnion F ∧ ∀ A∈F,¬e.toFinset⊆A := by
  dsimp only
  let F := P.blocksUsed ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P)))
  intro e he
  obtain ⟨f,hf,he'⟩ := mem_biUnion.mp he
  let L := flagFaceLift G P f
  refine ⟨?_,?_⟩
  · intro v hv
    have hv' := flagLift_edge_support_inside G P (↑S : Set _) ⟨f,hf⟩ L he' hv
    exact mem_biUnion.mpr ⟨P.block (P.classLabel v),mem_image.mpr ⟨_,hv',rfl⟩,
      (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v⟩
  · intro A hA
    exact flagLift_edge_crosses G P L he' A (P.blocksUsed_subset _ hA)

end RandomThresholds
