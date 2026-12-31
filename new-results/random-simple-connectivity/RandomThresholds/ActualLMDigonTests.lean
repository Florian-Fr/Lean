import RandomThresholds.ActualLMTests
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
noncomputable local instance : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMTrigon Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMDigon Y P) := Fintype.ofFinite _

/-- A corner of a triangular cell belongs to one of any two distinct sides. -/
theorem corner_on_two_sides {V E F : Type} (X : TriComplex V E F) (f : F)
    (i j l : Fin 3) (hij : i≠j) :
    ∃ k : Fin 3, (k=i ∨ k=j) ∧ ∃ b : Bool,
      X.endpoint (X.boundary f k).1 b=X.start (X.boundary f l) := by
  by_cases hli : l=i
  · exact ⟨l,Or.inl hli,(X.boundary f l).2,rfl⟩
  by_cases hlj : l=j
  · exact ⟨l,Or.inr hlj,(X.boundary f l).2,rfl⟩
  let k : Fin 3 := l+2
  have hk : k=i ∨ k=j := by
    dsimp [k]
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp_all
  have he : k+1=l := by dsimp [k]; fin_cases l <;> decide
  refine ⟨k,hk,!(X.boundary f k).2,?_⟩
  change X.finish (X.boundary f k) = _
  rw [X.finish_boundary_cycle,he]

theorem folded_endpoint_class_of_cross {V E F C : Type} (X : TriComplex V E F)
    (cls : V → C) [LinearOrder C] (e : X.CrossEdge cls) (b : Bool) :
    ∃ s : Bool, X.foldedEndpoint cls (X.foldEdge cls e) s = cls (X.endpoint e.val b) := by
  have hlt : cls (X.endpoint e.val false) < cls (X.endpoint e.val true) ∨
      cls (X.endpoint e.val true) < cls (X.endpoint e.val false) := lt_or_gt_of_ne e.property
  rcases hlt with h|h <;> cases b
  · exact ⟨false,by change min _ _ = _; exact min_eq_left h.le⟩
  · exact ⟨true,by change max _ _ = _; exact max_eq_right h.le⟩
  · exact ⟨true,by change max _ _ = _; exact max_eq_left h.le⟩
  · exact ⟨false,by change min _ _ = _; exact min_eq_right h.le⟩

/-- In a genuine digon test above a selected folded edge, every original
vertex projects into the two endpoint classes of that genuine edge. -/
theorem lmDigonTest_labeled_inside (S : Set (LMTrigon Y P))
    (g : LMDigon Y P)
    (hg : ∃ e : (LMQ Y P).SupportEdge S,
      (LMX Y).foldEdge P.classLabel ((LMX Y).digonTestFirst P.classLabel g) = e.val)
    {v : Fin n} (hv : v∈lmDigonTest Y P g) :
    P.classLabel v ∈ (LMQ Y P).supportLabels S := by
  let X := LMX Y
  let Q := LMQ Y P
  let a := X.digonTestFirst P.classLabel g
  let b := X.digonTestSecond P.classLabel g
  obtain ⟨e,he⟩ := hg
  have he' : X.foldEdge P.classLabel b = e.val :=
    (X.test_fold_same P.classLabel g).symm.trans he
  have Hw := X.digonTest_witness P.classLabel g
  obtain ⟨_,_,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := Hw
  have H : ∃ l : Fin 3, X.start (X.boundary g.val l)=v := by
    simp only [lmDigonTest,originalTriangleTest,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨l,rfl⟩ := H
  obtain ⟨s,hs,u,hu⟩ := corner_on_two_sides X g.val i j l hij
  apply (Q.supportLabels_mem_iff S _).mpr
  rcases hs with rfl|rfl
  · have ha : X.endpoint a.val u = X.start (X.boundary g.val l) := hi ▸ hu
    obtain ⟨z,hz⟩ := folded_endpoint_class_of_cross X P.classLabel a u
    change X.foldEdge P.classLabel a=e.val at he
    rw [he,ha] at hz
    exact ⟨e,z,hz⟩
  · have hb : X.endpoint b.val u = X.start (X.boundary g.val l) := hj ▸ hu
    obtain ⟨z,hz⟩ := folded_endpoint_class_of_cross X P.classLabel b u
    rw [he',hb] at hz
    exact ⟨e,z,hz⟩

theorem lmDigonTest_crosses (g : LMDigon Y P)
    (A : Finset (Fin n)) (hA : A ∈ P.blocks) :
    ¬ lmDigonTest Y P g ⊆ A := by
  intro h
  let X := LMX Y
  let a := X.digonTestFirst P.classLabel g
  have H := X.digonTest_witness P.classLabel g
  obtain ⟨_,_,i,j,k,_,_,_,hi,_,_⟩ := H
  have hmem (u : Bool) : X.endpoint a.val u ∈ lmDigonTest Y P g := by
    rw [← hi]
    fin_cases i <;> cases u <;> simp [X,lmDigonTest,originalTriangleTest,actualLMTriComplex,originalTriComplex,originalBoundary,originalEndpoint]
  have h0 := h (hmem false)
  have h1 := h (hmem true)
  apply a.property
  exact (P.classLabel_eq_iff _ _).mpr ((P.block_unique hA h0).trans (P.block_unique hA h1).symm)

/-- Every original test in the actual trigon/digon family lies on original
labels inside the union of precisely the support's selected classes. -/
theorem lmActualTests_local_crossing (S : Finset (LMTrigon Y P)) (D : Finset (LMDigon Y P))
    (hD : ∀ g∈D, ∃ e : (LMQ Y P).SupportEdge (↑S : Set (LMTrigon Y P)),
      (LMX Y).foldEdge P.classLabel ((LMX Y).digonTestFirst P.classLabel g)=e.val) :
    let F := P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)))
    ∀ t∈lmActualTests Y P S D,t⊆mergeUnion F ∧ ∀ A∈F,¬t⊆A := by
  dsimp only
  let F := P.blocksUsed ((LMQ Y P).supportLabels (↑S : Set (LMTrigon Y P)))
  intro t ht
  rcases mem_union.mp ht with h|h
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    refine ⟨?_,?_⟩
    · intro v hv
      have hv' := lmTrigonTest_labeled_inside Y P (↑S : Set _) ⟨f,hf⟩ hv
      exact mem_biUnion.mpr ⟨P.block (P.classLabel v),mem_image.mpr ⟨_,hv',rfl⟩,
        (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v⟩
    · intro A hA
      exact lmTrigonTest_crosses Y P (↑S : Set _) ⟨f,hf⟩ A (P.blocksUsed_subset _ hA)
  · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    refine ⟨?_,?_⟩
    · intro v hv
      have hv' := lmDigonTest_labeled_inside Y P (↑S : Set _) g (hD g hg) hv
      exact mem_biUnion.mpr ⟨P.block (P.classLabel v),mem_image.mpr ⟨_,hv',rfl⟩,
        (P.block_unique (P.block_mem v) (P.classLabel_mem v)).symm ▸ P.mem_block v⟩
    · intro A hA
      exact lmDigonTest_crosses Y P g A (P.blocksUsed_subset _ hA)

end RandomThresholds
