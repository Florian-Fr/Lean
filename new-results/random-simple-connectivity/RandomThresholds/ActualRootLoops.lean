import RandomThresholds.LowerRootCycle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex TopComb.RandomGraph SimpleGraph

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

def originalTriangleCycle (v : Fin 3 → Fin n) (hv : Function.Injective v)
    (he : ∀ i : Fin 3, K.IsEdge (v i) (v ⟨(i.1+1)%3,by omega⟩)) :
    (originalTriComplex K).ActualCycle 3 := by
  let d (i : Fin 3) := originalDart K (fun h => by
    have H := congrArg Fin.val (hv h)
    change i.1=(i.1+1)%3 at H
    omega) (he i)
  refine ⟨by omega,v,hv,d,?_,?_,v 0,?_⟩
  · intro i
    exact originalDart_start K _ _
  · intro i
    exact originalDart_finish K _ _
  · have hs (i : Fin 3) := originalDart_start K (he:=he i)
    have ht (i : Fin 3) := originalDart_finish K (he:=he i)
    have h0 := Walk.single (X:=originalTriComplex K) (d 0)
    have h1 := Walk.single (X:=originalTriComplex K) (d 1)
    have h2 := Walk.single (X:=originalTriComplex K) (d 2)
    simp only [d, originalDart_start,originalDart_finish] at h0 h1 h2
    change (originalTriComplex K).Walk (v 0) (v 1) [_] at h0
    change (originalTriComplex K).Walk (v 1) (v 2) [_] at h1
    change (originalTriComplex K).Walk (v 2) (v 0) [_] at h2
    simpa [List.ofFn_succ] using (h0.append h1).append h2

def originalSquareCycle (v : Fin 4 → Fin n) (hv : Function.Injective v)
    (he : ∀ i : Fin 4, K.IsEdge (v i) (v ⟨(i.1+1)%4,by omega⟩)) :
    (originalTriComplex K).ActualCycle 4 := by
  let d (i : Fin 4) := originalDart K (fun h => by
    have H := congrArg Fin.val (hv h)
    change i.1=(i.1+1)%4 at H
    omega) (he i)
  refine ⟨by omega,v,hv,d,?_,?_,v 0,?_⟩
  · intro i
    exact originalDart_start K _ _
  · intro i
    exact originalDart_finish K _ _
  · have h0 := Walk.single (X:=originalTriComplex K) (d 0)
    have h1 := Walk.single (X:=originalTriComplex K) (d 1)
    have h2 := Walk.single (X:=originalTriComplex K) (d 2)
    have h3 := Walk.single (X:=originalTriComplex K) (d 3)
    simp only [d, originalDart_start,originalDart_finish] at h0 h1 h2 h3
    change (originalTriComplex K).Walk (v 0) (v 1) [_] at h0
    change (originalTriComplex K).Walk (v 1) (v 2) [_] at h1
    change (originalTriComplex K).Walk (v 2) (v 3) [_] at h2
    change (originalTriComplex K).Walk (v 3) (v 0) [_] at h3
    simpa [List.ofFn_succ] using ((h0.append h1).append h2).append h3

/-- The ordered induced four-cycle is an actual original dart loop. -/
theorem flag_root_actual_cycle (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : S ∈ squareCopies G) :
    ∃ C : (actualFlagTriComplex G).ActualCycle 4, ∀ i, C.vertices i ∈ S := by
  have hs := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  let v := (S.orderEmbOfFin hs).toEmbedding
  have hmap : univ.map v = S := map_orderEmbOfFin S hs
  have hInd : Induced squarePattern G v := by
    have h := (mem_filter.mp hS).2
    rw [cpEvent_eq squarePattern hs] at h
    exact h
  have he (i : Fin 4) : G.cliqueComplex.IsEdge (v i) (v ⟨(i.1+1)%4,by omega⟩) := by
    apply (clique_isEdge_iff G).mpr
    right
    apply (hInd i _).mpr
    change i.val % 2 ≠ ((i.val+1)%4)%2
    omega
  let C := originalSquareCycle G.cliqueComplex v v.injective he
  refine ⟨C,?_⟩
  intro i
  rw [← hmap]
  exact mem_map.mpr ⟨i,mem_univ i,rfl⟩

/-- Every three distinct labels in LM give the actual loop, even if the
triangular two-face is absent. -/
theorem lm_root_actual_cycle (Y : Set (Finset (Fin n))) {S : Finset (Fin n)}
    (hS : S ∈ triangleRoots n) :
    ∃ C : (actualLMTriComplex Y).ActualCycle 3, ∀ i, C.vertices i ∈ S := by
  have hs := (mem_powersetCard.mp hS).2
  let v := (S.orderEmbOfFin hs).toEmbedding
  have hmap : univ.map v = S := map_orderEmbOfFin S hs
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  have he (i : Fin 3) : K.IsEdge (v i) (v ⟨(i.1+1)%3,by omega⟩) := by
    apply (K.isEdge_iff).mpr
    refine ⟨{v i,v ⟨(i.1+1)%3,by omega⟩},?_,by simp,by simp⟩
    apply (TopComb.LinialMeshulam.mem_lmSimplicial (by omega)).mpr
    exact ⟨insert_nonempty _ _, Or.inl (by exact card_le_two)⟩
  let C := originalTriangleCycle K v v.injective he
  refine ⟨C,?_⟩
  intro i
  rw [← hmap]
  exact mem_map.mpr ⟨i,mem_univ i,rfl⟩

/-- The genuine quotient preserves every root vertex outside the exceptional
set selected by the adaptive merger. -/
theorem root_class_injective {m : ℕ} (P : MergePartition (Fin n))
    (C : (originalTriComplex K).ActualCycle m)
    (S : Finset (Fin n)) (hC : ∀ i,C.vertices i ∈ S)
    (hD : Disjoint S (partitionExceptionalLabels P)) :
    Function.Injective (P.classLabel ∘ C.vertices) := by
  intro i j h
  change P.classLabel (C.vertices i) = P.classLabel (C.vertices j) at h
  rw [P.classLabel_of_nonexceptional (fun h => Finset.disjoint_left.mp hD (hC i) h),
    P.classLabel_of_nonexceptional (fun h => Finset.disjoint_left.mp hD (hC j) h)] at h
  exact C.vertices_inj h

/-- Nontriviality of the actual projected root class proves nontriviality of
the genuine fundamental group of the original random-complex realization. -/
theorem fundamentalGroup_nontrivial_of_projected_root {m : ℕ}
    (P : MergePartition (Fin n)) (C : (originalTriComplex K).ActualCycle m)
    (hc : Function.Injective (P.classLabel ∘ C.vertices))
    (hn : WordClass.mk (C.project P.classLabel hc).walk ≠
      WordClass.id (C.project P.classLabel hc).base) :
    Nontrivial (FundamentalGroup K.Realization (AbstractSimplicialComplex.vertex K C.base)) := by
  apply fundamentalGroup_nontrivial_of_wordClass K C.base
  exact ⟨⟨WordClass.mk C.walk,WordClass.id C.base,fun h => hn (C.project_null P.classLabel hc h)⟩⟩

end RandomThresholds
