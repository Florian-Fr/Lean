import RandomThresholds.LocalGlobalSparseRootFill

/-! Actual witness to a bounded root chart before measuring its filling.
A sparse chart can use the edge-count bound rather than the total
number of possible triangular cells. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F]
variable {X : TriComplex V E F} {r M C : ℕ}
local notation "S" => WitnessedCap X r C

theorem witnessed_null_root_chart {m : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    ∃ U : Finset V, U.card≤rootSupportBound r C m ∧
      ∃ ha : A.base∈U, ∃ q : List (Dart (X.ChartE U)),
        (X.vertexChart U).PathRel ⟨A.base,ha⟩ ⟨A.base,ha⟩ q [] ∧
          q.map (X.vertexChartMap U).dart=List.ofFn A.darts := by
  let p := (multiCap_base_simplicial S).edgePath (X.baryPath A.walk)
  have hp : edgePathLength p=2*m := by
    change edgePathLength ((multiCap_base_simplicial S).edgePath (X.baryPath A.walk))=2*m
    rw [map_edgePathLength,baryPath_length,List.length_ofFn]
  have hnull : EdgePathGroup.mk p=1 := by
    have h := congrArg (multiCap_base_simplicial S).edgePathClass (baryWord_null X hn)
    exact h
  have hl : 3≤edgePathLength p := by rw [hp]; have := A.hm; omega
  let η := circleOfLoop p hl
  have hη : η.word=(baryWord X (List.ofFn A.darts)).map Sum.inl := by
    rw [show η.word=edgeWord p from circleOfLoop_word p hl]
    change edgeWord ((multiCap_base_simplicial S).edgePath (X.baryPath A.walk))=(baryWord X (List.ofFn A.darts)).map Sum.inl
    rw [edgeWord_map,baryWord_eq_edgeWord]
  have hηnull := circleOfLoop_null p hl hnull
  obtain ⟨e,he⟩ := witnessed_global_disk_of_null hr compress supplier hM η hηnull
  have he' : e.domain.area≤globalConstant r*(2*m) := by
    apply he.trans
    have hper : edgePathLength p-3+3=2*m := by omega
    rw [hper]
  obtain ⟨B⟩ := witnessedDiskChart e
  have hB : B.support.card≤rootSupportBound r C m :=
    B.bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 he'))
  have hη' : (η.map (includeCapVertex_simplicial (witnessedInclusion (X:=X) (r:=r) (C:=C)))).word=
      capBaryWord X r (List.ofFn A.darts) := by
    rw [WeakDrawnCircle.map_word,hη,includeCapVertex_baseWord]
    rfl
  exact ⟨B.support,hB,chart_root_null B A.walk (by simp; have := A.hm; omega) hη'⟩

/-- Minimum supported face count is controlled by the actual number
of chart edges, not its potentially cubic complete face count. -/
theorem witnessed_null_root_smallFill_edges {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hedge : ∀ U : Finset V, U.card≤rootSupportBound r C m → Nat.card (X.ChartE U)≤N)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X N := by
  obtain ⟨U,hU,ha,q,hq,hproj⟩ := witnessed_null_root_chart A hr compress supplier hM hn
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  exact (X.vertexChartMap U).smallFill_of_chart_word_edge_count A hq hproj (hedge U hU)

theorem witnessed_root_word_nonnull_sparse_edges {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (metric : ConnectedChartMetricSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hedge : ∀ U : Finset V, U.card≤rootSupportBound r C m → Nat.card (X.ChartE U)≤N)
    (hno : ¬A.SmallFill X N) : WordClass.mk A.walk≠WordClass.id A.base := by
  intro h
  exact hno (witnessed_null_root_smallFill_edges A hr compress
    (chartWordDrawingSupplier_of_metric X r M metric) hM hedge (WordClass.eq_of_mk A.walk (.nil _) h))

#print axioms witnessed_null_root_chart
#print axioms witnessed_null_root_smallFill_edges
#print axioms witnessed_root_word_nonnull_sparse_edges
end
end RandomThresholds.LocalGlobal
