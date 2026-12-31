import RandomThresholds.LocalGlobalWitnessBack

/-! The corrected, noncircular local-to-global theorem. The ambient
cap family consists only of locally witnessed bounded loops;
compression is invoked only inside already small charts. The
larger chart cap target used internally has its permitted loops
mapped back to the locally witnessed ambient family. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning Finset
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {r M C b : ℕ}
local notation "S" => WitnessedCap X r C
local notation "T" => shortNullCap (K:=X.barycentric) r
variable {γ : WeakDrawnCircle (multiCapComplex (WitnessedCap X r C)) b}
variable {d : WeakDrawnDisk γ}

theorem witnessed_chart_coarse (B : CappedDiskChart X (witnessedOldDisk d) C) (hr : 1≤r)
    (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : B.support.card≤M) :
    γ.minimumArea≤coarseConstant r*(b+3) := by
  let Y := X.vertexChart B.support
  let hf := idSimplicial Y.barycentric
  have hinc (c : CapIndex Y.barycentric) (hc : shortNullCap r c) :
      B.localCapPred (c.map hf) := by
    rw [show c.map hf=c from c.map_id]
    exact (B.localCapPred_iff c).mpr hc
  have hs (a : ChartV B.support) (w : List (Dart (X.ChartE B.support)))
      (hw : Y.PathRel a a w []) (hl : 2≤w.length) :
      WordDrawing (multiCapComplex B.localCapPred) ((baryWord Y w).map Sum.inl) ((5*r+8)*(w.length+1)) := by
    have h := supplier B.support hM a w hw hl
    have h' := WordDrawing.map (multiCap_map_simplicial_functor hf hinc) h
    rw [capFunctor_boundary,List.map_id] at h'
    exact h'
  let p := B.restrictedCircle.edgeLoop
  have hp : EdgePathGroup.mk p=1 := B.restrictedDisk.boundary_null
  have hp_len : edgePathLength p=b+3 := B.restrictedCircle.edgeLoop_length
  have h := coarse_loop_of_wordDrawings Y r B.localCapPred (B.localCapPred_iff) hr hs p hp (by omega)
  have hm := WordDrawing.map (witnessBackVertex_simplicial d B compress hM) h
  change WordDrawing _ ((edgeWord B.restrictedCircle.edgeLoop).map (witnessBackVertex d B compress hM)) _ at hm
  rw [B.restrictedCircle.edgeLoop_word,witnessBack_boundary d B compress hM,hp_len] at hm
  obtain ⟨e,he⟩ := (γ.wordDrawing_iff _).mp hm
  exact (γ.minimum_le e).trans he

theorem witnessed_coarse_of_small_drawing (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M)
    (hM : 3*d.domain.area*(C*(r+1)+3*(r+1))≤M) :
    γ.minimumArea≤coarseConstant r*(b+3) := by
  obtain ⟨B⟩ := witnessedDiskChart d
  exact witnessed_chart_coarse B hr compress supplier (B.bound.trans hM)

/-- Actual global minimum drawn area, now with the correct local
compression premise. No claim of compressing any globally null
short root word is made or needed. -/
theorem witnessed_global_minimum (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (γ : WeakDrawnCircle (multiCapComplex (WitnessedCap X r C)) b)
    (hγ : Nonempty (WeakDrawnDisk γ)) :
    γ.minimumArea≤globalConstant r*(b+3) := by
  obtain ⟨D,hDa,hDp⟩ := MinimumWeakDiagram.exists_of_filling γ hγ
  have hpos : (0:ℝ)<(coarseConstant r:ℝ) := by
    unfold coarseConstant
    positivity
  have hlocal (P : MinimumWeakDiagram (multiCapComplex (WitnessedCap X r C)))
      (hP : (P.area:ℝ)≤448000000*((coarseConstant r:ℝ)+2)^2) :
      (P.area:ℝ)≤(coarseConstant r:ℝ)*P.perimeter := by
    have hPN : P.area≤coarseRange r := by
      unfold coarseRange
      exact_mod_cast hP
    have hm : 3*P.disk.domain.area*(C*(r+1)+3*(r+1))≤M :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hPN)).trans hM
    have he := witnessed_coarse_of_small_drawing (d:=P.disk) hr compress supplier hm
    change (P.disk.domain.area:ℝ)≤(coarseConstant r:ℝ)*(P.b+3:ℕ)
    rw [P.minimum]
    exact_mod_cast he
  have h := minimum_drawn_disk_local_to_global_explicit (coarseConstant r:ℝ) hpos hlocal D
  rw [hDa,hDp] at h
  unfold globalConstant
  exact_mod_cast h

theorem witnessed_global_disk_of_null (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (γ : WeakDrawnCircle (multiCapComplex (WitnessedCap X r C)) b)
    (hn : EdgePathGroup.mk γ.edgeLoop=1) :
    ∃ e : WeakDrawnDisk γ, e.domain.area≤globalConstant r*(b+3) := by
  have hf := γ.fillable_of_null hn
  obtain ⟨e,he⟩ := γ.exists_minimum hf
  exact ⟨e,he.trans_le (witnessed_global_minimum hr compress supplier hM γ hf)⟩

variable [Fintype V] [Fintype E] [Fintype F]

/-- A null root would have a genuine small drawing in the locally
witnessed ambient cap complex, hence a genuine small actual chart
filling. Importantly the root's own cap need not be permitted. -/
theorem witnessed_null_root_smallFill {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hface : ∀ U : Finset V, U.card≤rootSupportBound r C m → Nat.card (X.ChartF U)≤N)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X N := by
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
  exact rootSmallFill_of_chart B A hη' (hface _ hB)

/-- The actual finite-chart support exclusion proves the actual
root nontriviality under the local (not global) compression premise. -/
theorem witnessed_root_word_nonnull {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : LocalShortWordCompression X r M C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hface : ∀ U : Finset V, U.card≤rootSupportBound r C m→Nat.card (X.ChartF U)≤N)
    (hno : ¬A.SmallFill X N) : WordClass.mk A.walk≠WordClass.id A.base := by
  intro h
  exact hno (witnessed_null_root_smallFill A hr compress supplier hM hface (WordClass.eq_of_mk A.walk (.nil _) h))

end
end RandomThresholds.LocalGlobal
