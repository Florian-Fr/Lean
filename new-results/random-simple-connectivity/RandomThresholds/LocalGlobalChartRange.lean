import RandomThresholds.LocalGlobalCoarseLoop
import RandomThresholds.LocalGlobalRootSmallFill
import RandomThresholds.PruningLocalCapNull

/-! Actual finite chart coarse inequality and globalization. The
input supplier concerns genuine null typed *dart words* in small
charts (not arbitrary capped loops or a local isoperimetric
inequality). The checked connector geometry converts it into the
explicit actual disk range needed by the local-global theorem. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning Finset
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (r M : ℕ)

def ChartWordDrawingSupplier : Prop :=
  ∀ (U : Finset V), U.card≤M →
    ∀ (a : ChartV U) (w : List (Dart (X.ChartE U))),
      (X.vertexChart U).PathRel a a w [] → 2≤w.length →
      WordDrawing (multiCapComplex (shortNullCap (K:=(X.vertexChart U).barycentric) r))
        ((baryWord (X.vertexChart U) w).map Sum.inl) ((5*r+8)*(w.length+1))

variable {X r M}
variable {b : ℕ} {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable {d : WeakDrawnDisk γ} {C : ℕ}

theorem restricted_back_boundary (B : CappedDiskChart X d C) :
    B.restrictedCircle.word.map B.backVertex=γ.word := by
  rw [WeakDrawnCircle.word,List.map_ofFn,WeakDrawnCircle.word]
  congr 1
  funext i
  exact (B.backVertex_restricted (d.domain.boundaryVertex i)).trans (d.boundary_agrees i)

/-- Actual small chart supplier controls the ambient minimum area
of this drawn boundary, not just its projection. -/
theorem chart_coarse_minimum (B : CappedDiskChart X d C) (hr : 1≤r)
    (supplier : ChartWordDrawingSupplier X r M) (hM : B.support.card≤M) :
    γ.minimumArea≤200*r^2*(b+3) := by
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
  have hm := WordDrawing.map B.backVertex_simplicial h
  change WordDrawing _ ((edgeWord B.restrictedCircle.edgeLoop).map B.backVertex) _ at hm
  rw [B.restrictedCircle.edgeLoop_word,restricted_back_boundary B,hp_len] at hm
  obtain ⟨e,he⟩ := (γ.wordDrawing_iff _).mp hm
  exact (γ.minimum_le e).trans he

/-- For any genuine input drawing of sufficiently small area, the
actual selected chart has at most M vertices, and therefore the
minimum genuine area satisfies the coarse linear inequality. -/
theorem coarse_of_small_drawing (hr : 1≤r) (compress : ShortWordCompression X r C)
    (supplier : ChartWordDrawingSupplier X r M)
    (hM : 3*d.domain.area*(C*(r+1)+3*(r+1))≤M) :
    γ.minimumArea≤200*r^2*(b+3) := by
  obtain ⟨B⟩ := cappedDiskChart_of_compression X d C compress
  exact chart_coarse_minimum B hr supplier (B.bound.trans hM)

def coarseConstant (r : ℕ) : ℕ := 200*r^2

def coarseRange (r : ℕ) : ℕ := 448000000*(coarseConstant r+2)^2

def coarseRangeSupport (r C : ℕ) : ℕ :=
  3*coarseRange r*(C*(r+1)+3*(r+1))

def globalConstant (r : ℕ) : ℕ := 2*(coarseConstant r+2)

/-- Genuine local-to-global area inequality under the actual
short-word compression and chart-word drawing suppliers and
the explicit polynomial support range. It requires neither
an assumption of simple connectivity nor any homological
replacement of the genuine filling problem. -/
theorem capped_global_minimum (hr : 1≤r) (compress : ShortWordCompression X r C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b)
    (hγ : Nonempty (WeakDrawnDisk γ)) :
    γ.minimumArea≤globalConstant r*(b+3) := by
  obtain ⟨D,hDa,hDp⟩ := MinimumWeakDiagram.exists_of_filling γ hγ
  have hpos : (0:ℝ)<(coarseConstant r:ℝ) := by
    unfold coarseConstant
    positivity
  have hlocal (P : MinimumWeakDiagram (multiCapComplex (shortNullCap (K:=X.barycentric) r)))
      (hP : (P.area:ℝ)≤448000000*((coarseConstant r:ℝ)+2)^2) :
      (P.area:ℝ)≤(coarseConstant r:ℝ)*P.perimeter := by
    have hPN : P.area≤coarseRange r := by
      unfold coarseRange
      exact_mod_cast hP
    have hm : 3*P.disk.domain.area*(C*(r+1)+3*(r+1))≤M := by
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hPN)).trans hM
    have he := coarse_of_small_drawing (d:=P.disk) hr compress supplier hm
    change (P.disk.domain.area:ℝ)≤(coarseConstant r:ℝ)*(P.b+3:ℕ)
    rw [P.minimum]
    unfold coarseConstant
    exact_mod_cast he
  have h := minimum_drawn_disk_local_to_global_explicit (coarseConstant r:ℝ) hpos hlocal D
  rw [hDa,hDp] at h
  unfold globalConstant
  exact_mod_cast h

/-- A null actual fundamental-group loop in the capped target has
a genuine weak disk of the global linear area bound. -/
theorem capped_global_disk_of_null (hr : 1≤r) (compress : ShortWordCompression X r C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b)
    (hn : EdgePathGroup.mk γ.edgeLoop=1) :
    ∃ e : WeakDrawnDisk γ, e.domain.area≤globalConstant r*(b+3) := by
  have hf := γ.fillable_of_null hn
  obtain ⟨e,he⟩ := γ.exists_minimum hf
  exact ⟨e,he.trans_le (capped_global_minimum hr compress supplier hM γ hf)⟩


/-- The final root-support budget is linear in the global minimum
area bound and in the per-cap compression budget. -/
def rootSupportBound (r C m : ℕ) : ℕ :=
  3*(globalConstant r*(2*m))*(C*(r+1)+3*(r+1))

variable [Fintype V] [Fintype E] [Fintype F]

/-- If the actual root cycle were null, its genuine global weak
disk projects to a bounded actual chart and hence supplies an
actual small cellular filling. This is the topological
globalization used to contradict the lower random support
exclusion; no claim of nullity from a homological filling. -/
theorem null_root_smallFill {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : ShortWordCompression X r C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hface : ∀ U : Finset V, U.card≤rootSupportBound r C m → Nat.card (X.ChartF U)≤N)
    (hn : X.PathRel A.base A.base (List.ofFn A.darts) []) :
    A.SmallFill X N := by
  let S := shortNullCap (K:=X.barycentric) r
  let p := (multiCap_base_simplicial S).edgePath (X.baryPath A.walk)
  have hp : edgePathLength p=2*m := by
    change edgePathLength ((multiCap_base_simplicial S).edgePath (X.baryPath A.walk))=2*m
    rw [map_edgePathLength,baryPath_length,List.length_ofFn]
  have hnull : EdgePathGroup.mk p=1 := by
    have h := congrArg (multiCap_base_simplicial S).edgePathClass (baryWord_null X hn)
    exact h
  have hl : 3≤edgePathLength p := by rw [hp]; have := A.hm; omega
  let η := circleOfLoop p hl
  have hη : η.word=capBaryWord X r (List.ofFn A.darts) := by
    rw [show η.word=edgeWord p from circleOfLoop_word p hl]
    change edgeWord ((multiCap_base_simplicial S).edgePath (X.baryPath A.walk))=(baryWord X (List.ofFn A.darts)).map Sum.inl
    rw [edgeWord_map,baryWord_eq_edgeWord]
  have hηnull := circleOfLoop_null p hl hnull
  obtain ⟨e,he⟩ := capped_global_disk_of_null hr compress supplier hM η hηnull
  have he' : e.domain.area≤globalConstant r*(2*m) := by
    apply he.trans
    have hper : edgePathLength p-3+3=2*m := by omega
    rw [hper]
  obtain ⟨B⟩ := cappedDiskChart_of_compression X e C compress
  have hB : B.support.card≤rootSupportBound r C m :=
    B.bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 he'))
  exact rootSmallFill_of_chart B A hη (hface _ hB)

/-- The finite actual support obstruction rules out actual
fundamental-group nullity of the specified root. -/
theorem root_word_nonnull_of_noSmallFill {m N : ℕ} (A : X.ActualCycle m)
    (hr : 1≤r) (compress : ShortWordCompression X r C)
    (supplier : ChartWordDrawingSupplier X r M) (hM : coarseRangeSupport r C≤M)
    (hface : ∀ U : Finset V, U.card≤rootSupportBound r C m → Nat.card (X.ChartF U)≤N)
    (hno : ¬ A.SmallFill X N) :
    WordClass.mk A.walk≠WordClass.id A.base := by
  intro h
  exact hno (null_root_smallFill A hr compress supplier hM hface (WordClass.eq_of_mk A.walk (.nil _) h))

end
end RandomThresholds.LocalGlobal
