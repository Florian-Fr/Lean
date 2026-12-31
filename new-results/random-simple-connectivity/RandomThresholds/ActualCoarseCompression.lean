import RandomThresholds.ActualChartCounts
import RandomThresholds.ActualCandidateAccumulation
import RandomThresholds.LocalGlobalWitnessRange
import RandomThresholds.ActualChartMetric
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex LocalGlobal Pruning

/-- The remaining local metric input is stated for the actual flag image
quotient, on every bounded terminal merger chart. -/
def flagCoarseChartGood {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (L r C M : ℕ) (eps : ℝ) : Prop :=
  ∀ P, LowerTerminal E L eps P →
    let X := FlagQX G P
    LocalShortWordCompression X r M C ∧ ChartWordDrawingSupplier X r M

/-- The actual verified local-to-global disk theorem supplies the complete
root-compression premise, with the cube of its explicit support range. -/
theorem flag_rootCompression_of_coarse {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (L r C M N : ℕ) (eps : ℝ)
    (hr : 1≤r) (hM : coarseRangeSupport r C≤M)
    (hN : (rootSupportBound r C 4)^3≤N)
    (hgood : flagCoarseChartGood G E L r C M eps) :
    flagActualRootCompression G E L N eps := by
  intro P hP A hi hn
  obtain ⟨hcompress,hsupplier⟩ := hgood P hP
  let Q := FlagQX G P
  let R := (A.project _ P.classLabel hi).cycle _
  have hface (U : Finset (Fin n)) (hU : U.card≤rootSupportBound r C 4) :
      Nat.card (Q.ChartF U)≤N :=
    (chart_original_face_count (FlagQK G P) U).trans
      ((Nat.pow_le_pow_left hU _).trans hN)
  exact witnessed_null_root_smallFill R hr hcompress hsupplier hM hface
    (WordClass.eq_of_mk R.walk (Walk.nil _) hn)

def lmCoarseChartGood {n : ℕ} (Y : Set (Finset (Fin n)))
    (E : Finset (Finset (Fin n)) → Prop) (L r C M : ℕ) (eps : ℝ) : Prop :=
  ∀ P, LowerTerminal E L eps P →
    let Q := LMQ Y P
    LocalShortWordCompression Q r M C ∧ ChartWordDrawingSupplier Q r M

/-- Faithful LM digon quotient, with actual trigon multiplicity counted
using the original class cutoff L. -/
theorem lm_rootCompression_of_coarse {n : ℕ} (Y : Set (Finset (Fin n)))
    (E : Finset (Finset (Fin n)) → Prop) (L r C M N : ℕ) (eps : ℝ)
    (hr : 1≤r) (hM : coarseRangeSupport r C≤M)
    (hN : (rootSupportBound r C 3*L)^3≤N)
    (hgood : lmCoarseChartGood Y E L r C M eps) :
    actualRootCompression (TopComb.LinialMeshulam.lmSimplicial 2 Y) E L N 3 eps := by
  intro P hP A hi hn
  obtain ⟨hcompress,hsupplier⟩ := hgood P hP
  let X := originalTriComplex (TopComb.LinialMeshulam.lmSimplicial 2 Y)
  let Q := X.digonQuotient P.classLabel
  let R : Q.ActualCycle 3 := A.project P.classLabel hi
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  have hface (U : Finset (Fin n)) (hU : U.card≤rootSupportBound r C 3) :
      Nat.card (Q.ChartF U)≤N :=
    (chart_lm_face_count Y P U L hP.2.1).trans
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_right L hU) _).trans hN)
  change R.SmallFill Q N
  exact witnessed_null_root_smallFill R hr hcompress hsupplier hM hface
    (WordClass.eq_of_mk R.walk (Walk.nil _) hn)

/-- Actual terminal flag compression from the TWO remaining local
geometric inputs: bounded-chart short-word support and component margin.
The cap construction is locally witnessed, never using global-null
compression as an assumption. -/
theorem flag_rootCompression_of_terminal_margin {n : ℕ} (G : SimpleGraph (Fin n))
    (L freeze disk margin steps r C M N : ℕ) (eps : ℝ)
    (hdisk : 1≤disk) (hmarg : 1≤margin) (hr : 1≤r)
    (hR : capRadius (2*max 2 (3*freeze)+disk*steps)≤r)
    (hM : coarseRangeSupport r C≤M) (hN : (rootSupportBound r C 4)^3≤N)
    (hgood : ∀ P, LowerTerminal (flagMergerObstruction G M) L eps P →
      LocalShortWordCompression (FlagQX G P) r M C ∧
      ActualChartMargin (FlagQX G P) M freeze disk margin steps) :
    flagActualRootCompression G (flagMergerObstruction G M) L N eps := by
  apply flag_rootCompression_of_coarse G (flagMergerObstruction G M) L r C M N eps hr hM hN
  intro P hP
  obtain ⟨hc,hg⟩ := hgood P hP
  exact ⟨hc,chartWordDrawingSupplier_of_metric _ _ _
    (flag_terminal_metric G P M freeze disk margin steps r hdisk hmarg hR hP.2.2.1 hg)⟩

/-- Actual faithful LM compression from the same two local inputs, with the
label multiplicity L included in the explicit root-face budget. -/
theorem lm_rootCompression_of_terminal_margin {n : ℕ} (Y : Set (Finset (Fin n)))
    (L freeze disk margin steps r C M N : ℕ) (eps : ℝ) (allow : ℕ → ℕ)
    (hdisk : 1≤disk) (hmarg : 1≤margin) (hr : 1≤r)
    (hR : capRadius (2*max 2 (3*freeze)+disk*steps)≤r)
    (hM : coarseRangeSupport r C≤M) (hN : (rootSupportBound r C 3*L)^3≤N)
    (hgood : ∀ P, LowerTerminal (lmMergerObstruction Y M allow) L eps P →
      let X := actualLMTriComplex Y
      letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
      letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
      letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
      LocalShortWordCompression (X.digonQuotient P.classLabel) r M C ∧
      ActualChartMargin (X.digonQuotient P.classLabel) M freeze disk margin steps) :
    actualRootCompression (TopComb.LinialMeshulam.lmSimplicial 2 Y) (lmMergerObstruction Y M allow) L N 3 eps := by
  apply lm_rootCompression_of_coarse Y (lmMergerObstruction Y M allow) L r C M N eps hr hM hN
  intro P hP
  let X := actualLMTriComplex Y
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  let Q := X.digonQuotient P.classLabel
  obtain ⟨hc,hg⟩ := hgood P hP
  change LocalShortWordCompression Q r M C ∧ ChartWordDrawingSupplier Q r M
  exact ⟨hc,chartWordDrawingSupplier_of_metric Q r M
    (lm_terminal_metric Y P M freeze disk margin steps r allow hdisk hmarg hR hP.2.2.1 hg)⟩

end RandomThresholds
