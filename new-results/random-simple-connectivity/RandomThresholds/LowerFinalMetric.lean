import RandomThresholds.LowerCoveredSparse
import RandomThresholds.PruningFlagRootCodes
import RandomThresholds.PruningLMRootCodes
import RandomThresholds.LocalGlobalFlagMetricParameters

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TriComplex Pruning LocalGlobal AbstractSimplicialComplex

/-- Explicit metric and support budgets shared by the final actual lower endpoints. -/
structure LowerMetricParameters where
  freeze : ℕ
  q0 : ℕ
  R : ℕ
  L : ℕ
  steps : ℕ
  k : ℕ
  B : ℕ
  ε : ℝ

def LowerMetricParameters.flagC (a : LowerMetricParameters) : ℕ :=
  2*(2*(4*(a.B*(a.k+2))))+1

def LowerMetricParameters.lmC (a : LowerMetricParameters) : ℕ :=
  2*(2*((3*3)*a.B))+1

def LowerMetricParameters.flagRootSize (a : LowerMetricParameters) : ℕ :=
  4*rootSupportBound a.k a.flagC 4

def LowerMetricParameters.lmRootSize (a : LowerMetricParameters) : ℕ :=
  3*rootSupportBound a.k a.lmC 3

structure LowerMetricParameters.FlagOK (a : LowerMetricParameters) (M : ℕ) : Prop where
  hB : 1≤a.B
  hkpos : 1≤a.k
  hq0 : 0<a.q0
  hR : 8*a.q0≤a.R
  hfreeze : 32*a.q0≤a.freeze
  hε : 1/(a.R:ℝ)+3/(8*a.q0:ℝ)≤a.ε
  hε' : a.ε≤3
  hL : 1≤a.L
  hk : capRadius (2*max 2 (3*a.freeze)+a.L*a.steps)≤a.k
  hsteps : (36*a.R:ℝ)*Real.log ((M:ℝ)^3)<a.steps
  hM : coarseRangeSupport a.k a.flagC≤M

structure LowerMetricParameters.LMOK (a : LowerMetricParameters) (M : ℕ) : Prop where
  hB : 1≤a.B
  hkpos : 1≤a.k
  hq0 : 0<a.q0
  hR : 9*a.q0≤a.R
  hfreeze : 27*a.q0≤a.freeze
  hε : 1/(a.R:ℝ)+3/(9*a.q0:ℝ)≤a.ε
  hε' : a.ε≤2
  hL : 1≤a.L
  hk : capRadius (2*max 2 (3*a.freeze)+a.L*a.steps)≤a.k
  hsteps : (36*a.R:ℝ)*Real.log (3*(M:ℝ))<a.steps
  hM : coarseRangeSupport a.k a.lmC≤M

theorem flag_good_terminal_root_compress {n : ℕ} (β : ℝ) (G : SimpleGraph (Fin n))
    (P : MergePartition (Fin n)) (hP : FlagGoodTerminal β G P)
    (a : LowerMetricParameters) (ha : a.FlagOK (localChartCutoff n))
    (hnear : FlagNearSurfaceCodeExcluded G P (localChartCutoff n) a.q0 a.R a.L a.ε)
    (hsmall : FlagSmallBoundaryCodeExcluded G P (localChartCutoff n) a.B)
    (C : FlagSquareData G.cliqueComplex)
    (hi : Function.Injective (P.classLabel ∘ C.vertices)) :
    WordClass.mk ((C.project _ P.classLabel hi).cycle _).walk =
      WordClass.id ((C.project _ P.classLabel hi).cycle _).base →
      ((C.project _ P.classLabel hi).cycle _).SmallFill
        (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)) a.flagRootSize := by
  intro hnull
  by_contra hno
  let S := (C.project _ P.classLabel hi).cycle _
  letI : Nonempty (Fin n) := ⟨S.base⟩
  letI : Nonempty (OriginalEdge (FlagQK G P)) := ⟨(S.darts 0).1⟩
  have h := flag_actual_root_word_nonnull_codes G P S (by decide) (localChartCutoff n)
    a.freeze a.q0 a.R a.L a.steps a.k a.B a.ε ha.hB ha.hkpos ha.hq0 ha.hR ha.hfreeze
    ha.hε ha.hε' ha.hL hP.2.2 hP.1.2.2.1 hnear ha.hk ha.hsteps hsmall ha.hM
  apply h ?_ hnull
  intro hfill
  obtain ⟨y,hy,hcard⟩ := hfill
  apply hno
  refine ⟨y,?_,?_⟩
  · convert hy using 1; congr; apply Subsingleton.elim
  · change _ ≤ 4*rootSupportBound a.k a.flagC 4
    convert hcard using 1
    all_goals try congr
    all_goals apply Subsingleton.elim

theorem lm_good_terminal_root_compress {n : ℕ} (β : ℝ) (Y : Set (Finset (Fin n)))
    (P : MergePartition (Fin n)) (hP : LMGoodTerminal β Y P)
    (a : LowerMetricParameters) (ha : a.LMOK (localChartCutoff n))
    (hnear : LMNearSurfaceCodeExcluded Y P (localChartCutoff n) a.q0 a.R a.ε)
    (hsmall : LMSmallBoundaryCodeExcluded Y P (localChartCutoff n) a.B)
    (C : (actualLMTriComplex Y).ActualCycle 3)
    (hi : Function.Injective (P.classLabel ∘ C.vertices)) :
    WordClass.mk (C.project P.classLabel hi).walk =
      WordClass.id (C.project P.classLabel hi).base →
      actualRootSmallFill (TopComb.LinialMeshulam.lmSimplicial 2 Y) C P hi a.lmRootSize := by
  intro hnull
  by_contra hno
  let X := LMQ Y P
  let S := C.project P.classLabel hi
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  letI : Nonempty (Fin n) := ⟨S.base⟩
  letI : Nonempty (LMEdge Y P) := ⟨(S.darts 0).1⟩
  have hd : ActualChartSelective X (localChartCutoff n) false :=
    fun U hU=>lm_terminal_chart_density Y P _ (fun _=>0) hP.1.2.2.1 U hU
  have hne := lmNearSurfaceLabelExcluded_of_code Y P _ _ _ _ hnear
  have hsb := lmAmbientPureLabelBound_of_code Y P _ _ hsmall
  have h := lm_actual_root_word_nonnull X S (by decide) (localChartCutoff n)
    a.freeze a.q0 a.R a.L a.steps a.k a.B a.ε ha.hB ha.hkpos ha.hq0 ha.hR ha.hfreeze
    ha.hε ha.hε' ha.hL hP.2.2 hd hne ha.hk ha.hsteps hsb ha.hM hno
  exact h hnull


/-- Canonical scale choices; the radius and root support grow only
polylogarithmically, strictly below the actual chart cutoff. -/
def flagMetricParameters (A D : ℕ) (ρ ζ : ℝ) (n : ℕ) : LowerMetricParameters :=
  ⟨metricFreeze (11*A) n,A*logarithmicLength n,metricMargin (8*A) n,metricDisk D n,
    metricSteps (8*A) n,metricRadius (11*A) (8*A) D n,
    smallBoundaryCoefficient ρ (Real.log (n:ℝ)),ζ/Real.log (n:ℝ)⟩

def lmMetricParameters (A D : ℕ) (ρ ζ : ℝ) (n : ℕ) : LowerMetricParameters :=
  ⟨metricFreeze (9*A) n,A*logarithmicLength n,metricMargin (9*A) n,metricDisk D n,
    metricSteps (9*A) n,metricRadius (9*A) (9*A) D n,
    smallBoundaryCoefficient ρ (Real.log (n:ℝ)),ζ/Real.log (n:ℝ)⟩

theorem flag_metric_schedule {ρ ζ B : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (hζ : 0<ζ) :
    ∃ A : ℕ,1≤A ∧ ∀ D : ℕ,1≤D →
      ∀ᶠ n in atTop,let a := flagMetricParameters A D ρ ζ n
      a.FlagOK (localChartCutoff n) ∧ B*Real.log (n:ℝ)≤a.q0 ∧
      3*a.flagRootSize≤localChartCutoff n := by
  obtain ⟨A,hA,hmargin⟩ := eventually_flag_margin (B:=B) hζ
  refine ⟨A,hA,?_⟩
  intro D hD
  have hbud := eventually_flag_budgets hρ hρ1 (11*A) (8*A) D 4 4
  have hstep := eventually_metric_steps_cubic (8*A)
  filter_upwards [hmargin,hbud,hstep,eventually_logarithmicLength_pos] with n hm hb hs hlog
  obtain ⟨hq,hR,hfreeze,hB,hε,hε'⟩ := hm
  obtain ⟨hB0,hk,hM,hroot⟩ := hb
  refine ⟨⟨hB0,hk,hq,hR,hfreeze,hε,hε',?_,le_rfl,?_,hM⟩,hB,hroot⟩
  · unfold flagMetricParameters metricDisk
    exact Nat.mul_pos (by omega) (by omega)
  · simpa [flagMetricParameters] using hs ((localChartCutoff n)^3) le_rfl

theorem lm_metric_schedule {ρ ζ B : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (hζ : 0<ζ) :
    ∃ A : ℕ,1≤A ∧ ∀ D : ℕ,1≤D →
      ∀ᶠ n in atTop,let a := lmMetricParameters A D ρ ζ n
      a.LMOK (localChartCutoff n) ∧ B*Real.log (n:ℝ)≤a.q0 ∧
      3*a.lmRootSize≤localChartCutoff n := by
  obtain ⟨A,hA,hmarg⟩ := eventually_lm_margin (B:=B) hζ
  refine ⟨A,hA,?_⟩
  intro D hD
  have hbud := eventually_lm_budgets hρ hρ1 (9*A) (9*A) D 3 3
  have hstep := eventually_metric_steps (9*A)
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hmarg,hbud,hstep,eventually_logarithmicLength_pos,hlog.eventually_ge_atTop (ζ+1)] with n hm hb hs hl hlog
  obtain ⟨hq,hR,hF,hB,hε⟩ := hm
  obtain ⟨hB0,hk,hM,hroot⟩ := hb
  have hR9 : 9*(A*logarithmicLength n)≤metricMargin (9*A) n := by
    simpa only [metricMargin,Nat.mul_assoc] using Nat.mul_le_mul_left 9 hR
  have hF9 : 27*(A*logarithmicLength n)≤metricFreeze (9*A) n := by
    unfold metricFreeze; rw [show 3*(9*A)=27*A by ring,Nat.mul_assoc]
  have hR0 : 0<(metricMargin A n:ℝ) := by exact_mod_cast hq.trans_le hR
  have hRle : (metricMargin A n:ℝ) ≤ metricMargin (9*A) n := by
    unfold metricMargin
    push_cast
    nlinarith
  have hqR : (0:ℝ)<(A*logarithmicLength n:ℕ) := by exact_mod_cast hq
  have hε9 : 1/(metricMargin (9*A) n:ℝ)+3/(9*(A*logarithmicLength n:ℕ):ℝ)≤ζ/Real.log (n:ℝ) := by
    apply le_trans _ hε
    exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hR0 hRle)
      (div_le_div_of_nonneg_left (by norm_num) hqR (by push_cast at hqR ⊢; linarith))
  have hε2 : ζ/Real.log (n:ℝ)≤2 := by
    apply (div_le_iff₀ (show 0<Real.log (n:ℝ) by linarith)).2
    linarith
  refine ⟨⟨hB0,hk,hq,hR9,hF9,hε9,hε2,?_,le_rfl,hs,hM⟩,hB,hroot⟩
  unfold lmMetricParameters metricDisk
  exact Nat.mul_pos (by omega) (by omega)

end RandomThresholds
