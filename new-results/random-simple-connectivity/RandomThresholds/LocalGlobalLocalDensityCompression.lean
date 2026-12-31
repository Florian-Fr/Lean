import RandomThresholds.LocalGlobalEntropyCutoff
import RandomThresholds.ActualChartMetric
import RandomThresholds.LocalGlobalWitnessMetric

/-! Crucial scope: random selective-density events hold only in bounded
charts, not globally. This revision uses the actual bounded-chart
hypothesis throughout. The earlier global-density lemmas are valid
stronger-premise results and are not used for the main lower proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex LocalGlobal
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)
noncomputable local instance {A B C : Type} (Y : TriComplex A B C)
    [DecidableEq B] [DecidableEq C] (S : FaceState Y.incident) : DecidableEq (PureClass Y S) := Classical.decEq _
theorem localMinimumLabelBound_lm_local (r M B : ℕ)
    (density : ActualChartSelective X M false)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True)) :
    LocalMinimumLabelBound X r M B := by
  classical
  intro U hU a w hw T hT q hq c
  letI : Nonempty (ChartV U) := ⟨a⟩
  have he : Nonempty (X.ChartE U) := by
    obtain ⟨f,_⟩ := Quotient.mk_surjective c
    exact ⟨((X.vertexChart U).boundary f.1 0).1⟩
  letI : Nonempty (X.ChartE U) := he
  let P := ambientPureFaceSet X U T c
  let j := (componentUsed q (some c)).card
  have hd := density U hU
  have hfree := hT.rational_free false hd
  have hlab : (pureSupportLabels c).card = Nat.card (X.SupportVertex P) :=
    ambientPureSupport_labels X U T c
  exact hlab.trans_le (bound P j (hT.componentUsed_pos hq c)
    ((ambientPureSupport_vertex_bound X U T c).trans hU)
    (ambientPureSupport_dual X U T c)
    (ambientPureSupport_chi X U T c hfree)
    (ambientPureSupport_free_count X U T hT hq c) trivial)

/-- If the clean-leaf allowance is global for the whole word rather
than per pure component, use j=|w|+1. Since |w|≤r, one additional
factor r+2 in the compression constant suffices. -/
theorem localMinimumLabelBound_flag_whole_word_local (r M B : ℕ)
    (density : ActualChartSelective X M true) (clean : Set F → ℕ → Prop)
    (bound : AmbientPureLabelBound X M B clean)
    (hclean : LocalMinimumCleanBound X r M clean) :
    LocalMinimumLabelBound X r M (B*(r+2)) := by
  classical
  intro U hU a w hw T hT q hq c
  letI : Nonempty (ChartV U) := ⟨a⟩
  have he : Nonempty (X.ChartE U) := by
    obtain ⟨f,_⟩ := Quotient.mk_surjective c
    exact ⟨((X.vertexChart U).boundary f.1 0).1⟩
  letI : Nonempty (X.ChartE U) := he
  let P := ambientPureFaceSet X U T c
  have hd := density U hU
  have hfree := hT.rational_free true hd
  have hj : (componentUsed q (some c)).card ≤ w.length := by
    have hs : componentUsed q (some c) ⊆ usedStateEdges q := Finset.filter_subset _ _
    exact (Finset.card_le_card hs).trans ((usedStateEdges_card q).trans
      (by simpa using congrArg List.length hq |>.le))
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
  have hcount : (X.supportComplex P).freeEdges.card ≤ w.length+1 :=
    (ambientPureSupport_free_count X U T hT hq c).trans (hj.trans (by omega))
  have hlabel := bound P (w.length+1) (by omega)
    ((ambientPureSupport_vertex_bound X U T c).trans hU)
    (ambientPureSupport_dual X U T c)
    (ambientPureSupport_chi X U T c hfree)
    hcount (hclean U hU a w hw T hT c)
  have hlab : (pureSupportLabels c).card = Nat.card (X.SupportVertex P) :=
    ambientPureSupport_labels X U T c
  calc
    _ ≤ B*(w.length+1+1) := hlab.trans_le hlabel
    _ ≤ B*(r+2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (B*(r+2))*((componentUsed q (some c)).card+1) := by
      exact Nat.le_mul_of_pos_right _ (by omega)

theorem localShortWordCompression_lm_of_local_ambient (r M B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (density : ActualChartSelective X M false)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True))
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*((3*K)*B))+1) :=
  localShortWordCompression_lm_of_labels X r M B K hB hK
    (localMinimumLabelBound_lm_local X r M B density bound) sparse

theorem localShortWordCompression_flag_of_local_ambient (r M B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (density : ActualChartSelective X M true) (clean : Set F → ℕ → Prop)
    (bound : AmbientPureLabelBound X M B clean)
    (hclean : LocalMinimumCleanBound X r M clean)
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartE U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*(K*(B*(r+2))))+1) :=
  localShortWordCompression_flag_of_labels X r M (B*(r+2)) K
    (Nat.mul_le_mul hB (by omega : 1 ≤ r+2)) hK
    (localMinimumLabelBound_flag_whole_word_local X r M B density clean bound hclean) sparse

#print axioms localMinimumLabelBound_lm_local
#print axioms localMinimumLabelBound_flag_whole_word_local
#print axioms localShortWordCompression_lm_of_local_ambient
#print axioms localShortWordCompression_flag_of_local_ambient
end RandomThresholds.Pruning
