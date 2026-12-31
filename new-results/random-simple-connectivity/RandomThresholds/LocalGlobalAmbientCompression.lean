import RandomThresholds.LocalGlobalAmbientPureSupport

/-! The actual probabilistic input needed for compression is now a
label bound on ambient pure supports. LM needs only the free-edge
allowance. The flag variant accepts a separately verified clean-leaf
condition, and can use a whole-word bound rather than componentwise
counts: the extra factor r is harmless at the polylogarithmic scale. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)
noncomputable local instance {A B C : Type} (Y : TriComplex A B C)
    [DecidableEq B] [DecidableEq C] (S : FaceState Y.incident) : DecidableEq (PureClass Y S) := Classical.decEq _

def AmbientPureLabelBound (M B : ℕ) (clean : Set F → ℕ → Prop) : Prop :=
  ∀ (P : Set F) (j : ℕ),
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
    0 < j → Nat.card (X.SupportVertex P) ≤ M →
      (X.supportComplex P).DualConnected → (X.supportComplex P).normalizedChi ≤ 1 →
      (X.supportComplex P).freeEdges.card ≤ j → clean P j →
      Nat.card (X.SupportVertex P) ≤ B*(j+1)

def LocalMinimumCleanBound (r M : ℕ) (clean : Set F → ℕ → Prop) : Prop :=
  ∀ U : Finset V, U.card≤M →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    ∀ (a : ChartV U) (w : List (Dart (X.ChartE U))), w.length≤r →
      ∀ T : FaceState (X.vertexChart U).incident,
        MinimalNullState (X.vertexChart U) a w T →
        ∀ c : PureClass (X.vertexChart U) T,
          clean (ambientPureFaceSet X U T c) (w.length+1)

theorem localMinimumLabelBound_lm (r M B : ℕ)
    (density : X.SelectiveDensity false)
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
  have hd := X.chart_selective_density U false density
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
theorem localMinimumLabelBound_flag_whole_word (r M B : ℕ)
    (density : X.SelectiveDensity true) (clean : Set F → ℕ → Prop)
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
  have hd := X.chart_selective_density U true density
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

theorem localShortWordCompression_lm_of_ambient (r M B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (density : X.SelectiveDensity false)
    (bound : AmbientPureLabelBound X M B (fun _ _ => True))
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*((3*K)*B))+1) :=
  localShortWordCompression_lm_of_labels X r M B K hB hK
    (localMinimumLabelBound_lm X r M B density bound) sparse

theorem localShortWordCompression_flag_of_ambient (r M B K : ℕ) (hB : 1≤B) (hK : 1≤K)
    (density : X.SelectiveDensity true) (clean : Set F → ℕ → Prop)
    (bound : AmbientPureLabelBound X M B clean)
    (hclean : LocalMinimumCleanBound X r M clean)
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartE U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*(K*(B*(r+2))))+1) :=
  localShortWordCompression_flag_of_labels X r M (B*(r+2)) K
    (Nat.mul_le_mul hB (by omega : 1 ≤ r+2)) hK
    (localMinimumLabelBound_flag_whole_word X r M B density clean bound hclean) sparse

#print axioms localMinimumLabelBound_lm
#print axioms localMinimumLabelBound_flag_whole_word
#print axioms localShortWordCompression_lm_of_ambient
#print axioms localShortWordCompression_flag_of_ambient
end RandomThresholds.Pruning
