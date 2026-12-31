import RandomThresholds.LocalGlobalPureComponentLabels

/-! The two model-dependent compression suppliers now share one actual
local label-count hypothesis. All chart nesting is literal relabeling. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F)

def LocalMinimumLabelBound (r M B : ℕ) : Prop :=
  ∀ U : Finset V, U.card ≤ M →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    ∀ (a : ChartV U) (w : List (Dart (X.ChartE U))), w.length ≤ r →
      ∀ T : FaceState (X.vertexChart U).incident,
        MinimalNullState (X.vertexChart U) a w T →
        ∀ q : List (Dart (StateEdge (X.vertexChart U) T)),
          q.map (stateCellMap (X.vertexChart U) T).dart = w →
          ∀ c : PureClass (X.vertexChart U) T,
            (pureSupportLabels c).card ≤ B*((componentUsed q (some c)).card+1)

theorem localShortWordCompression_flag_of_labels (r M B K : ℕ) (hB : 1≤ B) (hK : 1≤ K)
    (label : LocalMinimumLabelBound X r M B)
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartE U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*(K*B))+1) := by
  apply localShortWordCompression_of_component_bounds X r M (K*B)
    (by exact Nat.mul_le_mul hK hB)
  intro U hU a w hw T hT q hq c
  letI : Nonempty (ChartV U) := ⟨a⟩
  have he : Nonempty (X.ChartE U) := by
    obtain ⟨f,_⟩ := Quotient.mk_surjective c
    exact ⟨((X.vertexChart U).boundary f.1 0).1⟩
  letI : Nonempty (X.ChartE U) := he
  let A := pureSupportLabels c
  have hs := sparse (flattenChartSet U A) ((Finset.card_le_card (flattenChartSet_subset U A)).trans hU)
  rw [flattenChartSet_card] at hs
  have hs' : Nat.card ((X.vertexChart U).ChartE A) ≤ K*A.card :=
    (Nat.card_congr (X.flattenChartE U A)).trans_le hs
  exact pureSupportEdges_of_label_bound c B K q (pureSupportEdges_le_flag_sparse c K hs')
    (label U hU a w hw T hT q hq c)

theorem localShortWordCompression_lm_of_labels (r M B K : ℕ) (hB : 1≤ B) (hK : 1≤ K)
    (label : LocalMinimumLabelBound X r M B)
    (sparse : ∀ U : Finset V, U.card≤M → Nat.card (X.ChartF U) ≤ K*U.card) :
    LocalShortWordCompression X r M (2*(2*((3*K)*B))+1) := by
  apply localShortWordCompression_of_component_bounds X r M ((3*K)*B)
    (by exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 3) hK) hB)
  intro U hU a w hw T hT q hq c
  letI : Nonempty (ChartV U) := ⟨a⟩
  have he : Nonempty (X.ChartE U) := by
    obtain ⟨f,_⟩ := Quotient.mk_surjective c
    exact ⟨((X.vertexChart U).boundary f.1 0).1⟩
  letI : Nonempty (X.ChartE U) := he
  let A := pureSupportLabels c
  have hs := sparse (flattenChartSet U A) ((Finset.card_le_card (flattenChartSet_subset U A)).trans hU)
  rw [flattenChartSet_card] at hs
  have hs' : Nat.card ((X.vertexChart U).ChartF A) ≤ K*A.card :=
    (Nat.card_congr (X.flattenChartF U A)).trans_le hs
  exact pureSupportEdges_of_label_bound c B (3*K) q (pureSupportEdges_le_lm_sparse c K hs')
    (label U hU a w hw T hT q hq c)

#print axioms localShortWordCompression_flag_of_labels
#print axioms localShortWordCompression_lm_of_labels
end RandomThresholds.Pruning
