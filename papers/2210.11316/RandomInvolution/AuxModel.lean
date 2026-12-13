module

public import RandomInvolution.Defs
public import TopComb.Probability.RandomGraph.Restrict
public import TopComb.Probability.RandomGraph.Tail

/-!
# Definition 15: the auxiliary random graph model `H(n, p_A, p_B, p_eA, p_eB, p_eAB)`

Definition 15 of arXiv:2210.11316 samples a graph on a subset of a ground set `W`: every vertex
is put into `A` with probability `p_A`, into `B` with probability `p_B` and left out otherwise,
independently; then every pair inside `A` is an edge with probability `p_eA`, every pair inside
`B` with probability `p_eB`, and every pair between `A` and `B` with probability `p_eAB`,
independently.

* `Slot`: the three possibilities `A`, `B`, `out` for a vertex; an outcome of the model is a pair
  `(τ, G)` of a slot assignment `τ : W → Slot` and a graph `G` on `W` whose edges lie in
  `A ∪ B`.
* `auxMeasure W p_A p_B p_eA p_eB p_eAB`: the model as a measure on `(W → Slot) × SimpleGraph W`,
  the mixture over `τ` (weight `∏_w slotProb (τ w)`) of the inhomogeneous random graphs
  `inhomogeneousRandomMeasure W (edgeProb τ …)` (`auxMeasure_real_apply`); it is a probability
  measure when `p_A, p_B ≥ 0` and `p_A + p_B ≤ 1`. The special case `H(n, p_A, p_B, q)` of the paper
  is `auxMeasure W p_A p_B q q (1 - q)`.
* `AuxNonempty`, `AuxConnected`: the graph on `A ∪ B` is nonempty, resp. connected.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset TopComb.RandomGraph

/-- The slot of a vertex in the model `H`: in `A`, in `B`, or left out. -/
inductive Slot
  | A
  | B
  | out
  deriving DecidableEq

instance : Fintype Slot := ⟨{.A, .B, .out}, by intro x; cases x <;> simp⟩

instance : MeasurableSpace Slot := ⊤

instance : DiscreteMeasurableSpace Slot := ⟨fun _ => trivial⟩

/-- The probability of each slot. -/
def slotProb (pA pB : ℝ) : Slot → ℝ
  | .A => pA
  | .B => pB
  | .out => 1 - pA - pB

theorem slotProb_nonneg {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1) (s : Slot) :
    0 ≤ slotProb pA pB s := by
  cases s <;> simp only [slotProb] <;> linarith

theorem sum_slotProb (pA pB : ℝ) : ∑ s, slotProb pA pB s = 1 := by
  rw [show (univ : Finset Slot) = {.A, .B, .out} from rfl]
  simp [slotProb]

/-- The edge probability between two slots. -/
def slotEdge (peA peB peAB : I) : Slot → Slot → I
  | .A, .A => peA
  | .B, .B => peB
  | .A, .B => peAB
  | .B, .A => peAB
  | _, _ => 0

theorem slotEdge_comm (peA peB peAB : I) (a b : Slot) :
    slotEdge peA peB peAB a b = slotEdge peA peB peAB b a := by
  cases a <;> cases b <;> rfl

variable {W : Type} [Fintype W]

/-- The edge probabilities of `H` once the slots `τ` are fixed. -/
def edgeProb (τ : W → Slot) (peA peB peAB : I) : Sym2 W → I :=
  Sym2.lift ⟨fun u v => slotEdge peA peB peAB (τ u) (τ v), fun _ _ => slotEdge_comm _ _ _ _ _⟩

omit [Fintype W] in
@[simp]
theorem edgeProb_mk (τ : W → Slot) (peA peB peAB : I) (u v : W) :
    edgeProb τ peA peB peAB s(u, v) = slotEdge peA peB peAB (τ u) (τ v) := rfl

variable (W) in
/-- **Definition 15.** The model `H(W, p_A, p_B, p_eA, p_eB, p_eAB)` on the ground set `W`, as a
measure on pairs `(τ, G)` of slots and graphs: the mixture, with weights `∏_w slotProb (τ w)`, of
the independent-edge random graphs with edge probabilities `edgeProb τ`. -/
def auxMeasure (pA pB : ℝ) (peA peB peAB : I) : Measure ((W → Slot) × SimpleGraph W) :=
  ∑ τ : W → Slot, ENNReal.ofReal (∏ w, slotProb pA pB (τ w)) •
    (inhomogeneousRandomMeasure W (edgeProb τ peA peB peAB)).map (fun G => (τ, G))

/-- The graph of an outcome of `H` has a vertex: `A ∪ B ≠ ∅`. -/
def AuxNonempty (x : (W → Slot) × SimpleGraph W) : Prop := ∃ w, x.1 w ≠ .out

/-- The graph of an outcome of `H`, on the vertex set `A ∪ B`, is connected. -/
def AuxConnected (x : (W → Slot) × SimpleGraph W) : Prop :=
  (x.2.induce {w | x.1 w ≠ .out}).Connected

omit [Fintype W] in
theorem measurable_pair (τ : W → Slot) :
    Measurable (fun G : SimpleGraph W => ((τ, G) : (W → Slot) × SimpleGraph W)) :=
  measurable_const.prodMk measurable_id

theorem measurableSet_aux (E : Set ((W → Slot) × SimpleGraph W)) : MeasurableSet E :=
  (Set.toFinite E).measurableSet

/-- The probability of an event under `H`: the weighted sum over the slot assignments of the
probabilities under the independent-edge random graphs. -/
theorem auxMeasure_real_apply {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
    (peA peB peAB : I) (E : Set ((W → Slot) × SimpleGraph W)) :
    (auxMeasure W pA pB peA peB peAB).real E =
      ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) *
        (inhomogeneousRandomMeasure W (edgeProb τ peA peB peAB)).real {G | (τ, G) ∈ E} := by
  have hnn : ∀ τ : W → Slot, 0 ≤ ∏ w, slotProb pA pB (τ w) :=
    fun τ => prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _
  rw [measureReal_def, auxMeasure, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum]
  · refine sum_congr rfl fun τ _ => ?_
    rw [smul_apply, Measure.map_apply (measurable_pair τ) (measurableSet_aux E),
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hnn τ)]
    rfl
  · intro τ _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem sum_prod_slotProb (pA pB : ℝ) :
    ∑ τ : W → Slot, ∏ w, slotProb pA pB (τ w) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun (_ : W) s => slotProb pA pB s)]
  simp [sum_slotProb]

theorem isProbabilityMeasure_auxMeasure {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB)
    (hAB : pA + pB ≤ 1) (peA peB peAB : I) :
    IsProbabilityMeasure (auxMeasure W pA pB peA peB peAB) := by
  refine ⟨?_⟩
  have h := auxMeasure_real_apply (W := W) hA hB hAB peA peB peAB Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, probReal_univ, mul_one, sum_prod_slotProb] at h
  rw [measureReal_def] at h
  rw [← ENNReal.ofReal_toReal (a := auxMeasure W pA pB peA peB peAB Set.univ), h,
    ENNReal.ofReal_one]
  rw [auxMeasure, FunLike.coe_sum, Finset.sum_apply]
  exact ENNReal.sum_ne_top.mpr fun τ _ => by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- **Conditioning on the slots.** If the event `E` has probability at most `ε` under every slot
assignment in `good`, then its probability under `H` is at most the weight of the assignments
outside `good` plus `ε`. -/
theorem auxMeasure_real_le {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
    (peA peB peAB : I) (E : Set ((W → Slot) × SimpleGraph W)) (good : (W → Slot) → Prop)
    [DecidablePred good] {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ τ, good τ →
      (inhomogeneousRandomMeasure W (edgeProb τ peA peB peAB)).real {G | (τ, G) ∈ E} ≤ ε) :
    (auxMeasure W pA pB peA peB peAB).real E ≤
      ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) * (if good τ then 0 else 1) + ε := by
  rw [auxMeasure_real_apply hA hB hAB]
  have hnn : ∀ τ : W → Slot, 0 ≤ ∏ w, slotProb pA pB (τ w) :=
    fun τ => prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _
  calc ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) *
        (inhomogeneousRandomMeasure W (edgeProb τ peA peB peAB)).real {G | (τ, G) ∈ E}
      ≤ ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) * ((if good τ then 0 else 1) + ε) := by
        refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (hnn τ)
        split_ifs with h
        · simpa using hgood τ h
        · linarith [measureReal_le_one (μ := inhomogeneousRandomMeasure W
            (edgeProb τ peA peB peAB)) (s := {G | (τ, G) ∈ E})]
    _ = ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) * (if good τ then 0 else 1) +
          ε * ∑ τ : W → Slot, ∏ w, slotProb pA pB (τ w) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun τ _ => by ring
    _ = _ := by rw [sum_prod_slotProb, mul_one]

/-- **Few vertices in a slot.** The weight of the slot assignments with at most `a` vertices in
the slot `s` is at most `exp (a - |W| p_s / 2)`. -/
theorem sum_slot_card_le {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
    (s : Slot) (a : ℝ) :
    ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) *
        (if ((univ.filter fun w => τ w = s).card : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (a - Fintype.card W * slotProb pA pB s / 2) := by
  classical
  have h := sum_prod_mul_ite_card_le_le (W := W) (slotProb pA pB)
    (slotProb_nonneg hA hB hAB) (sum_slotProb pA pB) {s} a
  simpa using h

end RandomInvolution
