module

public import RandomInvolution.PiComplex
public import RandomInvolution.CommonLink
public import TopComb.Probability.RandomGraph.Bipartite

/-!
# Extensions and spectral gaps of the links of `Z̃(G)` (Lemmas 18, 24 and 25)

For disjoint `P`, `M ⊆ V`, the extensions `bSet G M P` (plus side) and `bSet G P M` (minus side)
of `P * M` are the slots `A` and `B` of the common link of `P ∪ M` (§4 of arXiv:2210.11316), whose
law under `G ∼ G(V, p)` is the model `H` of Definition 15 (`map_linkData_binomialRandom`). The
side graph `sideLk G P M` is the graph of `H` inside `B`, and the cross graph `crossLk G P M` is
the graph of `H` between `A` and `B` (`sideLk_eq`, `crossLk_eq`).

* `aux_real_noB_le`, `aux_real_not_hasGap_side_le`, `aux_real_not_hasGap_cross_le`: in the model
  `H`, the slot `B` is empty, the graph inside `B` is not an expander, the graph between `A` and
  `B` is not an expander, with small probability (conditioning on the slots; lower and upper tails
  for the slot sizes; `G(m, p)` and the random bipartite graph);
* `real_not_nonempty_bSet_le`, `real_not_hasGap_sideLk_le`, `real_not_hasGap_crossLk_le`: the
  same events for `G ∼ G(V, p)`, through the law identity;
* `eventually_noB_le`, `eventually_side_le`, `eventually_cross_le`: for `p = n^{-α}`,
  `0 < α`, `d α < 1`, explicit bounds `e^{-c n^{1-dα}}`, uniform over the ground sets of size
  between `n - K` and `n`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory SimpleGraph unitInterval Finset Filter TopComb TopComb.RandomGraph

/-! ### Outcome graphs of the model `H` -/

section Aux

variable {W : Type} [Fintype W]

/-- The vertices in the slot `s`. -/
def slotSet (τ : W → Slot) (s : Slot) : Finset W := univ.filter fun w => τ w = s

/-- The graph of an outcome of `H` inside the slot `B`. -/
def auxSide (x : (W → Slot) × SimpleGraph W) : SimpleGraph W where
  Adj u v := x.2.Adj u v ∧ x.1 u = .B ∧ x.1 v = .B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => x.2.loopless.irrefl _ h.1⟩

/-- The graph of an outcome of `H` between the slots `A` and `B`. -/
def auxCross (x : (W → Slot) × SimpleGraph W) : SimpleGraph W :=
  x.2 ⊓ biGraph (slotSet x.1 .A ∪ slotSet x.1 .B) (slotSet x.1 .A)

theorem card_slotSet_le_iff (τ : W → Slot) (s : Slot) (a : ℝ) :
    ((slotSet τ s).card : ℝ) ≤ a ↔
      ((univ.filter fun w => τ w ∈ ({s} : Finset Slot)).card : ℝ) ≤ a :=
  by simp [slotSet]

/-- In `H`, the slot `B` is empty with probability at most `exp (-|W| p_B / 2)`. -/
theorem aux_real_noB_le {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
    (peA peB peAB : I) :
    (auxMeasure W pA pB peA peB peAB).real {x | ∀ w, x.1 w ≠ .B} ≤
      Real.exp (-(Fintype.card W * pB / 2)) := by
  have h := auxMeasure_real_le hA hB hAB peA peB peAB {x | ∀ w, x.1 w ≠ .B}
    (fun τ => ∃ w, τ w = .B) le_rfl (fun τ hτ => by
      have : {G : SimpleGraph W | (τ, G) ∈ {x : (W → Slot) × SimpleGraph W | ∀ w, x.1 w ≠ .B}} =
          ∅ := by
        ext G
        obtain ⟨w, hw⟩ := hτ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        exact ⟨w, hw⟩
      rw [this, measureReal_empty])
  refine h.trans ?_
  have h2 := sum_slot_card_le (W := W) hA hB hAB .B 0
  rw [add_zero]
  refine le_trans (le_of_eq (sum_congr rfl fun τ _ => ?_)) (h2.trans (le_of_eq ?_))
  · congr 1
    have : (((univ.filter fun w => τ w = Slot.B).card : ℕ) : ℝ) ≤ 0 ↔ ¬ ∃ w, τ w = .B := by
      rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
      simp
    by_cases hτ : ∃ w, τ w = .B
    · rw [ite_eq_left_iff.2 fun h => absurd hτ h, ite_eq_right_iff.2 fun h => absurd hτ
        (this.1 h)]
    · rw [ite_eq_right_iff.2 fun h => absurd h hτ, ite_eq_left_iff.2 fun h => absurd
        (this.2 hτ) h]
  · simp only [slotProb]
    ring_nf

/-- In `H`, the graph inside the slot `B` has spectral gap below `μ` with probability at most
`exp (a - |W| p_B / 2) + β` if `G(m, p_eB)` has with probability at most `β` for all
`a < m ≤ |W|`. -/
theorem aux_real_not_hasGap_side_le {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
    (peA peB peAB : I) {μ a β : ℝ} (hβ : 0 ≤ β)
    (hbound : ∀ m : ℕ, a < m → m ≤ Fintype.card W →
      (G(Fin m, peB)).real {H | ¬ Spectral.HasGap H μ} ≤ β) :
    (auxMeasure W pA pB peA peB peAB).real {x | ¬ Spectral.HasGap (auxSide x) μ} ≤
      Real.exp (a - Fintype.card W * pB / 2) + β := by
  have h := auxMeasure_real_le hA hB hAB peA peB peAB {x | ¬ Spectral.HasGap (auxSide x) μ}
    (fun τ : W → Slot => a < (slotSet τ .B).card) hβ (fun τ hτ => by
      set S := slotSet τ .B
      have hsub : {G : SimpleGraph W | (τ, G) ∈ {x : (W → Slot) × SimpleGraph W |
          ¬ Spectral.HasGap (auxSide x) μ}} ⊆
          {G | ¬ Spectral.HasGap (G.induce (S : Set W)) μ} := by
        intro G hG hgap
        refine hG (Spectral.hasGap_of_induce _ S (fun u v huv => by
          simpa [S, slotSet] using huv.2.1) ?_)
        have : (auxSide (τ, G)).induce (S : Set W) = G.induce (S : Set W) := by
          ext u v
          have hu : τ u = .B := by simpa [S, slotSet] using u.2
          have hv : τ v = .B := by simpa [S, slotSet] using v.2
          simp [auxSide, hu, hv]
        rwa [this]
      refine (measureReal_mono hsub).trans ((real_not_hasGap_induce_le_of_const _ S peB
        (fun u hu v hv _ => ?_) μ).trans (hbound _ hτ (card_le_univ _)))
      have hu' : τ u = .B := by simpa [S, slotSet] using hu
      have hv' : τ v = .B := by simpa [S, slotSet] using hv
      simp [hu', hv', slotEdge])
  refine h.trans (add_le_add_left ?_ _)
  have h2 := sum_slot_card_le (W := W) hA hB hAB .B a
  refine le_trans (le_of_eq (sum_congr rfl fun τ _ => ?_)) (h2.trans (le_of_eq ?_))
  · congr 1
    by_cases hτ : a < ((slotSet τ .B).card : ℝ)
    · rw [ite_eq_left_iff.2 fun h => absurd hτ h, ite_eq_right_iff.2 fun h => absurd hτ
        (not_lt.2 (by simpa [slotSet] using h))]
    · rw [ite_eq_right_iff.2 fun h => absurd h hτ, ite_eq_left_iff.2 fun h => absurd
        (by simpa [slotSet] using not_lt.1 hτ) h]
  · simp only [slotProb]

theorem filter_mem_A_B (τ : W → Slot) :
    (univ.filter fun w => τ w ∈ ({Slot.A, Slot.B} : Finset Slot)).card =
      (slotSet τ .A).card + (slotSet τ .B).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext w; simp [slotSet]
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [slotSet, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Slot.noConfusion h2

theorem filter_mem_single (τ : W → Slot) (s : Slot) :
    (univ.filter fun w => τ w ∈ ({s} : Finset Slot)) = slotSet τ s := by
  ext w; simp [slotSet]

/-- In `H`, the graph between the slots `A` and `B` has spectral gap below `1 - ε` with
probability at most the sum of the lower tails `exp (a - |W| p_A / 2)`, `exp (b - |W| p_B / 2)`
of the slot sizes, the upper tail `exp (2 |W| (p_A + p_B) - (c + 1))` of `|A| + |B|`, and the
bound of `real_not_hasGap_inf_biGraph_le` for `|A| > a`, `|B| > b`, `|A| + |B| ≤ c`. -/
theorem aux_real_not_hasGap_cross_le {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB)
    (hAB : pA + pB ≤ 1) (peA peB peAB : I) {a b δ sg t ε : ℝ} {c : ℕ} (hδ : 0 < δ)
    (ha : 2 * δ ≤ peAB * a) (hb : 2 * δ ≤ peAB * b) (hsg : 0 ≤ sg)
    (hvar : (peAB : ℝ) * (1 - peAB) ≤ sg ^ 2) (ht : 0 ≤ t) (hε : ε < 1)
    (hM : 16 * sg * Real.sqrt (c : ℝ) + 96 * ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 + t ≤ ε * δ) :
    (auxMeasure W pA pB peA peB peAB).real {x | ¬ Spectral.HasGap (auxCross x) (1 - ε)} ≤
      Real.exp (a - Fintype.card W * pA / 2) + Real.exp (b - Fintype.card W * pB / 2) +
        Real.exp (2 * (Fintype.card W * (pA + pB)) - (c + 1)) +
        (c * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128)) := by
  have hβ : 0 ≤ (c : ℝ) * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128) := by positivity
  have h := auxMeasure_real_le hA hB hAB peA peB peAB
    {x | ¬ Spectral.HasGap (auxCross x) (1 - ε)}
    (fun τ : W → Slot => a < (slotSet τ .A).card ∧ b < (slotSet τ .B).card ∧
      (slotSet τ .A).card + (slotSet τ .B).card ≤ c) hβ (fun τ hτ => by
      obtain ⟨hτa, hτb, hτc⟩ := hτ
      set S := slotSet τ .A ∪ slotSet τ .B
      have hSA : S \ slotSet τ .A = slotSet τ .B := by
        ext w
        by_cases h : τ w = .A <;> simp [S, slotSet, h]
      have hS : S.card ≤ c := by
        rw [card_union_of_disjoint]
        · exact hτc
        · rw [Finset.disjoint_left]
          intro w h1 h2
          simp only [slotSet, mem_filter, mem_univ, true_and] at h1 h2
          rw [h1] at h2
          exact Slot.noConfusion h2
      have hSr : (S.card : ℝ) ≤ c := by exact_mod_cast hS
      have hq : (0 : ℝ) ≤ peAB := peAB.2.1
      refine (real_not_hasGap_inf_biGraph_le (edgeProb τ peA peB peAB) S (slotSet τ .A)
        subset_union_left peAB (fun u hu v hv hvA => ?_) hδ
        (ha.trans (mul_le_mul_of_nonneg_left hτa.le hq))
        (by rw [hSA]; exact hb.trans (mul_le_mul_of_nonneg_left hτb.le hq)) hsg hvar ht hε
        (le_trans ?_ hM)).trans ?_
      · have hu' : τ u = .A := by simpa [slotSet] using hu
        have hv' : τ v = .B := by
          simp only [S, slotSet, mem_union, mem_filter, mem_univ, true_and] at hv hvA
          tauto
        simp [hu', hv', slotEdge]
      · have h1 : Real.sqrt (S.card : ℝ) ≤ Real.sqrt c := Real.sqrt_le_sqrt hSr
        have h2 : ((Nat.log 2 S.card + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 c + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hS) 1
        have h3 : ((Nat.log 2 S.card + 1 : ℕ) : ℝ) ^ 2 ≤ ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have h4 : 16 * sg * Real.sqrt (S.card : ℝ) ≤ 16 * sg * Real.sqrt c :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      · have := mul_le_mul_of_nonneg_right hSr (Real.exp_pos (-δ / 4)).le
        linarith)
  refine h.trans (add_le_add_left ?_ _)
  have key : ∀ τ : W → Slot,
      (if (a < (slotSet τ .A).card ∧ b < (slotSet τ .B).card ∧
        (slotSet τ .A).card + (slotSet τ .B).card ≤ c) then (0 : ℝ) else 1) ≤
      (if ((univ.filter fun w => τ w ∈ ({Slot.A} : Finset Slot)).card : ℝ) ≤ a then 1 else 0) +
      (if ((univ.filter fun w => τ w ∈ ({Slot.B} : Finset Slot)).card : ℝ) ≤ b then 1 else 0) +
      (if ((c : ℝ) + 1) ≤ ((univ.filter fun w => τ w ∈ ({Slot.A, Slot.B} : Finset Slot)).card : ℝ)
        then 1 else 0) := by
    intro τ
    rw [filter_mem_single, filter_mem_single, filter_mem_A_B]
    by_cases hg : a < (slotSet τ .A).card ∧ b < (slotSet τ .B).card ∧
        (slotSet τ .A).card + (slotSet τ .B).card ≤ c
    · rw [ite_eq_left_iff.2 fun h => absurd hg h]
      positivity
    · rw [ite_eq_right_iff.2 fun h => absurd h hg]
      have h0 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by
        split_ifs <;> norm_num
      by_cases h1 : ((slotSet τ .A).card : ℝ) ≤ a
      · rw [ite_eq_left_iff.2 fun h => absurd h1 h]
        linarith [h0 (((slotSet τ .B).card : ℝ) ≤ b),
          h0 ((c : ℝ) + 1 ≤ (((slotSet τ .A).card + (slotSet τ .B).card : ℕ) : ℝ))]
      by_cases h2 : ((slotSet τ .B).card : ℝ) ≤ b
      · rw [ite_eq_left_iff.2 fun h => absurd h2 h]
        linarith [h0 (((slotSet τ .A).card : ℝ) ≤ a),
          h0 ((c : ℝ) + 1 ≤ (((slotSet τ .A).card + (slotSet τ .B).card : ℕ) : ℝ))]
      have h3 : (c : ℝ) + 1 ≤ (((slotSet τ .A).card + (slotSet τ .B).card : ℕ) : ℝ) := by
        have : ¬ ((slotSet τ .A).card + (slotSet τ .B).card ≤ c) :=
          fun h => hg ⟨not_le.1 h1, not_le.1 h2, h⟩
        exact_mod_cast (show c + 1 ≤ (slotSet τ .A).card + (slotSet τ .B).card by omega)
      rw [ite_eq_left_iff.2 fun h => absurd h3 h]
      linarith [h0 (((slotSet τ .A).card : ℝ) ≤ a), h0 (((slotSet τ .B).card : ℝ) ≤ b)]
  have hnn : ∀ τ : W → Slot, 0 ≤ ∏ w, slotProb pA pB (τ w) :=
    fun τ => prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _
  refine (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (key τ) (hnn τ)).trans ?_
  have t1 := sum_prod_mul_ite_card_le_le (W := W) (slotProb pA pB) (slotProb_nonneg hA hB hAB)
    (sum_slotProb pA pB) {Slot.A} a
  have t2 := sum_prod_mul_ite_card_le_le (W := W) (slotProb pA pB) (slotProb_nonneg hA hB hAB)
    (sum_slotProb pA pB) {Slot.B} b
  have t3 := sum_prod_mul_ite_le_card_le (W := W) (slotProb pA pB) (slotProb_nonneg hA hB hAB)
    (sum_slotProb pA pB) {Slot.A, Slot.B} ((c : ℝ) + 1)
  rw [sum_singleton, show slotProb pA pB .A = pA from rfl] at t1
  rw [sum_singleton, show slotProb pA pB .B = pB from rfl] at t2
  rw [sum_insert (by decide), sum_singleton, show slotProb pA pB .A = pA from rfl,
    show slotProb pA pB .B = pB from rfl] at t3
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add t1 t2) t3)
  simp only [mul_add, sum_add_distrib]

end Aux

theorem auxCross_adj {W : Type} [Fintype W] (τ : W → Slot) (H : SimpleGraph W) (u v : W) :
    (auxCross (τ, H)).Adj u v ↔
      H.Adj u v ∧ ((τ u = .A ∧ τ v = .B) ∨ (τ u = .B ∧ τ v = .A)) := by
  simp only [auxCross, biGraph, inf_adj, slotSet, mem_union, mem_filter, mem_univ, true_and]
  rcases hu : τ u with _ | _ | _ <;> rcases hv : τ v with _ | _ | _ <;> simp

/-! ### Transfer to `G(V, p)` -/

section Transfer

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {P M : Finset V}

theorem notMem_of_mem_bSet {w : V} (h : w ∈ bSet G P M) : w ∉ P ∪ M := by
  rw [mem_bSet] at h
  simp [h.1, h.2.1]

theorem notMem_of_mem_bSet' {w : V} (h : w ∈ bSet G M P) : w ∉ P ∪ M := by
  rw [mem_bSet] at h
  simp [h.1, h.2.1]

theorem linkSlot_eq_B (hne : (P ∪ M).Nonempty) {w : V} (hw : w ∉ P ∪ M) :
    linkSlot G P M w = .B ↔ w ∈ bSet G P M := by
  rw [linkSlot, slotOf_eq_B_iff (by convert hne), mem_bSet]
  simp only [mem_union, not_or] at hw
  tauto

theorem linkSlot_eq_A {w : V} (hw : w ∉ P ∪ M) :
    linkSlot G P M w = .A ↔ w ∈ bSet G M P := by
  rw [linkSlot, slotOf_eq_A_iff, mem_bSet]
  simp only [mem_union, not_or] at hw
  tauto

/-- The side graph is the graph of the common link inside the slot `B`. -/
theorem sideLk_eq (hne : (P ∪ M).Nonempty) :
    sideLk G P M = (auxSide (linkData G P M)).map (Function.Embedding.subtype _) := by
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨hadj, hu, hv⟩
    have hu' := notMem_of_mem_bSet hu
    have hv' := notMem_of_mem_bSet hv
    have su := (linkSlot_eq_B (G := G) hne hu').2 hu
    have sv := (linkSlot_eq_B (G := G) hne hv').2 hv
    refine ⟨⟨u, by convert hu'⟩, ⟨v, by convert hv'⟩,
      ⟨⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h), ?_⟩, su, sv⟩, rfl, rfl⟩
    change slotAdj (linkSlot G P M u) (linkSlot G P M v) (G.Adj u v)
    rw [su, sv]
    exact hadj
  · rintro ⟨u', v', ⟨⟨-, hsa⟩, hu, hv⟩, rfl, rfl⟩
    change linkSlot G P M u' = .B at hu
    change linkSlot G P M v' = .B at hv
    change slotAdj (linkSlot G P M u') (linkSlot G P M v') (G.Adj u' v') at hsa
    rw [hu, hv] at hsa
    exact ⟨hsa, (linkSlot_eq_B hne (by convert u'.2; rfl)).1 hu,
      (linkSlot_eq_B hne (by convert v'.2; rfl)).1 hv⟩

/-- The cross graph is the graph of the common link between the slots `A` and `B`. -/
theorem crossLk_eq (hne : (P ∪ M).Nonempty) :
    crossLk G P M = (auxCross (linkData G P M)).map (Function.Embedding.subtype _) := by
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨huv, hn, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' := notMem_of_mem_bSet' hu
      have hv' := notMem_of_mem_bSet hv
      have su := (linkSlot_eq_A (G := G) hu').2 hu
      have sv := (linkSlot_eq_B (G := G) hne hv').2 hv
      refine ⟨⟨u, by convert hu'⟩, ⟨v, by convert hv'⟩, (auxCross_adj _ _ _ _).2 ⟨⟨fun h => huv
        (congrArg Subtype.val h), ?_⟩, Or.inl ⟨su, sv⟩⟩, rfl, rfl⟩
      change slotAdj (linkSlot G P M u) (linkSlot G P M v) (G.Adj u v)
      rw [su, sv]
      exact hn
    · have hu' := notMem_of_mem_bSet hu
      have hv' := notMem_of_mem_bSet' hv
      have su := (linkSlot_eq_B (G := G) hne hu').2 hu
      have sv := (linkSlot_eq_A (G := G) hv').2 hv
      refine ⟨⟨u, by convert hu'⟩, ⟨v, by convert hv'⟩, (auxCross_adj _ _ _ _).2 ⟨⟨fun h => huv
        (congrArg Subtype.val h), ?_⟩, Or.inr ⟨su, sv⟩⟩, rfl, rfl⟩
      change slotAdj (linkSlot G P M u) (linkSlot G P M v) (G.Adj u v)
      rw [su, sv]
      exact hn
  · rintro ⟨u', v', h, rfl, rfl⟩
    obtain ⟨⟨hne', hsa⟩, hs⟩ := (auxCross_adj _ _ _ _).1 h
    change slotAdj (linkSlot G P M u') (linkSlot G P M v') (G.Adj u' v') at hsa
    change (linkSlot G P M u' = .A ∧ linkSlot G P M v' = .B) ∨
      (linkSlot G P M u' = .B ∧ linkSlot G P M v' = .A) at hs
    refine ⟨fun h => hne' (Subtype.ext h), ?_⟩
    rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv] at hsa
      exact ⟨hsa, Or.inl ⟨(linkSlot_eq_A (by convert u'.2; rfl)).1 hu,
        (linkSlot_eq_B hne (by convert v'.2; rfl)).1 hv⟩⟩
    · rw [hu, hv] at hsa
      exact ⟨hsa, Or.inr ⟨(linkSlot_eq_B hne (by convert u'.2; rfl)).1 hu,
        (linkSlot_eq_A (by convert v'.2; rfl)).1 hv⟩⟩

theorem real_le_linkModel (p : I) (hPM : Disjoint P M) (hne : (P ∪ M).Nonempty)
    (E : Set (SimpleGraph V)) (F : Set ((Rest P M → Slot) × SimpleGraph (Rest P M)))
    (hEF : ∀ G, G ∈ E → linkData G P M ∈ F) :
    (G(V, p)).real E ≤ (linkModel (Rest P M) p P.card M.card).real F := by
  refine (measureReal_mono (s₂ := (fun G => linkData G P M) ⁻¹' F) hEF).trans (le_of_eq ?_)
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_aux F),
    map_linkData_binomialRandom (P := P) (U := M) (p := p) hPM (by convert hne)]
  have h : ∀ i1 i2 : Fintype (Rest P M), @linkModel (Rest P M) i1 p P.card M.card =
      @linkModel (Rest P M) i2 p P.card M.card := fun i1 i2 => by rw [Subsingleton.elim i1 i2]
  exact congrArg (fun μ : Measure ((Rest P M → Slot) × SimpleGraph (Rest P M)) => μ.real F)
    (h _ _)

theorem real_not_nonempty_bSet_le (p : I) (hPM : Disjoint P M) (hne : (P ∪ M).Nonempty) :
    (G(V, p)).real {G | ¬ (bSet G P M).Nonempty} ≤
      (linkModel (Rest P M) p P.card M.card).real {x | ∀ w, x.1 w ≠ .B} :=
  real_le_linkModel p hPM hne _ _ fun _ hG w hw => hG ⟨w, (linkSlot_eq_B hne (by convert w.2)).1 hw⟩

theorem real_not_hasGap_sideLk_le (p : I) (hPM : Disjoint P M) (hne : (P ∪ M).Nonempty)
    (μ : ℝ) :
    (G(V, p)).real {G | ¬ Spectral.HasGap (sideLk G P M) μ} ≤
      (linkModel (Rest P M) p P.card M.card).real {x | ¬ Spectral.HasGap (auxSide x) μ} :=
  real_le_linkModel p hPM hne _ _ fun G hG h => hG (by
    rw [sideLk_eq hne]; exact Spectral.hasGap_map _ h)

theorem real_not_hasGap_crossLk_le (p : I) (hPM : Disjoint P M) (hne : (P ∪ M).Nonempty)
    (μ : ℝ) :
    (G(V, p)).real {G | ¬ Spectral.HasGap (crossLk G P M) μ} ≤
      (linkModel (Rest P M) p P.card M.card).real {x | ¬ Spectral.HasGap (auxCross x) μ} :=
  real_le_linkModel p hPM hne _ _ fun G hG h => hG (by
    rw [crossLk_eq hne]; exact Spectral.hasGap_map _ h)

end Transfer

/-! ### Asymptotic bounds, uniform in the ground set -/

section Asymptotic

variable {α : ℝ} {d : ℕ}

/-- `B` is empty with probability at most `exp (-n^{1-dα}/8)`, for `ℓ ≤ d`. -/
theorem eventually_noB_le (hα0 : 0 < α) (K : ℕ) {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) (hℓ : ℓ ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], n - K ≤ Fintype.card W →
      (linkModel W (pw α n) k ℓ).real {x | ∀ w, x.1 w ≠ .B} ≤
        Real.exp (-(1 / 8 * (n : ℝ) ^ (1 - d * α))) := by
  filter_upwards [eventually_side_ge_d hα0 K ℓ k hℓ] with n hn W _ hW
  refine (aux_real_noB_le (sideProb_nonneg _ k ℓ) (sideProb_nonneg _ ℓ k)
    (sideProb_add_le_one _ hkl) _ _ _).trans (Real.exp_le_exp.2 ?_)
  have hW' : ((n - K : ℕ) : ℝ) ≤ Fintype.card W := by exact_mod_cast hW
  have := mul_le_mul_of_nonneg_right hW' (sideProb_nonneg (pw α n) ℓ k)
  linarith

/-- The graph inside `B` has spectral gap below `1 - ε` with probability at most
`exp (-n^{1-dα}/16) + (n + 2) exp (-n^{1-dα}/256)`, for `ℓ + 1 ≤ d`. -/
theorem eventually_side_le (hα0 : 0 < α) (hdα : d * α < 1) (K : ℕ) {k ℓ : ℕ}
    (hkl : 1 ≤ k + ℓ) (hℓ : ℓ + 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], n - K ≤ Fintype.card W →
      Fintype.card W ≤ n →
      (linkModel W (pw α n) k ℓ).real {x | ¬ Spectral.HasGap (auxSide x) (1 - ε)} ≤
        Real.exp (-(1 / 16 * (n : ℝ) ^ (1 - d * α))) +
          ((n : ℝ) + 2) * Real.exp (-(1 / 256 * (n : ℝ) ^ (1 - d * α))) := by
  set γ := 1 - d * α with hγ
  have hγ0 : 0 < γ := by linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (eventually_binomialRandom_real_not_hasGap_le hε hε1 (by positivity : 0 < γ / 2))
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (γ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_side_ge_d (d := d) hα0 K ℓ k (by omega),
    eventually_pw_mul_side_ge_d hα0 K ℓ k hℓ, eventually_ge_atTop 1,
    hlim.eventually_ge_atTop 16, hlim.eventually_ge_atTop (4 * Real.sqrt M₀)]
    with n hn hpn hn1 h16 hM
  intro W _ hW hWn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hhalf : (n : ℝ) ^ γ = (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  set p := pw α n
  set pB := sideProb p ℓ k
  have hp0 : (0 : ℝ) ≤ p := pw_nonneg α n
  have hpB : 0 ≤ pB := sideProb_nonneg p ℓ k
  have hW' : ((n - K : ℕ) : ℝ) ≤ Fintype.card W := by exact_mod_cast hW
  have hWB : (n : ℝ) ^ γ / 4 ≤ Fintype.card W * pB :=
    hn.trans (mul_le_mul_of_nonneg_right hW' hpB)
  have hWBp : (n : ℝ) ^ γ / 4 ≤ p * (Fintype.card W * pB) :=
    hpn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW' hpB) hp0)
  have hβ : (0 : ℝ) ≤ ((n : ℝ) + 2) * Real.exp (-(1 / 256 * (n : ℝ) ^ γ)) := by positivity
  refine (aux_real_not_hasGap_side_le (sideProb_nonneg _ k ℓ) hpB (sideProb_add_le_one _ hkl)
    p p (σ p) (a := Fintype.card W * pB / 4) hβ (fun m hm hmW => ?_)).trans ?_
  · have hmn : (m : ℝ) ≤ n := by exact_mod_cast hmW.trans hWn
    have hmp : (n : ℝ) ^ γ / 16 ≤ m * p := by
      have := mul_le_mul_of_nonneg_right hm.le hp0
      nlinarith
    have hm0 : M₀ ≤ m := by
      have h1 : (4 * Real.sqrt M₀) ^ 2 ≤ (n : ℝ) ^ γ := by
        rw [hhalf, ← sq]; gcongr
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      have : (M₀ : ℝ) ≤ m := by
        have hp1 : p ≤ 1 := pw_le_one α n
        have : (m : ℝ) * p ≤ m := mul_le_of_le_one_right (by positivity) hp1
        nlinarith
      exact_mod_cast this
    have hmc : (m : ℝ) ^ (γ / 2) ≤ m * p := by
      have h1 : (m : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ (γ / 2) :=
        Real.rpow_le_rpow (by positivity) hmn (by positivity)
      have h2 : 16 * (n : ℝ) ^ (γ / 2) ≤ (n : ℝ) ^ γ := by rw [hhalf]; nlinarith
      linarith
    refine (hM₀ m hm0 p hmc).trans ?_
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (by linarith)
  · gcongr
    linarith

/-- The operator-norm budget for the cross graph: if `n^γ ≤ Y`, `p ≤ 1/2`, `1 ≤ c ≤ 6n`,
`p c ≤ 10 Y` and `n^{γ/2} ≥ 64 (65 + L) / ε`, then
`16 √p √c + 96 (⌊log₂ c⌋ + 1)² + √Y ≤ ε (1 - p) Y / 32`. -/
theorem cross_budget {γ ε p Y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) {n c : ℕ}
    (hn1 : 1 ≤ n) (hYγ : (n : ℝ) ^ γ ≤ Y) (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hc1 : 1 ≤ c)
    (hcn : (c : ℝ) ≤ 6 * n) (hpc : p * c ≤ 10 * Y)
    (hr : 64 * (65 + 3456 * (8 / γ + 1) ^ 2) / ε ≤ (n : ℝ) ^ (γ / 2)) :
    16 * Real.sqrt p * Real.sqrt (c : ℝ) + 96 * ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 +
      Real.sqrt Y ≤ ε * ((1 - p) * Y / 32) := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hYγ
  obtain ⟨L, hL⟩ : ∃ L, L = 3456 * (8 / γ + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hL] at hr
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨sY, hsY⟩ : ∃ s, s = Real.sqrt Y := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = (n : ℝ) ^ (γ / 2) := ⟨_, rfl⟩
  rw [← hrdef] at hr
  have hr2 : r * r = (n : ℝ) ^ γ := by
    rw [hrdef, ← Real.rpow_add hn0]; ring_nf
  have hsY2 : sY * sY = Y := by rw [hsY]; exact Real.mul_self_sqrt hY0.le
  have hsY0 : 0 ≤ sY := by rw [hsY]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  have hsr : r ≤ sY := by nlinarith
  have h1 : Real.sqrt p * Real.sqrt (c : ℝ) ≤ 4 * sY := by
    rw [← Real.sqrt_mul hp0]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith
  have h2 := natLog_add_one_le hγ0 hc1
  have h3 : (c : ℝ) ^ (γ / 4) ≤ 6 * (n : ℝ) ^ (γ / 4) := by
    calc (c : ℝ) ^ (γ / 4) ≤ (6 * (n : ℝ)) ^ (γ / 4) :=
          Real.rpow_le_rpow (by positivity) hcn (by positivity)
      _ = (6 : ℝ) ^ (γ / 4) * (n : ℝ) ^ (γ / 4) := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 6 * (n : ℝ) ^ (γ / 4) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have h4 : ((n : ℝ) ^ (γ / 4)) ^ 2 = r := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
  have h5 : ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 ≤ 36 * (8 / γ + 1) ^ 2 * r := by
    have h6 : ((Nat.log 2 c + 1 : ℕ) : ℝ) ≤ (8 / γ + 1) * (6 * (n : ℝ) ^ (γ / 4)) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 ≤ ((8 / γ + 1) * (6 * (n : ℝ) ^ (γ / 4))) ^ 2 := by
          gcongr
      _ = 36 * (8 / γ + 1) ^ 2 * ((n : ℝ) ^ (γ / 4)) ^ 2 := by ring
      _ = _ := by rw [h4]
  have h7 : 64 * (65 + L) ≤ ε * sY := by
    have := hr.trans hsr
    rwa [div_le_iff₀' hε] at this
  have h8 : ε * sY * sY / 64 ≤ ε * ((1 - p) * Y / 32) := by
    rw [mul_assoc ε sY sY, hsY2]
    have : Y / 2 ≤ (1 - p) * Y := by nlinarith
    nlinarith
  rw [← hsY]
  have h9 : 96 * ((Nat.log 2 c + 1 : ℕ) : ℝ) ^ 2 ≤ L * r := by rw [hL]; nlinarith
  have h10 : (65 + L) * sY ≤ ε * sY * sY / 64 := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The bound of `eventually_cross_le` for one `n`. -/
theorem cross_final (p0 : I) (hα0 : 0 ≤ α) (hγ0 : 0 < 1 - d * α) (hγ1 : 1 - d * α ≤ 1) {k ℓ : ℕ}
    (hkl : 1 ≤ k + ℓ) (hk : k ≤ d) (hℓ : ℓ ≤ d) (hkℓ : k ≤ ℓ + 1) (hℓk : ℓ ≤ k + 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {n K : ℕ}
    (hnA : (n : ℝ) ^ (1 - k * α) / 4 ≤ ((n - K : ℕ) : ℝ) * sideProb p0 k ℓ)
    (hnB : (n : ℝ) ^ (1 - ℓ * α) / 4 ≤ ((n - K : ℕ) : ℝ) * sideProb p0 ℓ k)
    (hn1 : 1 ≤ n) (hp2 : (p0 : ℝ) ≤ 1 / 2)
    (hpow : ∀ j : ℕ, (n : ℝ) * (p0 : ℝ) ^ j = (n : ℝ) ^ (1 - (j : ℝ) * α))
    (hr : 64 * (65 + 3456 * (8 / (1 - d * α) + 1) ^ 2) / ε ≤ (n : ℝ) ^ ((1 - d * α) / 2))
    (W : Type) [Fintype W] (hW : n - K ≤ Fintype.card W) (hWn : Fintype.card W ≤ n) :
    (linkModel W p0 k ℓ).real {x | ¬ Spectral.HasGap (auxCross x) (1 - ε)} ≤
      11 * (n : ℝ) * Real.exp (-(1 / 256 * (n : ℝ) ^ (1 - d * α))) := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (p0 : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hpdef ▸ p0.2.1
  have hp1 : p ≤ 1 := hpdef ▸ p0.2.2
  rw [← hpdef] at hp2
  have hpA0 := sideProb_nonneg p0 k ℓ
  have hpB0 := sideProb_nonneg p0 ℓ k
  have hpAB := sideProb_add_le_one p0 hkl
  obtain ⟨pA, hpA⟩ : ∃ x, x = sideProb p0 k ℓ := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ x, x = sideProb p0 ℓ k := ⟨_, rfl⟩
  rw [← hpA] at hpA0 hpAB hnA
  rw [← hpB] at hpB0 hpAB hnB
  obtain ⟨N, hN⟩ : ∃ x : ℝ, x = (Fintype.card W : ℝ) := ⟨_, rfl⟩
  have hW' : ((n - K : ℕ) : ℝ) ≤ N := by rw [hN]; exact_mod_cast hW
  have hWn' : N ≤ n := by rw [hN]; exact_mod_cast hWn
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = max k ℓ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n : ℝ) ^ (1 - (e : ℝ) * α) := ⟨_, rfl⟩
  have hek : (k : ℝ) ≤ e := by rw [he]; exact_mod_cast le_max_left k ℓ
  have heℓ : (ℓ : ℝ) ≤ e := by rw [he]; exact_mod_cast le_max_right k ℓ
  have hed : (e : ℝ) ≤ d := by rw [he]; exact_mod_cast max_le hk hℓ
  have hek1 : e ≤ k + 1 := by rw [he]; omega
  have heℓ1 : e ≤ ℓ + 1 := by rw [he]; omega
  have hYγ : (n : ℝ) ^ (1 - d * α) ≤ Y := by rw [hY]; exact rpow_le_rpow_of_le hn1 (by nlinarith)
  have hγ1' : (1 : ℝ) ≤ (n : ℝ) ^ (1 - d * α) := Real.one_le_rpow hn1' hγ0.le
  have hWA : Y / 4 ≤ N * pA := by
    have h1 : Y ≤ (n : ℝ) ^ (1 - k * α) := by rw [hY]; exact rpow_le_rpow_of_le hn1 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hW' hpA0]
  have hWB : Y / 4 ≤ N * pB := by
    have h1 : Y ≤ (n : ℝ) ^ (1 - ℓ * α) := by rw [hY]; exact rpow_le_rpow_of_le hn1 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hW' hpB0]
  have hnp : (n : ℝ) * p ^ e = Y := by
    rw [hY, ← hpow e, hpdef]
  have hppA : p * pA ≤ p ^ e := by
    have h1 : pA ≤ p ^ k := by
      rw [hpA, sideProb, ← hpdef]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    calc p * pA ≤ p * p ^ k := mul_le_mul_of_nonneg_left h1 hp0
      _ = p ^ (k + 1) := by ring
      _ ≤ p ^ e := pow_le_pow_of_le_one hp0 hp1 hek1
  have hppB : p * pB ≤ p ^ e := by
    have h1 : pB ≤ p ^ ℓ := by
      rw [hpB, sideProb, ← hpdef]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    calc p * pB ≤ p * p ^ ℓ := mul_le_mul_of_nonneg_left h1 hp0
      _ = p ^ (ℓ + 1) := by ring
      _ ≤ p ^ e := pow_le_pow_of_le_one hp0 hp1 heℓ1
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈4 * (N * (pA + pB))⌉₊ + 1 := ⟨_, rfl⟩
  have hc1 : (c : ℝ) ≤ 4 * (N * (pA + pB)) + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * (N * (pA + pB)) by positivity)
    rw [hc]; push_cast; linarith
  have hc2 : 4 * (N * (pA + pB)) + 1 ≤ (c : ℝ) := by
    have := Nat.le_ceil (4 * (N * (pA + pB)))
    rw [hc]; push_cast; linarith
  have hcn : (c : ℝ) ≤ 6 * n := by
    have : N * (pA + pB) ≤ N := mul_le_of_le_one_right hN0 hpAB
    linarith
  have hY1 : 1 ≤ Y := hγ1'.trans hYγ
  have hpc : p * c ≤ 10 * Y := by
    have h1 : p * c ≤ 4 * N * (p * pA + p * pB) + 2 * p :=
      calc p * c ≤ p * (4 * (N * (pA + pB)) + 2) := mul_le_mul_of_nonneg_left hc1 hp0
        _ = 4 * N * (p * pA + p * pB) + 2 * p := by ring
    have h2 : 4 * N * (p * pA + p * pB) ≤ 8 * Y :=
      calc 4 * N * (p * pA + p * pB) ≤ 4 * N * (p ^ e + p ^ e) :=
            mul_le_mul_of_nonneg_left (add_le_add hppA hppB) (by positivity)
        _ = 8 * (N * p ^ e) := by ring
        _ ≤ 8 * ((n : ℝ) * p ^ e) := by gcongr
        _ = 8 * Y := by rw [hnp]
    linarith
  have hM := cross_budget hγ0 hγ1 hε hn1 hYγ hp0 hp2 (by omega) hcn hpc hr
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ((σ p0 : I) : ℝ) := ⟨_, rfl⟩
  have hq : q = 1 - p := by rw [hqdef, unitInterval.coe_symm_eq, hpdef]
  have hY0 : 0 < Y := by linarith
  have hδ0 : 0 < (1 - p) * Y / 32 := by
    have : 0 < 1 - p := by linarith
    positivity
  have hvar : q * (1 - q) ≤ Real.sqrt p ^ 2 := by
    rw [Real.sq_sqrt hp0, hq]
    have := mul_nonneg hp0 hp0
    linarith only [this, show (1 - p) * (1 - (1 - p)) = p - p * p by ring]
  have hqa : 2 * ((1 - p) * Y / 32) ≤ q * (Y / 16) := le_of_eq (by rw [hq]; ring)
  rw [hqdef] at hvar hqa
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-(1 / 256 * (n : ℝ) ^ (1 - d * α))) := ⟨_, rfl⟩
  have hE : ∀ x : ℝ, x ≤ -(1 / 256 * (n : ℝ) ^ (1 - d * α)) → Real.exp x ≤ E :=
    fun x hx => hEdef ▸ Real.exp_le_exp.2 hx
  have e1 := hE (Y / 16 - N * pA / 2) (by linarith only [hWA, hYγ, hγ1'])
  have e2 := hE (Y / 16 - N * pB / 2) (by linarith only [hWB, hYγ, hγ1'])
  have e3 := hE (2 * (N * (pA + pB)) - (c + 1)) (by
    have h1 : N * (pA + pB) = N * pA + N * pB := mul_add _ _ _
    linarith only [hc2, hWA, hWB, hYγ, hγ1', h1])
  have e4 := hE (-((1 - p) * Y / 32) / 4) (by
    have : Y / 2 ≤ (1 - p) * Y := by nlinarith only [hp2, hY0]
    linarith only [this, hYγ, hγ1'])
  have e5 := hE (-Y / 128) (by linarith only [hYγ, hγ1'])
  have hE0 : 0 ≤ E := hEdef ▸ (Real.exp_pos _).le
  have e4' : (c : ℝ) * Real.exp (-((1 - p) * Y / 32) / 4) ≤ 6 * n * E :=
    mul_le_mul hcn e4 (Real.exp_pos _).le (by positivity)
  have hnE : E ≤ n * E := le_mul_of_one_le_left hE0 hn1'
  have hfin : Real.exp (Y / 16 - N * pA / 2) + Real.exp (Y / 16 - N * pB / 2) +
      Real.exp (2 * (N * (pA + pB)) - (c + 1)) +
      (c * Real.exp (-((1 - p) * Y / 32) / 4) + 2 * Real.exp (-(Real.sqrt Y ^ 2) / 128)) ≤
      11 * (n : ℝ) * E := by
    rw [Real.sq_sqrt hY0.le]
    linarith only [e1, e2, e3, e4', e5, hnE]
  rw [hN] at hfin
  rw [hEdef] at hfin
  subst hpA hpB
  exact (aux_real_not_hasGap_cross_le (W := W) hpA0 hpB0 hpAB p0 p0 (σ p0) (a := Y / 16)
    (b := Y / 16) (c := c) hδ0 hqa hqa (Real.sqrt_nonneg _) hvar (Real.sqrt_nonneg _) hε1
    hM).trans hfin

/-- The graph between `A` and `B` has spectral gap below `1 - ε` with probability at most
`11 n exp (-n^{1-dα}/256)`, for `k, ℓ ≤ d` with `|k - ℓ| ≤ 1`. -/
theorem eventually_cross_le (hα0 : 0 < α) (hdα : d * α < 1) (K : ℕ) {k ℓ : ℕ}
    (hkl : 1 ≤ k + ℓ) (hk : k ≤ d) (hℓ : ℓ ≤ d) (hkℓ : k ≤ ℓ + 1) (hℓk : ℓ ≤ k + 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], n - K ≤ Fintype.card W →
      Fintype.card W ≤ n →
      (linkModel W (pw α n) k ℓ).real {x | ¬ Spectral.HasGap (auxCross x) (1 - ε)} ≤
        11 * (n : ℝ) * Real.exp (-(1 / 256 * (n : ℝ) ^ (1 - d * α))) := by
  have hγ0 : 0 < 1 - d * α := by linarith
  have hγ1 : 1 - d * α ≤ 1 := by have : (0 : ℝ) ≤ d * α := by positivity
                                 linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - d * α) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_side_ge hα0 K k ℓ, eventually_side_ge hα0 K ℓ k,
    eventually_ge_atTop 1, eventually_pw_le hα0 (by norm_num : (0 : ℝ) < 1 / 2),
    hlim.eventually_ge_atTop (64 * (65 + 3456 * (8 / (1 - d * α) + 1) ^ 2) / ε)]
    with n hnA hnB hn1 hp2 hr
  intro W _ hW hWn
  exact cross_final (pw α n) hα0.le hγ0 hγ1 hkl hk hℓ hkℓ hℓk hε hε1 hnA hnB hn1 hp2
    (fun j => by rw [rpow_one_sub_eq hn1, pw_pow hα0.le hn1 j]) hr W hW hWn

end Asymptotic

end RandomInvolution
