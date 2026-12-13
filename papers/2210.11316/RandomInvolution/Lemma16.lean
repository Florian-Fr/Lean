module

public import RandomInvolution.AuxModel

/-!
# Lemma 16: explicit bounds for the model `H`

Explicit, non-asymptotic forms of the two statements of Lemma 16 of arXiv:2210.11316 for the
model `H(W, p_A, p_B, q) = auxMeasure W p_A p_B q q (1 − q)` on a ground set `W` with `m = |W|`
elements:

* `aux_real_not_nonempty_le`: `P(A ∪ B = ∅) ≤ exp (-m p_s / 2)` for each side `s ∈ {A, B}`;
* `aux_real_not_connected_le_asym`: if the side `s` has at least `a₀` vertices, the graph on
  `A ∪ B` is connected as soon as the graph on side `s` is connected and every vertex on the other
  side has a neighbour on side `s`; hence
  `P(H disconnected) ≤ e^{a₀ - m p_s/2} + m² e^{-q a₀/2} + m q^{a₀}`;
* `aux_real_not_connected_le_sym`: if both sides have at least `a₀` vertices, the graph is
  connected as soon as any two vertices of `B` have a common neighbour in `A` and every vertex of
  `A` has a neighbour in `B`; hence
  `P(H disconnected) ≤ e^{a₀ - m p_A/2} + e^{a₀ - m p_B/2} + m² (1 - (1 - q)²)^{a₀} + m q^{a₀}`.

The asymptotic form of Lemma 16 is in `RandomInvolution.Lemma16Asymptotic`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset TopComb.RandomGraph

variable {W : Type} [Fintype W]

/-- The other side: `A ↔ B`. -/
def Slot.other : Slot → Slot
  | .A => .B
  | .B => .A
  | .out => .out

theorem Slot.other_ne {s : Slot} (hs : s ≠ .out) : s.other ≠ s := by
  cases s <;> simp_all [Slot.other]

theorem Slot.other_ne_out {s : Slot} (hs : s ≠ .out) : s.other ≠ .out := by
  cases s <;> simp_all [Slot.other]

theorem Slot.eq_or_eq_other {s t : Slot} (hs : s ≠ .out) (ht : t ≠ .out) : t = s ∨ t = s.other := by
  cases s <;> cases t <;> simp_all [Slot.other]

theorem slotEdge_same (q : I) {s : Slot} (hs : s ≠ .out) : slotEdge q q (σ q) s s = q := by
  cases s <;> simp_all [slotEdge]

theorem slotEdge_other (q : I) {s : Slot} (hs : s ≠ .out) :
    slotEdge q q (σ q) s.other s = σ q := by
  cases s <;> simp_all [slotEdge, Slot.other]

/-! ### Deterministic connectivity criteria -/

omit [Fintype W] in
/-- The graph on `A ∪ B` is connected if side `s` induces a connected graph and every vertex of the
other side has a neighbour on side `s`. -/
theorem auxConnected_of_side (τ : W → Slot) (G : SimpleGraph W) {s : Slot} (hs : s ≠ .out)
    (hX : (G.induce {w | τ w = s}).Connected)
    (hY : ∀ y, τ y = s.other → ∃ x, τ x = s ∧ G.Adj y x) : AuxConnected (τ, G) := by
  have hsub : {w | τ w = s} ⊆ {w | τ w ≠ .out} := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢; rw [hw]; exact hs
  obtain ⟨⟨x0, hx0⟩⟩ := hX.nonempty
  unfold AuxConnected
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x0, hsub hx0⟩, ?_⟩
  have hreachX : ∀ x (hx : τ x = s), (G.induce {w | τ w ≠ .out}).Reachable ⟨x0, hsub hx0⟩
      ⟨x, hsub hx⟩ := fun x hx =>
    (hX.preconnected ⟨x0, hx0⟩ ⟨x, hx⟩).map (induceHomOfLE G hsub).toHom
  rintro ⟨v, hv⟩
  rcases Slot.eq_or_eq_other hs hv with h | h
  · exact hreachX v h
  · obtain ⟨x, hx, hadj⟩ := hY v h
    exact (hreachX x hx).trans (Adj.reachable (G := G.induce {w | τ w ≠ .out})
      (u := ⟨x, hsub hx⟩) (v := ⟨v, hv⟩) hadj.symm)

omit [Fintype W] in
/-- The graph on `A ∪ B` is connected if `B ≠ ∅`, any two vertices of `B` have a common neighbour
in `A`, and every vertex of `A` has a neighbour in `B`. -/
theorem auxConnected_of_common (τ : W → Slot) (G : SimpleGraph W) (y0 : W) (hy0 : τ y0 = .B)
    (hB : ∀ y y', τ y = .B → τ y' = .B → y ≠ y' → ∃ x, τ x = .A ∧ G.Adj y x ∧ G.Adj y' x)
    (hA : ∀ x, τ x = .A → ∃ y, τ y = .B ∧ G.Adj x y) : AuxConnected (τ, G) := by
  set S := {w | τ w ≠ .out}
  have mem : ∀ {w} (s : Slot), τ w = s → s ≠ .out → w ∈ S := by
    intro w s h hs; simp only [S, Set.mem_ofPred_eq]; rw [h]; exact hs
  have h0 : y0 ∈ S := mem _ hy0 (by simp)
  unfold AuxConnected
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨y0, h0⟩, ?_⟩
  have hreachB : ∀ y (hy : τ y = .B), (G.induce S).Reachable ⟨y0, h0⟩ ⟨y, mem _ hy (by simp)⟩ := by
    intro y hy
    by_cases hyy : y0 = y
    · subst hyy; rfl
    obtain ⟨x, hx, h1, h2⟩ := hB y0 y hy0 hy hyy
    exact (Adj.reachable (G := G.induce S) (u := ⟨y0, h0⟩) (v := ⟨x, mem _ hx (by simp)⟩) h1).trans
      (Adj.reachable (G := G.induce S) (u := ⟨x, mem _ hx (by simp)⟩)
        (v := ⟨y, mem _ hy (by simp)⟩) h2.symm)
  rintro ⟨v, hv⟩
  rcases Slot.eq_or_eq_other (s := .A) (by simp) hv with h | h
  · obtain ⟨y, hy, hadj⟩ := hA v h
    exact (hreachB y hy).trans (Adj.reachable (G := G.induce S)
      (u := ⟨y, mem _ hy (by simp)⟩) (v := ⟨v, hv⟩) hadj.symm)
  · exact hreachB v h

/-! ### Explicit bounds -/

variable {pA pB : ℝ} (hA : 0 ≤ pA) (hB : 0 ≤ pB) (hAB : pA + pB ≤ 1)
include hA hB hAB

/-- The weight of the slot assignments with fewer than `a₀` vertices in slot `s`. -/
theorem sum_slot_lt_le (s : Slot) (a0 : ℕ) :
    ∑ τ : W → Slot, (∏ w, slotProb pA pB (τ w)) *
        (if a0 ≤ (univ.filter fun w => τ w = s).card then 0 else 1) ≤
      Real.exp (a0 - Fintype.card W * slotProb pA pB s / 2) := by
  refine le_trans ?_ (sum_slot_card_le hA hB hAB s a0)
  refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _)
  by_cases h1 : a0 ≤ (univ.filter fun w => τ w = s).card
  · rw [ite_eq_left h1]; split_ifs <;> norm_num
  · rw [ite_eq_right h1, ite_eq_left (by exact_mod_cast (not_le.mp h1).le)]

/-- **Lemma 16, nonempty, explicit.** `P(A ∪ B = ∅) ≤ exp (-m p_s / 2)` for `s ∈ {A, B}`. -/
theorem aux_real_not_nonempty_le (peA peB peAB : I) {s : Slot} (hs : s ≠ .out) :
    (auxMeasure W pA pB peA peB peAB).real {x | ¬ AuxNonempty x} ≤
      Real.exp (-(Fintype.card W * slotProb pA pB s / 2)) := by
  have h := auxMeasure_real_le hA hB hAB peA peB peAB {x | ¬ AuxNonempty x}
    (fun τ => 1 ≤ (univ.filter fun w => τ w = s).card) le_rfl (fun τ hτ => by
      obtain ⟨w, hw⟩ := card_pos.mp hτ
      have : {G : SimpleGraph W | (τ, G) ∈ {x | ¬ AuxNonempty x}} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, AuxNonempty, not_exists, not_not, Set.mem_empty_iff_false,
          iff_false, not_forall]
        refine ⟨w, ?_⟩
        rw [(mem_filter.mp hw).2]
        exact hs
      rw [this, measureReal_empty])
  refine h.trans ?_
  rw [add_zero]
  refine le_trans ?_ ((sum_slot_card_le (W := W) hA hB hAB s 0).trans (le_of_eq (by ring_nf)))
  refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _)
  by_cases h1 : 1 ≤ (univ.filter fun w => τ w = s).card
  · rw [ite_eq_left h1]; split_ifs <;> norm_num
  · rw [ite_eq_right h1, ite_eq_left (by exact_mod_cast (Nat.lt_one_iff.mp (not_le.mp h1)).le)]


omit hA hB hAB in
theorem card_filter_le_card (τ : W → Slot) (s : Slot) :
    ((univ.filter fun w => τ w = s).card : ℝ) ≤ Fintype.card W := by
  exact_mod_cast card_filter_le _ _

/-- **Lemma 16, connected, explicit, one large side `s`.** -/
theorem aux_real_not_connected_le_asym (q : I) {s : Slot} (hs : s ≠ .out) (a0 : ℕ)
    (ha0 : 1 ≤ a0) :
    (auxMeasure W pA pB q q (σ q)).real {x | ¬ AuxConnected x} ≤
      Real.exp (a0 - Fintype.card W * slotProb pA pB s / 2) +
        ((Fintype.card W : ℝ) ^ 2 * Real.exp (-((q : ℝ) * a0 / 2)) +
          Fintype.card W * (q : ℝ) ^ a0) := by
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  refine (auxMeasure_real_le hA hB hAB q q (σ q) _
    (fun τ => a0 ≤ (univ.filter fun w => τ w = s).card) (by positivity) ?_).trans
    (add_le_add_left (sum_slot_lt_le hA hB hAB s a0) _)
  intro τ hτ
  set X := univ.filter fun w => τ w = s with hXdef
  set Y := univ.filter fun w => τ w = s.other with hYdef
  set μ := inhomogeneousRandomMeasure W (edgeProb τ q q (σ q))
  have hXcard : (a0 : ℝ) ≤ X.card := by exact_mod_cast hτ
  have hXm : (X.card : ℝ) ≤ Fintype.card W := card_filter_le_card τ s
  have hYm : (Y.card : ℝ) ≤ Fintype.card W := card_filter_le_card τ s.other
  obtain ⟨x0, hx0⟩ := card_pos.mp (lt_of_lt_of_le ha0 hτ)
  have : Nonempty ↑(X : Set W) := ⟨⟨x0, hx0⟩⟩
  have hsub : {G | (τ, G) ∈ {x | ¬ AuxConnected x}} ⊆
      {G : SimpleGraph W | ¬ (G.induce (X : Set W)).Connected} ∪
        ⋃ y ∈ Y, {G : SimpleGraph W | ∀ x ∈ X, ¬ G.Adj y x} := by
    intro G hG
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_iUnion, not_exists,
      not_forall] at hcon
    apply hG
    refine auxConnected_of_side τ G hs ?_ fun y hy => ?_
    · have hXset : (X : Set W) = {w | τ w = s} := by ext w; simp [X]
      rw [← hXset]
      exact hcon.1
    · obtain ⟨x, hx, hadj⟩ := hcon.2 y (by simp [Y, hy])
      exact ⟨x, (mem_filter.mp hx).2, hadj⟩
  have h1 : μ.real {G : SimpleGraph W | ¬ (G.induce (X : Set W)).Connected} ≤
      (Fintype.card W : ℝ) ^ 2 * Real.exp (-((q : ℝ) * a0 / 2)) := by
    refine (real_not_connected_induce_le _ (X : Set W) q fun u hu v hv huv => ?_).trans ?_
    · have hu' : τ u = s := by simpa [X] using hu
      have hv' : τ v = s := by simpa [X] using hv
      rw [edgeProb_mk, hu', hv', slotEdge_same q hs]
    · have hc : (Fintype.card ↑(X : Set W) : ℝ) = X.card := by simp
      rw [hc]
      gcongr
  have h2 : μ.real (⋃ y ∈ Y, {G : SimpleGraph W | ∀ x ∈ X, ¬ G.Adj y x}) ≤
      Fintype.card W * (q : ℝ) ^ a0 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hy : ∀ y ∈ Y, μ.real {G : SimpleGraph W | ∀ x ∈ X, ¬ G.Adj y x} ≤ (q : ℝ) ^ a0 := by
      intro y hy
      have hyX : y ∉ X := by
        simp only [Y, X, mem_filter, mem_univ, true_and] at hy ⊢
        rw [hy]; exact Slot.other_ne hs
      rw [real_forall_not_adj_inhomogeneousRandomMeasure _ y X hyX]
      have : ∀ x ∈ X, (1 - (edgeProb τ q q (σ q) s(y, x) : ℝ)) = q := by
        intro x hx
        simp only [Y, X, mem_filter, mem_univ, true_and] at hy hx
        rw [edgeProb_mk, hy, hx, slotEdge_other q hs, unitInterval.coe_symm_eq]
        ring
      rw [prod_congr rfl this, prod_const]
      exact pow_le_pow_of_le_one hq0 hq1 hτ
    calc ∑ y ∈ Y, μ.real {G : SimpleGraph W | ∀ x ∈ X, ¬ G.Adj y x}
        ≤ ∑ _y ∈ Y, (q : ℝ) ^ a0 := sum_le_sum hy
      _ = Y.card * (q : ℝ) ^ a0 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  calc μ.real {G | (τ, G) ∈ {x | ¬ AuxConnected x}}
      ≤ μ.real ({G : SimpleGraph W | ¬ (G.induce (X : Set W)).Connected} ∪
          ⋃ y ∈ Y, {G : SimpleGraph W | ∀ x ∈ X, ¬ G.Adj y x}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- **Lemma 16, connected, explicit, two large sides.** -/
theorem aux_real_not_connected_le_sym (q : I) (a0 : ℕ) (ha0 : 1 ≤ a0) :
    (auxMeasure W pA pB q q (σ q)).real {x | ¬ AuxConnected x} ≤
      (Real.exp (a0 - Fintype.card W * pA / 2) + Real.exp (a0 - Fintype.card W * pB / 2)) +
        ((Fintype.card W : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) ^ a0 +
          Fintype.card W * (q : ℝ) ^ a0) := by
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hr0 : 0 ≤ 1 - (1 - (q : ℝ)) ^ 2 := by nlinarith
  have hr1 : 1 - (1 - (q : ℝ)) ^ 2 ≤ 1 := by nlinarith
  let good : (W → Slot) → Prop := fun τ =>
    a0 ≤ (univ.filter fun w => τ w = .A).card ∧ a0 ≤ (univ.filter fun w => τ w = .B).card
  refine (auxMeasure_real_le hA hB hAB q q (σ q) _ good (by positivity) ?_).trans
    (add_le_add_left ?_ _)
  swap
  · have hA' := sum_slot_lt_le (W := W) hA hB hAB .A a0
    have hB' := sum_slot_lt_le (W := W) hA hB hAB .B a0
    simp only [slotProb] at hA' hB'
    refine le_trans ?_ (add_le_add hA' hB')
    rw [← sum_add_distrib]
    refine sum_le_sum fun τ _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun w _ => slotProb_nonneg hA hB hAB _)
    simp only [good]
    split_ifs <;> simp_all
  intro τ hτ
  set X := univ.filter fun w => τ w = .A
  set Y := univ.filter fun w => τ w = .B
  set μ := inhomogeneousRandomMeasure W (edgeProb τ q q (σ q))
  have hXm : (X.card : ℝ) ≤ Fintype.card W := card_filter_le_card τ .A
  have hYm : (Y.card : ℝ) ≤ Fintype.card W := card_filter_le_card τ .B
  obtain ⟨y0, hy0⟩ := card_pos.mp (lt_of_lt_of_le ha0 hτ.2)
  have hsub : {G | (τ, G) ∈ {x | ¬ AuxConnected x}} ⊆
      (⋃ y ∈ Y, ⋃ y' ∈ Y.erase y, {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)}) ∪
        ⋃ x ∈ X, {G : SimpleGraph W | ∀ y ∈ Y, ¬ G.Adj x y} := by
    intro G hG
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_forall, not_not] at hcon
    apply hG
    refine auxConnected_of_common τ G y0 (mem_filter.mp hy0).2 (fun y y' hy hy' hyy' => ?_)
      (fun x hx => ?_)
    · obtain ⟨x, hx, h⟩ := hcon.1 y (by simp [Y, hy]) y'
        (mem_erase.mpr ⟨Ne.symm hyy', by simp [Y, hy']⟩)
      exact ⟨x, (mem_filter.mp hx).2, h⟩
    · obtain ⟨y, hy, h⟩ := hcon.2 x (by simp [X, hx])
      exact ⟨y, (mem_filter.mp hy).2, h⟩
  have h1 : μ.real (⋃ y ∈ Y, ⋃ y' ∈ Y.erase y,
      {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)}) ≤
      (Fintype.card W : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) ^ a0 := by
    have hpair : ∀ y ∈ Y, ∀ y' ∈ Y.erase y,
        μ.real {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)} ≤
          (1 - (1 - (q : ℝ)) ^ 2) ^ a0 := by
      intro y hy y' hy'
      obtain ⟨hne, hy'⟩ := mem_erase.mp hy'
      have hyX : ∀ z ∈ Y, z ∉ X := by
        intro z hz hzX
        simp only [Y, X, mem_filter, mem_univ, true_and] at hz hzX
        rw [hz] at hzX; exact Slot.noConfusion hzX
      rw [real_forall_not_common_adj_inhomogeneousRandomMeasure _ (Ne.symm hne) X (hyX y hy)
        (hyX y' hy')]
      have : ∀ x ∈ X, (1 - (edgeProb τ q q (σ q) s(y, x) : ℝ) *
          (edgeProb τ q q (σ q) s(y', x) : ℝ)) = 1 - (1 - (q : ℝ)) ^ 2 := by
        intro x hx
        simp only [Y, X, mem_filter, mem_univ, true_and] at hy hy' hx
        rw [edgeProb_mk, edgeProb_mk, hy, hy', hx]
        simp only [slotEdge, unitInterval.coe_symm_eq]
        ring
      rw [prod_congr rfl this, prod_const]
      exact pow_le_pow_of_le_one hr0 hr1 hτ.1
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ y ∈ Y, μ.real (⋃ y' ∈ Y.erase y,
          {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)})
        ≤ ∑ y ∈ Y, ∑ y' ∈ Y.erase y,
          μ.real {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)} :=
          sum_le_sum fun y _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ Y, ∑ _y' ∈ Y, (1 - (1 - (q : ℝ)) ^ 2) ^ a0 := by
          refine sum_le_sum fun y hy => ?_
          refine (sum_le_sum (hpair y hy)).trans ?_
          rw [sum_const, sum_const]
          gcongr
          exact erase_subset _ _
      _ = (Y.card : ℝ) ^ 2 * (1 - (1 - (q : ℝ)) ^ 2) ^ a0 := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have h2 : μ.real (⋃ x ∈ X, {G : SimpleGraph W | ∀ y ∈ Y, ¬ G.Adj x y}) ≤
      Fintype.card W * (q : ℝ) ^ a0 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hx : ∀ x ∈ X, μ.real {G : SimpleGraph W | ∀ y ∈ Y, ¬ G.Adj x y} ≤ (q : ℝ) ^ a0 := by
      intro x hx
      have hxY : x ∉ Y := by
        simp only [Y, X, mem_filter, mem_univ, true_and] at hx ⊢
        rw [hx]; exact Slot.noConfusion
      rw [real_forall_not_adj_inhomogeneousRandomMeasure _ x Y hxY]
      have : ∀ y ∈ Y, (1 - (edgeProb τ q q (σ q) s(x, y) : ℝ)) = q := by
        intro y hy
        simp only [Y, X, mem_filter, mem_univ, true_and] at hy hx
        rw [edgeProb_mk, hy, hx]
        simp only [slotEdge, unitInterval.coe_symm_eq]
        ring
      rw [prod_congr rfl this, prod_const]
      exact pow_le_pow_of_le_one hq0 hq1 hτ.2
    calc ∑ x ∈ X, μ.real {G : SimpleGraph W | ∀ y ∈ Y, ¬ G.Adj x y}
        ≤ ∑ _x ∈ X, (q : ℝ) ^ a0 := sum_le_sum hx
      _ = X.card * (q : ℝ) ^ a0 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  calc μ.real {G | (τ, G) ∈ {x | ¬ AuxConnected x}}
      ≤ μ.real ((⋃ y ∈ Y, ⋃ y' ∈ Y.erase y,
          {G : SimpleGraph W | ∀ x ∈ X, ¬ (G.Adj y x ∧ G.Adj y' x)}) ∪
          ⋃ x ∈ X, {G : SimpleGraph W | ∀ y ∈ Y, ¬ G.Adj x y}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2

end RandomInvolution
