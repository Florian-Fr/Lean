module

public import TopComb.Probability.RandomGraph.Spectral
public import TopComb.Probability.RandomGraph.Tail

/-!
# Deleting edges, random bipartite subgraphs and an upper tail

* `sum_prod_mul_ite_le_card_le`: **upper tail for independent types**:
  `P(#{w | τ w ∈ S} ≥ a) ≤ exp (2 |W| π(S) - a)`, by the exponential moment `E[e^{#}]`;
* `map_inf_inhomogeneousRandomMeasure`: **deleting edges.** If `G` is the independent-edge random
  graph with probabilities `p` and `F` is a fixed graph, `G ⊓ F` is the independent-edge random
  graph with probabilities `p e · 1[e ∈ F]`;
* `biGraph S A`: the complete bipartite graph between `A` and `S \ A`;
* `real_not_hasGap_inf_biGraph_le`: the edges of an independent-edge random graph between `A` and
  `S \ A`, all present with the same probability `q`, form a spectral expander outside an event
  of probability `|S| e^{-δ/4} + 2 e^{-t²/128}` (the bound `crossProb_real_not_hasGap_le` for the
  random bipartite graph, after restriction to `S` and relabelling).
-/

@[expose] public section

noncomputable section

namespace TopComb.RandomGraph

open Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval

/-! ### Upper tail -/

/-- **Upper tail for independent types.** -/
theorem sum_prod_mul_ite_le_card_le {W T : Type*} [Fintype W] [DecidableEq W] [Fintype T]
    [DecidableEq T] (π : T → ℝ) (hπ : ∀ t, 0 ≤ π t) (hsum : ∑ t, π t = 1) (S : Finset T)
    (a : ℝ) :
    ∑ τ : W → T, (∏ w, π (τ w)) *
        (if a ≤ ((univ.filter fun w => τ w ∈ S).card : ℝ) then 1 else 0) ≤
      Real.exp (2 * (Fintype.card W * ∑ t ∈ S, π t) - a) := by
  classical
  set πS := ∑ t ∈ S, π t with hπS
  have hπS0 : 0 ≤ πS := sum_nonneg fun t _ => hπ t
  set f : T → ℝ := fun t => π t * Real.exp (if t ∈ S then 1 else 0) with hf
  have hf_sum : ∑ t, f t = 1 + (Real.exp 1 - 1) * πS := by
    have : ∀ t, f t = π t + (if t ∈ S then (Real.exp 1 - 1) * π t else 0) := by
      intro t
      simp only [hf]
      split_ifs
      · ring
      · simp
    simp_rw [this, sum_add_distrib, hsum, sum_ite_mem, univ_inter, ← mul_sum, hπS]
  have he : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
  have hf_le : ∑ t, f t ≤ Real.exp (2 * πS) := by
    rw [hf_sum]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  have hind : ∀ τ : W → T, (if a ≤ ((univ.filter fun w => τ w ∈ S).card : ℝ) then (1 : ℝ) else 0)
      ≤ Real.exp (-a) * ∏ w, Real.exp (if τ w ∈ S then 1 else 0) := by
    intro τ
    rw [← Real.exp_sum, ← Real.exp_add]
    have hcard : ((univ.filter fun w => τ w ∈ S).card : ℝ) =
        ∑ w, (if τ w ∈ S then (1 : ℝ) else 0) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    split_ifs with h
    · rw [Real.one_le_exp_iff]
      rw [hcard] at h
      linarith
    · exact (Real.exp_pos _).le
  calc ∑ τ : W → T, (∏ w, π (τ w)) *
        (if a ≤ ((univ.filter fun w => τ w ∈ S).card : ℝ) then 1 else 0)
      ≤ ∑ τ : W → T, (∏ w, π (τ w)) *
          (Real.exp (-a) * ∏ w, Real.exp (if τ w ∈ S then 1 else 0)) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hind τ)
          (prod_nonneg fun w _ => hπ (τ w))
    _ = Real.exp (-a) * ∑ τ : W → T, ∏ w, f (τ w) := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [hf]
        simp only [prod_mul_distrib]
        ring
    _ = Real.exp (-a) * ∏ _w : W, ∑ t, f t := by
        rw [Fintype.prod_sum (fun (_ : W) t => f t)]
    _ ≤ Real.exp (-a) * ∏ _w : W, Real.exp (2 * πS) := by
        gcongr
        exact fun _ _ => sum_nonneg fun t _ => mul_nonneg (hπ t) (Real.exp_pos _).le
    _ = Real.exp (2 * (Fintype.card W * πS) - a) := by
        rw [prod_const, card_univ, ← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

/-! ### Deleting edges -/

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- **Deleting edges.** The intersection of the independent-edge random graph with probabilities
`p` with a fixed graph `F` is the independent-edge random graph with probabilities
`p e · 1[e ∈ F]`. -/
theorem map_inf_inhomogeneousRandomMeasure (p : Sym2 V → I) (F : SimpleGraph V) :
    (inhomogeneousRandomMeasure V p).map (· ⊓ F) =
      inhomogeneousRandomMeasure V fun e => if e ∈ F.edgeSet then p e else 0 := by
  classical
  refine Measure.ext_of_singleton fun H => ?_
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton H),
    inhomogeneousRandomMeasure_singleton, inhomogeneousWeight_def]
  by_cases hHF : H ≤ F
  · set A := (nonDiagSym2Finset V).filter (· ∈ H.edgeSet)
    set B := (nonDiagSym2Finset V).filter (fun e => e ∈ F.edgeSet ∧ e ∉ H.edgeSet)
    have hset : (fun G => G ⊓ F) ⁻¹' {H} =
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, A, B, mem_filter,
        mem_nonDiagSym2Finset_iff, and_imp]
      constructor
      · rintro rfl
        refine ⟨fun e _ he => ?_, fun e _ _ he => ?_⟩
        · rw [edgeSet_inf] at he; exact he.1
        · rw [edgeSet_inf] at he; tauto
      · rintro ⟨h1, h2⟩
        refine edgeSet_injective (Set.ext fun e => ?_)
        rw [edgeSet_inf]
        by_cases hd : e.IsDiag
        · constructor
          · rintro ⟨he, -⟩; exact absurd hd (G.not_isDiag_of_mem_edgeSet he)
          · intro he; exact absurd hd (H.not_isDiag_of_mem_edgeSet he)
        · constructor
          · rintro ⟨hG, hF⟩
            by_contra hH
            exact h2 e hd hF hH hG
          · intro he
            exact ⟨h1 e hd he, edgeSet_mono hHF he⟩
    have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he => mem_nonDiagSym2Finset_iff.1 (mem_filter.1 he).1
    have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he => mem_nonDiagSym2Finset_iff.1 (mem_filter.1 he).1
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e he he'
      exact (mem_filter.1 he').2.2 (mem_filter.1 he).2
    rw [hset, inhomogeneousRandomMeasure_cylinder p hA hB hAB]
    congr 1
    rw [prod_ite]
    congr 1
    · refine prod_congr rfl fun e he => ?_
      rw [ite_eq_left_iff.2 fun h => absurd (edgeSet_mono hHF (mem_filter.1 he).2) h]
    · have : ∀ e ∈ (nonDiagSym2Finset V).filter (fun e => e ∉ H.edgeSet),
          (1 - ((if e ∈ F.edgeSet then p e else 0 : I) : ℝ)) =
            if e ∈ F.edgeSet then 1 - (p e : ℝ) else 1 := fun e _ => by
        split_ifs <;> simp
      rw [prod_congr rfl this, prod_ite, prod_const_one, mul_one, filter_filter]
      refine prod_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
      tauto
  · have hset : (fun G => G ⊓ F) ⁻¹' {H} = ∅ := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hHF inf_le_right
    rw [hset, measure_empty]
    obtain ⟨u, v, huv, hF⟩ : ∃ u v, H.Adj u v ∧ ¬ F.Adj u v := by
      by_contra h
      push Not at h
      exact hHF fun u v huv => h u v huv
    symm
    rw [ENNReal.ofReal_eq_zero]
    refine le_of_eq (prod_eq_zero (i := s(u, v)) (mem_nonDiagSym2Finset_iff.2 (by
      simpa using huv.ne)) ?_)
    simp [huv, hF]

/-! ### Induced subgraphs with constant probabilities -/

/-- If all pairs inside `S` are edges with the same probability `q`, the subgraph induced on `S`
has spectral gap below `μ` with at most the probability that `G(|S|, q)` has. -/
theorem real_not_hasGap_induce_le_of_const [DecidableEq V] (p : Sym2 V → I) (S : Finset V)
    (q : I) (hp : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → p s(u, v) = q) (μ : ℝ) :
    (inhomogeneousRandomMeasure V p).real {G | ¬ Spectral.HasGap (G.induce (S : Set V)) μ} ≤
      (G(Fin S.card, q)).real {H | ¬ Spectral.HasGap H μ} := by
  have e1 := real_induce_inhomogeneousRandomMeasure p (S : Set V)
    {H | ¬ Spectral.HasGap H μ}
  have e2 := real_induce_inhomogeneousRandomMeasure (fun _ => q) (S : Set V)
    {H | ¬ Spectral.HasGap H μ}
  have e3 : (inhomogeneousRandomMeasure (S : Set V) fun e => p (e.map Subtype.val)) =
      inhomogeneousRandomMeasure (S : Set V) fun e => (fun _ => q) (e.map Subtype.val) := by
    refine inhomogeneousRandomMeasure_congr fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
    have huv : (u : V) ≠ v := fun h => he (by simp [Subtype.ext h])
    simpa using hp u u.2 v v.2 huv
  calc (inhomogeneousRandomMeasure V p).real {G | ¬ Spectral.HasGap (G.induce (S : Set V)) μ}
      = _ := e1
    _ = (inhomogeneousRandomMeasure V fun _ => q).real
          {G | ¬ Spectral.HasGap (G.induce (S : Set V)) μ} := by rw [e3, ← e2]; rfl
    _ = (G(V, q)).real {G | ¬ Spectral.HasGap (G.induce (S : Set V)) μ} := by
        rw [inhomogeneousRandomMeasure_const_eq_binomialRandom]
    _ ≤ _ := binomialRandom_real_not_hasGap_induce_le q S μ

/-! ### Random bipartite subgraphs -/

variable [DecidableEq V]

/-- The complete bipartite graph between `A` and `S \ A`. -/
def biGraph (S A : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ (u ∈ A ↔ v ∉ A)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, by tauto⟩⟩
  loopless := ⟨fun _ h => by tauto⟩

/-- **Random bipartite subgraphs are expanders.** If all pairs between `A ⊆ S` and `S \ A` are
edges with probability `q`, the bipartite subgraph between `A` and `S \ A` of the independent-edge
random graph has spectral gap at least `1 - ε` outside an event of probability at most
`|S| e^{-δ/4} + 2 e^{-t²/128}`, under the hypotheses of `crossProb_real_not_hasGap_le`. -/
theorem real_not_hasGap_inf_biGraph_le (p : Sym2 V → I) (S A : Finset V) (hAS : A ⊆ S) (q : I)
    (hp : ∀ u ∈ A, ∀ v ∈ S, v ∉ A → p s(u, v) = q) {δ sg t ε : ℝ} (hδ : 0 < δ)
    (hA : 2 * δ ≤ q * A.card) (hAc : 2 * δ ≤ q * (S \ A).card) (hsg : 0 ≤ sg)
    (hvar : (q : ℝ) * (1 - q) ≤ sg ^ 2) (ht : 0 ≤ t) (hε : ε < 1)
    (hM : 16 * sg * Real.sqrt (S.card : ℝ) + 96 * ((Nat.log 2 S.card + 1 : ℕ) : ℝ) ^ 2 + t ≤
      ε * δ) :
    (inhomogeneousRandomMeasure V p).real {H | ¬ Spectral.HasGap (H ⊓ biGraph S A) (1 - ε)} ≤
      S.card * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128) := by
  classical
  set F := biGraph S A
  set p' : Sym2 V → I := fun e => if e ∈ F.edgeSet then p e else 0
  -- restrict to `S`
  have h1 : {H : SimpleGraph V | ¬ Spectral.HasGap (H ⊓ F) (1 - ε)} ⊆
      (· ⊓ F) ⁻¹' {H | ¬ Spectral.HasGap (H.induce (S : Set V)) (1 - ε)} :=
    fun H hH h => hH (Spectral.hasGap_of_induce _ S
      (fun u v (huv : (H ⊓ F).Adj u v) => huv.2.1) h)
  refine (measureReal_mono h1).trans ?_
  rw [← map_measureReal_apply Measurable.of_discrete (Set.toFinite _).measurableSet,
    map_inf_inhomogeneousRandomMeasure]
  rw [show {H : SimpleGraph V | ¬ Spectral.HasGap (H.induce (S : Set V)) (1 - ε)} =
    {H | H.induce (S : Set V) ∈ {K : SimpleGraph (S : Set V) | ¬ Spectral.HasGap K (1 - ε)}}
    from rfl, real_induce_inhomogeneousRandomMeasure]
  -- relabel `S` by `Fin S.card`
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  let e : Fin S.card ≃ (S : Set V) := (Fintype.equivFinOfCardEq hcard).symm
  have hsub : {H : SimpleGraph (S : Set V) | ¬ Spectral.HasGap H (1 - ε)} ⊆
      SimpleGraph.comap e.toEmbedding ⁻¹' {K | ¬ Spectral.HasGap K (1 - ε)} :=
    fun H hH hK => hH (Spectral.hasGap_of_comap_equiv H e hK)
  set A' := univ.filter fun i => ((e i : V) ∈ A)
  refine (measureReal_mono hsub).trans ?_
  rw [← map_measureReal_apply (measurable_comap _) (Set.toFinite _).measurableSet,
    map_comap_inhomogeneousRandomMeasure]
  rw [inhomogeneousRandomMeasure_congr (p' := crossProb A' q) ?_]
  · have hA' : A'.card = A.card := by
      refine card_bij (fun i _ => (e i : V)) (fun i hi => (mem_filter.1 hi).2)
        (fun i _ j _ h => e.injective (Subtype.ext h)) (fun v hv => ?_)
      exact ⟨e.symm ⟨v, hAS hv⟩, by simp [A', hv], by simp⟩
    have hA'c : A'ᶜ.card = (S \ A).card := by
      refine card_bij (fun i _ => (e i : V)) (fun i hi => ?_)
        (fun i _ j _ h => e.injective (Subtype.ext h)) (fun v hv => ?_)
      · simp only [A', mem_compl, mem_filter, mem_univ, true_and] at hi
        exact mem_sdiff.2 ⟨(e i).2, hi⟩
      · obtain ⟨hvS, hvA⟩ := mem_sdiff.1 hv
        exact ⟨e.symm ⟨v, hvS⟩, by simp [A', hvA], by simp⟩
    exact crossProb_real_not_hasGap_le A' q hδ (by rw [hA']; exact hA) (by rw [hA'c]; exact hAc)
      hsg hvar ht hε hM
  · intro x hx
    induction x using Sym2.ind with
    | _ i j =>
    have hij : i ≠ j := by simpa using hx
    have hi : (e i : V) ∈ S := (e i).2
    have hj : (e j : V) ∈ S := (e j).2
    by_cases hiA : (e i : V) ∈ A <;> by_cases hjA : (e j : V) ∈ A
    · simp [A', crossProb_apply, F, biGraph, hiA, hjA]
    · simp [A', crossProb_apply, F, biGraph, hiA, hjA, hp _ hiA _ hj hjA]
    · have h3 : p s((e i : V), (e j : V)) = q := by
        rw [Sym2.eq_swap]; exact hp _ hjA _ hi hiA
      simp [A', crossProb_apply, F, biGraph, hiA, hjA, h3]
    · simp [A', crossProb_apply, F, biGraph, hiA, hjA]

end TopComb.RandomGraph
