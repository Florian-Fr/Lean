module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
public import TopComb.Probability.RandomGraph.Basic

/-!
# Restriction, independence and connectivity for independent-edge random graphs

Tools for the inhomogeneous independent-edge random graph `inhomogeneousRandomMeasure V p`
(PaperLib; every pair `e` is an edge independently with probability `p e`), which contains the
binomial random graph `G(V, p)` as the case of constant `p`
(`inhomogeneousRandomMeasure_const_eq_binomialRandom`):

* `map_comap_inhomogeneousRandomMeasure`: **restriction.** The graph induced on (the image of) an
  embedding `f : W ↪ V` is again an independent-edge random graph, with the probabilities
  `p (Sym2.map f e)`; `real_induce_inhomogeneousRandomMeasure` is the form for an induced subgraph
  `G.induce S`.
* `inhomogeneousRandomMeasure_congr`: the measure depends only on the probabilities of
  non-diagonal pairs.
* `real_iInter_inhomogeneousRandomMeasure`: **independence of local events.** Events each of which
  depends only on the edges inside one of pairwise disjoint sets of pairs are independent. This
  replaces "conditioning" arguments by products over the blocks.
* `binomialRandom_real_not_connected_le`: `P(G(V, p) is disconnected) ≤ N² e^{-pN/2}`,
  `N = |V|`, from PaperLib's cut bound; and `real_not_connected_induce_le`, the same for the
  subgraph induced on a set on which all pairs have probability `q`.
* `real_forall_not_adj_le`: a fixed vertex has no neighbour in a fixed set `S` with probability
  `∏_{s ∈ S} (1 - p s(v, s))`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory Filter SimpleGraph unitInterval
open scoped Finset

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ### Dependence on non-diagonal pairs only -/

theorem inhomogeneousWeight_congr {p p' : Sym2 V → I} (h : ∀ e, ¬ e.IsDiag → p e = p' e)
    (G : SimpleGraph V) : inhomogeneousWeight p G = inhomogeneousWeight p' G := by
  classical
  rw [inhomogeneousWeight_def, inhomogeneousWeight_def]
  exact Finset.prod_congr rfl fun e he => by rw [h e (mem_nonDiagSym2Finset_iff.mp he)]

theorem inhomogeneousRandomMeasure_congr {p p' : Sym2 V → I}
    (h : ∀ e, ¬ e.IsDiag → p e = p' e) :
    inhomogeneousRandomMeasure V p = inhomogeneousRandomMeasure V p' := by
  classical
  rw [inhomogeneousRandomMeasure_def, inhomogeneousRandomMeasure_def]
  simp_rw [inhomogeneousWeight_congr h]

/-! ### Restriction along an embedding -/

omit [Fintype V] in
/-- The event `G.comap f = H` is the cylinder "the images of the edges of `H` are present and the
images of its non-edges are absent". -/
theorem comap_eq_iff [DecidableEq V] [DecidableEq W] (f : W ↪ V) (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    G.comap f = H ↔
      (∀ e ∈ ((nonDiagSym2Finset W).filter (· ∈ H.edgeSet)).image (Sym2.map f), e ∈ G.edgeSet) ∧
      (∀ e ∈ ((nonDiagSym2Finset W).filter (· ∉ H.edgeSet)).image (Sym2.map f),
        e ∉ G.edgeSet) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with
      | _ u v => simpa using (Finset.mem_filter.mp he').2
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' using Sym2.ind with
      | _ u v => simpa using (Finset.mem_filter.mp he').2
  · rintro ⟨h₁, h₂⟩
    ext u v
    rw [comap_adj]
    by_cases huv : u = v
    · subst huv; simp
    have hnd : s(u, v) ∈ nonDiagSym2Finset W := mem_nonDiagSym2Finset_iff.mpr (by simpa using huv)
    by_cases hH : H.Adj u v
    · have := h₁ (Sym2.map f s(u, v))
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hnd, hH⟩))
      simpa [hH] using this
    · have := h₂ (Sym2.map f s(u, v))
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hnd, by simpa using hH⟩))
      simpa [hH] using this

/-- **Restriction.** The graph induced along an embedding `f : W ↪ V` by an independent-edge
random graph on `V` is the independent-edge random graph on `W` with the probabilities
`p (Sym2.map f e)`. -/
theorem map_comap_inhomogeneousRandomMeasure (f : W ↪ V) (p : Sym2 V → I) :
    (inhomogeneousRandomMeasure V p).map (SimpleGraph.comap f) =
      inhomogeneousRandomMeasure W (fun e => p (e.map f)) := by
  classical
  refine Measure.ext_of_singleton fun H => ?_
  rw [Measure.map_apply (measurable_comap f) (MeasurableSet.singleton H)]
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have hset : (SimpleGraph.comap f ⁻¹' {H} : Set (SimpleGraph V)) =
      {G : SimpleGraph V |
        (∀ e ∈ ((nonDiagSym2Finset W).filter (· ∈ H.edgeSet)).image (Sym2.map f),
          e ∈ G.edgeSet) ∧
        (∀ e ∈ ((nonDiagSym2Finset W).filter (· ∉ H.edgeSet)).image (Sym2.map f),
          e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact comap_eq_iff f G H
  have hnd : ∀ (P : Sym2 W → Prop) [DecidablePred P],
      ∀ e ∈ ((nonDiagSym2Finset W).filter P).image (Sym2.map f), ¬ e.IsDiag := by
    intro P _ e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.isDiag_map f.injective]
    exact mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he').1
  rw [hset, inhomogeneousRandomMeasure_cylinder p (hnd _) (hnd _)]
  · rw [inhomogeneousRandomMeasure_singleton, Finset.prod_image (fun x _ y _ h => hinj h),
      Finset.prod_image (fun x _ y _ h => hinj h), inhomogeneousWeight_def, Finset.prod_ite]
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp he'
    rw [hinj hab] at hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2

/-- **Restriction to an induced subgraph.** The probability of an event about `G.induce S` is
its probability under the independent-edge random graph on `S` with the restricted
probabilities. -/
theorem real_induce_inhomogeneousRandomMeasure (p : Sym2 V → I) (S : Set V) [Fintype S]
    (E : Set (SimpleGraph S)) :
    (inhomogeneousRandomMeasure V p).real {G | G.induce S ∈ E} =
      (inhomogeneousRandomMeasure S fun e => p (e.map Subtype.val)).real E := by
  have h : (inhomogeneousRandomMeasure S fun e => p (e.map Subtype.val)) =
      (inhomogeneousRandomMeasure V p).map
        (SimpleGraph.comap (Function.Embedding.subtype (· ∈ S))) :=
    (map_comap_inhomogeneousRandomMeasure (Function.Embedding.subtype (· ∈ S)) p).symm
  rw [h, map_measureReal_apply (measurable_comap _) (Set.toFinite E).measurableSet]
  rfl

/-! ### Independence of events on disjoint sets of pairs -/

/-- **Independence of local events.** If each event `E i` depends only on the edges inside `S i`,
and the sets `S i` of non-diagonal pairs are pairwise disjoint, then the events are independent:
the probability of their intersection is the product of their probabilities. -/
theorem real_iInter_inhomogeneousRandomMeasure {ι : Type*} [Fintype ι] (p : Sym2 V → I)
    {S : ι → Finset (Sym2 V)} (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag) (E : ι → Set (SimpleGraph V))
    (hE : ∀ i G G', G.edgeSet ∩ (S i : Set (Sym2 V)) = G'.edgeSet ∩ (S i : Set (Sym2 V)) →
      G ∈ E i → G' ∈ E i) :
    (inhomogeneousRandomMeasure V p).real (⋂ i, E i) =
      ∏ i, (inhomogeneousRandomMeasure V p).real (E i) := by
  classical
  let g : ∀ i, Set (Sym2 V) → Prop := fun i s => ∃ G ∈ E i, G.edgeSet ∩ (S i : Set (Sym2 V)) = s
  have hind := iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure p hdisj hS g
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind
  have hpre : ∀ i, (fun G : SimpleGraph V => g i (G.edgeSet ∩ (S i : Set (Sym2 V)))) ⁻¹'
      {True} = E i := by
    intro i
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff, iff_true, g]
    exact ⟨fun ⟨G', hG', h⟩ => hE i G' G h hG', fun h => ⟨G, h, rfl⟩⟩
  have h := hind Finset.univ (sets := fun _ => {True})
    (fun i _ => MeasurableSpace.measurableSet_top)
  simp only [Finset.mem_univ, Set.iInter_true, hpre] at h
  rw [measureReal_def, h, ENNReal.toReal_prod]
  rfl

/-! ### Missing neighbours -/

/-- A vertex `v` has no neighbour in a set `S ∌ v` with probability `∏_{s ∈ S} (1 - p s(v, s))`. -/
theorem real_forall_not_adj_inhomogeneousRandomMeasure (p : Sym2 V → I) (v : V) (S : Finset V)
    (hv : v ∉ S) :
    (inhomogeneousRandomMeasure V p).real {G | ∀ s ∈ S, ¬ G.Adj v s} =
      ∏ s ∈ S, (1 - (p s(v, s) : ℝ)) := by
  classical
  have hinj : Set.InjOn (fun s => s(v, s)) (S : Set V) := by
    intro a _ b _ h
    rcases (by simpa using h : a = b ∨ v = b ∧ a = v) with h | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hnd : ∀ e ∈ S.image (fun s => s(v, s)), ¬ e.IsDiag := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    simpa using fun h : v = s => hv (h ▸ hs)
  have h := inhomogeneousRandomMeasure_cylinder p (A := ∅) (B := S.image (fun s => s(v, s)))
    (by simp) hnd (Finset.disjoint_empty_left _)
  have hset : {G : SimpleGraph V | ∀ s ∈ S, ¬ G.Adj v s} =
      {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        ∀ e ∈ S.image (fun s => s(v, s)), e ∉ G.edgeSet} := by
    ext G
    simp
  rw [measureReal_def, hset, h, Finset.prod_empty, one_mul, Finset.prod_image hinj,
    ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun s _ => sub_nonneg.mpr (p _).2.2

/-- Two vertices `y ≠ y'` outside a set `S` have no common neighbour in `S` with probability
`∏_{x ∈ S} (1 - p s(y, x) p s(y', x))`: the events at different `x` read disjoint pairs. -/
theorem real_forall_not_common_adj_inhomogeneousRandomMeasure (p : Sym2 V → I) {y y' : V}
    (hyy' : y ≠ y') (S : Finset V) (hy : y ∉ S) (hy' : y' ∉ S) :
    (inhomogeneousRandomMeasure V p).real {G | ∀ x ∈ S, ¬ (G.Adj y x ∧ G.Adj y' x)} =
      ∏ x ∈ S, (1 - (p s(y, x) : ℝ) * (p s(y', x) : ℝ)) := by
  classical
  set μ := inhomogeneousRandomMeasure V p
  have hne : ∀ x ∈ S, s(y, x) ≠ s(y', x) := by
    intro x hx h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hyy' h1
    · exact hy (h1 ▸ hx)
  let T : {x // x ∈ S} → Finset (Sym2 V) := fun x => {s(y, x.1), s(y', x.1)}
  let E : {x // x ∈ S} → Set (SimpleGraph V) := fun x => {G | ¬ (G.Adj y x.1 ∧ G.Adj y' x.1)}
  have hT : ∀ i, ∀ e ∈ T i, ¬ e.IsDiag := by
    rintro ⟨x, hx⟩ e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simpa using fun h : y = x => hy (h ▸ hx)
    · rw [Finset.mem_singleton.mp he]
      simpa using fun h : y' = x => hy' (h ▸ hx)
  have hdisj : Pairwise fun i j => Disjoint (T i) (T j) := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ hij
    rw [Finset.disjoint_left]
    intro e he he'
    have hxx' : x ≠ x' := fun h => hij (Subtype.ext h)
    have key : ∀ z ∈ ({y, y'} : Finset V), ∀ z' ∈ ({y, y'} : Finset V), s(z, x) ≠ s(z', x') := by
      intro z hz z' hz' h
      have hz1 : z ∉ S := by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · rw [Finset.mem_singleton.mp hz]; exact hy'
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hxx' h2
      · exact hz1 (h1 ▸ hx')
    rcases Finset.mem_insert.mp he with rfl | he <;>
    rcases Finset.mem_insert.mp he' with h' | h'
    all_goals first
      | exact key _ (by simp) _ (by simp) h'
      | exact key _ (by simp) _ (by simp) (Finset.mem_singleton.mp h')
      | (rw [Finset.mem_singleton.mp he] at h'; exact key _ (by simp) _ (by simp) h')
      | (rw [Finset.mem_singleton.mp he] at h'
         exact key _ (by simp) _ (by simp) (Finset.mem_singleton.mp h'))
  have hE : ∀ i G G', G.edgeSet ∩ (T i : Set (Sym2 V)) = G'.edgeSet ∩ (T i : Set (Sym2 V)) →
      G ∈ E i → G' ∈ E i := by
    rintro ⟨x, hx⟩ G G' h hG
    have h1 := congrArg (s(y, x) ∈ ·) h
    have h2 := congrArg (s(y', x) ∈ ·) h
    simp only [Set.mem_inter_iff, mem_edgeSet, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_true, eq_iff_iff, T]
      at h1 h2
    simp only [E, Set.mem_ofPred_eq] at hG ⊢
    rwa [← h1, ← h2]
  have hset : {G : SimpleGraph V | ∀ x ∈ S, ¬ (G.Adj y x ∧ G.Adj y' x)} = ⋂ i, E i := by
    ext G
    simp [E]
  rw [hset, real_iInter_inhomogeneousRandomMeasure p hdisj hT E hE]
  rw [← Finset.prod_coe_sort S]
  refine Fintype.prod_congr _ _ fun x => ?_
  obtain ⟨x, hx⟩ := x
  have hcyl := inhomogeneousRandomMeasure_cylinder p (A := {s(y, x), s(y', x)}) (B := ∅)
    (hT ⟨x, hx⟩) (by simp) (Finset.disjoint_empty_right _)
  have hc : {G : SimpleGraph V | ¬ (G.Adj y x ∧ G.Adj y' x)} =
      {G : SimpleGraph V | (∀ e ∈ ({s(y, x), s(y', x)} : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        ∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet}ᶜ := by
    ext G
    simp
  simp only [E]
  rw [hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, measureReal_def, hcyl,
    Finset.prod_pair (hne x hx), Finset.prod_empty, mul_one, ENNReal.toReal_ofReal
      (mul_nonneg (p _).2.1 (p _).2.1)]

/-! ### Connectivity -/

/-- A graph on a type with at most one element and at least one vertex is connected. -/
theorem connected_of_card_le_one [Nonempty V] (h : Fintype.card V ≤ 1) (G : SimpleGraph V) :
    G.Connected := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  exact ⟨fun u v => Subsingleton.elim u v ▸ Reachable.refl u⟩

/-- **Disconnection bound.** `P(G(V, p) is disconnected) ≤ N² e^{-pN/2}` for `N = |V| ≥ 1`. -/
theorem binomialRandom_real_not_connected_le [Nonempty V] (p : I) :
    (G(V, p)).real {G | ¬ G.Connected} ≤
      (Fintype.card V : ℝ) ^ 2 * Real.exp (-((p : ℝ) * Fintype.card V / 2)) := by
  set N := Fintype.card V with hN
  have hN1 : 1 ≤ N := Fintype.card_pos
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · have : {G : SimpleGraph V | ¬ G.Connected} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact connected_of_card_le_one (by omega) G
    rw [this, measureReal_empty]
    positivity
  set x := (N : ℝ) * Real.exp (-((p : ℝ) * N / 2)) with hx
  have hx0 : 0 ≤ x := by positivity
  rcases le_or_gt 1 x with hx1 | hx1
  · calc (G(V, p)).real {G | ¬ G.Connected} ≤ 1 := measureReal_le_one
      _ ≤ (N : ℝ) * x := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          nlinarith
      _ = _ := by rw [hx]; ring
  refine (PaperLib.SimpleGraph.binomialRandom_real_not_connected_le_sum h2 p).trans ?_
  have hterm : ∀ k ∈ Finset.Icc 1 (N / 2),
      ((N.choose k : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (k * (N - k)) ≤ x := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hkN : k ≤ N := (Nat.div_le_self N 2).trans' hk2
    have h2k : 2 * k ≤ N := by omega
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    calc ((N.choose k : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (k * (N - k))
        ≤ (N : ℝ) ^ k * (Real.exp (-(p : ℝ))) ^ (k * (N - k)) := by
          exact mul_le_mul (by exact_mod_cast Nat.choose_le_pow N k)
            (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _)
            (pow_nonneg (sub_nonneg.mpr p.2.2) _) (by positivity)
      _ ≤ (N : ℝ) ^ k * Real.exp (-((p : ℝ) * N / 2)) ^ k := by
          gcongr
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
          have hcast : ((k * (N - k) : ℕ) : ℝ) = k * ((N : ℝ) - k) := by
            rw [Nat.cast_mul, Nat.cast_sub hkN]
          rw [hcast]
          have : (N : ℝ) / 2 ≤ (N : ℝ) - k := by
            have : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
            linarith
          have hk0 : (0 : ℝ) ≤ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hk0 hp0)]
      _ = x ^ k := by rw [hx, mul_pow]
      _ ≤ x := pow_le_of_le_one hx0 hx1.le (by omega)
  calc ∑ k ∈ Finset.Icc 1 (N / 2), ((N.choose k : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (k * (N - k))
      ≤ ∑ _k ∈ Finset.Icc 1 (N / 2), x := Finset.sum_le_sum hterm
    _ = (N / 2 : ℕ) * x := by simp
    _ ≤ (N : ℝ) * x := by
        gcongr
        exact_mod_cast Nat.div_le_self N 2
    _ = _ := by rw [hx]; ring

/-- **Disconnection bound for an induced subgraph.** If all pairs inside a nonempty set `S` have
probability `q`, the subgraph induced on `S` is disconnected with probability at most
`|S|² e^{-q|S|/2}`. -/
theorem real_not_connected_induce_le (p : Sym2 V → I) (S : Set V) [Fintype S] [Nonempty S]
    (q : I) (hq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → p s(u, v) = q) :
    (inhomogeneousRandomMeasure V p).real {G | ¬ (G.induce S).Connected} ≤
      (Fintype.card S : ℝ) ^ 2 * Real.exp (-((q : ℝ) * Fintype.card S / 2)) := by
  have h := real_induce_inhomogeneousRandomMeasure p S {H | ¬ H.Connected}
  simp only [Set.mem_ofPred_eq] at h
  rw [h, inhomogeneousRandomMeasure_congr (p' := fun _ => q),
    inhomogeneousRandomMeasure_const_eq_binomialRandom]
  · exact binomialRandom_real_not_connected_le q
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk]
      exact hq u u.2 v v.2 fun h => he (by simp [Subtype.ext h])

end TopComb.RandomGraph
