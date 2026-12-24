module

public import TopComb.Probability.RandomGraph.Restrict
public import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Induced copies of a balanced graph in `G(n, n^{-α})`

For a graph `H` on `Fin m` and the binomial random graph `G(V, p)`:

* `pairsIn s`: the pairs of distinct vertices of a finite set `s` (`card_pairsIn`: there are
  `C(|s|, 2)` of them); `eIn H U`: the number of edges of `H` inside `U`;
* `real_forall_mem_edgeSet`: all pairs of a set `A` are edges with probability `p^{|A|}`;
* `Induced H G e`: the embedding `e` maps `H` onto an induced subgraph of `G`; `real_induced`: its
  probability `p^e (1 − p)^{C(m,2) − e}`; `real_induced_adj`: the same together with a vertex
  outside the copy adjacent to all of `e(X)`; `real_induced_inter_of_card_le_one`: copies on
  vertex sets sharing at most one vertex are independent;
* `copyCount`, `badCount`: the number of induced copies of `H` on `m`-subsets of `V` (in their
  increasing labelling), and the number of pairs of a copy and a vertex outside it adjacent to all
  of `X₁` or to all of `X₂`; `integral_copyCount`, `integral_badCount_le`: their expectations;
* `variance_copyCount_le`, `sum_overlap_copy_le`: the second moment of `copyCount` for a graph
  with `a · eIn H U ≤ b |U|` for all `U` (balance), by the overlap of two copies;
* `whp_exists_induced_free`: for such `H` with `α > 0`, `α b < a`, and two sets `X₁`, `X₂` of
  vertices of `H` with `α |Xᵢ| > 1`, with high probability `G(n, n^{-α})` contains an induced copy
  of `H` such that no vertex outside it is adjacent to all of `X₁` or to all of `X₂`.

The second moment uses the variance bound `variance_sum_indicator_one_le` of the vendored PaperLib
(`SetBernoulli/SecondMoment`), Chebyshev's inequality for the number of copies and Markov's
inequality for the number of bad pairs. Used in `papers/2210.11316` for the two cones over
cross-polytope boundaries with adjacent apexes.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.RandomGraph

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter

/-! ### Pairs inside a set -/

section Pairs

variable {V : Type}

/-- The pairs of distinct vertices of `s`. -/
def pairsIn (s : Finset V) : Finset (Sym2 V) := s.offDiag.image (Function.uncurry Sym2.mk)

theorem mk_mem_pairsIn {s : Finset V} {a b : V} : s(a, b) ∈ pairsIn s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  simp only [pairsIn, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, Ne.symm hxy⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem mem_pairsIn {s : Finset V} {e : Sym2 V} :
    e ∈ pairsIn s ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ s := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_pairsIn, Sym2.mk_isDiag_iff]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    tauto

theorem card_pairsIn (s : Finset V) : #(pairsIn s) = (#s).choose 2 :=
  Sym2.card_image_offDiag s

theorem not_isDiag_of_mem_pairsIn {s : Finset V} {e : Sym2 V} (h : e ∈ pairsIn s) : ¬ e.IsDiag :=
  (mem_pairsIn.1 h).1

theorem pairsIn_mono {s t : Finset V} (h : s ⊆ t) : pairsIn s ⊆ pairsIn t := fun _ he =>
  mem_pairsIn.2 ⟨(mem_pairsIn.1 he).1, fun v hv => h ((mem_pairsIn.1 he).2 v hv)⟩

theorem pairsIn_inter (s t : Finset V) : pairsIn s ∩ pairsIn t = pairsIn (s ∩ t) := by
  ext e
  simp only [mem_inter, mem_pairsIn]
  constructor
  · rintro ⟨⟨h, hs⟩, -, ht⟩
    exact ⟨h, fun v hv => ⟨hs v hv, ht v hv⟩⟩
  · rintro ⟨h, hst⟩
    exact ⟨⟨h, fun v hv => (hst v hv).1⟩, h, fun v hv => (hst v hv).2⟩

theorem pairsIn_eq_empty_of_card_le_one {s : Finset V} (h : #s ≤ 1) : pairsIn s = ∅ := by
  rw [← card_eq_zero, card_pairsIn, Nat.choose_eq_zero_of_lt (by omega)]
end Pairs

/-! ### Probabilities -/

section Prob

variable {V : Type} [Fintype V]

/-- Every set of graphs on a finite vertex type is measurable. -/
theorem measurableSet_simpleGraph (E : Set (SimpleGraph V)) : MeasurableSet E :=
  (Set.toFinite E).measurableSet

/-- The probability that all pairs of `A` are edges. -/
theorem real_forall_mem_edgeSet (p : I) {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    (G(V, p)).real {G | ∀ e ∈ A, e ∈ G.edgeSet} = (p : ℝ) ^ #A := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph V | ∀ e ∈ A, e ∈ G.edgeSet} =
      {G | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 V)), e ∉ G.edgeSet)} := by
    ext G; simp
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _ hA (by simp)
    (Finset.disjoint_empty_right _), prod_empty, mul_one, prod_const,
    ENNReal.toReal_ofReal (pow_nonneg p.2.1 _)]

end Prob

/-! ### Edges inside a set of vertices -/

/-- The number of edges of `H` with both ends in `U`. -/
def eIn {m : ℕ} (H : SimpleGraph (Fin m)) (U : Finset (Fin m)) : ℕ := #(H.edgeFinset ∩ pairsIn U)

theorem eIn_le_choose {m : ℕ} (H : SimpleGraph (Fin m)) (U : Finset (Fin m)) :
    eIn H U ≤ (#U).choose 2 := by
  rw [eIn, ← card_pairsIn]; exact card_le_card inter_subset_right

/-! ### Induced copies of a graph in `G(V, p)` -/

section Copies

variable {m : ℕ} (H : SimpleGraph (Fin m)) {V : Type}

/-- The embedding `e` maps `H` onto an induced subgraph of `G`. -/
def Induced (G : SimpleGraph V) (e : Fin m ↪ V) : Prop := ∀ i j, G.Adj (e i) (e j) ↔ H.Adj i j

/-- The pairs that are edges of `G` for an induced copy of `H` along `e`. -/
def reqE (e : Fin m ↪ V) : Finset (Sym2 V) := H.edgeFinset.map e.sym2Map

/-- The pairs that are non-edges of `G` for an induced copy of `H` along `e`. -/
def nonE (e : Fin m ↪ V) : Finset (Sym2 V) :=
  (pairsIn (univ : Finset (Fin m)) \ H.edgeFinset).map e.sym2Map

variable {H}

theorem not_isDiag_sym2Map {e : Fin m ↪ V} {x : Sym2 (Fin m)} (hx : ¬ x.IsDiag) :
    ¬ (e.sym2Map x).IsDiag := by
  induction x using Sym2.ind with
  | _ i j =>
    rw [Sym2.mk_isDiag_iff] at hx
    exact fun h => hx (e.injective (Sym2.mk_isDiag_iff.1 h))

theorem not_isDiag_of_mem_reqE {e : Fin m ↪ V} {x : Sym2 V} (hx : x ∈ reqE H e) :
    ¬ x.IsDiag := by
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact not_isDiag_sym2Map (H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 hy))

theorem not_isDiag_of_mem_nonE {e : Fin m ↪ V} {x : Sym2 V} (hx : x ∈ nonE H e) :
    ¬ x.IsDiag := by
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact not_isDiag_sym2Map (not_isDiag_of_mem_pairsIn (mem_sdiff.1 hy).1)

theorem disjoint_reqE_nonE (e : Fin m ↪ V) : Disjoint (reqE H e) (nonE H e) :=
  (Finset.disjoint_map _).2 disjoint_sdiff

/-- Every vertex of a pair of `reqE` or `nonE` lies in the image of `e`. -/
theorem mem_range_of_mem {e : Fin m ↪ V} {x : Sym2 V} (hx : x ∈ reqE H e ∨ x ∈ nonE H e)
    {v : V} (hv : v ∈ x) : v ∈ Set.range e := by
  rcases hx with hx | hx <;> obtain ⟨y, -, rfl⟩ := mem_map.1 hx <;>
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hv <;> exact ⟨a, rfl⟩

theorem induced_iff {G : SimpleGraph V} {e : Fin m ↪ V} :
    Induced H G e ↔ (∀ x ∈ reqE H e, x ∈ G.edgeSet) ∧ ∀ x ∈ nonE H e, x ∉ G.edgeSet := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      induction y using Sym2.ind with
      | _ i j =>
        rw [mem_edgeFinset, mem_edgeSet] at hy
        exact (h i j).2 hy
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      induction y using Sym2.ind with
      | _ i j =>
        have hy' := (mem_sdiff.1 hy).2
        rw [mem_edgeFinset, mem_edgeSet] at hy'
        exact fun h' => hy' ((h i j).1 h')
  · rintro ⟨h1, h2⟩ i j
    by_cases hij : i = j
    · subst hij; simp
    by_cases hH : H.Adj i j
    · have h' : s(e i, e j) ∈ G.edgeSet :=
        h1 (e.sym2Map s(i, j)) (mem_map_of_mem _ (mem_edgeFinset.2 hH))
      exact iff_of_true ((mem_edgeSet G).1 h') hH
    · have h' : s(e i, e j) ∉ G.edgeSet := h2 (e.sym2Map s(i, j)) (mem_map_of_mem _ (mem_sdiff.2
        ⟨mk_mem_pairsIn.2 ⟨mem_univ _, mem_univ _, hij⟩, by rwa [mem_edgeFinset]⟩))
      exact iff_of_false (fun h'' => h' ((mem_edgeSet G).2 h'')) hH

/-- An induced copy along `e` depends only on the pairs inside the image of `e`. -/
theorem Induced.congr {G G' : SimpleGraph V} {e : Fin m ↪ V}
    (h : G.edgeSet ∩ (pairsIn (univ.map e) : Set (Sym2 V)) =
      G'.edgeSet ∩ (pairsIn (univ.map e) : Set (Sym2 V))) (hG : Induced H G e) :
    Induced H G' e := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  have hm : s(e i, e j) ∈ pairsIn (univ.map e) :=
    mk_mem_pairsIn.2 ⟨mem_map_of_mem _ (mem_univ _), mem_map_of_mem _ (mem_univ _),
      e.injective.ne hij⟩
  have := congrArg (s(e i, e j) ∈ ·) h
  simp only [Set.mem_inter_iff, mem_coe, hm, and_true, eq_iff_iff, mem_edgeSet] at this
  rw [← this]
  exact hG i j

variable [Fintype V]

variable (H) in
/-- **The probability of an induced copy.** -/
theorem real_induced (p : I) (e : Fin m ↪ V) :
    (G(V, p)).real {G | Induced H G e} =
      (p : ℝ) ^ #H.edgeFinset * (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset) := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph V | Induced H G e} =
      {G | (∀ x ∈ reqE H e, x ∈ G.edgeSet) ∧ ∀ x ∈ nonE H e, x ∉ G.edgeSet} := by
    ext G; exact induced_iff
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _
    (fun x hx => not_isDiag_of_mem_reqE hx) (fun x hx => not_isDiag_of_mem_nonE hx)
    (disjoint_reqE_nonE e), prod_const, prod_const,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 _)
      (pow_nonneg (sub_nonneg.2 p.2.2) _)), reqE, nonE, card_map, card_map]

/-- An induced copy together with a vertex `u` outside it adjacent to all of `e(X)`. -/
theorem real_induced_adj (p : I) (e : Fin m ↪ V) {u : V} (hu : u ∉ Set.range e)
    (X : Finset (Fin m)) :
    (G(V, p)).real {G | Induced H G e ∧ ∀ i ∈ X, G.Adj u (e i)} =
      (p : ℝ) ^ #X * (G(V, p)).real {G | Induced H G e} := by
  have hinj : Function.Injective fun i => s(u, e i) := by
    intro i j h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact e.injective h
    · exact absurd ⟨j, h.symm⟩ hu
  set A := X.map ⟨fun i => s(u, e i), hinj⟩
  have hA : ∀ x ∈ A, ¬ x.IsDiag := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact fun h => hu ⟨i, (Sym2.mk_isDiag_iff.1 h).symm⟩
  have hAd : ∀ x ∈ A, x ∉ reqE H e ∧ x ∉ nonE H e := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact ⟨fun h => hu (mem_range_of_mem (Or.inl h) (Sym2.mem_mk_left _ _)),
      fun h => hu (mem_range_of_mem (Or.inr h) (Sym2.mem_mk_left _ _))⟩
  rw [real_induced, ← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  have hset : {G : SimpleGraph V | Induced H G e ∧ ∀ i ∈ X, G.Adj u (e i)} =
      {G | (∀ x ∈ reqE H e ∪ A, x ∈ G.edgeSet) ∧ ∀ x ∈ nonE H e, x ∉ G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, induced_iff, mem_union, A, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun x hx => ?_, h2⟩
      rcases hx with hx | ⟨i, hi, rfl⟩
      · exact h1 x hx
      · exact h3 i hi
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => h1 x (Or.inl hx), h2⟩, fun i hi => h1 _ (Or.inr ⟨i, hi, rfl⟩)⟩
  have hdisj : Disjoint (reqE H e) A :=
    disjoint_right.2 fun x hx => (hAd x hx).1
  rw [hset, measureReal_def, inhomogeneousRandomMeasure_cylinder _
    (fun x hx => (mem_union.1 hx).elim (not_isDiag_of_mem_reqE) (hA x))
    (fun x hx => not_isDiag_of_mem_nonE hx)
    (disjoint_union_left.2 ⟨disjoint_reqE_nonE e, disjoint_left.2 fun x hx => (hAd x hx).2⟩),
    prod_const, prod_const, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg p.2.1 _)
      (pow_nonneg (sub_nonneg.2 p.2.2) _)), card_union_of_disjoint hdisj, reqE, card_map,
    nonE, card_map, card_map, pow_add]
  ring

/-- Two induced copies on vertex sets sharing at most one vertex are independent. -/
theorem real_induced_inter_of_card_le_one (p : I) {e e' : Fin m ↪ V}
    (h : #(univ.map e ∩ univ.map e') ≤ 1) :
    (G(V, p)).real ({G | Induced H G e} ∩ {G | Induced H G e'}) =
      (G(V, p)).real {G | Induced H G e} * (G(V, p)).real {G | Induced H G e'} := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  let S : Bool → Finset (Sym2 V) := fun b => if b then pairsIn (univ.map e) else
    pairsIn (univ.map e')
  let E : Bool → Set (SimpleGraph V) := fun b =>
    if b then {G | Induced H G e} else {G | Induced H G e'}
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    have h0 : Disjoint (pairsIn (univ.map e)) (pairsIn (univ.map e')) := by
      rw [Finset.disjoint_iff_inter_eq_empty, pairsIn_inter]
      exact pairsIn_eq_empty_of_card_le_one h
    rintro (_ | _) (_ | _) hij
    · exact absurd rfl hij
    · exact h0.symm
    · exact h0
    · exact absurd rfl hij
  have hS : ∀ i, ∀ x ∈ S i, ¬ x.IsDiag := by
    rintro (_ | _) x hx <;> exact not_isDiag_of_mem_pairsIn hx
  have hE : ∀ i G G', G.edgeSet ∩ (S i : Set (Sym2 V)) = G'.edgeSet ∩ (S i : Set (Sym2 V)) →
      G ∈ E i → G' ∈ E i := by
    rintro (_ | _) G G' hG
    · exact Induced.congr hG
    · exact Induced.congr hG
  have := real_iInter_inhomogeneousRandomMeasure (fun _ => p) hdisj hS E hE
  rw [Fintype.prod_bool] at this
  have hi : (⋂ i, E i) = {G | Induced H G e} ∩ {G | Induced H G e'} := by
    ext G; simp [E, Set.mem_iInter, Bool.forall_bool, and_comm]
  rw [hi] at this
  simpa [E] using this

/-- Two induced copies: all required edges of both are present. -/
theorem real_induced_inter_le [DecidableEq V] (p : I) (e e' : Fin m ↪ V) :
    (G(V, p)).real ({G | Induced H G e} ∩ {G | Induced H G e'}) ≤
      (p : ℝ) ^ #(reqE H e ∪ reqE H e') := by
  have hsub : {G | Induced H G e} ∩ {G | Induced H G e'} ⊆
      {G : SimpleGraph V | ∀ x ∈ reqE H e ∪ reqE H e', x ∈ G.edgeSet} := by
    rintro G ⟨h1, h2⟩ x hx
    rcases mem_union.1 hx with hx | hx
    · exact (induced_iff.1 h1).1 x hx
    · exact (induced_iff.1 h2).1 x hx
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
  exact real_forall_mem_edgeSet p fun x hx =>
    (mem_union.1 hx).elim not_isDiag_of_mem_reqE not_isDiag_of_mem_reqE

omit [Fintype V] in
/-- The required edges shared by two copies lie inside the common vertices. -/
theorem card_reqE_inter_le [DecidableEq V] (e e' : Fin m ↪ V) :
    #(reqE H e ∩ reqE H e') ≤ eIn H (univ.filter fun i => e i ∈ univ.map e') := by
  rw [eIn, ← card_map e.sym2Map]
  refine card_le_card fun x hx => ?_
  obtain ⟨hx, hx'⟩ := mem_inter.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  refine mem_map_of_mem _ (mem_inter.2 ⟨hy, ?_⟩)
  induction y using Sym2.ind with
  | _ i j =>
    rw [mem_edgeFinset, mem_edgeSet] at hy
    have hr : ∀ v ∈ e.sym2Map s(i, j), v ∈ Set.range e' := fun v hv =>
      mem_range_of_mem (e := e') (Or.inl hx') hv
    obtain ⟨a, ha⟩ := hr (e i) (Sym2.mem_mk_left _ _)
    obtain ⟨b, hb⟩ := hr (e j) (Sym2.mem_mk_right _ _)
    refine mk_mem_pairsIn.2 ⟨?_, ?_, H.ne_of_adj hy⟩ <;> rw [mem_filter] <;>
      refine ⟨mem_univ _, ?_⟩
    · exact ha ▸ mem_map_of_mem _ (mem_univ _)
    · exact hb ▸ mem_map_of_mem _ (mem_univ _)

omit [Fintype V] in
theorem card_filter_mem_map [DecidableEq V] (e e' : Fin m ↪ V) :
    #(univ.filter fun i => e i ∈ univ.map e') = #(univ.map e ∩ univ.map e') := by
  rw [← card_map e]
  congr 1
  ext v
  simp only [Finset.mem_map, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩

end Copies

/-! ### Counting copies -/

section Count

variable {m : ℕ} (H : SimpleGraph (Fin m)) {V : Type} [Fintype V] [LinearOrder V]

/-- The event that `G[S]` is a copy of `H` in the increasing labelling of `S`. -/
def cpEvent (S : Finset V) : Set (SimpleGraph V) :=
  {G | ∃ h : #S = m, Induced H G (S.orderEmbOfFin h).toEmbedding}

/-- The event that `G[S]` is a copy of `H` and the vertex `u` is adjacent to all of `X`. -/
def badEvent (X : Finset (Fin m)) (S : Finset V) (u : V) : Set (SimpleGraph V) :=
  {G | ∃ h : #S = m, Induced H G (S.orderEmbOfFin h).toEmbedding ∧
    ∀ i ∈ X, G.Adj u (S.orderEmbOfFin h i)}

/-- The number of induced copies of `H`. -/
def copyCount (G : SimpleGraph V) : ℝ :=
  ∑ S ∈ powersetCard m univ, (cpEvent H S).indicator 1 G

/-- The number of pairs of a copy of `H` and a vertex outside it adjacent to all of `X₁` or to
all of `X₂`, counted with multiplicity. -/
def badCount [DecidableEq V] (X₁ X₂ : Finset (Fin m)) (G : SimpleGraph V) : ℝ :=
  ∑ S ∈ powersetCard m univ, ∑ u ∈ univ \ S,
    ((badEvent H X₁ S u).indicator 1 G + (badEvent H X₂ S u).indicator 1 G)

omit [Fintype V] in
theorem cpEvent_eq {S : Finset V} (h : #S = m) :
    cpEvent H S = {G | Induced H G (S.orderEmbOfFin h).toEmbedding} := by
  ext G; exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩

omit [Fintype V] in
theorem badEvent_eq (X : Finset (Fin m)) {S : Finset V} (h : #S = m) (u : V) :
    badEvent H X S u = {G | Induced H G (S.orderEmbOfFin h).toEmbedding ∧
      ∀ i ∈ X, G.Adj u ((S.orderEmbOfFin h).toEmbedding i)} := by
  ext G; exact ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩

omit [Fintype V] in
theorem map_orderEmbOfFin (S : Finset V) (h : #S = m) :
    univ.map (S.orderEmbOfFin h).toEmbedding = S := by
  rw [← coe_inj, coe_map, coe_univ, Set.image_univ, RelEmbedding.coe_toEmbedding,
    range_orderEmbOfFin]

theorem copyCount_nonneg (G : SimpleGraph V) : 0 ≤ copyCount H G :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem badCount_nonneg [DecidableEq V] (X₁ X₂ : Finset (Fin m)) (G : SimpleGraph V) :
    0 ≤ badCount H X₁ X₂ G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem memLp_copyCount (p : I) : MemLp (copyCount H) 2 (G(V, p)) :=
  memLp_finsetSum _ fun _ _ =>
    (memLp_const (1 : ℝ)).indicator (measurableSet_simpleGraph _).nullMeasurableSet

omit [LinearOrder V] in
theorem integrable_indicator_add (p : I) (A B : Set (SimpleGraph V)) :
    Integrable (fun G => A.indicator (1 : SimpleGraph V → ℝ) G + B.indicator 1 G) (G(V, p)) :=
  ((integrable_const (1 : ℝ)).indicator (measurableSet_simpleGraph A)).add
    ((integrable_const (1 : ℝ)).indicator (measurableSet_simpleGraph B))

theorem integrable_badCount [DecidableEq V] (p : I) (X₁ X₂ : Finset (Fin m)) :
    Integrable (badCount H X₁ X₂) (G(V, p)) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_indicator_add p _ _

/-- The expected number of copies: `C(|V|, m) p^e (1 - p)^{C(m,2) − e}`. -/
theorem integral_copyCount (p : I) :
    ∫ G, copyCount H G ∂(G(V, p)) = #(powersetCard m (univ : Finset V)) *
      ((p : ℝ) ^ #H.edgeFinset * (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)) := by
  rw [show (fun G => copyCount H G) =
      fun G => ∑ S ∈ powersetCard m univ, (cpEvent H S).indicator (1 : SimpleGraph V → ℝ) G
      from rfl, PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
      (fun _ _ => measurableSet_simpleGraph _), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [cpEvent_eq H (mem_powersetCard.1 hS).2, real_induced]

/-- The expected number of bad pairs. -/
theorem integral_badCount_le [DecidableEq V] (p : I) (X₁ X₂ : Finset (Fin m)) :
    ∫ G, badCount H X₁ X₂ G ∂(G(V, p)) ≤ Fintype.card V * ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) *
      ∫ G, copyCount H G ∂(G(V, p)) := by
  have hq : 0 ≤ (p : ℝ) ^ #H.edgeFinset * (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \
      H.edgeFinset) := mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.2 p.2.2) _)
  unfold badCount
  rw [integral_copyCount, integral_finsetSum _ fun _ _ => integrable_finsetSum _
    fun _ _ => integrable_indicator_add p _ _]
  rw [show (Fintype.card V : ℝ) * ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) *
      (#(powersetCard m (univ : Finset V)) * ((p : ℝ) ^ #H.edgeFinset *
        (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset))) =
      ∑ _S ∈ powersetCard m (univ : Finset V), Fintype.card V * ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) *
        ((p : ℝ) ^ #H.edgeFinset * (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)) by
    rw [sum_const, nsmul_eq_mul]; ring]
  refine sum_le_sum fun S hS => ?_
  have hSm := (mem_powersetCard.1 hS).2
  rw [integral_finsetSum _ fun _ _ => integrable_indicator_add p _ _]
  have hterm : ∀ u ∈ univ \ S, ∫ G, ((badEvent H X₁ S u).indicator 1 G +
      (badEvent H X₂ S u).indicator 1 G) ∂(G(V, p)) =
      ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) * ((p : ℝ) ^ #H.edgeFinset *
        (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)) := by
    intro u hu
    have hur : u ∉ Set.range (S.orderEmbOfFin hSm).toEmbedding := by
      rintro ⟨i, rfl⟩
      exact (mem_sdiff.1 hu).2 (orderEmbOfFin_mem S hSm i)
    rw [integral_add (f := fun G => (badEvent H X₁ S u).indicator (1 : SimpleGraph V → ℝ) G)
      (g := fun G => (badEvent H X₂ S u).indicator (1 : SimpleGraph V → ℝ) G)
      (by exact (integrable_const (1 : ℝ)).indicator (measurableSet_simpleGraph _))
      (by exact (integrable_const (1 : ℝ)).indicator (measurableSet_simpleGraph _)),
      integral_indicator_one (measurableSet_simpleGraph _), integral_indicator_one
      (measurableSet_simpleGraph _), badEvent_eq H X₁ hSm, badEvent_eq H X₂ hSm]
    rw [real_induced_adj p _ hur, real_induced_adj p _ hur, real_induced]
    ring
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have : (#(univ \ S) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (card_le_card sdiff_subset).trans (card_univ.le)
  have h0 : 0 ≤ ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) * ((p : ℝ) ^ #H.edgeFinset *
      (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)) :=
    mul_nonneg (add_nonneg (pow_nonneg p.2.1 _) (pow_nonneg p.2.1 _)) hq
  calc (#(univ \ S) : ℝ) * (((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) * ((p : ℝ) ^ #H.edgeFinset *
        (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)))
      ≤ Fintype.card V * (((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) * ((p : ℝ) ^ #H.edgeFinset *
        (1 - p) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset))) := by gcongr
    _ = _ := by ring

/-- If no copy of `H` is free of bad vertices, every copy has a bad vertex, so the number of copies
is at most the number of bad pairs. -/
theorem copyCount_le_badCount [DecidableEq V] (X₁ X₂ : Finset (Fin m)) (G : SimpleGraph V)
    (h : ¬ ∃ e : Fin m ↪o V, Induced H G e.toEmbedding ∧
      ∀ u, u ∉ Set.range e → (¬ ∀ i ∈ X₁, G.Adj u (e i)) ∧ ¬ ∀ i ∈ X₂, G.Adj u (e i)) :
    copyCount H G ≤ badCount H X₁ X₂ G := by
  refine sum_le_sum fun S hS => ?_
  have hSm := (mem_powersetCard.1 hS).2
  by_cases hG : G ∈ cpEvent H S
  · rw [Set.indicator_of_mem hG, Pi.one_apply]
    rw [cpEvent_eq H hSm] at hG
    have hn : ¬ ∀ u, u ∉ Set.range (S.orderEmbOfFin hSm) →
        (¬ ∀ i ∈ X₁, G.Adj u (S.orderEmbOfFin hSm i)) ∧
          ¬ ∀ i ∈ X₂, G.Adj u (S.orderEmbOfFin hSm i) := fun hall => h ⟨_, hG, hall⟩
    obtain ⟨u, hu⟩ := not_forall.1 hn
    obtain ⟨hu, hbad⟩ := Classical.not_imp.1 hu
    have huS : u ∈ univ \ S := mem_sdiff.2 ⟨mem_univ _, fun h' => hu (by
      rw [range_orderEmbOfFin]; exact h')⟩
    refine le_trans ?_ (single_le_sum (f := fun u => (badEvent H X₁ S u).indicator 1 G +
      (badEvent H X₂ S u).indicator (1 : SimpleGraph V → ℝ) G) (fun _ _ => add_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) huS)
    by_cases h1 : ∀ i ∈ X₁, G.Adj u (S.orderEmbOfFin hSm i)
    · rw [Set.indicator_of_mem (show G ∈ badEvent H X₁ S u from ⟨hSm, hG, h1⟩), Pi.one_apply]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · have h2 : ∀ i ∈ X₂, G.Adj u (S.orderEmbOfFin hSm i) := by
        by_contra h2; exact hbad ⟨h1, h2⟩
      rw [Set.indicator_of_mem (show G ∈ badEvent H X₂ S u from ⟨hSm, hG, h2⟩),
        Pi.one_apply]
      exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · rw [Set.indicator_of_notMem hG]
    exact sum_nonneg fun _ _ => add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

omit [LinearOrder V] in
/-- The sets of size `m` meeting a fixed set `S` of size `m` in exactly `j` elements: at most
`2^m |V|^{m - j}` of them. -/
theorem card_powersetCard_inter_eq_le [DecidableEq V] {S : Finset V} (hS : #S = m) (j : ℕ) :
    #((powersetCard m (univ : Finset V)).filter fun S' => #(S ∩ S') = j) ≤
      2 ^ m * Fintype.card V ^ (m - j) := by
  have hmaps : ∀ S' ∈ (powersetCard m (univ : Finset V)).filter (fun S' => #(S ∩ S') = j),
      (S ∩ S', S' \ S) ∈ S.powerset ×ˢ powersetCard (m - j) univ := by
    intro S' hS'
    obtain ⟨hS', hj⟩ := mem_filter.1 hS'
    have hc := (mem_powersetCard.1 hS').2
    have := card_sdiff_add_card_inter S' S
    rw [inter_comm] at hj
    refine mem_product.2 ⟨mem_powerset.2 inter_subset_left,
      mem_powersetCard.2 ⟨subset_univ _, show #(S' \ S) = m - j by omega⟩⟩
  have hinj : Set.InjOn (fun S' => (S ∩ S', S' \ S))
      ((powersetCard m (univ : Finset V)).filter fun S' => #(S ∩ S') = j) := by
    intro S₁ _ S₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter S₁ S, ← sdiff_union_inter S₂ S, h.2, inter_comm, h.1, inter_comm]
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powerset, card_powersetCard, card_univ, hS] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

end Count

/-! ### The second moment -/

section SecondMoment

variable {m : ℕ} (H : SimpleGraph (Fin m)) {a b : ℕ} {α : ℝ} {n : ℕ}

theorem eIn_univ : eIn H univ = #H.edgeFinset := by
  rw [eIn, inter_eq_left.2]
  intro x hx
  rw [mem_edgeFinset] at hx
  exact mem_pairsIn.2 ⟨H.not_isDiag_of_mem_edgeSet hx, fun _ _ => mem_univ _⟩

/-- Two copies sharing `j` vertices: the probability of both is at most
`n^{-α (2e − b j / a)}`, by the balance `a · eIn H U ≤ b |U|`. -/
theorem real_cpEvent_inter_le (ha : 0 < a) (hbal : ∀ U, a * eIn H U ≤ b * #U) (hα : 0 ≤ α)
    (hn : 1 ≤ n) {S S' : Finset (Fin n)} (hS : #S = m) (hS' : #S' = m) :
    (G(Fin n, pw α n)).real (cpEvent H S ∩ cpEvent H S') ≤
      (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) := by
  rw [cpEvent_eq H hS, cpEvent_eq H hS']
  set e := (S.orderEmbOfFin hS).toEmbedding
  set e' := (S'.orderEmbOfFin hS').toEmbedding
  refine (real_induced_inter_le (pw α n) e e').trans ?_
  have hU := card_union_add_card_inter (reqE H e) (reqE H e')
  rw [show #(reqE H e) = #H.edgeFinset from card_map _,
    show #(reqE H e') = #H.edgeFinset from card_map _] at hU
  have hI := card_reqE_inter_le (H := H) e e'
  have hB := hbal (univ.filter fun i => e i ∈ univ.map e')
  have hcard : #(univ.filter fun i => e i ∈ univ.map e') = #(S ∩ S') := by
    have h1 := card_filter_mem_map e e'
    have h2 : #(univ.map e ∩ univ.map e') = #(S ∩ S') := by
      rw [map_orderEmbOfFin, map_orderEmbOfFin]
    exact h1.trans h2
  rw [pw_pow hα hn]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  generalize #(reqE H e ∪ reqE H e') = Un at hU ⊢
  generalize #(reqE H e ∩ reqE H e') = Ic at hU hI
  generalize eIn H (univ.filter fun i => e i ∈ univ.map e') = F at hI hB
  generalize #(univ.filter fun i => e i ∈ univ.map e') = J at hB hcard
  generalize #(S ∩ S') = j at hcard ⊢
  subst hcard
  generalize #H.edgeFinset = E at hU ⊢
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hIB : (a : ℝ) * Ic ≤ b * J := by exact_mod_cast (Nat.mul_le_mul_left a hI).trans hB
  have hU' : (Un : ℝ) = 2 * E - Ic := by
    have : Un + Ic = 2 * E := by omega
    have : (Un : ℝ) + Ic = 2 * E := by exact_mod_cast this
    linarith
  have hI' : (Ic : ℝ) ≤ b / a * J := by rw [div_mul_eq_mul_div, le_div_iff₀ ha']; linarith
  have key : α * Ic ≤ α * b / a * J := by
    have := mul_le_mul_of_nonneg_left hI' hα
    rw [mul_div_assoc, mul_assoc]; exact this
  rw [hU', show -((2 * (E : ℝ) - Ic) * α) = -(α * (2 * E)) + α * Ic by ring]
  linarith

/-- **Second moment** of the number of copies. -/
theorem variance_copyCount_le (ha : 0 < a) (hbal : ∀ U, a * eIn H U ≤ b * #U) (hα : 0 ≤ α)
    (hn : 1 ≤ n) :
    Var[copyCount H; G(Fin n, pw α n)] ≤ ∫ G, copyCount H G ∂(G(Fin n, pw α n)) +
      ∑ S ∈ powersetCard m (univ : Finset (Fin n)), ∑ S' ∈ powersetCard m univ,
        if 2 ≤ #(S ∩ S') then
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) else 0 := by
  have hv := variance_sum_indicator_one_le (P := G(Fin n, pw α n)) (powersetCard m univ)
    (A := cpEvent H) (fun _ _ => measurableSet_simpleGraph _)
  rw [← PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ => measurableSet_simpleGraph _)] at hv
  refine hv.trans (add_le_add_right (sum_le_sum fun S hS => ?_) _)
  have hSm := (mem_powersetCard.1 hS).2
  have hle : ∀ S' ∈ powersetCard m (univ : Finset (Fin n)),
      (G(Fin n, pw α n)).real (cpEvent H S ∩ cpEvent H S') -
        (G(Fin n, pw α n)).real (cpEvent H S) * (G(Fin n, pw α n)).real (cpEvent H S') ≤
      if 2 ≤ #(S ∩ S') then
        (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) else 0 := by
    intro S' hS'
    have hSm' := (mem_powersetCard.1 hS').2
    split_ifs with h
    · have h1 := real_cpEvent_inter_le H ha hbal hα hn hSm hSm'
      have h2 : 0 ≤ (G(Fin n, pw α n)).real (cpEvent H S) *
          (G(Fin n, pw α n)).real (cpEvent H S') := mul_nonneg measureReal_nonneg measureReal_nonneg
      linarith
    · rw [cpEvent_eq H hSm, cpEvent_eq H hSm', real_induced_inter_of_card_le_one, sub_self]
      have h1 : #(S ∩ S') ≤ 1 := by omega
      rw [map_orderEmbOfFin, map_orderEmbOfFin]
      convert h1 using 2
      ext x; simp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S' => S' ≠ S) _)
    fun S' _ _ => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (by positivity) _)
  convert sum_le_sum fun S' hS' => hle S' (mem_filter.1 hS').1 using 1
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The sum over overlapping pairs of copies: at most `C(n, m) (m + 1) 2^m n^{m − 2αe − 2β}`,
`β = 1 − α b / a`. -/
theorem sum_overlap_copy_le (hβ : α * b / a ≤ 1) (hn : 1 ≤ n) :
    ∑ S ∈ powersetCard m (univ : Finset (Fin n)), ∑ S' ∈ powersetCard m univ,
        (if 2 ≤ #(S ∩ S') then
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) else 0) ≤
      #(powersetCard m (univ : Finset (Fin n))) * (((m + 1) * 2 ^ m : ℝ) *
        (n : ℝ) ^ ((m : ℝ) - α * (2 * #H.edgeFinset) - 2 * (1 - α * b / a))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [show (#(powersetCard m (univ : Finset (Fin n))) : ℝ) * (((m + 1) * 2 ^ m : ℝ) *
      (n : ℝ) ^ ((m : ℝ) - α * (2 * #H.edgeFinset) - 2 * (1 - α * b / a))) =
      ∑ _S ∈ powersetCard m (univ : Finset (Fin n)), ((m + 1) * 2 ^ m : ℝ) *
        (n : ℝ) ^ ((m : ℝ) - α * (2 * #H.edgeFinset) - 2 * (1 - α * b / a)) by
    rw [sum_const, nsmul_eq_mul]]
  refine sum_le_sum fun S hS => ?_
  have hSm := (mem_powersetCard.1 hS).2
  have hmaps : ∀ S' ∈ powersetCard m (univ : Finset (Fin n)), #(S ∩ S') ∈ range (m + 1) :=
    fun S' _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hSm.le))
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [show ((m + 1) * 2 ^ m : ℝ) * (n : ℝ) ^ ((m : ℝ) - α * (2 * #H.edgeFinset) -
      2 * (1 - α * b / a)) = ∑ _j ∈ range (m + 1), 2 ^ m * (n : ℝ) ^ ((m : ℝ) -
        α * (2 * #H.edgeFinset) - 2 * (1 - α * b / a)) by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring]
  refine sum_le_sum fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  by_cases h2 : 2 ≤ j
  · have hle : ∀ S' ∈ (powersetCard m (univ : Finset (Fin n))).filter (fun S' => #(S ∩ S') = j),
        (if 2 ≤ #(S ∩ S') then
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) else 0) ≤
        (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * j) := by
      intro S' hS'
      simp only [(mem_filter.1 hS').2, h2, ↓reduceIte, le_refl]
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc := card_powersetCard_inter_eq_le (V := Fin n) hSm j
    rw [Fintype.card_fin] at hc
    have hc' : (#((powersetCard m (univ : Finset (Fin n))).filter
        fun S' => #(S ∩ S') = j) : ℝ) ≤ 2 ^ m * (n : ℝ) ^ ((m - j : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hc
    calc (#((powersetCard m (univ : Finset (Fin n))).filter fun S' => #(S ∩ S') = j) : ℝ) *
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * j)
        ≤ 2 ^ m * (n : ℝ) ^ ((m - j : ℕ) : ℝ) *
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * j) :=
          mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hn0.le _)
      _ = 2 ^ m * (n : ℝ) ^ (((m - j : ℕ) : ℝ) + (-(α * (2 * #H.edgeFinset)) +
          α * b / a * j)) := by rw [mul_assoc, ← Real.rpow_add hn0]
      _ ≤ 2 ^ m * (n : ℝ) ^ ((m : ℝ) - α * (2 * #H.edgeFinset) - 2 * (1 - α * b / a)) := by
          gcongr
          rw [Nat.cast_sub hjm]
          have : (2 : ℝ) ≤ j := by exact_mod_cast h2
          nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 this)]
  · have hzero : ∀ S' ∈ (powersetCard m (univ : Finset (Fin n))).filter
        (fun S' => #(S ∩ S') = j), (if 2 ≤ #(S ∩ S') then
          (n : ℝ) ^ (-(α * (2 * #H.edgeFinset)) + α * b / a * #(S ∩ S')) else 0) = 0 := by
      intro S' hS'
      simp only [(mem_filter.1 hS').2, h2, ↓reduceIte]
    rw [sum_congr rfl hzero, sum_const_zero]
    positivity

end SecondMoment

/-! ### Copies with high probability -/

/-- A finite bound on the failure probability. The exponent may depend on `n`.
The two inverse powers come from the variance bound and the last term from the
expected number of vertices adjacent to a whole distinguished set. -/
theorem real_no_induced_free_le {m n : ℕ} (H : SimpleGraph (Fin m)) {a b : ℕ}
    (ha : 0 < a) (hbal : ∀ U, a * eIn H U ≤ b * #U) {α : ℝ} (hα0 : 0 ≤ α)
    (hρ : α * b / a ≤ 1) (X₁ X₂ : Finset (Fin m)) (hn2 : 2 * m ≤ n) (hn1 : 1 ≤ n)
    (hq : (1 / 2 : ℝ) ≤ (1 - (pw α n : ℝ)) ^ #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)) :
    (G(Fin n, pw α n)).real {G | ¬ ∃ e : Fin m ↪o Fin n, Induced H G e.toEmbedding ∧
        ∀ u, u ∉ Set.range e → (¬ ∀ i ∈ X₁, G.Adj u (e i)) ∧ ¬ ∀ i ∈ X₂, G.Adj u (e i)} ≤
      8 / (1 / (2 ^ m * m.factorial)) * (n : ℝ) ^ (-((m : ℝ) - α * #H.edgeFinset)) +
      16 * ((m + 1) * 2 ^ m) / (1 / (2 ^ m * m.factorial)) *
        (n : ℝ) ^ (-(2 * (1 - α * b / a))) +
      2 * ((n : ℝ) * (pw α n : ℝ) ^ #X₁ + (n : ℝ) * (pw α n : ℝ) ^ #X₂) := by
  set E := #H.edgeFinset
  set Nn := #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)
  set β := 1 - α * b / a with hβdef
  set γ := (m : ℝ) - α * E with hγdef
  set c : ℝ := 1 / (2 ^ m * m.factorial) with hcdef
  have hc : 0 < c := by positivity
  set K : ℝ := (m + 1) * 2 ^ m with hKdef
  have hK : 0 < K := by positivity
  set μ := G(Fin n, pw α n)
  set p := pw α n
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set N0 : ℝ := (#(powersetCard m (univ : Finset (Fin n))) : ℝ) with hN0def
  set Q : ℝ := (n : ℝ) ^ (-(E * α)) with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hn0 _
  set q : ℝ := (p : ℝ) ^ E * (1 - p) ^ Nn with hqdef
  have hq2 : Q / 2 ≤ q := by
    rw [hqdef, pw_pow hα0 hn1 E]
    calc Q / 2 = Q * (1 / 2) := by ring
      _ ≤ Q * (1 - (p : ℝ)) ^ Nn := mul_le_mul_of_nonneg_left hq hQ.le
  have hN0 : c * (n : ℝ) ^ m ≤ N0 := by
    rw [hN0def, card_powersetCard, card_univ, Fintype.card_fin]
    have h := Nat.pow_le_choose (α := ℝ) m n
    have hh : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      have : (2 * m : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    calc c * (n : ℝ) ^ m = ((n : ℝ) / 2) ^ m / m.factorial := by
          rw [hcdef, div_pow]; field_simp
      _ ≤ ((n + 1 - m : ℕ) : ℝ) ^ m / m.factorial := by gcongr
      _ ≤ _ := h
  have hN0pos : 0 < N0 := lt_of_lt_of_le (by positivity) hN0
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq2
  set EY := ∫ G, copyCount H G ∂μ with hEYdef
  have hEY : EY = N0 * q := integral_copyCount H p
  have hEYlow : c / 2 * (n : ℝ) ^ γ ≤ EY := by
    rw [hEY]
    have : (n : ℝ) ^ γ = (n : ℝ) ^ m * Q := by
      rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_add hn0, hγdef]; ring_nf
    rw [this]
    calc c / 2 * ((n : ℝ) ^ m * Q) = (c * (n : ℝ) ^ m) * (Q / 2) := by ring
      _ ≤ N0 * q := mul_le_mul hN0 hq2 (by positivity) hN0pos.le
  have hEYpos : 0 < EY := lt_of_lt_of_le (by positivity) hEYlow
  -- the second moment
  have hVar : Var[copyCount H; μ] ≤ EY + N0 * (K * (n : ℝ) ^ ((m : ℝ) - α * (2 * E) - 2 * β)) :=
    (variance_copyCount_le H ha hbal hα0 hn1).trans
      (add_le_add le_rfl ((sum_overlap_copy_le H hρ hn1).trans_eq (by rw [hKdef, hβdef])))
  -- the bad pairs
  have hBad := integral_badCount_le (V := Fin n) H p X₁ X₂
  rw [Fintype.card_fin] at hBad
  have hsub : {G : SimpleGraph (Fin n) | ¬ ∃ e : Fin m ↪o Fin n, Induced H G e.toEmbedding ∧
      ∀ u, u ∉ Set.range e → (¬ ∀ i ∈ X₁, G.Adj u (e i)) ∧ ¬ ∀ i ∈ X₂, G.Adj u (e i)} ⊆
      {G | EY / 2 ≤ |copyCount H G - μ[copyCount H]|} ∪
        {G | EY / 2 ≤ badCount H X₁ X₂ G} := by
    intro G hG
    have hle := copyCount_le_badCount H X₁ X₂ G hG
    by_cases h : copyCount H G ≤ EY / 2
    · left
      show EY / 2 ≤ |copyCount H G - μ[copyCount H]|
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      rw [← hEYdef]; linarith
    · right
      show EY / 2 ≤ badCount H X₁ X₂ G
      linarith
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) (memLp_copyCount H p) (half_pos hEYpos)
  have hcheb' : μ.real {G | EY / 2 ≤ |copyCount H G - μ[copyCount H]|} ≤
      Var[copyCount H; μ] / (EY / 2) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun G => badCount_nonneg H X₁ X₂ G) (integrable_badCount H p X₁ X₂)
    (EY / 2)
  have hmark : μ.real {G | EY / 2 ≤ badCount H X₁ X₂ G} ≤
      (∫ G, badCount H X₁ X₂ G ∂μ) / (EY / 2) := by
    rw [le_div_iff₀ (half_pos hEYpos), mul_comm]; exact hmk
  -- the four terms
  have hi : 4 / EY ≤ 8 / c * (n : ℝ) ^ (-γ) := by
    rw [Real.rpow_neg hn0.le, div_le_iff₀ hEYpos]
    have hγpos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 _
    calc (4 : ℝ) = 8 / c * ((n : ℝ) ^ γ)⁻¹ * (c / 2 * (n : ℝ) ^ γ) := by
          rw [show 8 / c * ((n : ℝ) ^ γ)⁻¹ * (c / 2 * (n : ℝ) ^ γ) =
            4 * (c / c) * ((n : ℝ) ^ γ / (n : ℝ) ^ γ) by ring, div_self hc.ne',
            div_self hγpos.ne']; ring
      _ ≤ 8 / c * ((n : ℝ) ^ γ)⁻¹ * EY := by gcongr
  have hii : 4 * (N0 * (K * (n : ℝ) ^ ((m : ℝ) - α * (2 * E) - 2 * β))) / EY ^ 2 ≤
      16 * K / c * (n : ℝ) ^ (-(2 * β)) := by
    set R := (n : ℝ) ^ (-(2 * β)) with hRdef
    have hR : 0 < R := Real.rpow_pos_of_pos hn0 _
    have hsplit : (n : ℝ) ^ ((m : ℝ) - α * (2 * E) - 2 * β) = (n : ℝ) ^ m * Q ^ 2 * R := by
      rw [hRdef, hQdef, sq, ← Real.rpow_natCast, ← Real.rpow_add hn0, ← Real.rpow_add hn0,
        ← Real.rpow_add hn0]
      ring_nf
    have h1 : c * (n : ℝ) ^ m * Q ^ 2 / 4 ≤ N0 * q ^ 2 := by
      have : Q ^ 2 / 4 ≤ q ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ Q / 2) hq2 2
        calc Q ^ 2 / 4 = (Q / 2) ^ 2 := by ring
          _ ≤ q ^ 2 := this
      calc c * (n : ℝ) ^ m * Q ^ 2 / 4 = (c * (n : ℝ) ^ m) * (Q ^ 2 / 4) := by ring
        _ ≤ N0 * q ^ 2 := mul_le_mul hN0 this (by positivity) hN0pos.le
    rw [hsplit, hEY, div_le_iff₀ (pow_pos (mul_pos hN0pos hqpos) 2)]
    calc 4 * (N0 * (K * ((n : ℝ) ^ m * Q ^ 2 * R))) =
          (16 * K / c * R * N0) * (c * (n : ℝ) ^ m * Q ^ 2 / 4) := by
          rw [show (16 * K / c * R * N0) * (c * (n : ℝ) ^ m * Q ^ 2 / 4) =
            4 * (N0 * (K * ((n : ℝ) ^ m * Q ^ 2 * R))) * (c / c) by ring, div_self hc.ne',
            mul_one]
      _ ≤ (16 * K / c * R * N0) * (N0 * q ^ 2) := by gcongr
      _ = 16 * K / c * R * (N0 * q) ^ 2 := by ring
  calc μ.real {G | ¬ ∃ e : Fin m ↪o Fin n, Induced H G e.toEmbedding ∧
        ∀ u, u ∉ Set.range e → (¬ ∀ i ∈ X₁, G.Adj u (e i)) ∧ ¬ ∀ i ∈ X₂, G.Adj u (e i)}
      ≤ μ.real ({G | EY / 2 ≤ |copyCount H G - μ[copyCount H]|} ∪
          {G | EY / 2 ≤ badCount H X₁ X₂ G}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real {G | EY / 2 ≤ |copyCount H G - μ[copyCount H]|} +
          μ.real {G | EY / 2 ≤ badCount H X₁ X₂ G} := measureReal_union_le _ _
    _ ≤ Var[copyCount H; μ] / (EY / 2) ^ 2 + (∫ G, badCount H X₁ X₂ G ∂μ) / (EY / 2) :=
          add_le_add hcheb' hmark
    _ ≤ (EY + N0 * (K * (n : ℝ) ^ ((m : ℝ) - α * (2 * E) - 2 * β))) / (EY / 2) ^ 2 +
          n * ((p : ℝ) ^ #X₁ + (p : ℝ) ^ #X₂) * EY / (EY / 2) := by gcongr
    _ = 4 / EY + 4 * (N0 * (K * (n : ℝ) ^ ((m : ℝ) - α * (2 * E) - 2 * β))) / EY ^ 2 +
          2 * ((n : ℝ) * (p : ℝ) ^ #X₁ + (n : ℝ) * (p : ℝ) ^ #X₂) := by
          field_simp; ring
    _ ≤ 8 / c * (n : ℝ) ^ (-γ) + 16 * K / c * (n : ℝ) ^ (-(2 * β)) +
          2 * ((n : ℝ) * (p : ℝ) ^ #X₁ + (n : ℝ) * (p : ℝ) ^ #X₂) :=
          add_le_add (add_le_add hi hii) le_rfl

/-- **Induced copies without bad vertices.** Let `H` be a graph on `Fin m`, `m ≥ 1`, with
`a · eIn H U ≤ b |U|` for every set `U` of vertices, let `α > 0` with `α b < a`, and let `X₁`, `X₂`
be sets of vertices of `H` with `α |Xᵢ| > 1`. With high probability `G(n, n^{-α})` contains an
induced copy of `H` such that no vertex outside it is adjacent to all of `X₁` or to all of `X₂`. -/
theorem whp_exists_induced_free {m : ℕ} (H : SimpleGraph (Fin m)) {a b : ℕ} (ha : 0 < a)
    (hbal : ∀ U, a * eIn H U ≤ b * #U) {α : ℝ} (hα0 : 0 < α) (hαb : α * b < a) (hm : 1 ≤ m)
    (X₁ X₂ : Finset (Fin m)) (h₁ : 1 < α * #X₁) (h₂ : 1 < α * #X₂) :
    WHP (pw α) fun n G => ∃ e : Fin m ↪o Fin n, Induced H G e.toEmbedding ∧
      ∀ u, u ∉ Set.range e → (¬ ∀ i ∈ X₁, G.Adj u (e i)) ∧ ¬ ∀ i ∈ X₂, G.Adj u (e i) := by
  set E := #H.edgeFinset with hEdef
  set Nn := #(pairsIn (univ : Finset (Fin m)) \ H.edgeFinset)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hρ : α * b / a < 1 := by rw [div_lt_one ha']; exact hαb
  set β := 1 - α * b / a with hβdef
  have hβ : 0 < β := by simp only [β]; linarith
  have hEm : (a : ℝ) * E ≤ b * m := by
    have := hbal univ
    rw [eIn_univ, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  set γ := (m : ℝ) - α * E with hγdef
  have hγ : 0 < γ := by
    have h1 : α * E ≤ α * b / a * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha']
      nlinarith [mul_le_mul_of_nonneg_left hEm hα0.le]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [γ]; nlinarith
  set k₁ := α * #X₁ - 1 with hk₁def
  set k₂ := α * #X₂ - 1 with hk₂def
  have hk₁ : 0 < k₁ := by simp only [k₁]; linarith
  have hk₂ : 0 < k₂ := by simp only [k₂]; linarith
  set c : ℝ := 1 / (2 ^ m * m.factorial) with hcdef
  have hc : 0 < c := by positivity
  set K : ℝ := (m + 1) * 2 ^ m with hKdef
  clear_value c K β γ k₁ k₂
  rw [whp_iff_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 8 / c * (n : ℝ) ^ (-γ) + 16 * K / c * (n : ℝ) ^ (-(2 * β)) +
      2 * ((n : ℝ) ^ (-k₁) + (n : ℝ) ^ (-k₂))) atTop (nhds 0) := by
    simpa using (((tendsto_natCast_rpow_neg hγ).const_mul (8 / c)).add
      ((tendsto_natCast_rpow_neg (by positivity : 0 < 2 * β)).const_mul (16 * K / c))).add
      (((tendsto_natCast_rpow_neg hk₁).add (tendsto_natCast_rpow_neg hk₂)).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 * m), eventually_ge_atTop 1,
    eventually_one_sub_pw_pow_ge hα0 Nn] with n hn2 hn1 hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hiii : ∀ k : ℕ, (n : ℝ) * (pw α n : ℝ) ^ k = (n : ℝ) ^ (-(α * k - 1)) := by
    intro k
    rw [pw_pow hα0.le hn1, show (n : ℝ) * (n : ℝ) ^ (-(k * α)) = (n : ℝ) ^ (1 + -(k * α)) by
      rw [Real.rpow_add hn0, Real.rpow_one]]
    congr 1; ring
  refine (real_no_induced_free_le H ha hbal hα0.le hρ.le X₁ X₂ hn2 hn1 hq).trans_eq ?_
  rw [hiii, hiii, hk₁def, hk₂def, hcdef, hKdef, hγdef, hβdef, hEdef]

end TopComb.RandomGraph
