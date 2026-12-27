module

public import TopComb.PerfectGraphs.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted clique numbers and weighted chromatic numbers

Let `w` be a function from the vertices of a finite graph `G` to the natural numbers. The weighted
clique number `ω(G, w)` is the largest weight of a clique. The weighted chromatic number `χ(G, w)`
is the smallest number of independent sets such that every vertex `v` lies in exactly `w v` of them.
For the weights `1` these are the clique number and the chromatic number, and for the
characteristic function of a set `s` they are the numbers of the subgraph induced on `s`. In general
`ω(G, w) ≤ χ(G, w)`. A graph is perfect if and only if there is equality for all weights.

The equality for perfect graphs is proved by induction on the sum of the weights. If `w v ≥ 2` for a
vertex `v`, take independent sets for the weights `w - 1_{v}`. If their number is less than
`ω(G, w)`, then add the set `{v}`. Otherwise let `J` be one of the sets that contain `v`. The
weights `w - 1_J` have a smaller clique number, since a clique meets `J` or has a smaller weight,
and so there is a smaller number of independent sets for these weights, to which `J` is added.

## Main results

* `weightedCliqueNum G w`, `weightedChromaticNumber G w`, `HasIndepCover G w N`.
* `weightedCliqueNum_le_weightedChromaticNumber`: `ω(G, w) ≤ χ(G, w)`.
* `isPerfectGraph_iff_weighted`: `G` is perfect if and only if `ω(G, w) = χ(G, w)` for all `w`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1, Theorem 12.1.2, (i) ⇒ (ii).
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {N : ℕ}

/-- **The weighted clique number** `ω(G, w)`: the largest weight of a clique of `G`, where the
weight of a clique is the sum of the weights of its vertices. -/
noncomputable def weightedCliqueNum (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sSup {n | ∃ K : Finset V, G.IsClique K ∧ ∑ v ∈ K, w v = n}

/-- There are `N` independent sets of `G`, with repetitions and possibly empty, such that every
vertex `v` lies in exactly `w v` of them. -/
def HasIndepCover (G : SimpleGraph V) (w : V → ℕ) (N : ℕ) : Prop :=
  ∃ I : Fin N → Set V, (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, {i | v ∈ I i}.ncard = w v

/-- **The weighted chromatic number** `χ(G, w)`: the smallest number of independent sets of `G` such
that every vertex `v` lies in exactly `w v` of them. -/
noncomputable def weightedChromaticNumber (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {N | HasIndepCover G w N}

/-! ### Cliques -/

section Cliques

variable [Finite V]

private theorem bddAbove_weights (G : SimpleGraph V) (w : V → ℕ) :
    BddAbove {n | ∃ K : Finset V, G.IsClique K ∧ ∑ v ∈ K, w v = n} := by
  have := Fintype.ofFinite V
  refine ⟨∑ v, w v, ?_⟩
  rintro _ ⟨K, -, rfl⟩
  exact sum_le_sum_of_subset (subset_univ K)

theorem sum_le_weightedCliqueNum {K : Finset V} (hK : G.IsClique K) (w : V → ℕ) :
    ∑ v ∈ K, w v ≤ weightedCliqueNum G w :=
  le_csSup (bddAbove_weights G w) ⟨K, hK, rfl⟩

theorem exists_sum_eq_weightedCliqueNum (G : SimpleGraph V) (w : V → ℕ) :
    ∃ K : Finset V, G.IsClique K ∧ ∑ v ∈ K, w v = weightedCliqueNum G w :=
  Nat.sSup_mem (s := {n | ∃ K : Finset V, G.IsClique K ∧ ∑ v ∈ K, w v = n}) ⟨0, ∅, by simp⟩
    (bddAbove_weights G w)

theorem weightedCliqueNum_le_iff {n : ℕ} :
    weightedCliqueNum G w ≤ n ↔ ∀ K : Finset V, G.IsClique K → ∑ v ∈ K, w v ≤ n := by
  refine ⟨fun h K hK => (sum_le_weightedCliqueNum hK w).trans h, fun h => ?_⟩
  obtain ⟨K, hK, hw⟩ := exists_sum_eq_weightedCliqueNum G w
  exact hw ▸ h K hK

/-- For the characteristic function of `s` the weighted clique number is the clique number of the
subgraph induced on `s`. -/
theorem weightedCliqueNum_indicator (G : SimpleGraph V) (s : Set V) :
    weightedCliqueNum G (s.indicator 1) = (G.induce s).cliqueNum := by
  classical
  refine le_antisymm (weightedCliqueNum_le_iff.2 fun K hK => ?_) ?_
  · have hs : (G.induce s).IsClique (K.subtype (· ∈ s) : Finset s) := by
      intro a ha b hb hab
      rw [mem_coe, mem_subtype] at ha hb
      exact hK ha hb fun h => hab (Subtype.ext h)
    refine le_trans (le_of_eq ?_) hs.card_le_cliqueNum
    simp [Set.indicator_apply, card_subtype]
  · obtain ⟨K, hK⟩ := (G.induce s).exists_isNClique_cliqueNum
    rw [SimpleGraph.isNClique_induce_iff] at hK
    refine le_trans (le_of_eq ?_) (sum_le_weightedCliqueNum hK.1 _)
    rw [← hK.2, card_eq_sum_ones]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨a, -, rfl⟩ := mem_map.1 hv
    simp

/-- For the weights `1` the weighted clique number is the clique number. -/
theorem weightedCliqueNum_one (G : SimpleGraph V) : weightedCliqueNum G 1 = G.cliqueNum := by
  rw [← cliqueNum_congr G.induceUnivIso, ← weightedCliqueNum_indicator, Set.indicator_univ]

end Cliques

/-! ### Independent sets -/

/-- The condition of `HasIndepCover` with a sum of characteristic functions. -/
theorem hasIndepCover_iff_sum : HasIndepCover G w N ↔ ∃ I : Fin N → Set V,
    (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, ∑ i, (I i).indicator 1 v = w v := by
  classical
  refine exists_congr fun I => and_congr_right fun _ => forall_congr' fun v => ?_
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
  simp [Set.indicator_apply]

/-- An independent set is added to a family of independent sets. -/
theorem HasIndepCover.add_indicator (h : HasIndepCover G w N) {J : Set V} (hJ : G.IsIndepSet J) :
    HasIndepCover G (w + J.indicator 1) (N + 1) := by
  rw [hasIndepCover_iff_sum] at h ⊢
  obtain ⟨I, hI, hw⟩ := h
  refine ⟨Fin.cons J I, Fin.cases hJ hI, fun v => ?_⟩
  simp [Fin.sum_univ_succ, hw, add_comm]

theorem HasIndepCover.mono (h : HasIndepCover G w N) {M : ℕ} (hNM : N ≤ M) :
    HasIndepCover G w M := by
  induction M, hNM using Nat.le_induction with
  | base => exact h
  | succ M _ ih =>
    have := ih.add_indicator (J := ∅) (by simp [SimpleGraph.isIndepSet_iff])
    rwa [Set.indicator_empty, show (fun _ => 0 : V → ℕ) = 0 from rfl, add_zero] at this

theorem hasIndepCover_zero : HasIndepCover G 0 0 :=
  hasIndepCover_iff_sum.2 ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- For the characteristic function of `s`, families of `N` independent sets as in `HasIndepCover`
correspond to colorings with `N` colors of the subgraph induced on `s`. -/
theorem hasIndepCover_indicator_iff {s : Set V} :
    HasIndepCover G (s.indicator 1) N ↔ (G.induce s).Colorable N := by
  constructor
  · rintro ⟨I, hI, hw⟩
    have h (v : s) : ∃ i, v.1 ∈ I i := by
      by_contra! h
      have := hw v
      simp [h] at this
    choose c hc using h
    exact ⟨.mk c fun {u v} huv hcuv => hI (c u) (hc u) (hcuv ▸ hc v) (G.ne_of_adj huv) huv⟩
  · rintro ⟨c⟩
    refine ⟨fun i => {v | ∃ h : v ∈ s, c ⟨v, h⟩ = i}, ?_, fun v => ?_⟩
    · rintro i u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ - huv
      exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (hu'.trans hv'.symm)
    · by_cases hv : v ∈ s
      · simp [hv]
      · simp [hv]

section Finite

variable [Finite V]

theorem exists_hasIndepCover (G : SimpleGraph V) (w : V → ℕ) : ∃ N, HasIndepCover G w N := by
  classical
  have := Fintype.ofFinite V
  induction hn : ∑ v, w v generalizing w with
  | zero =>
    refine ⟨0, ?_⟩
    rw [show w = 0 from funext fun v => by simpa using sum_eq_zero_iff.1 hn v (mem_univ v)]
    exact hasIndepCover_zero
  | succ n ih =>
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    have hw : w = (w - ({v} : Set V).indicator 1) + ({v} : Set V).indicator 1 := by
      ext u
      by_cases h : u = v
      · subst h
        simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem (Set.mem_singleton u),
          Pi.one_apply]
        lia
      · simp [h]
    have h1 : ∑ u, ({v} : Set V).indicator (1 : V → ℕ) u = 1 := by simp [Set.indicator_apply]
    obtain ⟨N, hN⟩ := ih (w - ({v} : Set V).indicator 1) (by
      rw [hw] at hn
      simp only [Pi.add_apply, sum_add_distrib, h1] at hn
      simpa using hn)
    exact ⟨N + 1, hw ▸ hN.add_indicator (by simp [SimpleGraph.isIndepSet_iff])⟩

/-- `χ(G, w) ≤ N` if and only if there are `N` independent sets that contain every vertex `v`
exactly `w v` times. -/
theorem weightedChromaticNumber_le_iff : weightedChromaticNumber G w ≤ N ↔ HasIndepCover G w N :=
  ⟨fun h => (show HasIndepCover G w _ from
    Nat.sInf_mem (s := {N | HasIndepCover G w N}) (exists_hasIndepCover G w)).mono h,
    fun h => Nat.sInf_le h⟩

/-- For the characteristic function of `s` the weighted chromatic number is the chromatic number of
the subgraph induced on `s`. -/
theorem weightedChromaticNumber_indicator (G : SimpleGraph V) (s : Set V) :
    (weightedChromaticNumber G (s.indicator 1) : ℕ∞) = (G.induce s).chromaticNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (SimpleGraph.chromaticNumber_ne_top_iff_exists.2
      ⟨_, (G.induce s).colorable_chromaticNumber_of_fintype⟩)
    rw [← hn, Nat.cast_le, weightedChromaticNumber_le_iff, hasIndepCover_indicator_iff,
      ← SimpleGraph.chromaticNumber_le_iff_colorable, hn]
  · rw [SimpleGraph.chromaticNumber_le_iff_colorable, ← hasIndepCover_indicator_iff,
      ← weightedChromaticNumber_le_iff]

/-- For the weights `1` the weighted chromatic number is the chromatic number. -/
theorem weightedChromaticNumber_one (G : SimpleGraph V) :
    (weightedChromaticNumber G 1 : ℕ∞) = G.chromaticNumber := by
  rw [← SimpleGraph.chromaticNumber_congr G.induceUnivIso, ← weightedChromaticNumber_indicator,
    Set.indicator_univ]

/-! ### Comparison -/

omit [Finite V] in
/-- A clique has at most one vertex in an independent set. -/
theorem sum_indicator_le_one_of_isClique {R : Type*} [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] {K : Finset V} {I : Set V} (hK : G.IsClique K) (hI : G.IsIndepSet I) :
    ∑ v ∈ K, I.indicator (1 : V → R) v ≤ 1 := by
  by_cases h : ∃ v ∈ K, v ∈ I
  · obtain ⟨v, hv, hvI⟩ := h
    rw [sum_eq_single_of_mem v hv fun u hu huv => Set.indicator_of_notMem
      (fun huI => hI huI hvI huv (hK hu hv huv)) _]
    simp [hvI]
  · push Not at h
    rw [sum_eq_zero fun v hv => Set.indicator_of_notMem (h v hv) _]
    exact zero_le_one

theorem weightedCliqueNum_le_of_hasIndepCover (h : HasIndepCover G w N) :
    weightedCliqueNum G w ≤ N := by
  obtain ⟨I, hI, hw⟩ := hasIndepCover_iff_sum.1 h
  refine weightedCliqueNum_le_iff.2 fun K hK => ?_
  simp_rw [← hw]
  rw [sum_comm]
  exact (sum_le_sum fun i _ => sum_indicator_le_one_of_isClique hK (hI i)).trans (by simp)

/-- **The weighted clique number is at most the weighted chromatic number.** -/
theorem weightedCliqueNum_le_weightedChromaticNumber (G : SimpleGraph V) (w : V → ℕ) :
    weightedCliqueNum G w ≤ weightedChromaticNumber G w :=
  weightedCliqueNum_le_of_hasIndepCover (weightedChromaticNumber_le_iff.1 le_rfl)

/-- **Weights on perfect graphs.** In a perfect graph there are `ω(G, w)` independent sets such that
every vertex `v` lies in exactly `w v` of them. -/
theorem IsPerfectGraph.hasIndepCover (hG : IsPerfectGraph G) (w : V → ℕ) :
    HasIndepCover G w (weightedCliqueNum G w) := by
  classical
  have := Fintype.ofFinite V
  induction hn : ∑ v, w v using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  by_cases h1 : ∀ v, w v ≤ 1
  · obtain ⟨s, rfl⟩ : ∃ s : Set V, w = s.indicator 1 := by
      refine ⟨{v | w v = 1}, funext fun v => ?_⟩
      by_cases hv : w v = 1
      · simp [hv]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hv, ite_false]
        have := h1 v
        lia
    rw [hasIndepCover_indicator_iff, weightedCliqueNum_indicator]
    exact isPerfectGraph_iff_colorable.1 hG s
  push Not at h1
  obtain ⟨a, ha⟩ := h1
  have ha1 : ({a} : Set V).indicator (1 : V → ℕ) ≤ w := by
    intro v
    by_cases hv : v = a
    · subst hv
      simpa using ha.le
    · simp [hv]
  obtain ⟨w', hw'⟩ : ∃ w', w' + ({a} : Set V).indicator 1 = w := 
    ⟨w - ({a} : Set V).indicator 1, funext fun v => Nat.sub_add_cancel (ha1 v)⟩
  have hlt {u : V → ℕ} {J : Set V} (h : u + J.indicator 1 = w) (hJ : a ∈ J) :
      ∑ v, u v < ∑ v, w v := by
    refine sum_lt_sum (fun v _ => ?_) ⟨a, mem_univ a, ?_⟩
    · simp [← h]
    · simp [← h, hJ]
  have hcov := ih _ (hlt hw' rfl) w' rfl
  rcases lt_or_ge (weightedCliqueNum G w') (weightedCliqueNum G w) with h | h
  · refine HasIndepCover.mono ?_ h
    rw [← hw']
    exact hcov.add_indicator (by simp [SimpleGraph.isIndepSet_iff])
  obtain ⟨I, hI, hIw⟩ := hasIndepCover_iff_sum.1 hcov
  -- a set of the family that contains `a`
  obtain ⟨j, hj⟩ : ∃ j, a ∈ I j := by
    by_contra! hno
    have := hIw a
    simp only [Set.indicator_of_notMem (hno _), sum_const_zero] at this
    have := congrFun hw' a
    simp only [Pi.add_apply, Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply] at this
    lia
  have hle : (I j).indicator (1 : V → ℕ) ≤ w' := fun v => by
    rw [← hIw v]
    exact single_le_sum (f := fun i => (I i).indicator (1 : V → ℕ) v) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
  have hw'w : w' ≤ w := fun v => by simp [← hw']
  obtain ⟨u, hu⟩ : ∃ u, u + (I j).indicator 1 = w := 
    ⟨w - (I j).indicator 1, funext fun v => Nat.sub_add_cancel ((hle v).trans (hw'w v))⟩
  have huw' : u ≤ w' := fun v => by
    have h1 := congrFun hu v
    have h2 := congrFun hw' v
    simp only [Pi.add_apply] at h1 h2
    by_cases hva : v = a
    · subst hva
      simp only [Set.indicator_of_mem hj, Set.indicator_of_mem (Set.mem_singleton v),
        Pi.one_apply] at h1 h2
      lia
    · rw [Set.indicator_of_notMem (by simpa using hva)] at h2
      lia
  have hu1 : weightedCliqueNum G u < weightedCliqueNum G w := by
    obtain ⟨K, hK, hKu⟩ := exists_sum_eq_weightedCliqueNum G u
    rw [← hKu]
    by_cases hKj : ∃ v ∈ K, v ∈ I j
    · obtain ⟨v, hv, hvj⟩ := hKj
      refine lt_of_lt_of_le ?_ (sum_le_weightedCliqueNum hK w)
      exact sum_lt_sum (fun v _ => by simp [← hu]) ⟨v, hv, by simp [← hu, hvj]⟩
    · push Not at hKj
      have h1 : ∑ v ∈ K, w' v < weightedCliqueNum G w' := by
        simp_rw [← hIw]
        rw [sum_comm]
        refine lt_of_lt_of_le (sum_lt_sum (g := fun _ => 1)
          (fun i _ => sum_indicator_le_one_of_isClique hK (hI i)) ⟨j, mem_univ j, ?_⟩) (by simp)
        rw [sum_eq_zero fun v hv => Set.indicator_of_notMem (hKj v hv) _]
        exact one_pos
      have h2 : weightedCliqueNum G w' ≤ weightedCliqueNum G w :=
        weightedCliqueNum_le_iff.2 fun K hK =>
          (sum_le_sum fun v _ => hw'w v).trans (sum_le_weightedCliqueNum hK w)
      exact (sum_le_sum fun v _ => huw' v).trans_lt (h1.trans_le h2)
  refine HasIndepCover.mono ?_ hu1
  conv_lhs => rw [← hu]
  exact (ih _ (hlt hu hj) u rfl).add_indicator (hI j)

/-- **Perfect graphs and weights** (Theorem 12.1.2, (i) ⇔ (ii), of J. Matoušek, *Lectures on
Discrete Geometry*): a finite graph `G` is perfect if and only if `ω(G, w) = χ(G, w)` for all
weights `w` of the vertices with values in the natural numbers. -/
theorem isPerfectGraph_iff_weighted :
    IsPerfectGraph G ↔ ∀ w : V → ℕ, weightedCliqueNum G w = weightedChromaticNumber G w := by
  refine ⟨fun hG w => le_antisymm (weightedCliqueNum_le_weightedChromaticNumber G w)
    (weightedChromaticNumber_le_iff.2 (hG.hasIndepCover w)), fun h s => ?_⟩
  rw [← weightedChromaticNumber_indicator, ← weightedCliqueNum_indicator, h]

end Finite

end TopComb
