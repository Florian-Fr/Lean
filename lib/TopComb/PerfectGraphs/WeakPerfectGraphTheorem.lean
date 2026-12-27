module

public import TopComb.PerfectGraphs.CliquePolytope
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# The perfect graph theorem

The complement of a perfect graph is perfect (L. Lovász). The proof uses the clique polytope `P(G)`.
If `G` is perfect, then `P(G)` is the convex hull of the characteristic vectors of the independent
sets. For such a graph there is a clique that meets all independent sets of the largest size `α(G)`:
otherwise the mean of their characteristic vectors has a sum smaller than `1` over each clique, so
that a multiple of it with a factor larger than `1` belongs to `P(G)`, while the sum of the
coordinates is at most `α(G)` on the convex hull. By induction the vertices of `G` are covered by
`α(G)` cliques. The property passes to induced subgraphs, and so the complement is perfect.

## Main results

* `exists_isClique_forall_isIndepSet`: a clique that meets all largest independent sets.
* `colorable_compl_of_independentSetPolytope_eq`: a covering by `α(G)` cliques.
* `isPerfectGraph_tfae`: the equivalence of perfectness of `G`, equality of the weighted clique
  number and the weighted chromatic number, integrality of `P(G)`, equality of `P(G)` with the
  polytope of the independent sets, and perfectness of the complement.
* `isPerfectGraph_compl_iff`: the perfect graph theorem.

## References

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Mathematics 2 (1972).
* M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer, 1988.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1, Theorem 12.1.2.
-/

public section

open Finset
open TopComb.MatroidGeometry

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-- The sum of the coordinates is at most `α(G)` on the polytope of the independent sets. -/
theorem sum_le_indepNum_of_mem_independentSetPolytope [Fintype V] {x : V → ℝ}
    (hx : x ∈ independentSetPolytope G) : ∑ v, x v ≤ G.indepNum := by
  classical
  refine familyPolytope_subset (T := {x : V → ℝ | ∑ v, x v ≤ G.indepNum}) ?_ (fun I hI => ?_) hx
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum]
    calc _ ≤ a * (G.indepNum : ℝ) + b * G.indepNum := by gcongr
      _ = G.indepNum := by rw [← add_mul, hab, one_mul]
  · have h : G.IsIndepSet (I.toFinset : Set V) := by simpa using hI
    have h1 : ∑ v, setVec I v = #I.toFinset := by
      rw [← Set.filter_mem_univ_eq_toFinset, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun v _ => by by_cases hv : v ∈ I <;> simp [setVec, hv]
    rw [Set.mem_ofPred_eq, h1]
    exact_mod_cast h.card_le_indepNum

/-- **A clique that meets all largest independent sets.** If the clique polytope of a graph with at
least one vertex is the polytope of the independent sets, then there is a clique that has a common
vertex with every independent set of the largest size `α(G)`. -/
theorem exists_isClique_forall_isIndepSet [Finite V] [Nonempty V]
    (h : independentSetPolytope G = cliquePolytope G) :
    ∃ K : Finset V, G.IsClique K ∧
      ∀ I : Finset V, G.IsIndepSet I → #I = G.indepNum → ∃ v ∈ K, v ∈ I := by
  classical
  have := Fintype.ofFinite V
  by_contra! hno
  let M : Finset (Finset V) := {I | G.IsIndepSet I ∧ #I = G.indepNum}
  obtain ⟨I₀, hI₀⟩ := G.exists_isNIndepSet_indepNum
  have hm : 0 < (#M : ℝ) := by
    exact_mod_cast card_pos.2 ⟨I₀, by simpa [M] using ⟨hI₀.1, hI₀.2⟩⟩
  have hα : 0 < (G.indepNum : ℝ) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have : #({v} : Finset V) ≤ G.indepNum :=
      SimpleGraph.IsIndepSet.card_le_indepNum (by simp [SimpleGraph.isIndepSet_iff])
    rw [card_singleton] at this
    exact_mod_cast this
  let c : ℝ := (#M + 1) / #M ^ 2
  let x : V → ℝ := fun v => c * ∑ I ∈ M, setVec (I : Set V) v
  have hx : x ∈ cliquePolytope G := by
    refine ⟨fun v => mul_nonneg (by positivity) (sum_nonneg fun I _ => setVec_nonneg _ v),
      fun K hK => ?_⟩
    obtain ⟨I₁, hI₁, hc₁, hd⟩ := hno K hK
    have hI₁M : I₁ ∈ M := by simpa [M] using ⟨hI₁, hc₁⟩
    have h1 : ∑ I ∈ M, ∑ v ∈ K, setVec (I : Set V) v ≤ #M - 1 := by
      rw [← add_sum_erase _ _ hI₁M, sum_eq_zero fun v hv => setVec_of_notMem (hd v hv), zero_add]
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun I hI => ?_).trans (le_of_eq ?_)
      · exact sum_indicator_le_one_of_isClique hK (mem_filter.1 (mem_of_mem_erase hI)).2.1
      · rw [sum_const, card_erase_of_mem hI₁M, nsmul_one, Nat.cast_pred (card_pos.2 ⟨_, hI₁M⟩)]
    calc ∑ v ∈ K, x v = c * ∑ I ∈ M, ∑ v ∈ K, setVec (I : Set V) v := by
          rw [← mul_sum, sum_comm]
      _ ≤ c * (#M - 1) := by gcongr
      _ = 1 - 1 / #M ^ 2 := by simp only [c]; field_simp; ring
      _ ≤ 1 := by linarith [show 0 ≤ 1 / (#M : ℝ) ^ 2 by positivity]
  rw [← h] at hx
  have h2 := sum_le_indepNum_of_mem_independentSetPolytope hx
  have h3 : ∑ v, x v = G.indepNum + G.indepNum / #M := by
    calc ∑ v, x v = c * ∑ I ∈ M, ∑ v, setVec (I : Set V) v := by rw [← mul_sum, sum_comm]
      _ = c * ∑ I ∈ M, (G.indepNum : ℝ) := by
          congr 1
          refine sum_congr rfl fun I hI => ?_
          rw [← (mem_filter.1 hI).2.2]
          simp [setVec, Set.indicator_apply]
      _ = _ := by simp only [c, sum_const, nsmul_eq_mul]; field_simp
  have h4 : 0 < (G.indepNum : ℝ) / #M := by positivity
  linarith

/-- **A covering by `α(G)` cliques.** If the clique polytope of a finite graph `G` is the polytope
of the independent sets, then the complement of `G` has a coloring with `α(G)` colors. -/
theorem colorable_compl_of_independentSetPolytope_eq [Finite V]
    (h : independentSetPolytope G = cliquePolytope G) : Gᶜ.Colorable G.indepNum := by
  classical
  have := Fintype.ofFinite V
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨.mk isEmptyElim fun {u} => isEmptyElim u⟩
  obtain ⟨K, hK, hKI⟩ := exists_isClique_forall_isIndepSet h
  let s : Set V := (K : Set V)ᶜ
  have hs : Fintype.card s < Fintype.card V := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨v, hv, -⟩ := hKI I hI.1 hI.2
    exact Fintype.card_subtype_lt (x := v) (by simpa [s] using hv)
  obtain ⟨c⟩ := ih _ hs (independentSetPolytope_eq_cliquePolytope_induce h s) inferInstance rfl
  have hlt : (G.induce s).indepNum < G.indepNum := by
    obtain ⟨I, hI⟩ := (G.induce s).exists_isNIndepSet_indepNum
    have hI' : G.IsIndepSet (I.map (Function.Embedding.subtype (· ∈ s)) : Finset V) := by
      rw [coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hI.1 ha hb fun h => hab (congrArg Subtype.val h)
    have hcard : #(I.map (Function.Embedding.subtype (· ∈ s))) = (G.induce s).indepNum := by
      rw [card_map, hI.2]
    refine lt_of_le_of_ne (hcard ▸ hI'.card_le_indepNum) fun heq => ?_
    obtain ⟨v, hv, hvI⟩ := hKI _ hI' (hcard.trans heq)
    obtain ⟨a, -, rfl⟩ := mem_map.1 hvI
    exact a.2 hv
  refine SimpleGraph.Colorable.mono hlt ?_
  let d : Gᶜ.Coloring (Option (Fin (G.induce s).indepNum)) :=
    .mk (fun v => if hv : v ∈ s then some (c ⟨v, hv⟩) else none) fun {u v} huv => by
      by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
      · simp only [hu, hv, dite_true, ne_eq, Option.some.injEq]
        refine c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) ?_
        rw [SimpleGraph.compl_adj] at huv ⊢
        exact ⟨fun h => huv.1 (congrArg Subtype.val h), huv.2⟩
      · simp [hu, hv]
      · simp [hu, hv]
      · refine absurd (hK ?_ ?_ huv.1) huv.2
        · simpa [s] using hu
        · simpa [s] using hv
  simpa using d.colorable

/-- If the clique polytope of a finite graph is the polytope of the independent sets, then the
complement of the graph is perfect. -/
theorem isPerfectGraph_compl_of_independentSetPolytope_eq [Finite V]
    (h : independentSetPolytope G = cliquePolytope G) : IsPerfectGraph Gᶜ := by
  refine isPerfectGraph_iff_colorable.2 fun s => ?_
  have hs : Gᶜ.induce s = (G.induce s)ᶜ := by
    ext u v
    simp [SimpleGraph.compl_adj, Subtype.ext_iff]
  rw [hs, SimpleGraph.cliqueNum_compl]
  exact colorable_compl_of_independentSetPolytope_eq
    (independentSetPolytope_eq_cliquePolytope_induce h s)

/-- **Characterizations of perfect graphs** (L. Lovász, D. R. Fulkerson; Theorem 12.1.2 of
J. Matoušek, *Lectures on Discrete Geometry*). For a finite graph `G` the following are equivalent:
`G` is perfect; `ω(G, w) = χ(G, w)` for all weights `w` of the vertices with values in the natural
numbers; all vertices of the clique polytope of `G` are integral; the clique polytope is the
polytope of the independent sets; the complement of `G` is perfect. -/
theorem isPerfectGraph_tfae [Finite V] (G : SimpleGraph V) : List.TFAE [
    IsPerfectGraph G,
    ∀ w : V → ℕ, weightedCliqueNum G w = weightedChromaticNumber G w,
    ∀ x ∈ (cliquePolytope G).extremePoints ℝ, ∀ v, ∃ z : ℤ, x v = z,
    independentSetPolytope G = cliquePolytope G,
    IsPerfectGraph Gᶜ] := by
  tfae_have 1 ↔ 2 := isPerfectGraph_iff_weighted
  tfae_have 4 ↔ 3 := independentSetPolytope_eq_cliquePolytope_iff
  tfae_have 1 → 4 := IsPerfectGraph.independentSetPolytope_eq_cliquePolytope
  tfae_have 4 → 5 := isPerfectGraph_compl_of_independentSetPolytope_eq
  tfae_have 5 → 1 := fun h => by
    simpa using
      isPerfectGraph_compl_of_independentSetPolytope_eq h.independentSetPolytope_eq_cliquePolytope
  tfae_finish

/-- **The perfect graph theorem** (L. Lovász): a finite graph is perfect if and only if its
complement is perfect. -/
theorem isPerfectGraph_compl_iff [Finite V] : IsPerfectGraph Gᶜ ↔ IsPerfectGraph G :=
  (isPerfectGraph_tfae G).out 5 1

/-- The complement of an odd cycle with at least five vertices is not perfect. -/
theorem not_isPerfectGraph_compl_cycleGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsPerfectGraph (SimpleGraph.cycleGraph (2 * k + 1))ᶜ := fun h =>
  not_isPerfectGraph_cycleGraph hk (isPerfectGraph_compl_iff.1 h)

/-- **Odd holes and odd antiholes**: neither a perfect graph nor its complement contains an odd
cycle with at least five vertices as an induced subgraph. -/
theorem IsPerfectGraph.not_isIndContained_cycleGraph [Finite V] (hG : IsPerfectGraph G) {k : ℕ}
    (hk : 2 ≤ k) : ¬ (SimpleGraph.cycleGraph (2 * k + 1)).IsIndContained G ∧
      ¬ (SimpleGraph.cycleGraph (2 * k + 1)).IsIndContained Gᶜ :=
  ⟨fun h => not_isPerfectGraph_cycleGraph hk (hG.of_isIndContained h),
    fun h => not_isPerfectGraph_cycleGraph hk
      ((isPerfectGraph_compl_iff.2 hG).of_isIndContained h)⟩

end TopComb
