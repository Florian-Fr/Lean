module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TopComb.PerfectGraphs.CliquePolytope
import Mathlib.Data.Sym.Sym2.Card
import TopComb.PerfectGraphs.WeakPerfectGraphTheorem
import TopComb.Polytopes.SubstochasticMatrices

/-!
# Matching polytopes and bipartite graphs

The matching polytope of a graph `G` is the convex hull of the characteristic vectors of its
matchings in the space with one coordinate for each edge. Matchings are the independent sets of the
line graph of `G`. The points of the matching polytope have nonnegative coordinates, the sum of the
coordinates over the edges at a vertex is at most `1`, and for a set `S` with an odd number of
vertices the sum over the edges in `S` is at most `(|S| - 1) / 2`. A theorem of J. Edmonds states
that these inequalities describe the matching polytope. For a bipartite graph the inequalities of
the first two kinds suffice, which is proved here from the theorem of Birkhoff on doubly stochastic
matrices. It follows that the line graph of a bipartite graph is perfect.

## Main results

* `IsMatchingSet M`, `matchingPolytope G`.
* `isIndepSet_lineGraph_iff`, `matchingPolytope_eq_independentSetPolytope_lineGraph`.
* `matchingPolytope_subset_edmonds`: the inequalities for the matching polytope of any graph.
* `matchingPolytope_eq_of_isBipartite`: the description for bipartite graphs.
* `isPerfectGraph_lineGraph_of_isBipartite`: line graphs of bipartite graphs are perfect.

## References

* G. Birkhoff, *Three observations on linear algebra*, 1946.
* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, 1965.
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1, remarks.
-/

@[expose] public section

open Finset
open TopComb.MatroidGeometry

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-- **Matchings** as sets of edges: two different edges of the set have no common vertex. -/
def IsMatchingSet (M : Set G.edgeSet) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e.1 → v ∈ f.1 → e = f

/-- **The matching polytope** of a graph `G`: the convex hull of the characteristic vectors of the
matchings of `G`. -/
noncomputable def matchingPolytope (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  familyPolytope {M | IsMatchingSet M}

/-- The matchings of a graph are the independent sets of its line graph. -/
theorem isIndepSet_lineGraph_iff {M : Set G.edgeSet} :
    G.lineGraph.IsIndepSet M ↔ IsMatchingSet M := by
  constructor
  · intro h e he f hf v hve hvf
    by_contra hne
    exact h he hf hne ⟨hne, v, hve, hvf⟩
  · rintro h e he f hf hne ⟨-, v, hve, hvf⟩
    exact hne (h e he f hf v hve hvf)

/-- The matching polytope of `G` is the polytope of the independent sets of the line graph. -/
theorem matchingPolytope_eq_independentSetPolytope_lineGraph (G : SimpleGraph V) :
    matchingPolytope G = independentSetPolytope G.lineGraph := by
  simp only [matchingPolytope, independentSetPolytope, isIndepSet_lineGraph_iff]

variable [Fintype G.edgeSet] [DecidableEq V]

/-- The sum over the edges at a vertex is at most `1` on the matching polytope. -/
theorem sum_edges_le_one_of_mem_matchingPolytope {x : G.edgeSet → ℝ} (hx : x ∈ matchingPolytope G)
    (v : V) : ∑ e with v ∈ e.1, x e ≤ 1 := by
  rw [matchingPolytope_eq_independentSetPolytope_lineGraph] at hx
  refine (independentSetPolytope_subset_cliquePolytope _ hx).2 _ fun e he f hf hne => ?_
  exact ⟨hne, v, (mem_filter.1 (mem_coe.1 he)).2, (mem_filter.1 (mem_coe.1 hf)).2⟩

omit [Fintype G.edgeSet] in
/-- The edges of a matching with both ends in a set `S` have together at most `|S|` vertices. -/
theorem IsMatchingSet.two_mul_card_le {M : Finset G.edgeSet}
    (hM : IsMatchingSet (M : Set G.edgeSet)) (S : Finset V) :
    2 * #{e ∈ M | e.1 ∈ S.sym2} ≤ #S := by
  have h2 : ∀ e ∈ M.filter (fun e => e.1 ∈ S.sym2), #{v ∈ S | v ∈ e.1} = 2 := by
    intro e he
    rw [← Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)]
    congr 1
    ext v
    simpa using mem_sym2_iff.1 (mem_filter.1 he).2 v
  calc 2 * #{e ∈ M | e.1 ∈ S.sym2}
      = ∑ e ∈ M with e.1 ∈ S.sym2, #{v ∈ S | v ∈ e.1} := by
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    _ = ∑ v ∈ S, #{e ∈ M.filter (fun e => e.1 ∈ S.sym2) | v ∈ e.1} := by
        simp only [card_filter _ S, card_filter _ (M.filter _)]
        exact sum_comm
    _ ≤ ∑ v ∈ S, 1 := by
        refine sum_le_sum fun v _ => card_le_one.2 fun e he f hf => ?_
        simp only [mem_filter] at he hf
        exact hM e he.1.1 f hf.1.1 v he.2 hf.2
    _ = #S := by simp

/-- **The inequalities of J. Edmonds**: a point `x` of the matching polytope of a graph has
nonnegative coordinates, the sum of the coordinates over the edges at a vertex is at most `1`, and
for a set `S` with an odd number of vertices the sum over the edges with both ends in `S` is at most
`(|S| - 1) / 2`. -/
theorem matchingPolytope_subset_edmonds (G : SimpleGraph V) [Fintype G.edgeSet] :
    matchingPolytope G ⊆ {x | (∀ e, 0 ≤ x e) ∧ (∀ v, ∑ e with v ∈ e.1, x e ≤ 1) ∧
      ∀ S : Finset V, Odd #S → ∑ e : G.edgeSet with e.1 ∈ S.sym2, x e ≤ ((#S : ℝ) - 1) / 2} := by
  classical
  intro x hx
  refine ⟨(familyPolytope_subset_Icc _ hx).1, sum_edges_le_one_of_mem_matchingPolytope hx,
    fun S hS => ?_⟩
  refine familyPolytope_subset (T := {x : G.edgeSet → ℝ |
    ∑ e : G.edgeSet with e.1 ∈ S.sym2, x e ≤ ((#S : ℝ) - 1) / 2}) ?_ (fun M hM => ?_) hx
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum]
    calc _ ≤ a * (((#S : ℝ) - 1) / 2) + b * (((#S : ℝ) - 1) / 2) := by gcongr
      _ = ((#S : ℝ) - 1) / 2 := by rw [← add_mul, hab, one_mul]
  · have hM' : IsMatchingSet (M.toFinset : Set G.edgeSet) := by simpa using hM
    have h := hM'.two_mul_card_le S
    obtain ⟨k, hk⟩ := hS
    have h1 : ∑ e : G.edgeSet with e.1 ∈ S.sym2, setVec M e =
        #{e ∈ M.toFinset | e.1 ∈ S.sym2} := by
      rw [← Set.filter_mem_univ_eq_toFinset, filter_comm, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by by_cases he : e ∈ M <;> simp [setVec, he]
    have h2 : #{e ∈ M.toFinset | e.1 ∈ S.sym2} ≤ k := by lia
    have h3 : ((#{e ∈ M.toFinset | e.1 ∈ S.sym2} : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
    rw [Set.mem_ofPred_eq, h1, hk]
    push_cast
    linarith

/-- **The matching polytope of a bipartite graph** (G. Birkhoff) is described by the inequalities
`x ≥ 0` and the inequalities that the sum of the coordinates over the edges at each vertex is at
most `1`. -/
theorem matchingPolytope_eq_of_isBipartite [Finite V] (hG : G.IsBipartite) :
    matchingPolytope G = {x | (∀ e, 0 ≤ x e) ∧ ∀ v, ∑ e with v ∈ e.1, x e ≤ 1} := by
  classical
  have := Fintype.ofFinite V
  refine Set.Subset.antisymm (fun x hx => ⟨(familyPolytope_subset_Icc _ hx).1,
    sum_edges_le_one_of_mem_matchingPolytope hx⟩) fun x hx => ?_
  -- the two ends of the edges
  obtain ⟨c⟩ := hG
  have hends (e : G.edgeSet) : ∃ a b, e.1 = s(a, b) ∧ c a = 0 ∧ c b = 1 := by
    obtain ⟨⟨a, b⟩, h⟩ := e
    have hab : c a ≠ c b := c.valid h
    by_cases h0 : c a = 0
    · exact ⟨a, b, rfl, h0, by lia⟩
    · exact ⟨b, a, Sym2.eq_swap, by lia, by lia⟩
  choose l r hlr hl hr using hends
  have hinj {e f : G.edgeSet} (h : l e = l f) (h' : r e = r f) : e = f :=
    Subtype.ext (by rw [hlr, hlr, h, h'])
  let φ : Matrix V V ℝ →ₗ[ℝ] (G.edgeSet → ℝ) :=
    { toFun := fun X e => X (l e) (r e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let X : Matrix V V ℝ := fun a b => ∑ e with l e = a ∧ r e = b, x e
  have hX : X ∈ Polytopes.substochasticMatrices V V := by
    refine ⟨fun a b => sum_nonneg fun e _ => hx.1 e, fun a => ?_, fun b => ?_⟩
    · refine le_trans ?_ (hx.2 a)
      simp only [X, ← filter_filter]
      rw [sum_fiberwise]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hx.1 e
      rw [mem_filter] at he ⊢
      exact ⟨he.1, by rw [hlr, ← he.2]; exact Sym2.mem_mk_left _ _⟩
    · refine le_trans ?_ (hx.2 b)
      have h (a : V) : X a b = ∑ e ∈ {e | r e = b} with l e = a, x e := by
        simp only [X, filter_filter, and_comm]
      simp only [h]
      rw [sum_fiberwise]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hx.1 e
      rw [mem_filter] at he ⊢
      exact ⟨he.1, by rw [hlr, ← he.2]; exact Sym2.mem_mk_right _ _⟩
  have hφ : φ X = x := by
    funext e
    refine sum_eq_single_of_mem e (by simp) fun f hf hne => ?_
    exact absurd (hinj (mem_filter.1 hf).2.1 (mem_filter.1 hf).2.2) hne
  rw [Polytopes.substochasticMatrices_eq_convexHull] at hX
  refine hφ ▸ convexHull_mono ?_ ((φ.image_convexHull _).le (Set.mem_image_of_mem φ hX))
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨{e | Y (l e) (r e) = 1}, fun e he f hf v hve hvf => ?_, ?_⟩
  · rw [hlr, Sym2.mem_iff] at hve hvf
    rw [Set.mem_ofPred_eq] at he hf
    have hne (e f : G.edgeSet) : l e ≠ r f := fun h => by
      have := (hl e).symm.trans ((congrArg c h).trans (hr f))
      simp at this
    rcases hve with hve | hve <;> rcases hvf with hvf | hvf
    · have h : l e = l f := hve.symm.trans hvf
      exact hinj h (Polytopes.eq_of_mem_partialPermutationMatrices_row hY he (h ▸ hf))
    · exact absurd (hve.symm.trans hvf) (hne e f)
    · exact absurd (hvf.symm.trans hve) (hne f e)
    · have h : r e = r f := hve.symm.trans hvf
      exact hinj (Polytopes.eq_of_mem_partialPermutationMatrices_col hY he (h ▸ hf)) h
  · funext e
    change setVec _ e = Y (l e) (r e)
    rcases hY.1 (l e) (r e) with h | h
    · rw [h, setVec_of_notMem]
      simp [h]
    · rw [h, setVec_of_mem]
      exact h

omit [Fintype G.edgeSet] [DecidableEq V] in
/-- **The line graph of a bipartite graph is perfect.** The equality of the chromatic number and the
clique number of the line graph is the theorem of D. Kőnig on proper colorings of the edges. -/
theorem isPerfectGraph_lineGraph_of_isBipartite [Finite V] (hG : G.IsBipartite) :
    IsPerfectGraph G.lineGraph := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.edgeSet
  refine ((isPerfectGraph_tfae G.lineGraph).out 4 1).1 ?_
  refine (independentSetPolytope_subset_cliquePolytope _).antisymm fun x hx => ?_
  rw [← matchingPolytope_eq_independentSetPolytope_lineGraph, matchingPolytope_eq_of_isBipartite hG]
  refine ⟨hx.1, fun v => hx.2 _ fun e he f hf hne => ?_⟩
  exact ⟨hne, v, (mem_filter.1 (mem_coe.1 he)).2, (mem_filter.1 (mem_coe.1 hf)).2⟩

end TopComb
