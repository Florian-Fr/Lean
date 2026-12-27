module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TopComb.ColorfulCaratheodory.Tverberg
import TopComb.Convex.Kirchberger

/-!
# The constrained colorful Carathéodory theorem with two graphs

In the constrained colorful Carathéodory theorem
(`TopComb.exists_constrained_transversal_zero_mem_convexHull`) the transversal has to contain an
edge of a connected bipartite graph between two of the classes.
`TopComb.not_exists_transversal_cubeGraph` shows that one cannot prescribe two such graphs, for two
disjoint pairs of classes, already for four classes in dimension three (Observation 2.5 of
arXiv:2607.06172).

The classes are the four pairs of antipodal vertices of the cube `[-1, 1]³`, the graphs are obtained
from complete bipartite graphs by deleting one edge. The four diagonals `v 0 = (1, 1, 1)`,
`v 1 = (1, -1, -1)`, `v 2 = (1, 1, -1)`, `v 3 = (1, -1, 1)` satisfy `v 0 + v 1 = v 2 + v 3`, and
this is their only linear relation up to multiples. So a transversal `{±v i}` has `0` in its convex
hull only if it is `{v 0, v 1, -v 2, -v 3}` or its negative. The first one contains the pair
`-v 2, -v 3` and the second one the pair `-v 0, -v 1`; these are the deleted edges.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The vertices of the cube `[-1, 1]³`: the vertex `(i, true)` is `v i`, and `(i, false)` is
`-v i`, where `v 0 = (1, 1, 1)`, `v 1 = (1, -1, -1)`, `v 2 = (1, 1, -1)`, `v 3 = (1, -1, 1)`. The
first coordinate of `(i, false)` is `-1`. -/
def cubeVertex (v : Fin 4 × Bool) : Fin 3 → ℝ :=
  (if v.2 then 1 else -1 : ℝ) •
    (![![1, 1, 1], ![1, -1, -1], ![1, 1, -1], ![1, -1, 1]] : Fin 4 → Fin 3 → ℝ) v.1

/-- The complete bipartite graph between the classes `i` and `j` of vertices of the cube without the
edge between the two vertices with first coordinate `-1`. -/
def cubeGraph (i j : Fin 4) : SimpleGraph (Fin 4 × Bool) where
  Adj v w := i ≠ j ∧ (v.1 = i ∧ w.1 = j ∨ v.1 = j ∧ w.1 = i) ∧ (v.2 = true ∨ w.2 = true)
  symm := ⟨fun v w h => ⟨h.1, by tauto, by tauto⟩⟩
  loopless := ⟨fun v h => by
    rcases h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.1 (h1.symm.trans h2)
    · exact h.1 (h2.symm.trans h1)⟩

/-- The two vertices of the cube on the diagonal `i`. -/
def cubePair (i : Fin 4) : Finset (Fin 4 × Bool) := {(i, true), (i, false)}

theorem mem_cubePair {i : Fin 4} {v : Fin 4 × Bool} : v ∈ cubePair i ↔ v.1 = i := by
  obtain ⟨j, b⟩ := v
  cases b <;> simp [cubePair]

/-- The vectors `cubeVertex v` are the vertices of the cube. -/
theorem range_cubeVertex : Set.range cubeVertex = {x | ∀ k, x k = 1 ∨ x k = -1} := by
  ext x
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩ k
    fin_cases i <;> cases b <;> fin_cases k <;> simp [cubeVertex]
  · intro hx
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2
    · exact ⟨(0, true), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(2, true), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(3, true), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(1, true), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(1, false), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(3, false), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(2, false), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩
    · exact ⟨(0, false), by funext k; fin_cases k <;> simp [cubeVertex, h0, h1, h2]⟩

/-- The point `0` is the midpoint of every diagonal. -/
theorem zero_mem_convexHull_cubePair (i : Fin 4) :
    (0 : Fin 3 → ℝ) ∈ convexHull ℝ (cubeVertex '' cubePair i) := by
  have h : (0 : Fin 3 → ℝ) = (1 / 2 : ℝ) • cubeVertex (i, true) + (1 / 2 : ℝ) •
      cubeVertex (i, false) := by
    simp [cubeVertex]
  rw [h]
  have h1 : ∀ b, cubeVertex (i, b) ∈ convexHull ℝ (cubeVertex '' cubePair i) := fun b =>
    subset_convexHull ℝ _ ⟨(i, b), mem_coe.2 (mem_cubePair.2 rfl), rfl⟩
  exact convex_convexHull ℝ _ (h1 true) (h1 false) (by norm_num) (by norm_num) (by norm_num)

theorem isBipartiteWith_cubeGraph {i j : Fin 4} (hij : i ≠ j) : (cubeGraph i j).IsBipartiteWith
    (cubePair i : Set (Fin 4 × Bool)) (cubePair j : Set (Fin 4 × Bool)) where
  disjoint := disjoint_coe.2 (disjoint_left.2 fun _ hv hv' =>
    hij ((mem_cubePair.1 hv).symm.trans (mem_cubePair.1 hv')))
  mem_of_adj v w h := by
    simp only [mem_coe, mem_cubePair]
    exact h.2.1

theorem connected_cubeGraph {i j : Fin 4} (hij : i ≠ j) : ((cubeGraph i j).induce
    ((cubePair i : Set (Fin 4 × Bool)) ∪ (cubePair j : Set (Fin 4 × Bool)))).Connected := by
  -- the graph is a path with four vertices
  refine connected_induce_of_forall_mem (SimpleGraph.connected_pathGraph_add_one 3)
    ![(i, false), (j, true), (i, true), (j, false)] ?_ ?_ ?_
  · intro x y h
    rw [SimpleGraph.pathGraph_adj] at h
    fin_cases x <;> fin_cases y <;> first
      | exact absurd h (by decide)
      | exact ⟨hij, .inl ⟨rfl, rfl⟩, .inl rfl⟩
      | exact ⟨hij, .inl ⟨rfl, rfl⟩, .inr rfl⟩
      | exact ⟨hij, .inr ⟨rfl, rfl⟩, .inl rfl⟩
      | exact ⟨hij, .inr ⟨rfl, rfl⟩, .inr rfl⟩
  · intro x
    simp only [Set.mem_union, mem_coe, mem_cubePair]
    fin_cases x <;> simp
  · rintro ⟨k, b⟩ hv
    simp only [Set.mem_union, mem_coe, mem_cubePair] at hv
    rcases hv with rfl | rfl <;> cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩

/-- **Two graphs cannot be prescribed** in the constrained colorful Carathéodory theorem
(Observation 2.5 of arXiv:2607.06172). For the four pairs `cubePair i` of antipodal vertices of the
cube in dimension three, `0` is in the convex hull of every class. The graph `cubeGraph 0 1` is a
connected bipartite graph between the classes `0` and `1`, and `cubeGraph 2 3` is one between the
classes `2` and `3`. But no transversal that contains an edge of the first and an edge of the second
graph has `0` in its convex hull. -/
theorem not_exists_transversal_cubeGraph :
    (∀ i, (0 : Fin 3 → ℝ) ∈ convexHull ℝ (cubeVertex '' cubePair i)) ∧
    (∀ i j, i ≠ j → Disjoint (cubePair i) (cubePair j)) ∧
    (∀ i j, i ≠ j → (cubeGraph i j).IsBipartiteWith (cubePair i : Set (Fin 4 × Bool))
      (cubePair j : Set (Fin 4 × Bool)) ∧ ((cubeGraph i j).induce
        ((cubePair i : Set (Fin 4 × Bool)) ∪ (cubePair j : Set (Fin 4 × Bool)))).Connected) ∧
    ¬ ∃ u : Fin 4 → Fin 4 × Bool, (∀ i, u i ∈ cubePair i) ∧ (cubeGraph 0 1).Adj (u 0) (u 1) ∧
      (cubeGraph 2 3).Adj (u 2) (u 3) ∧
      (0 : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (cubeVertex ∘ u)) := by
  refine ⟨zero_mem_convexHull_cubePair, fun i j hij => disjoint_coe.1
    (isBipartiteWith_cubeGraph hij).disjoint, fun i j hij =>
      ⟨isBipartiteWith_cubeGraph hij, connected_cubeGraph hij⟩, ?_⟩
  rintro ⟨u, hu, h1, h2, h0⟩
  obtain ⟨w, hw, hw1, hw0⟩ := Kirchberger.exists_weights (cubeVertex ∘ u) univ (p := 0)
    (by rwa [coe_univ, Set.image_univ])
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → Bool, ∀ i, u i = (i, b i) :=
    ⟨fun i => (u i).2, fun i => Prod.ext (mem_cubePair.1 (hu i)) rfl⟩
  have h3 := h1.2.2
  have h4 := h2.2.2
  have e0 := congrFun hw0 0
  have e1 := congrFun hw0 1
  have e2 := congrFun hw0 2
  have p0 := hw 0
  have p1 := hw 1
  have p2 := hw 2
  have p3 := hw 3
  simp only [Fin.sum_univ_four, Function.comp_apply, hb, cubeVertex] at h3 h4 hw1 e0 e1 e2
  rcases hb0 : b 0 <;> rcases hb1 : b 1 <;> rcases hb2 : b 2 <;> rcases hb3 : b 3 <;>
    simp [hb0, hb1, hb2, hb3] at h3 h4 hw1 e0 e1 e2 <;> linarith

end TopComb
