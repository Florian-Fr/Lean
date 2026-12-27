module

public import TopComb.Planar.Minors
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Grid graphs

* `TopComb.gridGraph m n`: the **grid graph** `G(m,n)`, the box product of a path with `m` and a
  path with `n` vertices. Two points of the grid are adjacent if they agree in one coordinate and
  differ by one in the other one (`TopComb.gridGraph_adj`).
* `TopComb.ncard_edgeSet_gridGraph`: it has `m n` vertices and `m (n - 1) + n (m - 1)` edges.
* `TopComb.gridGraphComm`: `G(m,n)` and `G(n,m)` are isomorphic.
* `TopComb.isMinorOf_gridGraph_of_le`: a smaller grid is a minor of a larger one.
-/

open Set SimpleGraph

namespace TopComb

/-- **The grid graph** `G(m,n)` with `m n` vertices. -/
def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  pathGraph m □ pathGraph n

theorem gridGraph_adj {m n : ℕ} {x y : Fin m × Fin n} : (gridGraph m n).Adj x y ↔
    ((x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧ x.2 = y.2) ∨
      ((x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) ∧ x.1 = y.1) := by
  rw [gridGraph, boxProd_adj, pathGraph_adj, pathGraph_adj]

instance (m n : ℕ) : DecidableRel (gridGraph m n).Adj := fun _ _ =>
  decidable_of_iff' _ gridGraph_adj

/-- The grid graphs `G(m,n)` and `G(n,m)` are isomorphic. -/
def gridGraphComm (m n : ℕ) : gridGraph m n ≃g gridGraph n m :=
  boxProdComm _ _

/-- The number of vertices of a grid graph. -/
theorem card_gridGraph_vertices (m n : ℕ) : Nat.card (Fin m × Fin n) = m * n := by
  simp

theorem ncard_edgeSet_pathGraph (n : ℕ) : (pathGraph n).edgeSet.ncard = n - 1 := by
  classical
  cases n with
  | zero =>
    have : (pathGraph 0).edgeSet = ∅ := by
      ext e
      induction e with
      | _ a _ => exact a.elim0
    rw [this, ncard_empty]
  | succ n =>
    have h := (isTree_pathGraph_add_one n).card_edgeFinset
    rw [Fintype.card_fin] at h
    rw [← coe_edgeFinset, ncard_coe_finset]
    lia

/-- **The number of edges of a grid graph** `G(m,n)` is `m (n - 1) + n (m - 1)`. -/
theorem ncard_edgeSet_gridGraph (m n : ℕ) :
    (gridGraph m n).edgeSet.ncard = m * (n - 1) + n * (m - 1) := by
  classical
  have h := (gridGraph m n).sum_degrees_eq_twice_card_edges
  have h₁ := (pathGraph m).sum_degrees_eq_twice_card_edges
  have h₂ := (pathGraph n).sum_degrees_eq_twice_card_edges
  have e₁ := ncard_edgeSet_pathGraph m
  have e₂ := ncard_edgeSet_pathGraph n
  rw [← coe_edgeFinset, ncard_coe_finset] at e₁ e₂ ⊢
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hd (x : Fin m × Fin n) : (gridGraph m n).degree x =
      (fun i => (pathGraph m).degree i) x.1 + (fun j => (pathGraph n).degree j) x.2 := by
    refine Eq.trans ?_ (degree_boxProd (G := pathGraph m) (H := pathGraph n) x)
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr (Equiv.refl _)
  have hs (f : Fin m → ℕ) (g : Fin n → ℕ) : ∑ x : Fin m × Fin n, (f x.1 + g x.2) =
      n * ∑ i, f i + m * ∑ j, g j := by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hd x, hs (fun i => (pathGraph m).degree i)
    fun j => (pathGraph n).degree j, h₁, h₂] at h
  linarith

/-- A smaller grid is a minor of a larger grid. -/
theorem isMinorOf_gridGraph_of_le {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    IsMinorOf (gridGraph m n) (gridGraph m' n') := by
  refine isMinorOf_of_hom ⟨Prod.map (Fin.castLE hm) (Fin.castLE hn), fun {a b} h => ?_⟩
    ((Fin.castLE_injective hm).prodMap (Fin.castLE_injective hn))
  rw [gridGraph_adj] at h ⊢
  simpa [Fin.ext_iff] using h

end TopComb
