module

public import Mathlib.Data.Set.Card
public import TopComb.Incidences.KEdgeChains

/-!
# Chapter 11: Convex chains of halving edges

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.4, pp. 287–288.

The points are `(x v, y v)`, `v ∈ V`, in general position: the first coordinates are different, and
no three points are on a line. A `k`-edge is a pair of points such that exactly `k` points lie below
the line through them; for `n = 2 k + 2` points these are the halving edges. -/

public section

open Finset TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-- **Convex and concave chains** (pp. 287–288). Let `n = 2 m` points in general position be given,
`m ≥ 1`. The halving edges can be divided into at most `m = n / 2` classes such that each class lies
on the graph of a convex function: the edges of a class are over disjoint open intervals, and the
line of each of them is not above the others. Similarly, they can be divided into at most `n / 2`
classes that lie on the graphs of concave functions. It follows that at most `n² / 2` ordered pairs
of halving edges cross. -/
theorem page_288_chains {V : Type*} [Fintype V] {x y : V → ℝ} (h : InGeneralPosition x y) {m : ℕ}
    (hm : 1 ≤ m) (hV : Fintype.card V = 2 * m) :
    (∃ (c : KEdge x y (m - 1) → V) (A : Finset V), #A ≤ m ∧ (∀ e, c e ∈ A) ∧
      ∀ e e', c e = c e' → ∀ t ∈ Set.Ioo (x e'.1.1) (x e'.1.2),
        e.line t ≤ e'.line t ∧ (t ∈ Set.Ioo (x e.1.1) (x e.1.2) → e = e')) ∧
    (∃ (c : KEdge x y (m - 1) → V) (A : Finset V), #A ≤ m ∧ (∀ e, c e ∈ A) ∧
      ∀ e e', c e = c e' → ∀ t ∈ Set.Ioo (x e'.1.1) (x e'.1.2),
        e'.line t ≤ e.line t ∧ (t ∈ Set.Ioo (x e.1.1) (x e.1.2) → e = e')) ∧
    {p : KEdge x y (m - 1) × KEdge x y (m - 1) | p.1.Cross p.2}.ncard ≤ 2 * m ^ 2 := by
  classical
  have := Fintype.ofFinite (KEdge x y (m - 1))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, A, hA, h1⟩ := exists_convex_chains h (m - 1)
    exact ⟨c, A, hA.trans (by omega), h1⟩
  · obtain ⟨c, A, hA, h1⟩ := exists_concave_chains h (m - 1)
    exact ⟨c, A, hA.trans (by omega), h1⟩
  · have h1 := card_crossing_kEdges_le h (k := m - 1)
    rw [hV, show m - 1 + 1 = m by omega, show 2 * m - 1 - (m - 1) = m by omega, ← sq] at h1
    rw [← Set.ncard_coe_finset] at h1
    simpa using h1

end LecturesOnDiscreteGeometry
