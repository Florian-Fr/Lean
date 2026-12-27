module

public import TopComb.Planar.GridGraphs
public import TopComb.Planar.DrawingExamples

@[expose] public section

/-!
# Grid graphs with diagonals

* `TopComb.triangulatedGridGraph m n`: the grid graph `G(m,n)` with one diagonal in each square. The
  diagonals are parallel to each other and join the points `(i, j + 1)` and `(i + 1, j)`.
* `TopComb.isPlanarGraph_triangulatedGridGraph`: this graph is planar; it is drawn with straight
  edges, with the points of the grid as vertices (`TopComb.GraphDrawing.ofSegments`).
* `TopComb.isPlanarGraph_gridGraph`: the grid graphs are planar.
-/

open Set

namespace TopComb

/-- **The grid graph with diagonals**: the graph `G(m,n)` and, for each of its squares, the edge
between `(i, j + 1)` and `(i + 1, j)`. -/
def triangulatedGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj x y := (gridGraph m n).Adj x y ∨ (x.1.1 + 1 = y.1.1 ∧ y.2.1 + 1 = x.2.1) ∨
    (y.1.1 + 1 = x.1.1 ∧ x.2.1 + 1 = y.2.1)
  symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm Or.symm⟩
  loopless := ⟨fun x h => h.elim ((gridGraph m n).loopless.irrefl x) (by lia)⟩

theorem triangulatedGridGraph_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (triangulatedGridGraph m n).Adj x y ↔ (gridGraph m n).Adj x y ∨
      (x.1.1 + 1 = y.1.1 ∧ y.2.1 + 1 = x.2.1) ∨ (y.1.1 + 1 = x.1.1 ∧ x.2.1 + 1 = y.2.1) :=
  Iff.rfl

theorem gridGraph_le_triangulatedGridGraph (m n : ℕ) :
    gridGraph m n ≤ triangulatedGridGraph m n :=
  fun _ _ => Or.inl

/-- The point of the plane with integral coordinates that belongs to a vertex of a grid graph. -/
noncomputable def gridPoint {m n : ℕ} (x : Fin m × Fin n) : ℂ :=
  ⟨(x.1 : ℕ), (x.2 : ℕ)⟩

theorem gridPoint_injective {m n : ℕ} : Function.Injective (gridPoint (m := m) (n := n)) := by
  intro x y h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [gridPoint, Nat.cast_inj] at h₁ h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

/-- The points in the interior of an edge of the grid with diagonals: a point of a horizontal, of a
vertical or of a diagonal edge. -/
theorem exists_of_mem_openSegment_gridPoint {m n : ℕ} {a b : Fin m × Fin n}
    (h : (triangulatedGridGraph m n).Adj a b) {z : ℂ}
    (hz : z ∈ openSegment ℝ (gridPoint a) (gridPoint b)) :
    ∃ (i j : ℕ) (t : ℝ), 0 < t ∧ t < 1 ∧
      ((z.re = i + t ∧ z.im = j ∧ s(gridPoint a, gridPoint b) = s(⟨i, j⟩, ⟨i + 1, j⟩)) ∨
        (z.re = i ∧ z.im = j + t ∧ s(gridPoint a, gridPoint b) = s(⟨i, j⟩, ⟨i, j + 1⟩)) ∨
        (z.re = i + 1 - t ∧ z.im = j + t ∧
          s(gridPoint a, gridPoint b) = s(⟨i + 1, j⟩, ⟨i, j + 1⟩))) := by
  -- the ends are exchanged if necessary
  wlog hab : a.1.1 < b.1.1 ∨ (a.1.1 = b.1.1 ∧ a.2.1 < b.2.1) generalizing a b
  · have hba : b.1.1 < a.1.1 ∨ (b.1.1 = a.1.1 ∧ b.2.1 < a.2.1) := by
      rw [triangulatedGridGraph_adj, gridGraph_adj, Fin.ext_iff, Fin.ext_iff] at h
      lia
    obtain ⟨i, j, t, h₀, h₁, h⟩ := this h.symm (by rwa [openSegment_symm]) hba
    exact ⟨i, j, t, h₀, h₁, by rwa [Sym2.eq_swap (a := gridPoint a)]⟩
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  obtain rfl : s = 1 - t := by linarith
  rw [triangulatedGridGraph_adj, gridGraph_adj, Fin.ext_iff, Fin.ext_iff] at h
  have h : (a.1.1 + 1 = b.1.1 ∧ a.2.1 = b.2.1) ∨ (a.1.1 = b.1.1 ∧ a.2.1 + 1 = b.2.1) ∨
      (a.1.1 + 1 = b.1.1 ∧ b.2.1 + 1 = a.2.1) := by lia
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨a.1.1, a.2.1, t, ht, by linarith, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp [gridPoint, ← h₁]
      ring
    · simp [gridPoint, ← h₂]
      ring
    · simp [gridPoint, ← h₁, ← h₂]
  · refine ⟨a.1.1, a.2.1, t, ht, by linarith, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
    · simp [gridPoint, ← h₁]
      ring
    · simp [gridPoint, ← h₂]
      ring
    · simp [gridPoint, ← h₁, ← h₂]
  · refine ⟨a.1.1, b.2.1, 1 - t, hs, by linarith, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
    · simp [gridPoint, ← h₁]
      ring
    · simp [gridPoint, ← h₂]
      ring
    · rw [Sym2.eq_swap]
      simp [gridPoint, ← h₁, ← h₂]

/-- **The grid graph with diagonals is planar**: it is drawn with straight edges, with the points of
the grid as vertices. -/
theorem isPlanarGraph_triangulatedGridGraph (m n : ℕ) :
    IsPlanarGraph (triangulatedGridGraph m n) := by
  have key {i i' : ℕ} {t t' : ℝ} (h₀ : 0 < t) (h₁ : t < 1) (h₀' : 0 < t') (h₁' : t' < 1)
      (h : (i : ℝ) + t = i' + t') : i = i' := by
    have h₂ : (i : ℝ) < (i' + 1 : ℕ) := by
      push_cast
      linarith
    have h₃ : (i' : ℝ) < (i + 1 : ℕ) := by
      push_cast
      linarith
    rw [Nat.cast_lt] at h₂ h₃
    lia
  have key' {i i' : ℕ} {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) (h : (i : ℝ) + t = i') : False := by
    have h₂ : (i : ℝ) < (i' : ℕ) := by linarith
    have h₃ : (i' : ℝ) < (i + 1 : ℕ) := by
      push_cast
      linarith
    rw [Nat.cast_lt] at h₂ h₃
    lia
  refine (GraphDrawing.ofSegments (X := ℂ) _ gridPoint gridPoint_injective ?_ ?_).isPlanar
  · intro a b v hab hv
    obtain ⟨i, j, t, h₀, h₁, ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ :=
      exists_of_mem_openSegment_gridPoint hab hv
    all_goals exact key' h₀ h₁ h.symm
  · intro a b c d hab hcd hne
    refine disjoint_left.2 fun z hz hz' => hne (Sym2.map.injective gridPoint_injective ?_)
    simp only [Sym2.map_mk]
    obtain ⟨i, j, t, h₀, h₁, h⟩ := exists_of_mem_openSegment_gridPoint hab hz
    obtain ⟨i', j', t', h₀', h₁', h'⟩ := exists_of_mem_openSegment_gridPoint hcd hz'
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ <;>
      rcases h' with ⟨hx', hy', h'⟩ | ⟨hx', hy', h'⟩ | ⟨hx', hy', h'⟩ <;> rw [hx] at hx' <;>
        rw [hy] at hy'
    · rw [h, h', key h₀ h₁ h₀' h₁' hx', hy']
    · exact (key' h₀ h₁ hx').elim
    · exact (key' h₀' h₁' hy'.symm).elim
    · exact (key' h₀' h₁' hx'.symm).elim
    · rw [h, h', key h₀ h₁ h₀' h₁' hy', hx']
    · exact (key' (i := i') (i' := i) (t := 1 - t') (by linarith) (by linarith)
        (by linarith)).elim
    · exact (key' h₀ h₁ hy').elim
    · exact (key' (i := i) (i' := i') (t := 1 - t) (by linarith) (by linarith) (by linarith)).elim
    · have hj := key h₀ h₁ h₀' h₁' hy'
      have ht : t = t' := by
        rw [hj] at hy'
        linarith
      have hi : (i : ℝ) = i' := by linarith
      rw [h, h', hj, hi]

/-- **Grid graphs are planar.** -/
theorem isPlanarGraph_gridGraph (m n : ℕ) : IsPlanarGraph (gridGraph m n) :=
  (isPlanarGraph_triangulatedGridGraph m n).of_hom
    (SimpleGraph.Hom.ofLE (gridGraph_le_triangulatedGridGraph m n)) Function.injective_id

end TopComb
