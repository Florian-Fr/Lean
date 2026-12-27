module

public import TopComb.Planar.SimpleDeltaWye

@[expose] public section

/-!
# Reduction of the grid graphs to the complete graph with four vertices

* `TopComb.exists_isSimpleDeltaWyeReducible_gridGraph`: **for `m, n ≥ 3` the grid graph `G(m,n)` can
  be reduced to `K₄`.** The four corners of the grid have degree two. After the series reductions at
  the corners, the graph is 3-connected and can be transformed into `K₄` by simple Delta-Wye
  transformations. This is Lemma 4.6 of G. M. Ziegler, *Lectures on Polytopes*, with the graph `K₄`
  at the end of the reduction.
* `TopComb.isVertexConnected_three_of_truncatedGrid`: the connectivity of the truncated grid, the
  grid without its corners and with four further edges at the corners.
-/

open Set

namespace TopComb

/-- The points `(i, j)`, `i < m`, `j < n`, of the grid, except for the four corners. -/
def IsTruncatedGridPoint (m n i j : ℕ) : Prop :=
  i < m ∧ j < n ∧ ¬ ((i = 0 ∨ i + 1 = m) ∧ (j = 0 ∨ j + 1 = n))

/-- The edges of the truncated grid: `(i, j)` and `(p, q)` are neighbouring points of the grid, the
second one with a larger coordinate, or the two neighbours of a corner, in the order of the first
coordinates. -/
def IsTruncatedGridStep (m n i j p q : ℕ) : Prop :=
  (i + 1 = p ∧ j = q) ∨ (i = p ∧ j + 1 = q) ∨
    (i = 0 ∧ j = 1 ∧ p = 1 ∧ q = 0) ∨ (i = 0 ∧ j + 2 = n ∧ p = 1 ∧ q + 1 = n) ∨
      (i + 2 = m ∧ j = 0 ∧ p + 1 = m ∧ q = 1) ∨ (i + 2 = m ∧ j + 1 = n ∧ p + 1 = m ∧ q + 2 = n)

/-- If one further point in the row and one in the column of a point are omitted, then the point has
a neighbour that belongs to a row or to a column without omitted points. -/
theorem exists_isTruncatedGridStep {m n i j i' j' : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (h : IsTruncatedGridPoint m n i j) (hi : IsTruncatedGridPoint m n i' j)
    (hj : IsTruncatedGridPoint m n i j') (hii : i' ≠ i) (hjj : j' ≠ j) :
    ∃ p q, IsTruncatedGridPoint m n p q ∧ ((p ≠ i ∧ p ≠ i') ∨ (q ≠ j ∧ q ≠ j')) ∧
      (IsTruncatedGridStep m n i j p q ∨ IsTruncatedGridStep m n p q i j) := by
  unfold IsTruncatedGridPoint at *
  unfold IsTruncatedGridStep
  by_cases hi₀ : 0 < i ∧ i + 1 < m
  · -- the row is not a boundary row
    by_cases h₁ : j + 1 < n ∧ j + 1 ≠ j'
    · exact ⟨i, j + 1, by omega, Or.inr (by omega),
        Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    by_cases h₂ : 0 < j ∧ j - 1 ≠ j'
    · exact ⟨i, j - 1, by omega, Or.inr (by omega),
        Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    by_cases hj₀ : j = 0
    · have hj₁ : j' = 1 := by omega
      clear h₁ h₂
      by_cases hi₁ : i = 1
      · exact ⟨0, 1, by omega, Or.inl (by omega),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩
      by_cases hi₂ : i + 2 = m
      · exact ⟨m - 1, 1, by omega, Or.inl (by omega),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl 
            ⟨by omega, by omega, by omega, by omega⟩)))))⟩
      by_cases hi₃ : i + 1 = i'
      · exact ⟨i - 1, j, by omega, Or.inl (by omega),
          Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      · exact ⟨i + 1, j, by omega, Or.inl (by omega),
          Or.inl (Or.inl ⟨by omega, rfl⟩)⟩
    · have hj₁ : j + 1 = n := by omega
      have hj₂ : j' = n - 2 := by omega
      clear h₁ h₂
      by_cases hi₁ : i = 1
      · exact ⟨0, n - 2, by omega, Or.inl (by omega),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))⟩
      by_cases hi₂ : i + 2 = m
      · exact ⟨m - 1, n - 2, by omega, Or.inl (by omega),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr 
            ⟨by omega, by omega, by omega, by omega⟩)))))⟩
      by_cases hi₃ : i + 1 = i'
      · exact ⟨i - 1, j, by omega, Or.inl (by omega),
          Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      · exact ⟨i + 1, j, by omega, Or.inl (by omega),
          Or.inl (Or.inl ⟨by omega, rfl⟩)⟩
  · -- the column is not a boundary column
    have hj₀ : 0 < j ∧ j + 1 < n := by omega
    by_cases h₁ : i + 1 < m ∧ i + 1 ≠ i'
    · exact ⟨i + 1, j, by omega, Or.inl (by omega),
        Or.inl (Or.inl ⟨by omega, rfl⟩)⟩
    by_cases h₂ : 0 < i ∧ i - 1 ≠ i'
    · exact ⟨i - 1, j, by omega, Or.inl (by omega),
        Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    by_cases hi₁ : i = 0
    · have hi₂ : i' = 1 := by omega
      clear h₁ h₂
      by_cases hj₁ : j = 1
      · exact ⟨1, 0, by omega, Or.inr (by omega),
          Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩
      by_cases hj₂ : j + 2 = n
      · exact ⟨1, n - 1, by omega, Or.inr (by omega),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))⟩
      by_cases hj₃ : j + 1 = j'
      · exact ⟨i, j - 1, by omega, Or.inr (by omega),
          Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
      · exact ⟨i, j + 1, by omega, Or.inr (by omega),
          Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
    · have hi₂ : i + 1 = m := by omega
      have hi₃ : i' = m - 2 := by omega
      clear h₁ h₂
      by_cases hj₁ : j = 1
      · exact ⟨m - 2, 0, by omega, Or.inr (by omega),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl 
            ⟨by omega, by omega, by omega, by omega⟩)))))⟩
      by_cases hj₂ : j + 2 = n
      · exact ⟨m - 2, n - 1, by omega, Or.inr (by omega),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr 
            ⟨by omega, by omega, by omega, by omega⟩)))))⟩
      by_cases hj₃ : j + 1 = j'
      · exact ⟨i, j - 1, by omega, Or.inr (by omega),
          Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
      · exact ⟨i, j + 1, by omega, Or.inr (by omega),
          Or.inl (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩

/-- Linear arithmetic for the points and the edges of the truncated grid. -/
local macro "grid_omega" : tactic =>
  `(tactic| ((try simp only [IsTruncatedGridPoint, IsTruncatedGridStep] at *) <;> omega))

/-- **The truncated grid is 3-connected.** Let the vertices of `H` be the points `(i, j)`, `i < m`,
`j < n`, `m, n ≥ 3`, except for the four corners. If `H` contains the edges of the grid and the four
edges between the two neighbours of a corner, then `H` is 3-connected. -/
theorem isVertexConnected_three_of_truncatedGrid {W : Type*} {H : SimpleGraph W} {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (φ : W → ℕ × ℕ) (hφ : Function.Injective φ)
    (hr : ∀ i j, (∃ x, φ x = (i, j)) ↔ IsTruncatedGridPoint m n i j)
    (h : ∀ x y i j p q, φ x = (i, j) → φ y = (p, q) →
      IsTruncatedGridStep m n i j p q → H.Adj x y) : H.IsVertexConnected 3 := by
  refine isVertexConnected_of_forall ?_ fun S X Y hS hX hY hXY hXS hYS hc he => ?_
  · -- there are at least four vertices
    obtain ⟨a, ha⟩ := (hr 0 1).2 (by grid_omega)
    obtain ⟨b, hb⟩ := (hr 1 0).2 (by grid_omega)
    obtain ⟨c, hc⟩ := (hr 1 1).2 (by grid_omega)
    obtain ⟨d, hd⟩ := (hr 1 2).2 (by grid_omega)
    have hinj : Function.Injective ![a, b, c, d] := by
      refine Function.Injective.of_comp (f := φ) ?_
      have : φ ∘ ![a, b, c, d] = ![(0, 1), (1, 0), (1, 1), (1, 2)] := by
        ext i <;> fin_cases i <;> simp [ha, hb, hc, hd]
      rw [this]
      decide
    exact (show (3 : ℕ∞) + 1 = ENat.card (Fin 4) by simp; rfl).le.trans
      (ENat.card_le_card_of_injective hinj)
  -- the points of `S` and of `X`
  let s (i j : ℕ) : Prop := ∃ x ∈ S, φ x = (i, j)
  let c (i j : ℕ) : Prop := ∃ x ∈ X, φ x = (i, j)
  have hsV {i j : ℕ} (hs : s i j) : IsTruncatedGridPoint m n i j :=
    (hr i j).1 (hs.imp fun _ h => h.2)
  have hs3 {i₁ j₁ i₂ j₂ i₃ j₃ : ℕ} (h₁ : s i₁ j₁) (h₂ : s i₂ j₂) (h₃ : s i₃ j₃) :
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = i₃ ∧ j₁ = j₃) ∨ (i₂ = i₃ ∧ j₂ = j₃) := by
    obtain ⟨x, hx, hx'⟩ := h₁
    obtain ⟨y, hy, hy'⟩ := h₂
    obtain ⟨z, hz, hz'⟩ := h₃
    by_contra! hcon
    have h3 : ({x, y, z} : Set W).encard = 3 := by
      refine encard_eq_three.2 ⟨x, y, z, ?_, ?_, ?_, rfl⟩ <;> rintro rfl
      · rw [hx', Prod.mk.injEq] at hy'
        exact hcon.1 hy'.1 hy'.2
      · rw [hx', Prod.mk.injEq] at hz'
        exact hcon.2.1 hz'.1 hz'.2
      · rw [hy', Prod.mk.injEq] at hz'
        exact hcon.2.2 hz'.1 hz'.2
    have hsub : ({x, y, z} : Set W) ⊆ S := by
      rintro _ (rfl | rfl | rfl) <;> assumption
    exact absurd ((encard_le_encard hsub).trans_lt hS) (by rw [h3]; exact lt_irrefl _)
  -- adjacent points outside of `S` belong to the same part
  have hside {x y : W} (hxy : H.Adj x y) (hx : x ∉ S) (hy : y ∉ S) : x ∈ X ↔ y ∈ X :=
    ⟨fun hxX => (hc y).resolve_right fun h => h.elim (he x hxX y · hxy) hy,
      fun hyX => (hc x).resolve_right fun h => h.elim (he y hyX x · hxy.symm) hx⟩
  have hstep {i j p q : ℕ} (hV : IsTruncatedGridPoint m n i j)
      (hV' : IsTruncatedGridPoint m n p q) (hs : ¬ s i j) (hs' : ¬ s p q)
      (hadj : IsTruncatedGridStep m n i j p q) : c i j ↔ c p q := by
    obtain ⟨x, hx⟩ := (hr i j).2 hV
    obtain ⟨y, hy⟩ := (hr p q).2 hV'
    have hcx : c i j ↔ x ∈ X :=
      ⟨fun ⟨z, hz, hz'⟩ => hφ (hz'.trans hx.symm) ▸ hz, fun h => ⟨x, h, hx⟩⟩
    have hcy : c p q ↔ y ∈ X :=
      ⟨fun ⟨z, hz, hz'⟩ => hφ (hz'.trans hy.symm) ▸ hz, fun h => ⟨y, h, hy⟩⟩
    rw [hcx, hcy]
    exact hside (h x y i j p q hx hy hadj) (fun h => hs ⟨x, h, hx⟩) fun h => hs' ⟨y, h, hy⟩
  -- rows and columns without points of `S`
  have hrow {i : ℕ} (hi : i < m) (hR : ∀ j, ¬ s i j) (j : ℕ) (hV : IsTruncatedGridPoint m n i j) :
      c i j ↔ c i 1 := by
    induction j with
    | zero => exact hstep hV (by grid_omega) (hR _) (hR _) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rfl
      · have hV' : IsTruncatedGridPoint m n i j := by grid_omega
        exact (hstep hV' hV (hR _) (hR _) (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm.trans (ih hV')
  have hcol {j : ℕ} (hj : j < n) (hR : ∀ i, ¬ s i j) (i : ℕ) (hV : IsTruncatedGridPoint m n i j) :
      c i j ↔ c 1 j := by
    induction i with
    | zero => exact hstep hV (by grid_omega) (hR _) (hR _) (Or.inl ⟨rfl, rfl⟩)
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · have hV' : IsTruncatedGridPoint m n i j := by grid_omega
        exact (hstep hV' hV (hR _) (hR _) (Or.inl ⟨rfl, rfl⟩)).symm.trans (ih hV')
  have hcross {i j : ℕ} (hi : i < m) (hj : j < n) (hR : ∀ j, ¬ s i j) (hC : ∀ i, ¬ s i j) :
      c i 1 ↔ c 1 j := by
    by_cases hV : IsTruncatedGridPoint m n i j
    · exact (hrow hi hR j hV).symm.trans (hcol hj hC i hV)
    · -- the row and the column meet in a corner
      have hcor : (i = 0 ∨ i + 1 = m) ∧ (j = 0 ∨ j + 1 = n) := by
        by_contra hcon
        exact hV ⟨hi, hj, hcon⟩
      obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q, IsTruncatedGridPoint m n p j ∧
          IsTruncatedGridPoint m n i q ∧ (c i q ↔ c p j) := by
        rcases hcor with ⟨rfl | hi', rfl | hj'⟩
        · refine ⟨1, 1, by grid_omega, by grid_omega,
            hstep (by grid_omega) (by grid_omega) (hR _) (hC _)
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
        · refine ⟨1, n - 2, by grid_omega, by grid_omega,
            hstep (by grid_omega) (by grid_omega) (hR _) (hC _)
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl, hj'⟩))))⟩
        · refine ⟨m - 2, 1, by grid_omega, by grid_omega,
            (hstep (by grid_omega) (by grid_omega) (hC _) (hR _)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hi', rfl⟩)))))).symm⟩
        · refine ⟨m - 2, n - 2, by grid_omega, by grid_omega,
            (hstep (by grid_omega) (by grid_omega) (hC _) (hR _) (by grid_omega)).symm⟩
      exact (hrow hi hR q hq).symm.trans (hpq.trans (hcol hj hC p hp))
  obtain ⟨i₀, hi₀, hR₀⟩ : ∃ i < m, ∀ j, ¬ s i j := by
    by_contra! hcon
    obtain ⟨j₀, h₀⟩ := hcon 0 (by grid_omega)
    obtain ⟨j₁, h₁⟩ := hcon 1 (by grid_omega)
    obtain ⟨j₂, h₂⟩ := hcon 2 (by grid_omega)
    have := hs3 h₀ h₁ h₂
    omega
  obtain ⟨j₀, hj₀, hC₀⟩ : ∃ j < n, ∀ i, ¬ s i j := by
    by_contra! hcon
    obtain ⟨i₀, h₀⟩ := hcon 0 (by grid_omega)
    obtain ⟨i₁, h₁⟩ := hcon 1 (by grid_omega)
    obtain ⟨i₂, h₂⟩ := hcon 2 (by grid_omega)
    have := hs3 h₀ h₁ h₂
    omega
  have hR' {i j : ℕ} (hV : IsTruncatedGridPoint m n i j) (hR : ∀ j, ¬ s i j) : c i j ↔ c i₀ 1 :=
    (hrow hV.1 hR j hV).trans ((hcross hV.1 hj₀ hR hC₀).trans (hcross hi₀ hj₀ hR₀ hC₀).symm)
  have hC' {i j : ℕ} (hV : IsTruncatedGridPoint m n i j) (hC : ∀ i, ¬ s i j) : c i j ↔ c i₀ 1 :=
    (hcol hV.2.1 hC i hV).trans (hcross hi₀ hV.2.1 hR₀ hC).symm
  -- all points outside of `S` belong to the same part
  have hall {i j : ℕ} (hV : IsTruncatedGridPoint m n i j) (hs : ¬ s i j) : c i j ↔ c i₀ 1 := by
    by_cases hR : ∀ j, ¬ s i j
    · exact hR' hV hR
    by_cases hC : ∀ i, ¬ s i j
    · exact hC' hV hC
    push Not at hR hC
    obtain ⟨j', hj'⟩ := hR
    obtain ⟨i', hi'⟩ := hC
    have hjj : j' ≠ j := fun e => hs (e ▸ hj')
    have hii : i' ≠ i := fun e => hs (e ▸ hi')
    have hVj := hsV hj'
    have hVi := hsV hi'
    -- a neighbour in another row or another column
    have hN {p q : ℕ} (hV' : IsTruncatedGridPoint m n p q)
        (hpq : (p ≠ i ∧ p ≠ i') ∨ (q ≠ j ∧ q ≠ j')) : ¬ s p q ∧ (c p q ↔ c i₀ 1) := by
      rcases hpq with hp | hq
      · have hp' : ∀ q, ¬ s p q := fun q hq => by
          have := hs3 hj' hi' hq
          omega
        exact ⟨hp' q, hR' hV' hp'⟩
      · have hq' : ∀ p, ¬ s p q := fun p hp => by
          have := hs3 hj' hi' hp
          omega
        exact ⟨hq' p, hC' hV' hq'⟩
    obtain ⟨p, q, hV', hpq, hadj⟩ := exists_isTruncatedGridStep hm hn hV hVi hVj hii hjj
    obtain ⟨hs', hc'⟩ := hN hV' hpq
    exact hadj.elim (fun hadj => (hstep hV hV' hs hs' hadj).trans hc')
      fun hadj => (hstep hV' hV hs' hs hadj).symm.trans hc'
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  have hx' := hall ((hr _ _).1 ⟨x, rfl⟩)
    fun ⟨z, hz, hzx⟩ => disjoint_left.1 hXS hx (hφ hzx ▸ hz)
  have hy' := hall ((hr _ _).1 ⟨y, rfl⟩)
    fun ⟨z, hz, hzy⟩ => disjoint_left.1 hYS hy (hφ hzy ▸ hz)
  obtain ⟨z, hz, hzy⟩ := hy'.2 (hx'.1 ⟨x, hx, rfl⟩)
  exact disjoint_left.1 hXY hz (hφ hzy ▸ hy)

/-- A vertex `x` that is not adjacent to the eliminated vertex keeps its degree. -/
theorem encard_neighborSet_eliminateVertex {V : Type*} {G : SimpleGraph V} {v : V}
    {x : {x // x ≠ v}} (h : ¬ G.Adj v x) :
    ((eliminateVertex G v).neighborSet x).encard = (G.neighborSet x).encard := by
  rw [← Subtype.val_injective.encard_image]
  congr 1
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy.2.resolve_right fun h' => h h'.1
  · intro hy
    exact ⟨⟨y, fun e => h (e ▸ hy).symm⟩, ⟨SimpleGraph.Adj.ne hy, Or.inl hy⟩, rfl⟩

/-- The corners of a grid graph `G(m,n)`, `m, n ≥ 2`, have degree two. -/
theorem encard_neighborSet_gridGraph_corner {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {x : Fin m × Fin n}
    (h₁ : x.1.1 = 0 ∨ x.1.1 + 1 = m) (h₂ : x.2.1 = 0 ∨ x.2.1 + 1 = n) :
    ((gridGraph m n).neighborSet x).encard = 2 := by
  obtain ⟨i, hi, hi'⟩ : ∃ i, i < m ∧ ∀ k < m, (x.1.1 + 1 = k ∨ k + 1 = x.1.1) ↔ k = i := by
    rcases h₁ with h | h
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨m - 2, by omega, by omega⟩
  obtain ⟨j, hj, hj'⟩ : ∃ j, j < n ∧ ∀ k < n, (x.2.1 + 1 = k ∨ k + 1 = x.2.1) ↔ k = j := by
    rcases h₂ with h | h
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨n - 2, by omega, by omega⟩
  refine encard_eq_two.2 ⟨(⟨i, hi⟩, x.2), (x.1, ⟨j, hj⟩), fun h => ?_, ?_⟩
  · have := (hi' i hi).2 rfl
    have := congrArg (fun y => y.1.1) h
    simp only at this
    omega
  · ext y
    rw [SimpleGraph.mem_neighborSet, gridGraph_adj, hi' _ y.1.2, hj' _ y.2.2]
    simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Fin.ext_iff]
    omega

/-- **Reduction of grid graphs to `K₄`.** Let `m, n ≥ 3`. The four corners of the grid graph
`G(m,n)` have degree two. The graph obtained by the series reductions at the four corners is
3-connected and can be reduced to `K₄` by simple Delta-Wye transformations. G. M. Ziegler,
*Lectures on Polytopes*, Lemma 4.6. -/
theorem exists_isSimpleDeltaWyeReducible_gridGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ (v₁ : Fin m × Fin n) (v₂ : {x // x ≠ v₁}) (v₃ : {x // x ≠ v₂}) (v₄ : {x // x ≠ v₃}),
      ((gridGraph m n).neighborSet v₁).encard = 2 ∧
      ((eliminateVertex (gridGraph m n) v₁).neighborSet v₂).encard = 2 ∧
      ((eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂).neighborSet v₃).encard = 2 ∧
      ((eliminateVertex (eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂)
        v₃).neighborSet v₄).encard = 2 ∧
      IsSimpleDeltaWyeReducible (eliminateVertex (eliminateVertex (eliminateVertex
        (eliminateVertex (gridGraph m n) v₁) v₂) v₃) v₄) := by
  have hne {i j p q : ℕ} (hi : i < m) (hj : j < n) (hp : p < m) (hq : q < n)
      (h : i ≠ p ∨ j ≠ q) : ((⟨i, hi⟩, ⟨j, hj⟩) : Fin m × Fin n) ≠ (⟨p, hp⟩, ⟨q, hq⟩) := by
    simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq]
    lia
  have h0m : 0 < m := by lia
  have h0n : 0 < n := by lia
  have h1m : m - 1 < m := by lia
  have h1n : n - 1 < n := by lia
  let v₁ : Fin m × Fin n := (⟨0, h0m⟩, ⟨0, h0n⟩)
  let v₂ : {x // x ≠ v₁} := ⟨(⟨0, h0m⟩, ⟨n - 1, h1n⟩), hne _ _ _ _ (by lia)⟩
  let v₃ : {x // x ≠ v₂} := ⟨⟨(⟨m - 1, h1m⟩, ⟨0, h0n⟩), hne _ _ _ _ (by lia)⟩,
    fun h => hne _ _ _ _ (by lia) (congrArg Subtype.val h)⟩
  let v₄ : {x // x ≠ v₃} := ⟨⟨⟨(⟨m - 1, h1m⟩, ⟨n - 1, h1n⟩), hne _ _ _ _ (by lia)⟩,
    fun h => hne _ _ _ _ (by lia) (congrArg Subtype.val h)⟩,
    fun h => hne _ _ _ _ (by lia) (congrArg (fun x => x.1.1) h)⟩
  -- the edges of the grid remain, and no two corners are adjacent
  have hup {V : Type} {G : SimpleGraph V} {v : V} {x y : {x // x ≠ v}} (h : G.Adj x y) :
      (eliminateVertex G v).Adj x y := induce_le_eliminateVertex v h
  have hnot {V : Type} {G : SimpleGraph V} {v : V} {x y : {x // x ≠ v}} (h : ¬ G.Adj x y)
      (h' : ¬ G.Adj v x) : ¬ (eliminateVertex G v).Adj x y :=
    fun h₁ => h₁.2.elim h fun h₂ => h' h₂.1
  have h₁₂ : ¬ (gridGraph m n).Adj v₁ v₂ := by simp [gridGraph_adj, v₁, v₂]; omega
  have h₁₃ : ¬ (gridGraph m n).Adj v₁ v₃.1 := by simp [gridGraph_adj, v₁, v₃]; omega
  have h₁₄ : ¬ (gridGraph m n).Adj v₁ v₄.1.1 := by simp [gridGraph_adj, v₁, v₄]; omega
  have h₂₃ : ¬ (gridGraph m n).Adj v₂ v₃.1 := by simp [gridGraph_adj, v₂, v₃]; omega
  have h₂₄ : ¬ (gridGraph m n).Adj v₂ v₄.1.1 := by simp [gridGraph_adj, v₂, v₄]; omega
  have h₃₄ : ¬ (gridGraph m n).Adj v₃.1 v₄.1.1 := by simp [gridGraph_adj, v₃, v₄]; omega
  have hd₁ : ((gridGraph m n).neighborSet v₁).encard = 2 :=
    encard_neighborSet_gridGraph_corner (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
  have hd₂ : ((eliminateVertex (gridGraph m n) v₁).neighborSet v₂).encard = 2 :=
    (encard_neighborSet_eliminateVertex h₁₂).trans (encard_neighborSet_gridGraph_corner (by omega)
      (by omega) (Or.inl rfl) (Or.inr (Nat.sub_add_cancel h0n)))
  have hd₃ : ((eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂).neighborSet v₃).encard =
      2 :=
    (encard_neighborSet_eliminateVertex (hnot h₂₃ h₁₂)).trans
      ((encard_neighborSet_eliminateVertex h₁₃).trans (encard_neighborSet_gridGraph_corner
        (by omega) (by omega) (Or.inr (Nat.sub_add_cancel h0m)) (Or.inl rfl)))
  have hd₄ : ((eliminateVertex (eliminateVertex (eliminateVertex (gridGraph m n) v₁) v₂)
      v₃).neighborSet v₄).encard = 2 :=
    (encard_neighborSet_eliminateVertex (hnot (hnot h₃₄ h₁₃) (hnot h₂₃ h₁₂))).trans
      ((encard_neighborSet_eliminateVertex (hnot h₂₄ h₁₂)).trans
        ((encard_neighborSet_eliminateVertex h₁₄).trans (encard_neighborSet_gridGraph_corner
          (by omega) (by omega) (Or.inr (Nat.sub_add_cancel h0m))
            (Or.inr (Nat.sub_add_cancel h0n)))))
  refine ⟨v₁, v₂, v₃, v₄, hd₁, hd₂, hd₃, hd₄, IsPlanarMinor.isSimpleDeltaWyeReducible ?_ ?_⟩
  · exact (isPlanarGraph_gridGraph m n).isPlanarMinor ((isMinorOf_eliminateVertex hd₄.le).trans
      ((isMinorOf_eliminateVertex hd₃.le).trans ((isMinorOf_eliminateVertex hd₂.le).trans
        (isMinorOf_eliminateVertex hd₁.le))))
  refine isVertexConnected_three_of_truncatedGrid hm hn
    (fun x => (x.1.1.1.1.1.1, x.1.1.1.1.2.1)) (fun x y hxy => ?_) (fun i j => ⟨?_, fun h => ?_⟩) ?_
  · rw [Prod.mk.injEq] at hxy
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (Fin.ext hxy.1)
      (Fin.ext hxy.2)))))
  · rintro ⟨x, hx⟩
    rw [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨x.1.1.1.1.1.2, x.1.1.1.1.2.2, fun h => ?_⟩
    have e₁ : x.1.1.1.1 ≠ (⟨0, h0m⟩, ⟨0, h0n⟩) := x.1.1.1.2
    have e₂ : x.1.1.1.1 ≠ (⟨0, h0m⟩, ⟨n - 1, h1n⟩) := fun h => x.1.1.2 (Subtype.ext h)
    have e₃ : x.1.1.1.1 ≠ (⟨m - 1, h1m⟩, ⟨0, h0n⟩) :=
      fun h => x.1.2 (Subtype.ext (Subtype.ext h))
    have e₄ : x.1.1.1.1 ≠ (⟨m - 1, h1m⟩, ⟨n - 1, h1n⟩) :=
      fun h => x.2 (Subtype.ext (Subtype.ext (Subtype.ext h)))
    simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at e₁ e₂ e₃ e₄
    omega
  · have hv {p q : ℕ} (hp : p < m) (hq : q < n) (hpq : (p = 0 ∨ p + 1 = m) ∧ (q = 0 ∨ q + 1 = n)) :
        ((⟨i, h.1⟩, ⟨j, h.2.1⟩) : Fin m × Fin n) ≠ (⟨p, hp⟩, ⟨q, hq⟩) :=
      hne _ _ _ _ (by grid_omega)
    exact ⟨⟨⟨⟨⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩), hv _ _ (by omega)⟩,
      fun h => hv _ _ (by omega) (congrArg Subtype.val h)⟩,
      fun h => hv _ _ (by omega) (congrArg (fun x => x.1.1) h)⟩,
      fun h => hv _ _ (by omega) (congrArg (fun x => x.1.1.1) h)⟩, rfl⟩
  · intro x y i j p q hx hy h
    rw [Prod.mk.injEq] at hx hy
    have hxy : x.1.1.1.1 ≠ y.1.1.1.1 := by
      rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      grid_omega
    -- the coordinates of the corners
    have c₁ : v₁.1.1 = 0 ∧ v₁.2.1 = 0 := ⟨rfl, rfl⟩
    have c₂ : v₂.1.1.1 = 0 ∧ v₂.1.2.1 = n - 1 := ⟨rfl, rfl⟩
    have c₃ : v₃.1.1.1.1 = m - 1 ∧ v₃.1.1.2.1 = 0 := ⟨rfl, rfl⟩
    have c₄ : v₄.1.1.1.1.1 = m - 1 ∧ v₄.1.1.1.2.1 = n - 1 := ⟨rfl, rfl⟩
    rcases h with h | h | h | h | h | h
    · refine hup (hup (hup (hup (gridGraph_adj.2 ?_))))
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
    · refine hup (hup (hup (hup (gridGraph_adj.2 ?_))))
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
    · refine hup (hup (hup ⟨hxy, Or.inr ⟨gridGraph_adj.2 ?_, gridGraph_adj.2 ?_⟩⟩)) <;>
        rw [Fin.ext_iff, Fin.ext_iff] <;> omega
    · refine hup (hup ⟨fun e => hxy (congrArg Subtype.val e), Or.inr ⟨hup (gridGraph_adj.2 ?_),
        hup (gridGraph_adj.2 ?_)⟩⟩) <;> rw [Fin.ext_iff, Fin.ext_iff] <;> omega
    · refine hup ⟨fun e => hxy (congrArg (fun x => x.1.1) e), Or.inr
        ⟨hup (hup (gridGraph_adj.2 ?_)), hup (hup (gridGraph_adj.2 ?_))⟩⟩ <;>
        rw [Fin.ext_iff, Fin.ext_iff] <;> omega
    · refine ⟨fun e => hxy (congrArg (fun x => x.1.1.1) e), Or.inr
        ⟨hup (hup (hup (gridGraph_adj.2 ?_))), hup (hup (hup (gridGraph_adj.2 ?_)))⟩⟩ <;>
        rw [Fin.ext_iff, Fin.ext_iff] <;> omega

end TopComb
