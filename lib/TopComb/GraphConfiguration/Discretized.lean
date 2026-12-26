module

public import Mathlib.Data.Set.Card
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.GraphConfiguration.Contraction

/-!
# The discretized configuration space of a graph

Let the edge `e` of a graph be divided into `l e` equal parts. The *discretized configuration space*
consists of the configurations of `n` points such that the closed cells of the subdivision that
contain the points in their interior are pairwise disjoint. It is the union of the products
`c₁ × ⋯ × cₙ` of pairwise disjoint closed cells, a subcomplex of the cube complex `|Γ|ⁿ`.

## Main definitions

* `TopComb.Multigraph.closedCell l x`: the smallest closed cell of the subdivision that contains
  `x`.
* `TopComb.Multigraph.discretized Γ l n`: the discretized configuration space, as a subset of
  `|Γ|ⁿ`.
* `TopComb.Multigraph.sparse Γ l n`: the configurations with less than `l e` points on every open
  edge `e`.

## Main results

* `TopComb.Multigraph.disjoint_closedCell_iff`: two closed cells are disjoint if no vertex is close
  to both points, and if there is a vertex of the subdivision between points on the same edge.
* `TopComb.Multigraph.discretized_subset_sparse`: a configuration in the discretized configuration
  space has less than `l e` points on the open edge `e`.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-- **The closed cell** of the subdivision of the edges `e` into `l e` equal parts that contains the
given point in its interior: a vertex of the subdivision, or a closed part of an edge. -/
def closedCell (l : E → ℕ) : Γ.Realization → Set Γ.Realization
  | vertex v => {vertex v}
  | edge e t => Γ.char e '' Icc ((⌊l e * (t : ℝ)⌋ : ℝ) / l e) ((⌈l e * (t : ℝ)⌉ : ℝ) / l e)

@[simp] theorem closedCell_vertex (l : E → ℕ) (v : V) :
    closedCell l (vertex v : Γ.Realization) = {vertex v} := rfl

theorem closedCell_char (l : E → ℕ) (e : E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    closedCell l (Γ.char e t) =
      Γ.char e '' Icc ((⌊l e * t⌋ : ℝ) / l e) ((⌈l e * t⌉ : ℝ) / l e) := by
  rw [char_of_mem ht]
  rfl

theorem mem_closedCell {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) (x : Γ.Realization) :
    x ∈ closedCell l x := by
  rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · rfl
  · have h : (0 : ℝ) < l e := by exact_mod_cast hl e
    rw [closedCell_char l e ht]
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · rw [div_le_iff₀ h, mul_comm]
      exact Int.floor_le _
    · rw [le_div_iff₀ h, mul_comm]
      exact Int.le_ceil _

/-- The cell of a point contains the vertex `v` if the point has distance less than `1` to `v`. -/
theorem vertex_mem_closedCell_iff {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {v : V} {x : Γ.Realization} :
    vertex v ∈ closedCell l x ↔ vertexDist l v x < 1 := by
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
  · rw [closedCell_vertex, mem_singleton_iff, vertex_injective.eq_iff]
    by_cases h : u = v
    · simp [h]
    · simp [vertexDist_vertex_of_ne l h, Ne.symm h]
  have h : (0 : ℝ) < l e := by exact_mod_cast hl e
  rw [closedCell_char l e ht, vertexDist_lt_iff (char_mem_openEdge ht) le_rfl, coord_char ht,
    Bool.exists_bool]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, h3⟩
    rw [div_le_iff₀ h] at h1
    rw [le_div_iff₀ h] at h2
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · exact absurd h3 (char_ne_vertex hr v)
    rcases le_or_gt r 0 with h0 | h0
    · refine Or.inl ⟨vertex_injective ((char_of_nonpos h0).symm.trans h3), ?_⟩
      have h4 : (⌊l e * t⌋ : ℝ) ≤ 0 := h1.trans (by nlinarith)
      have h5 : ⌊l e * t⌋ ≤ 0 := by exact_mod_cast h4
      have := Int.floor_lt.1 (Int.lt_add_one_iff.2 h5)
      simpa [endDist] using this
    · have h1' : 1 ≤ r := not_lt.1 fun h' => hr ⟨h0, h'⟩
      refine Or.inr ⟨vertex_injective ((char_of_one_le h1').symm.trans h3), ?_⟩
      have h4 : (l e : ℝ) ≤ ⌈l e * t⌉ := le_trans (by nlinarith) h2
      have h5 : ((l e : ℤ) - 1 : ℤ) < ⌈l e * t⌉ := by
        have : (l e : ℤ) ≤ ⌈l e * t⌉ := by exact_mod_cast h4
        linarith
      have h6 := Int.lt_ceil.1 h5
      push_cast at h6
      simp only [endDist]
      linarith
  · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
    · refine ⟨0, ⟨?_, ?_⟩, char_zero e⟩
      · have h2 : ⌊l e * t⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨(mul_pos h ht.1).le, h1⟩
        simp [h2]
      · exact div_nonneg (by exact_mod_cast Int.ceil_nonneg (mul_pos h ht.1).le) h.le
    · refine ⟨1, ⟨?_, ?_⟩, char_one e⟩
      · rw [div_le_one₀ h]
        exact (Int.floor_le _).trans (by nlinarith [ht.2])
      · rw [one_le_div₀ h]
        have h2 : ((l e : ℤ) - 1 : ℤ) < ⌈l e * t⌉ := by
          refine Int.lt_ceil.2 ?_
          push_cast
          simp only [endDist] at h1
          linarith
        have h3 : (l e : ℤ) ≤ ⌈l e * t⌉ := by linarith
        exact_mod_cast h3

/-- The points of the cell of `x` that are not vertices. -/
theorem char_mem_closedCell_iff {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {e : E} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {x : Γ.Realization} :
    Γ.char e r ∈ closedCell l x ↔ x ∈ Γ.openEdge e ∧ (⌊l e * coord e x⌋ : ℝ) ≤ l e * r ∧
      l e * r ≤ (⌈l e * coord e x⌉ : ℝ) := by
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e', t, ht, rfl⟩
  · rw [closedCell_vertex, mem_singleton_iff]
    exact ⟨fun h => absurd h (char_ne_vertex hr u),
      fun h => absurd h.1 (vertex_notMem_openEdge u e)⟩
  · have h : (0 : ℝ) < l e' := by exact_mod_cast hl e'
    rw [closedCell_char l e' ht]
    constructor
    · rintro ⟨r', ⟨h1, h2⟩, h3⟩
      have hr' : r' ∈ Ioo (0 : ℝ) 1 := by
        by_contra h4
        rw [char_of_notMem h4] at h3
        exact char_ne_vertex hr _ h3.symm
      obtain ⟨rfl, rfl⟩ := (char_eq_char_iff hr' hr).1 h3
      rw [div_le_iff₀ h] at h1
      rw [le_div_iff₀ h] at h2
      rw [coord_char ht, mul_comm _ r']
      exact ⟨char_mem_openEdge ht, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      obtain rfl := openEdge_disjoint h0 (char_mem_openEdge ht)
      rw [coord_char ht] at h1 h2
      refine ⟨r, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ h, mul_comm r]
        exact h1
      · rw [le_div_iff₀ h, mul_comm r]
        exact h2

/-- **Disjoint cells.** The closed cells of two points are disjoint if and only if no vertex has
distance less than `1` to both, and, for points on the same edge, there is a vertex of the
subdivision between the two cells. -/
theorem disjoint_closedCell_iff {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {x y : Γ.Realization} :
    Disjoint (closedCell l x) (closedCell l y) ↔
      (∀ v, ¬(vertexDist l v x < 1 ∧ vertexDist l v y < 1)) ∧
      ∀ e, x ∈ Γ.openEdge e → y ∈ Γ.openEdge e → ⌈l e * coord e x⌉ < ⌊l e * coord e y⌋ ∨
        ⌈l e * coord e y⌉ < ⌊l e * coord e x⌋ := by
  constructor
  · refine fun h => ⟨fun v hv => disjoint_left.1 h ((vertex_mem_closedCell_iff hl).2 hv.1)
      ((vertex_mem_closedCell_iff hl).2 hv.2), fun e hx hy => ?_⟩
    by_contra! h'
    have hl0 : (0 : ℝ) < l e := by exact_mod_cast hl e
    let a := l e * coord e x
    let b := l e * coord e y
    have h1 : ((max ⌊a⌋ ⌊b⌋ : ℤ) : ℝ) / l e ∈
        Icc ((⌊a⌋ : ℝ) / l e) ((⌈a⌉ : ℝ) / l e) := by
      refine ⟨?_, ?_⟩ <;> gcongr
      · exact le_max_left _ _
      · exact max_le (Int.floor_le_ceil _) h'.1
    have h2 : ((max ⌊a⌋ ⌊b⌋ : ℤ) : ℝ) / l e ∈
        Icc ((⌊b⌋ : ℝ) / l e) ((⌈b⌉ : ℝ) / l e) := by
      refine ⟨?_, ?_⟩ <;> gcongr
      · exact le_max_right _ _
      · exact max_le h'.2 (Int.floor_le_ceil _)
    have h3 : Γ.char e (((max ⌊a⌋ ⌊b⌋ : ℤ) : ℝ) / l e) ∈ closedCell l x := by
      rw [← char_coord hx, closedCell_char l e (coord_mem hx)]
      exact mem_image_of_mem _ h1
    have h4 : Γ.char e (((max ⌊a⌋ ⌊b⌋ : ℤ) : ℝ) / l e) ∈ closedCell l y := by
      rw [← char_coord hy, closedCell_char l e (coord_mem hy)]
      exact mem_image_of_mem _ h2
    exact disjoint_left.1 h h3 h4
  · rintro ⟨h1, h2⟩
    refine disjoint_left.2 fun z hzx hzy => ?_
    rcases eq_vertex_or_eq_char z with ⟨u, rfl⟩ | ⟨e, r, hr, rfl⟩
    · exact h1 u ⟨(vertex_mem_closedCell_iff hl).1 hzx, (vertex_mem_closedCell_iff hl).1 hzy⟩
    · obtain ⟨hx, h3, h4⟩ := (char_mem_closedCell_iff hl hr).1 hzx
      obtain ⟨hy, h5, h6⟩ := (char_mem_closedCell_iff hl hr).1 hzy
      rcases h2 e hx hy with h | h
      · exact (h5.trans h4).not_gt (by exact_mod_cast h)
      · exact (h3.trans h6).not_gt (by exact_mod_cast h)

variable (Γ) in
/-- **The discretized configuration space** of a graph with the edges `e` divided into `l e` equal
parts: the configurations of `n` points with pairwise disjoint closed cells. -/
def discretized (l : E → ℕ) (n : ℕ) : Set (Fin n → Γ.Realization) :=
  {x | ∀ i j, i ≠ j → Disjoint (closedCell l (x i)) (closedCell l (x j))}

variable (Γ) in
/-- The configurations of `n` different points with less than `l e` points on every open edge
`e`. -/
def sparse (l : E → ℕ) (n : ℕ) : Set (Fin n → Γ.Realization) :=
  {x | Function.Injective x ∧ ∀ e, {i | x i ∈ Γ.openEdge e}.ncard < l e}

theorem injective_of_mem_discretized {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {n : ℕ}
    {x : Fin n → Γ.Realization} (hx : x ∈ Γ.discretized l n) : Function.Injective x := by
  intro i j h
  by_contra hij
  exact disjoint_left.1 (hx i j hij) (mem_closedCell hl _) (h ▸ mem_closedCell hl _)

/-- **The number of points to the right.** If the point `i` lies on the edge `e`, then the number of
points with a larger parameter on `e` is at most the number of vertices of the subdivision in the
open edge `e` that lie behind the cell of the point `i`. -/
theorem ncard_right_add_le {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {n : ℕ} {x : Fin n → Γ.Realization}
    (hx : x ∈ Γ.discretized l n) {e : E} {i : Fin n} (hi : x i ∈ Γ.openEdge e) :
    ({j | x j ∈ Γ.openEdge e ∧ coord e (x i) < coord e (x j)}.ncard : ℤ) + ⌈l e * coord e (x i)⌉ <
      l e ∨ {j | x j ∈ Γ.openEdge e ∧ coord e (x i) < coord e (x j)} = ∅ := by
  have hl0 : (0 : ℝ) < l e := by exact_mod_cast hl e
  set S := {j | x j ∈ Γ.openEdge e ∧ coord e (x i) < coord e (x j)} with hS
  have hlt : ∀ j k, x j ∈ Γ.openEdge e → x k ∈ Γ.openEdge e → coord e (x j) < coord e (x k) →
      ⌈l e * coord e (x j)⌉ < ⌊l e * coord e (x k)⌋ := by
    intro j k hj hk hjk
    have hne : j ≠ k := by
      rintro rfl
      exact lt_irrefl _ hjk
    refine (((disjoint_closedCell_iff hl).1 (hx j k hne)).2 e hj hk).resolve_right fun h => ?_
    have h1 : l e * coord e (x j) < l e * coord e (x k) := mul_lt_mul_of_pos_left hjk hl0
    have h2 := Int.floor_le_floor h1.le
    have h3 := Int.floor_le_ceil (l e * coord e (x k))
    omega
  rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
  · exact Or.inr h
  left
  have hmaps : ∀ j ∈ S, ⌊l e * coord e (x j)⌋ ∈
      (Finset.Ioo ⌈l e * coord e (x i)⌉ (l e : ℤ) : Set ℤ) := by
    intro j hj
    rw [Finset.coe_Ioo]
    refine ⟨hlt i j hi hj.1 hj.2, Int.floor_lt.2 ?_⟩
    have := (coord_mem hj.1).2
    push_cast
    nlinarith
  have hinj : InjOn (fun j => ⌊l e * coord e (x j)⌋) S := by
    intro j hj k hk h
    by_contra hne
    have hne' : coord e (x j) ≠ coord e (x k) := fun h' =>
      hne (injective_of_mem_discretized hl hx (by
        rw [← char_coord hj.1, ← char_coord hk.1, h']))
    rcases hne'.lt_or_gt with h' | h'
    · exact ((Int.floor_le_ceil _).trans_lt (hlt j k hj.1 hk.1 h')).ne h
    · exact ((Int.floor_le_ceil _).trans_lt (hlt k j hk.1 hj.1 h')).ne h.symm
  have h1 := ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
  rw [ncard_coe_finset, Int.card_Ioo] at h1
  have h2 := (hlt i j hi hj.1 hj.2)
  have h3 := (hmaps j hj)
  rw [Finset.coe_Ioo] at h3
  have h4 := h3.2
  omega

/-- A configuration in the discretized configuration space has less than `l e` points on the open
edge `e`. -/
theorem discretized_subset_sparse {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (n : ℕ) :
    Γ.discretized l n ⊆ Γ.sparse l n := by
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  intro x hx
  refine ⟨injective_of_mem_discretized hl1 hx, fun e => ?_⟩
  rcases {i | x i ∈ Γ.openEdge e}.eq_empty_or_nonempty with h | h
  · rw [h, ncard_empty]
    exact zero_lt_two.trans_le (hl e)
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun i => coord e (x i)) (toFinite _) h
  have hS : {j | x j ∈ Γ.openEdge e} =
      insert i {j | x j ∈ Γ.openEdge e ∧ coord e (x i) < coord e (x j)} := by
    ext j
    constructor
    · intro hj
      rcases (hmin j hj).eq_or_lt with h' | h'
      · refine Or.inl (injective_of_mem_discretized hl1 hx ?_)
        rw [← char_coord hj, ← char_coord hi, h']
      · exact Or.inr ⟨hj, h'⟩
    · rintro (rfl | hj)
      exacts [hi, hj.1]
  rw [hS]
  refine (ncard_insert_le _ _).trans_lt ?_
  rcases ncard_right_add_le hl1 hx hi with h' | h'
  · have : 0 < ⌈l e * coord e (x i)⌉ := Int.ceil_pos.2
      (mul_pos (by exact_mod_cast hl1 e) (coord_mem hi).1)
    omega
  · rw [h', ncard_empty]
    exact hl e

/-- If every edge has more than `n` parts, then every configuration of `n` points is sparse. -/
theorem sparse_eq_of_lt {l : E → ℕ} {n : ℕ} (hl : ∀ e, n < l e) :
    Γ.sparse l n = {x | Function.Injective x} := by
  ext x
  refine ⟨And.left, fun h => ⟨h, fun e => lt_of_le_of_lt ?_ (hl e)⟩⟩
  exact (ncard_le_ncard (subset_univ _)).trans (by simp [ncard_univ])

end TopComb.Multigraph
