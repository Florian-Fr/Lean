module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Faces of Gelfand–Tsetlin polytopes

A Gelfand–Tsetlin pattern is a triangular array of nonnegative real numbers `x i j` for
`1 ≤ i ≤ j ≤ n` with `x i (j + 1) ≥ x i j ≥ x (i + 1) (j + 1)`. The entries with a fixed `j` form
the `j`-th row. For sequences `lam` and `mu` the Gelfand–Tsetlin polytope consists of the patterns
with top row `lam` for which the sums of consecutive rows differ by the entries of `mu`.

The tiles of a pattern are the classes of equal and adjacent entries. A tile is free if it meets
neither the top row nor the bottom row, and the tiling matrix counts the entries of the free tiles
in the rows `2, …, n - 1`. The kernel of the tiling matrix describes the directions in which the
pattern can be moved forwards and backwards in the polytope.

## Main results

* `TopComb.GelfandTsetlin.gtPolytope`, `TopComb.GelfandTsetlin.tilingMatrix`: the definitions.
* `TopComb.GelfandTsetlin.finrank_ker_tilingMatrix`: **the dimension of the minimal face of a
  Gelfand–Tsetlin polytope that contains a pattern is the dimension of the kernel of its tiling
  matrix.**
* `TopComb.GelfandTsetlin.mem_extremePoints_iff_ker_eq_bot` and
  `TopComb.GelfandTsetlin.mem_extremePoints_iff_exists_det_ne_zero`: a pattern is a vertex if and
  only if the kernel is trivial, if and only if some square submatrix with all columns has a nonzero
  determinant.
* `TopComb.mem_vectorSpan_minimalFace_iff`: the directions of the minimal face of a point of a
  polytope.

## References

* J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin polytopes*,
  arXiv:math/0309329.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb

/-- A vector is a direction of the minimal face of a point `x` of a polytope if and only if one can
move from `x` in this direction and in the opposite direction without leaving the polytope. -/
theorem mem_vectorSpan_minimalFace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {x : E} (hx : x ∈ P) (v : E) :
    v ∈ vectorSpan ℝ (Convex.minimalFace P x) ↔
      ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ P ∧ x - ε • v ∈ P := by
  set M := Convex.minimalFace P x with hM
  constructor
  · intro hv
    have hxM : x ∈ intrinsicInterior ℝ M := Convex.mem_intrinsicInterior_minimalFace hP hx
    have hMP : M ⊆ P := Convex.minimalFace_subset_self hx
    rw [← direction_affineSpan] at hv
    have h1 := (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxM hv).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 := (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxM
      (neg_mem hv)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    refine ⟨ε, h5, hMP h3, ?_⟩
    rw [smul_neg, ← sub_eq_add_neg] at h4
    exact hMP h4
  · rintro ⟨ε, hε, h1, h2⟩
    have hF := Convex.isFace_minimalFace hP hx
    have hseg : x ∈ openSegment ℝ (x + ε • v) (x - ε • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h3 : x + ε • v ∈ M :=
      hF.isExtreme.2 h1 h2 (Convex.mem_minimalFace P x) hseg
    have h4 := vsub_mem_vectorSpan ℝ h3 (Convex.mem_minimalFace P x)
    rw [vsub_eq_sub, add_sub_cancel_left] at h4
    have h5 := Submodule.smul_mem _ ε⁻¹ h4
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h5

namespace GelfandTsetlin

variable {n : ℕ}

/-! ### Patterns and polytopes -/

/-- The positions `(i, j)` with `1 ≤ i ≤ j ≤ n` of a triangular array. -/
def positions (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 ≤ p.2

theorem mem_positions {p : ℕ × ℕ} : p ∈ positions n ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [positions, mem_filter, mem_product, mem_Icc]
  omega

/-- The sum of the `j`-th row of a triangular array. -/
def rowSum (x : positions n → ℝ) (j : ℕ) : ℝ := ∑ p with p.1.2 = j, x p

/-- Gelfand–Tsetlin patterns: nonnegative triangular arrays with
`x i (j + 1) ≥ x i j ≥ x (i + 1) (j + 1)`. -/
structure IsGTPattern (x : positions n → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ x p
  le_left : ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 → x p ≤ x q
  right_le : ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 + 1 → x q ≤ x p

/-- The Gelfand–Tsetlin polytope: the patterns with top row `lam 1, …, lam n` such that the sum of
the `j`-th row minus the sum of the row below is `mu j` for `1 ≤ j ≤ n`. -/
def gtPolytope (n : ℕ) (lam mu : ℕ → ℝ) : Set (positions n → ℝ) :=
  {x | IsGTPattern x ∧ (∀ p : positions n, p.1.2 = n → x p = lam p.1.1) ∧
    ∀ j ∈ Icc 1 n, rowSum x j - rowSum x (j - 1) = mu j}

variable {lam mu : ℕ → ℝ} {x : positions n → ℝ}

theorem rowSum_zero (x : positions n → ℝ) : rowSum x 0 = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have := mem_positions.1 p.2
  have := (mem_filter.1 hp).2
  omega

theorem rowSum_add (x y : positions n → ℝ) (j : ℕ) :
    rowSum (x + y) j = rowSum x j + rowSum y j := sum_add_distrib

theorem rowSum_smul (c : ℝ) (x : positions n → ℝ) (j : ℕ) :
    rowSum (c • x) j = c * rowSum x j := by
  simp [rowSum, mul_sum]

/-- The sum of the `j`-th row of an element of the polytope is `mu 1 + ⋯ + mu j`. -/
theorem rowSum_eq (hx : x ∈ gtPolytope n lam mu) {j : ℕ} (hj : j ≤ n) :
    rowSum x j = ∑ i ∈ Icc 1 j, mu i := by
  induction j with
  | zero => simp [rowSum_zero]
  | succ j ih =>
    have h := hx.2.2 (j + 1) (mem_Icc.2 ⟨by omega, hj⟩)
    rw [Nat.add_sub_cancel, ih (by omega)] at h
    rw [Finset.sum_Icc_succ_top (by omega), ← h]
    ring

/-- The conditions on the row sums in terms of partial sums. -/
theorem mem_gtPolytope_iff : x ∈ gtPolytope n lam mu ↔
    IsGTPattern x ∧ (∀ p : positions n, p.1.2 = n → x p = lam p.1.1) ∧
      ∀ j ≤ n, rowSum x j = ∑ i ∈ Icc 1 j, mu i := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun j hj => rowSum_eq h hj⟩, fun h => ⟨h.1, h.2.1, fun j hj => ?_⟩⟩
  obtain ⟨hj1, hjn⟩ := mem_Icc.1 hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, h.2.2 _ hjn, h.2.2 _ (by omega), Finset.sum_Icc_succ_top (by omega)]
  ring

/-- A triangular array that satisfies the inequalities between adjacent entries and has a
nonnegative top row is nonnegative. -/
theorem isGTPattern_of_top
    (h1 : ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 → x p ≤ x q)
    (h2 : ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 + 1 → x q ≤ x p)
    (h3 : ∀ p : positions n, p.1.2 = n → 0 ≤ x p) : IsGTPattern x := by
  refine ⟨fun p => ?_, h1, h2⟩
  obtain ⟨d, hd⟩ : ∃ d, p.1.2 + d = n := ⟨n - p.1.2, by have := mem_positions.1 p.2; omega⟩
  induction d generalizing p with
  | zero => exact h3 p hd
  | succ d ih =>
    have hp := mem_positions.1 p.2
    let q : positions n := ⟨(p.1.1 + 1, p.1.2 + 1), mem_positions.2 ⟨by simp, by simpa using hp.2.1,
      by simp only; omega⟩⟩
    exact (ih q (by simp only [q]; omega)).trans (h2 p q rfl rfl)

theorem isConvexPolyhedron_setOf_forall_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x | ∀ i, l i x ≤ c i} := by
  convert TauCeti.isConvexPolyhedron_setOf_forall fun i =>
    (LinearMap.toContinuousLinearMap (l i)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (c i) using 1
  ext x
  simp

/-- The sum of a row as a linear map. -/
def rowSumLinear (n j : ℕ) : (positions n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p with p.1.2 = j, LinearMap.proj p

theorem rowSumLinear_apply (x : positions n → ℝ) (j : ℕ) : rowSumLinear n j x = rowSum x j := by
  simp [rowSumLinear, rowSum]

theorem isBounded_gtPolytope (n : ℕ) (lam mu : ℕ → ℝ) :
    Bornology.IsBounded (gtPolytope n lam mu) := by
  refine (Metric.isBounded_Icc (0 : positions n → ℝ)
    fun p => ∑ i ∈ Icc 1 p.1.2, mu i).subset fun x hx => ⟨hx.1.nonneg, fun p => ?_⟩
  refine le_of_le_of_eq ?_ (rowSum_eq hx (mem_positions.1 p.2).2.2)
  exact single_le_sum (f := x) (fun q _ => hx.1.nonneg q) (by simp)

/-- Gelfand–Tsetlin polytopes are convex polytopes. -/
theorem isPolytope_gtPolytope (n : ℕ) (lam mu : ℕ → ℝ) :
    Convex.IsPolytope (gtPolytope n lam mu) := by
  have hpoly : TauCeti.IsConvexPolyhedron (gtPolytope n lam mu) := by
    let pr (p : positions n) : (positions n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj p
    have h1 := isConvexPolyhedron_setOf_forall_le (fun p => -pr p) (fun _ => 0)
    have h2 := isConvexPolyhedron_setOf_forall_le
      (fun s : {s : positions n × positions n // s.2.1.2 = s.1.1.2 + 1 ∧ s.2.1.1 = s.1.1.1} =>
        pr s.1.1 - pr s.1.2) (fun _ => 0)
    have h3 := isConvexPolyhedron_setOf_forall_le
      (fun s : {s : positions n × positions n // s.2.1.2 = s.1.1.2 + 1 ∧ s.2.1.1 = s.1.1.1 + 1} =>
        pr s.1.2 - pr s.1.1) (fun _ => 0)
    have h4 := isConvexPolyhedron_setOf_forall_le
      (fun p : {p : positions n // p.1.2 = n} => pr p.1) (fun p => lam p.1.1.1)
    have h5 := isConvexPolyhedron_setOf_forall_le
      (fun p : {p : positions n // p.1.2 = n} => -pr p.1) (fun p => -lam p.1.1.1)
    have h6 := isConvexPolyhedron_setOf_forall_le
      (fun j : Icc 1 n => rowSumLinear n j - rowSumLinear n (j - 1)) (fun j => mu j)
    have h7 := isConvexPolyhedron_setOf_forall_le
      (fun j : Icc 1 n => -(rowSumLinear n j - rowSumLinear n (j - 1))) (fun j => -mu j)
    convert (((h1.inter h2).inter h3).inter (h4.inter h5)).inter (h6.inter h7) using 1
    ext x
    simp only [gtPolytope, Set.mem_ofPred_eq, Set.mem_inter_iff, LinearMap.neg_apply,
      LinearMap.sub_apply, rowSumLinear_apply, pr, LinearMap.proj_apply, neg_le_neg_iff,
      Left.neg_nonpos_iff, sub_nonpos]
    refine ⟨fun h => ⟨⟨⟨⟨h.1.nonneg, fun s => h.1.le_left _ _ s.2.1 s.2.2⟩,
      fun s => h.1.right_le _ _ s.2.1 s.2.2⟩, fun p => (h.2.1 p.1 p.2).le,
      fun p => (h.2.1 p.1 p.2).ge⟩, fun j => (h.2.2 j.1 j.2).le, fun j => (h.2.2 j.1 j.2).ge⟩,
      fun h => ⟨⟨h.1.1.1.1, fun p q h1 h2 => h.1.1.1.2 ⟨(p, q), h1, h2⟩,
        fun p q h1 h2 => h.1.1.2 ⟨(p, q), h1, h2⟩⟩, fun p hp =>
        le_antisymm (h.1.2.1 ⟨p, hp⟩) (h.1.2.2 ⟨p, hp⟩), fun j hj =>
        le_antisymm (h.2.1 ⟨j, hj⟩) (h.2.2 ⟨j, hj⟩)⟩⟩
  rcases (gtPolytope n lam mu).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Convex.isPolytope_empty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.1
      ⟨h, Metric.isCompact_of_isClosed_isBounded hpoly.isClosed (isBounded_gtPolytope n lam mu),
        hpoly⟩).2

/-! ### Tiles -/

/-- Two positions of a triangular array are adjacent if they lie in consecutive rows and correspond
to one of the inequalities between the entries of a pattern. -/
def Adjacent (p q : positions n) : Prop :=
  (q.1.2 = p.1.2 + 1 ∧ (q.1.1 = p.1.1 ∨ q.1.1 = p.1.1 + 1)) ∨
    (p.1.2 = q.1.2 + 1 ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.1 + 1))

/-- The equivalence relation on the positions that is generated by the pairs of adjacent positions
with equal entries. -/
def tileSetoid (x : positions n → ℝ) : Setoid (positions n) :=
  Relation.EqvGen.setoid fun p q => Adjacent p q ∧ x p = x q

/-- The tiles of a triangular array. -/
def Tile (x : positions n → ℝ) : Type := Quotient (tileSetoid x)

/-- The tile that contains a position. -/
def tile (x : positions n → ℝ) (p : positions n) : Tile x := Quotient.mk (tileSetoid x) p

theorem tile_surjective (x : positions n → ℝ) : Function.Surjective (tile x) :=
  Quotient.mk_surjective

instance (x : positions n → ℝ) : Finite (Tile x) := Finite.of_surjective _ (tile_surjective x)

theorem tile_eq_of_adjacent {p q : positions n} (h : Adjacent p q) (hx : x p = x q) :
    tile x p = tile x q :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨h, hx⟩)

/-- A function on the positions that agrees on adjacent positions with equal entries is constant on
the tiles. -/
theorem eq_of_tile_eq {β : Type*} {v : positions n → β}
    (hv : ∀ p q, Adjacent p q → x p = x q → v p = v q) {p q : positions n}
    (h : tile x p = tile x q) : v p = v q := by
  have h' : Relation.EqvGen (fun p q => Adjacent p q ∧ x p = x q) p q := Quotient.exact h
  clear h
  induction h' with
  | rel p q h => exact hv p q h.1 h.2
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih1 ih2 => exact ih1.trans ih2

theorem apply_eq_of_tile_eq {p q : positions n} (h : tile x p = tile x q) : x p = x q :=
  eq_of_tile_eq (v := x) (fun _ _ _ h => h) h

/-- A tile is free if it meets neither the bottom row nor the top row. -/
def IsFree (t : Tile x) : Prop := ∀ p, tile x p = t → p.1.2 ≠ 1 ∧ p.1.2 ≠ n

/-- The free tiles of a triangular array. -/
abbrev FreeTile (x : positions n → ℝ) : Type := {t : Tile x // IsFree t}

instance (x : positions n → ℝ) : Fintype (FreeTile x) := Fintype.ofFinite _

open Classical in
/-- The tiling matrix: the entry for the row `j` with `2 ≤ j ≤ n - 1` and the free tile `t` is the
number of the positions in the `j`-th row that belong to `t`. -/
def tilingMatrix (x : positions n → ℝ) : Matrix (Icc 2 (n - 1)) (FreeTile x) ℤ :=
  fun j t => #{p | p.1.2 = j.1 ∧ tile x p = t.1}

/-- The tiling matrix as a linear map between real vector spaces. -/
def tilingMap (x : positions n → ℝ) : (FreeTile x → ℝ) →ₗ[ℝ] (Icc 2 (n - 1) → ℝ) :=
  ((tilingMatrix x).map (Int.cast : ℤ → ℝ)).mulVecLin

open Classical in
/-- The triangular array with the constant value `e t` on every free tile `t` and with the value
zero on the other tiles. -/
def spread (x : positions n → ℝ) : (FreeTile x → ℝ) →ₗ[ℝ] (positions n → ℝ) where
  toFun e p := if h : IsFree (tile x p) then e ⟨tile x p, h⟩ else 0
  map_add' e f := by
    ext p
    by_cases h : IsFree (tile x p) <;> simp [h]
  map_smul' c e := by
    ext p
    by_cases h : IsFree (tile x p) <;> simp [h]

theorem spread_of_isFree {p : positions n} (h : IsFree (tile x p)) (e : FreeTile x → ℝ) :
    spread x e p = e ⟨tile x p, h⟩ := dite_eq_left h

theorem spread_of_not_isFree {p : positions n} (h : ¬ IsFree (tile x p)) (e : FreeTile x → ℝ) :
    spread x e p = 0 := dite_eq_right h

theorem spread_injective (x : positions n → ℝ) : Function.Injective (spread x) := by
  intro e f h
  ext ⟨t, ht⟩
  obtain ⟨p, rfl⟩ := tile_surjective x t
  have := congrFun h p
  rwa [spread_of_isFree ht, spread_of_isFree ht] at this

theorem spread_eq_of_tile_eq (e : FreeTile x → ℝ) {p q : positions n}
    (h : tile x p = tile x q) : spread x e p = spread x e q := by
  by_cases hp : IsFree (tile x p)
  · rw [spread_of_isFree hp, spread_of_isFree (h ▸ hp)]
    simp only [h]
  · rw [spread_of_not_isFree hp, spread_of_not_isFree (h ▸ hp)]

/-- The array of a vector is obtained in this way from the values on the free tiles. -/
theorem exists_spread_eq {v : positions n → ℝ}
    (hv : ∀ p q, Adjacent p q → x p = x q → v p = v q)
    (h0 : ∀ p, ¬ IsFree (tile x p) → v p = 0) : ∃ e, spread x e = v := by
  refine ⟨fun t => v (Function.surjInv (tile_surjective x) t.1), funext fun p => ?_⟩
  by_cases hp : IsFree (tile x p)
  · rw [spread_of_isFree hp]
    exact eq_of_tile_eq hv (Function.surjInv_eq (tile_surjective x) _)
  · rw [spread_of_not_isFree hp, h0 p hp]

/-- The row sums of the array of a vector are the coordinates of its image under the tiling
matrix. -/
theorem rowSum_spread (e : FreeTile x → ℝ) (j : Icc 2 (n - 1)) :
    rowSum (spread x e) j = tilingMap x e j := by
  classical
  have h (p : positions n) :
      spread x e p = ∑ t : FreeTile x, if tile x p = t.1 then e t else 0 := by
    by_cases hp : IsFree (tile x p)
    · rw [spread_of_isFree hp, sum_eq_single ⟨tile x p, hp⟩ (fun t _ ht => ?_) (by simp)]
      · simp
      · exact ite_eq_right fun h => ht (Subtype.ext h.symm)
    · rw [spread_of_not_isFree hp]
      exact (sum_eq_zero fun t _ => ite_eq_right fun h => hp (by rw [h]; exact t.2)).symm
  simp only [rowSum, h, tilingMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, tilingMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
  simp

/-- The row sums of the array of a vector vanish in the bottom row and in the top row. -/
theorem rowSum_spread_eq_zero (e : FreeTile x → ℝ) {j : ℕ} (hj : j ∉ Icc 2 (n - 1)) :
    rowSum (spread x e) j = 0 := by
  refine sum_eq_zero fun p hp => spread_of_not_isFree (fun h => hj ?_) e
  have h1 := h p rfl
  have h2 := mem_positions.1 p.2
  have h3 := (mem_filter.1 hp).2
  exact mem_Icc.2 (by omega)

/-! ### The minimal face -/

/-- The directions in which an element of a Gelfand–Tsetlin polytope can be moved forwards and
backwards are the arrays of the vectors in the kernel of the tiling matrix. -/
theorem exists_add_sub_mem_gtPolytope_iff (hx : x ∈ gtPolytope n lam mu) (v : positions n → ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ gtPolytope n lam mu ∧ x - ε • v ∈ gtPolytope n lam mu) ↔
      v ∈ (LinearMap.ker (tilingMap x)).map (spread x) := by
  constructor
  · rintro ⟨ε, hε, h1, h2⟩
    have hadj (p q : positions n) (h : Adjacent p q) (hpq : x p = x q) : v p = v q := by
      have key (p q : positions n) (h : q.1.2 = p.1.2 + 1 ∧ (q.1.1 = p.1.1 ∨ q.1.1 = p.1.1 + 1))
          (hpq : x p = x q) : v p = v q := by
        have h3 : ε * v p = ε * v q := by
          rcases h.2 with h' | h'
          · have h4 := h1.1.le_left p q h.1 h'
            have h5 := h2.1.le_left p q h.1 h'
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4 h5
            linarith
          · have h4 := h1.1.right_le p q h.1 h'
            have h5 := h2.1.right_le p q h.1 h'
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4 h5
            linarith
        exact mul_left_cancel₀ hε.ne' h3
      rcases h with h | h
      · exact key p q h hpq
      · exact (key q p h hpq.symm).symm
    have hrow {j : ℕ} (hj : j ≤ n) : rowSum v j = 0 := by
      have h3 := rowSum_eq h1 hj
      rw [rowSum_add, rowSum_smul, rowSum_eq hx hj] at h3
      have h4 : ε * rowSum v j = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left hε.ne'
    have h0 (p : positions n) (hp : ¬ IsFree (tile x p)) : v p = 0 := by
      simp only [IsFree, not_forall] at hp
      obtain ⟨q, hq, hq'⟩ := hp
      rw [← eq_of_tile_eq hadj hq]
      have hqn := mem_positions.1 q.2
      by_cases hn : q.1.2 = n
      · have h3 := h1.2.1 q hn
        rw [Pi.add_apply, hx.2.1 q hn, Pi.smul_apply, smul_eq_mul] at h3
        have h4 : ε * v q = 0 := by linarith
        exact (mul_eq_zero.1 h4).resolve_left hε.ne'
      · have h3 : q.1.2 = 1 := by
          by_contra h
          exact hq' ⟨h, hn⟩
        have h4 := hrow (show 1 ≤ n by omega)
        rwa [rowSum, sum_eq_single q (fun r hr hrq => ?_) (fun h => ?_)] at h4
        · have hr1 := mem_positions.1 r.2
          have hr2 := (mem_filter.1 hr).2
          exact absurd (Subtype.ext (Prod.ext (by omega) (by omega))) hrq
        · exact absurd (by simp [h3]) h
    obtain ⟨e, rfl⟩ := exists_spread_eq hadj h0
    refine ⟨e, LinearMap.mem_ker.2 (funext fun j => ?_), rfl⟩
    have hj := mem_Icc.1 j.2
    rw [← rowSum_spread, hrow (by omega), Pi.zero_apply]
  · rintro ⟨e, he, rfl⟩
    have hrow (j : ℕ) : rowSum (spread x e) j = 0 := by
      by_cases hj : j ∈ Icc 2 (n - 1)
      · rw [rowSum_spread e ⟨j, hj⟩, LinearMap.mem_ker.1 he, Pi.zero_apply]
      · exact rowSum_spread_eq_zero e hj
    have hcont (p : positions n) : Continuous fun t : ℝ => (x + t • spread x e) p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hle (p q : positions n) (h : Adjacent p q) (hpq : x p ≤ x q) :
        ∀ᶠ t : ℝ in 𝓝 0, (x + t • spread x e) p ≤ (x + t • spread x e) q := by
      rcases hpq.eq_or_lt with h1 | h1
      · refine Eventually.of_forall fun t => le_of_eq ?_
        simp only [Pi.add_apply, Pi.smul_apply, h1,
          spread_eq_of_tile_eq e (tile_eq_of_adjacent h h1)]
      · have h2 := (hcont p).continuousAt.eventually_lt (hcont q).continuousAt
          (x₀ := (0 : ℝ)) (by simpa using h1)
        exact h2.mono fun t ht => ht.le
    have hleft : ∀ᶠ t : ℝ in 𝓝 0, ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 →
        (x + t • spread x e) p ≤ (x + t • spread x e) q := by
      simp only [eventually_all]
      exact fun p q h1 h2 => hle p q (Or.inl ⟨h1, Or.inl h2⟩) (hx.1.le_left p q h1 h2)
    have hright : ∀ᶠ t : ℝ in 𝓝 0, ∀ p q : positions n, q.1.2 = p.1.2 + 1 → q.1.1 = p.1.1 + 1 →
        (x + t • spread x e) q ≤ (x + t • spread x e) p := by
      simp only [eventually_all]
      exact fun p q h1 h2 => hle q p (Or.inr ⟨h1, Or.inr h2⟩) (hx.1.right_le p q h1 h2)
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • spread x e ∈ gtPolytope n lam mu := by
      filter_upwards [hleft, hright] with t h1 h2
      have htop (p : positions n) (hp : p.1.2 = n) : (x + t • spread x e) p = x p := by
        rw [Pi.add_apply, Pi.smul_apply, spread_of_not_isFree fun h => (h p rfl).2 hp, smul_zero,
          add_zero]
      refine mem_gtPolytope_iff.2 ⟨isGTPattern_of_top h1 h2 fun p hp => ?_, fun p hp => ?_,
        fun j hj => ?_⟩
      · rw [htop p hp]
        exact hx.1.nonneg p
      · rw [htop p hp, hx.2.1 p hp]
      · rw [rowSum_add, rowSum_smul, hrow, mul_zero, add_zero, rowSum_eq hx hj]
    have hneg : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • spread x e ∈ gtPolytope n lam mu := by
      have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact this.eventually hmem
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((hmem.and hneg).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h1, by rwa [neg_smul, ← sub_eq_add_neg] at h2⟩

/-- The directions of the minimal face of a pattern in a Gelfand–Tsetlin polytope are the arrays of
the vectors in the kernel of the tiling matrix. -/
theorem vectorSpan_minimalFace_gtPolytope (hx : x ∈ gtPolytope n lam mu) :
    vectorSpan ℝ (Convex.minimalFace (gtPolytope n lam mu) x) =
      (LinearMap.ker (tilingMap x)).map (spread x) := by
  ext v
  rw [mem_vectorSpan_minimalFace_iff (isPolytope_gtPolytope n lam mu) hx,
    exists_add_sub_mem_gtPolytope_iff hx]

/-- **Faces of Gelfand–Tsetlin polytopes** (J. A. De Loera, T. B. McAllister, *Vertices of
Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Theorem 1.5). The dimension of the kernel of the
tiling matrix of a pattern in a Gelfand–Tsetlin polytope is the dimension of the minimal face that
contains the pattern. The numbers `lam` and `mu` can be real. -/
theorem finrank_ker_tilingMatrix (hx : x ∈ gtPolytope n lam mu) :
    Module.finrank ℝ (LinearMap.ker ((tilingMatrix x).map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Convex.affineDim (Convex.minimalFace (gtPolytope n lam mu) x) := by
  rw [Convex.affineDim_def, vectorSpan_minimalFace_gtPolytope hx]
  exact (Submodule.equivMapOfInjective _ (spread_injective x) _).finrank_eq

/-- **Vertices of Gelfand–Tsetlin polytopes** (J. A. De Loera, T. B. McAllister, *Vertices of
Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Corollary 1.6). A pattern is a vertex of a
Gelfand–Tsetlin polytope that contains it if and only if its tiling matrix has trivial kernel. -/
theorem mem_extremePoints_iff_ker_eq_bot (hx : x ∈ gtPolytope n lam mu) :
    x ∈ (gtPolytope n lam mu).extremePoints ℝ ↔
      LinearMap.ker ((tilingMatrix x).map (Int.cast : ℤ → ℝ)).mulVecLin = ⊥ := by
  rw [← Convex.affineDim_minimalFace_eq_zero_iff (isPolytope_gtPolytope n lam mu) hx,
    ← finrank_ker_tilingMatrix hx, Submodule.finrank_eq_zero]

/-- A real matrix has trivial kernel if and only if some square submatrix that contains all columns
has a nonzero determinant. -/
theorem ker_mulVecLin_eq_bot_iff_exists_det_ne_zero {m s : Type*} [Finite m] [Fintype s]
    [DecidableEq s] (A : Matrix m s ℝ) :
    LinearMap.ker A.mulVecLin = ⊥ ↔ ∃ r : s → m, (A.submatrix r id).det ≠ 0 := by
  have := Fintype.ofFinite m
  constructor
  · intro h
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.row
    have hκ : Fintype κ := @Fintype.ofFinite κ (Finite.of_injective a ha)
    have hcard : Fintype.card κ = Fintype.card s := by
      rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_row, Matrix.rank,
        LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 h),
        Module.finrank_fintype_fun_eq_card]
    let e : s ≃ κ := (Fintype.equivOfCardEq hcard).symm
    refine ⟨a ∘ e, ?_⟩
    have h1 : LinearIndependent ℝ (A.submatrix (a ∘ e) id).row :=
      hli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_row_iff_isUnit.1 h1)).ne_zero
  · rintro ⟨r, hr⟩
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    refine Matrix.eq_zero_of_mulVec_eq_zero hr (funext fun i => ?_)
    exact congrFun (LinearMap.mem_ker.1 hv) (r i)

open Classical in
/-- **Vertices of Gelfand–Tsetlin polytopes and determinants** (J. A. De Loera, T. B. McAllister,
*Vertices of Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Corollary 1.6). A pattern with `s` free
tiles is a vertex of a Gelfand–Tsetlin polytope that contains it if and only if some `s × s`
submatrix of its tiling matrix has a nonzero determinant. -/
theorem mem_extremePoints_iff_exists_det_ne_zero (hx : x ∈ gtPolytope n lam mu) :
    x ∈ (gtPolytope n lam mu).extremePoints ℝ ↔
      ∃ r : FreeTile x → Icc 2 (n - 1), ((tilingMatrix x).submatrix r id).det ≠ 0 := by
  rw [mem_extremePoints_iff_ker_eq_bot hx, ker_mulVecLin_eq_bot_iff_exists_det_ne_zero]
  refine exists_congr fun r => ?_
  rw [Matrix.submatrix_map, ← Int.cast_det, Int.cast_ne_zero]

end GelfandTsetlin

end TopComb
