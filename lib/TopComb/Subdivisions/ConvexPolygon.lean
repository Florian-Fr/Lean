module

public import TopComb.Subdivisions.PointsOnLine
public import TopComb.Subdivisions.LodayCoordinates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The secondary polytope of a convex polygon is the associahedron

Let `a 0, …, a (m + 1)` be the vertices of a convex polygon in the plane, in counterclockwise order:
for `i < j < k` the triangle `(a i, a j, a k)` is positively oriented (`IsConvexPolygon`).

* `cellDiagonals S`: the diagonals of the polygon that are cells of the subdivision `S`. They form a
  dissection of the polygon (`isDissection_cellDiagonals`).
* `le_iff_cellDiagonals`: `S` refines `T` if and only if every diagonal of `T` is a diagonal of `S`.
* `cellDiagonals_regularSubdivision`: every dissection is given by a regular subdivision; the
  heights are the sums of the distances from the lines through the diagonals, up to factors. Hence
  all subdivisions of a convex polygon are regular (`IsConvexPolygon.isRegular`).
* `secondaryPolygonOrderIso`: **the secondary polytope of a convex polygon with `m + 2` vertices has
  the face poset of the associahedron** `TopComb.Polytopes.associahedron m`.
* `isConvexPolygon_parabola`: an example, the points `(i, i ^ 2)` on a parabola.

## References

* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
-/

@[expose] public section

open MeasureTheory Finset Module TopComb.Polytopes
open Set (range)

namespace TopComb.Subdivisions

section General

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : ι → E} {C : Finset ι} {S T : Subdivision a}

/-- A simplex of a subdivision is a cell of each refinement. -/
theorem Subdivision.mem_of_le_of_affineIndependent (h : S ≤ T) (hC : C ∈ T.cells)
    (hi : AffineIndependent ℝ fun i : C => a i) : C ∈ S.cells := by
  obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (T.nonempty hC)
  obtain ⟨B, hB, hxB⟩ := S.exists_mem (mem_convexHull_range_iff.2 ⟨w, hw⟩)
  obtain ⟨F, w', hF, hw', hwF⟩ := exists_carrier hxB
  have hne : F.Nonempty := by
    obtain ⟨j, hj⟩ := hw'.exists_ne_zero
    exact ⟨j, (hwF j).1 hj⟩
  have hFS := S.mem_of_isCellFace hB hF hne
  obtain ⟨D, hD, hFD⟩ := h F hFS
  have hface := isCellFace_of_isRep hC hD hw hwC hw' fun j hj => hFD ((hwF j).1 hj)
  have hFC : ∀ j, w' j ≠ 0 → j ∈ C := hface.mem_of_isRep hw (fun k => (hwC k).1) hw'
    fun j hj => hFD ((hwF j).1 hj)
  have hww := hw.eq_of_affineIndependent hi (fun j => (hwC j).1) hw' hFC
  have : F = C := by
    ext j
    rw [← hwF, ← hwC, hww]
  exact this ▸ hFS

end General

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The affine function that vanishes on the line through `x` and `y`; its value at `z` is twice the
oriented area of the triangle `(x, y, z)`. -/
noncomputable def orient (x y : Plane) : Plane →ᵃ[ℝ] ℝ :=
  ((y 0 - x 0) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap -
      (y 1 - x 1) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap).toAffineMap +
    AffineMap.const ℝ Plane ((y 1 - x 1) * x 0 - (y 0 - x 0) * x 1)

theorem orient_apply (x y z : Plane) :
    orient x y z = (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) := by
  change ((y 0 - x 0) * z 1 - (y 1 - x 1) * z 0) + ((y 1 - x 1) * x 0 - (y 0 - x 0) * x 1) = _
  ring

variable {m : ℕ} {a : Fin (m + 2) → Plane} {i j k l : Fin (m + 2)}

/-- The points `a 0, …, a (m + 1)` are the vertices of a convex polygon in counterclockwise order.
-/
def IsConvexPolygon (a : Fin (m + 2) → Plane) : Prop :=
  ∀ i j k, i < j → j < k → 0 < orient (a i) (a j) (a k)

/-- The points `(i, i ^ 2)` on a parabola are the vertices of a convex polygon. -/
theorem isConvexPolygon_parabola (m : ℕ) :
    IsConvexPolygon fun i : Fin (m + 2) => (!₂[(i : ℝ), (i : ℝ) ^ 2] : Plane) := by
  intro i j k hij hjk
  have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
  have h2 : ((j : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast hjk
  rw [orient_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have : 0 < ((j : ℕ) - (i : ℕ) : ℝ) * ((k : ℕ) - (i : ℕ)) * ((k : ℕ) - (j : ℕ)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

namespace IsConvexPolygon

variable (ha : IsConvexPolygon a)
include ha

theorem orient_pos (hij : i < j) (hk : k < i ∨ j < k) : 0 < orient (a i) (a j) (a k) := by
  rcases hk with hk | hk
  · have := ha k i j hk hij
    rw [orient_apply] at this ⊢
    linarith
  · exact ha i j k hij hk

theorem orient_neg (hik : i < k) (hkj : k < j) : orient (a i) (a j) (a k) < 0 := by
  have := ha i k j hik hkj
  rw [orient_apply] at this ⊢
  linarith

theorem orient_eq_zero_iff (hij : i < j) : orient (a i) (a j) (a k) = 0 ↔ k = i ∨ k = j := by
  constructor
  · intro h
    by_contra H
    push Not at H
    rcases lt_or_gt_of_ne H.1 with h1 | h1
    · exact (ha.orient_pos hij (.inl h1)).ne' h
    rcases lt_or_gt_of_ne H.2 with h2 | h2
    · exact (ha.orient_neg h1 h2).ne h
    · exact (ha.orient_pos hij (.inr h2)).ne' h
  · rintro (rfl | rfl) <;> rw [orient_apply] <;> ring

theorem injective (hm : 1 ≤ m) : Function.Injective a := by
  have key : ∀ i j : Fin (m + 2), i < j → a i ≠ a j := by
    intro i j hij h
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 2), k ≠ i ∧ k ≠ j := by
      have : 2 < Fintype.card (Fin (m + 2)) := by rw [Fintype.card_fin]; omega
      obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ)
        ((card_le_two).trans_lt (by rwa [card_univ]))
      exact ⟨k, by simpa using hk.2⟩
    have h1 : orient (a i) (a j) (a k) = 0 := by rw [orient_apply, h]; ring
    exact ((ha.orient_eq_zero_iff hij).1 h1).elim hk.1 hk.2
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

theorem affineSpan_eq_top (hm : 1 ≤ m) : affineSpan ℝ (range a) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  let i0 : Fin (m + 2) := ⟨0, by omega⟩
  let i1 : Fin (m + 2) := ⟨1, by omega⟩
  let i2 : Fin (m + 2) := ⟨2, by omega⟩
  have hpos := ha i0 i1 i2 (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
  have hmem (i : Fin (m + 2)) : a i ∈ affineSpan ℝ (range a) := subset_affineSpan ℝ _ ⟨i, rfl⟩
  set D := orient (a i0) (a i1) (a i2) with hD
  set s := ((y 0 - a i0 0) * (a i2 1 - a i0 1) - (y 1 - a i0 1) * (a i2 0 - a i0 0)) / D with hs
  set t := ((a i1 0 - a i0 0) * (y 1 - a i0 1) - (a i1 1 - a i0 1) * (y 0 - a i0 0)) / D with ht
  have hsD : s * D = (y 0 - a i0 0) * (a i2 1 - a i0 1) - (y 1 - a i0 1) * (a i2 0 - a i0 0) :=
    div_mul_cancel₀ _ hpos.ne'
  have htD : t * D = (a i1 0 - a i0 0) * (y 1 - a i0 1) - (a i1 1 - a i0 1) * (y 0 - a i0 0) :=
    div_mul_cancel₀ _ hpos.ne'
  have hy : y = (s • (a i1 - a i0) + t • (a i2 - a i0)) +ᵥ a i0 := by
    ext c
    refine mul_left_cancel₀ hpos.ne' ?_
    rw [vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm D s, mul_comm D t, hsD, htD, hD,
        orient_apply]
    fin_cases c
    · simp only [Fin.zero_eta]; ring
    · simp only [Fin.mk_one]; ring
  rw [hy]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (hmem i0)
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (hmem i1) (hmem i0)))
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (hmem i2) (hmem i0)))

/-- **Crossing diagonals of a convex polygon intersect** in the interiors of both. -/
theorem exists_crossing (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∃ (x : Plane) (w w' : Fin (m + 2) → ℝ), IsRep a w x ∧ IsRep a w' x ∧
      (∀ c, w c ≠ 0 ↔ c ∈ ({i, k} : Finset _)) ∧ ∀ c, w' c ≠ 0 ↔ c ∈ ({j, l} : Finset _) := by
  classical
  have h1 := ha j k l hjk hkl
  have h2 := ha i k l (hij.trans hjk) hkl
  have h3 := ha i j l hij (hjk.trans hkl)
  have h4 := ha i j k hij hjk
  have hsum : orient (a j) (a k) (a l) + orient (a i) (a j) (a l) =
      orient (a i) (a k) (a l) + orient (a i) (a j) (a k) := by
    simp only [orient_apply]; ring
  have hrel (c : Fin 2) : orient (a j) (a k) (a l) * a i c + orient (a i) (a j) (a l) * a k c =
      orient (a i) (a k) (a l) * a j c + orient (a i) (a j) (a k) * a l c := by
    simp only [orient_apply]
    fin_cases c
    · simp only [Fin.zero_eta]; ring
    · simp only [Fin.mk_one]; ring
  set A := orient (a j) (a k) (a l)
  set B := orient (a i) (a k) (a l)
  set C := orient (a i) (a j) (a l)
  set D := orient (a i) (a j) (a k)
  have hs : 0 < A + C := by linarith
  have hsum2 {p q : Fin (m + 2)} (hpq : p ≠ q) (α β : ℝ) {V : Type} [AddCommGroup V] [Module ℝ V]
      (f : Fin (m + 2) → V) : ∑ c, (if c = p then α else if c = q then β else 0) • f c =
        α • f p + β • f q := by
    rw [← sum_subset (subset_univ {p, q}) fun c _ hc => by
      simp only [mem_insert, mem_singleton, not_or] at hc
      simp [hc.1, hc.2], sum_pair hpq]
    simp [hpq.symm]
  have hik : i ≠ k := (hij.trans hjk).ne
  have hjl : j ≠ l := (hjk.trans hkl).ne
  have hne {p q : Fin (m + 2)} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (c : Fin (m + 2)) :
      (if c = p then α else if c = q then β else 0) ≠ 0 ↔ c ∈ ({p, q} : Finset _) := by
    rw [mem_insert, mem_singleton]
    split_ifs with h h'
    · simp [h, hα.ne']
    · simp [h', hβ.ne']
    · simp [h, h']
  refine ⟨(A / (A + C)) • a i + (C / (A + C)) • a k,
    fun c => if c = i then A / (A + C) else if c = k then C / (A + C) else 0,
    fun c => if c = j then B / (A + C) else if c = l then D / (A + C) else 0,
    ⟨fun c => ?_, ?_, hsum2 hik _ _ a⟩, ⟨fun c => ?_, ?_, ?_⟩,
    hne (div_pos h1 hs) (div_pos h3 hs), hne (div_pos h2 hs) (div_pos h4 hs)⟩
  · split_ifs <;> positivity
  · have := hsum2 hik (A / (A + C)) (C / (A + C)) fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    field_simp
  · split_ifs <;> positivity
  · have := hsum2 hjl (B / (A + C)) (D / (A + C)) fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, ← add_div, ← hsum, div_self hs.ne']
  · rw [hsum2 hjl]
    ext c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := hrel c
    field_simp
    linarith

theorem affineIndependent_pair (hm : 1 ≤ m) (hij : i ≠ j) :
    AffineIndependent ℝ fun c : ({i, j} : Finset (Fin (m + 2))) => a c := by
  classical
  rw [affineIndependent_cell_iff]
  rintro z ⟨h0, h1, hz⟩
  have hz' (c : Fin (m + 2)) (hi : c ≠ i) (hj : c ≠ j) : z c = 0 := by
    by_contra h
    have := hz c h
    rw [mem_insert, mem_singleton] at this
    exact this.elim hi hj
  rw [← sum_subset (subset_univ {i, j}) fun c _ hc => by
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact hz' c hc.1 hc.2, sum_pair hij] at h0
  rw [← sum_subset (subset_univ {i, j}) fun c _ hc => by
    simp only [mem_insert, mem_singleton, not_or] at hc
    rw [hz' c hc.1 hc.2, zero_smul], sum_pair hij] at h1
  have h2 : z i • (a i - a j) = 0 := by
    rw [smul_sub, ← h1, show z i = -z j by linarith]
    module
  have h3 : z i = 0 := (smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 ((ha.injective hm).ne hij))
  ext c
  by_cases hi : c = i
  · rw [hi, h3]; rfl
  by_cases hj : c = j
  · rw [hj, Pi.zero_apply]; linarith
  · exact hz' c hi hj

/-- Two labels of a cell that are neighbors in the cell span a face of the cell. -/
theorem isCellFace_pair {F : Finset (Fin (m + 2))} (hij : i < j) (hi : i ∈ F) (hj : j ∈ F)
    (h : (∀ c ∈ F, i < c → j ≤ c) ∨ ∀ c ∈ F, i ≤ c ∧ c ≤ j) : IsCellFace a F {i, j} := by
  rcases h with h | h
  · refine ⟨orient (a i) (a j), fun c hc => ?_, fun c => ?_⟩
    · by_contra H
      push Not at H
      have h1 : ¬(c < i ∨ j < c) := fun h' => lt_asymm H (ha.orient_pos hij h')
      push Not at h1
      rcases h1.1.eq_or_lt with h2 | h2
      · exact H.ne ((ha.orient_eq_zero_iff hij).2 (.inl h2.symm))
      · exact H.ne ((ha.orient_eq_zero_iff hij).2 (.inr (le_antisymm h1.2 (h c hc h2))))
    · rw [ha.orient_eq_zero_iff hij, mem_insert, mem_singleton]
      exact ⟨fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩, fun h => h.2⟩
  · refine ⟨-orient (a i) (a j), fun c hc => ?_, fun c => ?_⟩
    · change 0 ≤ -(orient (a i) (a j) (a c))
      obtain ⟨h1, h2⟩ := h c hc
      rcases h1.eq_or_lt with rfl | h1
      · rw [(ha.orient_eq_zero_iff hij).2 (.inl rfl), neg_zero]
      rcases h2.eq_or_lt with rfl | h2
      · rw [(ha.orient_eq_zero_iff hij).2 (.inr rfl), neg_zero]
      · linarith [ha.orient_neg h1 h2]
    · change _ ↔ c ∈ F ∧ -(orient (a i) (a j) (a c)) = 0
      rw [neg_eq_zero, ha.orient_eq_zero_iff hij, mem_insert, mem_singleton]
      exact ⟨fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩, fun h => h.2⟩

/-- **The sides of the polygon are cells of every subdivision.** -/
theorem side_mem (hm : 1 ≤ m) (S : Subdivision a) (hij : i < j)
    (h : (j : ℕ) = i + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = m + 1)) : {i, j} ∈ S.cells := by
  refine Subdivision.mem_of_le_of_affineIndependent (T := ⊤) le_top (mem_cells_top_iff.2
    ⟨insert_nonempty _ _, ha.isCellFace_pair hij (mem_univ _) (mem_univ _) ?_⟩)
    (ha.affineIndependent_pair hm hij.ne)
  rcases h with h | h
  · refine .inl fun c _ hc => ?_
    have h1 : (i : ℕ) < c := hc
    change (j : ℕ) ≤ c
    omega
  · refine .inr fun c _ => ⟨?_, ?_⟩
    · change (i : ℕ) ≤ c
      omega
    · change (c : ℕ) ≤ j
      omega

theorem singleton_mem (hm : 1 ≤ m) (S : Subdivision a) (i : Fin (m + 2)) : {i} ∈ S.cells := by
  obtain ⟨p, q, hpq, hC, hi⟩ : ∃ p q : Fin (m + 2), p ≠ q ∧ {p, q} ∈ S.cells ∧ i ∈
      ({p, q} : Finset _) := by
    by_cases h : (i : ℕ) = m + 1
    · let p : Fin (m + 2) := ⟨m, by omega⟩
      have hp : p < i := by change m < (i : ℕ); omega
      exact ⟨p, i, hp.ne, ha.side_mem hm S hp (.inl h), by simp⟩
    · let q : Fin (m + 2) := ⟨i + 1, by omega⟩
      have hq : i < q := by change (i : ℕ) < i + 1; omega
      exact ⟨i, q, hq.ne, ha.side_mem hm S hq (.inl rfl), by simp⟩
  exact S.mem_of_isCellFace hC (isCellFace_of_affineIndependent (ha.affineIndependent_pair hm hpq)
    (singleton_subset_iff.2 hi)) (singleton_nonempty i)

/-- Two cells that are pairs of labels do not cross. -/
theorem not_crosses_of_mem {S : Subdivision a} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h1 : {i, k} ∈ S.cells) (h2 : {j, l} ∈ S.cells) : False := by
  obtain ⟨x, w, w', hw, hw', h3, h4⟩ := ha.exists_crossing hij hjk hkl
  have h5 := Subdivision.eq_of_pos h1 h2 hw h3 hw' h4
  have h6 : i ∈ ({j, l} : Finset _) := h5 ▸ mem_insert_self i _
  rw [mem_insert, mem_singleton] at h6
  exact h6.elim hij.ne (hij.trans (hjk.trans hkl)).ne

end IsConvexPolygon

/-! ### The diagonals of a subdivision -/

/-- The first end of a diagonal, as a label. -/
def firstEnd (p : Diagonal (m + 2)) : Fin (m + 2) := ⟨p.1.1, by
  have := p.2.1
  have := p.2.2.1
  omega⟩

/-- The second end of a diagonal, as a label. -/
def secondEnd (p : Diagonal (m + 2)) : Fin (m + 2) := ⟨p.1.2, p.2.2.1⟩

theorem firstEnd_lt_secondEnd (p : Diagonal (m + 2)) : firstEnd p < secondEnd p := by
  have := p.2.1
  change p.1.1 < p.1.2
  omega

/-- The diagonals of the polygon that are cells of a subdivision. -/
noncomputable def cellDiagonals (S : Subdivision a) : Finset (Diagonal (m + 2)) :=
  (Set.toFinite {p : Diagonal (m + 2) | {firstEnd p, secondEnd p} ∈ S.cells}).toFinset

theorem mem_cellDiagonals {S : Subdivision a} {p : Diagonal (m + 2)} :
    p ∈ cellDiagonals S ↔ {firstEnd p, secondEnd p} ∈ S.cells := by simp [cellDiagonals]

theorem isDissection_cellDiagonals (ha : IsConvexPolygon a) (S : Subdivision a) :
    IsDissection (cellDiagonals S) := fun _ hp _ hq h =>
  ha.not_crosses_of_mem (S := S) h.1 h.2.1 h.2.2 (mem_cellDiagonals.1 hp) (mem_cellDiagonals.1 hq)

/-- **The refinement order of the subdivisions of a convex polygon** in terms of diagonals. -/
theorem le_iff_cellDiagonals (ha : IsConvexPolygon a) (hm : 1 ≤ m) {S T : Subdivision a} :
    S ≤ T ↔ cellDiagonals T ⊆ cellDiagonals S := by
  classical
  constructor
  · intro h p hp
    exact mem_cellDiagonals.2 (Subdivision.mem_of_le_of_affineIndependent h (mem_cellDiagonals.1 hp)
      (ha.affineIndependent_pair hm (firstEnd_lt_secondEnd p).ne))
  · intro h
    have hpair (i j : Fin (m + 2)) (hij : i < j) (hT : {i, j} ∈ T.cells) : {i, j} ∈ S.cells := by
      by_cases h1 : (j : ℕ) = i + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = m + 1)
      · exact ha.side_mem hm S hij h1
      · push Not at h1
        have h2 : (i : ℕ) < j := hij
        let p : Diagonal (m + 2) := ⟨((i : ℕ), (j : ℕ)), by change (i : ℕ) + 2 ≤ j; omega, j.2,
          fun h' => h1.2 (congrArg Prod.fst h') (congrArg Prod.snd h')⟩
        have hp : p ∈ cellDiagonals T := mem_cellDiagonals.2 hT
        exact mem_cellDiagonals.1 (h hp)
    intro C hC
    obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
    obtain ⟨D, hD, hxD⟩ := T.exists_mem (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    obtain ⟨F, w', hF, hw', hwF⟩ := exists_carrier hxD
    have hne : F.Nonempty := by
      obtain ⟨i, hi⟩ := hw'.exists_ne_zero
      exact ⟨i, (hwF i).1 hi⟩
    have hFT := T.mem_of_isCellFace hD hF hne
    refine ⟨F, hFT, fun c hc => ?_⟩
    by_contra hcF
    -- the case of a vertex
    by_cases hcard : F.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hcard
      have := Subdivision.eq_of_pos hC (ha.singleton_mem hm S i) hw hwC hw' hwF
      exact hcF (this ▸ hc)
    -- a pair of labels of `F` that separates `c` from `F`
    obtain ⟨i, hi, j, hj, hij, hsep⟩ : ∃ i ∈ F, ∃ j ∈ F, i < j ∧
        (((∀ e ∈ F, i < e → j ≤ e) ∧ i < c ∧ c < j) ∨ ((∀ e ∈ F, i ≤ e ∧ e ≤ j) ∧
            (c < i ∨ j < c))) := by
      have hmm : F.min' hne < F.max' hne := by
        refine F.min'_lt_max'_of_card ?_
        have := hne.card_pos
        omega
      by_cases hc1 : c < F.min' hne ∨ F.max' hne < c
      · exact ⟨_, F.min'_mem hne, _, F.max'_mem hne, hmm,
          .inr ⟨fun e he => ⟨F.min'_le e he, F.le_max' e he⟩, hc1⟩⟩
      push Not at hc1
      obtain ⟨i, hi, himax⟩ := (F.filter (· < c)).exists_max_image id ⟨F.min' hne, mem_filter.2
        ⟨F.min'_mem hne, lt_of_le_of_ne hc1.1 fun h => hcF (h ▸ F.min'_mem hne)⟩⟩
      obtain ⟨j, hj, hjmin⟩ := (F.filter (c < ·)).exists_min_image id ⟨F.max' hne, mem_filter.2
        ⟨F.max'_mem hne, lt_of_le_of_ne hc1.2 fun h => hcF (h ▸ F.max'_mem hne)⟩⟩
      simp only [mem_filter, id_eq] at hi hj himax hjmin
      refine ⟨i, hi.1, j, hj.1, hi.2.trans hj.2, .inl ⟨fun e he hie => ?_, hi.2, hj.2⟩⟩
      rcases lt_trichotomy e c with h1 | h1 | h1
      · exact absurd (himax e ⟨he, h1⟩) (not_le.2 hie)
      · exact (hcF (h1 ▸ he)).elim
      · exact hjmin e ⟨he, h1⟩
    have hface : IsCellFace a F {i, j} := ha.isCellFace_pair hij hi hj
      (hsep.imp (fun h => h.1) fun h => h.1)
    have hijS := hpair i j hij (T.mem_of_isCellFace hFT hface (insert_nonempty _ _))
    -- the function that separates
    obtain ⟨σ, hσF, hσc⟩ : ∃ σ : ℝ, (∀ e ∈ F, 0 ≤ σ * orient (a i) (a j) (a e)) ∧
        σ * orient (a i) (a j) (a c) < 0 := by
      rcases hsep with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine ⟨1, fun e he => ?_, by linarith [ha.orient_neg h2 h3]⟩
        rw [one_mul]
        by_cases h4 : i < e ∧ e < j
        · exact absurd (h1 e he h4.1) (not_le.2 h4.2)
        · rcases lt_trichotomy e i with h5 | rfl | h5
          · exact (ha.orient_pos hij (.inl h5)).le
          · exact ((ha.orient_eq_zero_iff hij).2 (.inl rfl)).ge
          · rcases (not_lt.1 fun h => h4 ⟨h5, h⟩).eq_or_lt with rfl | h6
            · exact ((ha.orient_eq_zero_iff hij).2 (.inr rfl)).ge
            · exact (ha.orient_pos hij (.inr h6)).le
      · refine ⟨-1, fun e he => ?_, by linarith [ha.orient_pos hij h2]⟩
        obtain ⟨h3, h4⟩ := h1 e he
        rcases h3.eq_or_lt with rfl | h3
        · rw [(ha.orient_eq_zero_iff hij).2 (.inl rfl), mul_zero]
        rcases h4.eq_or_lt with rfl | h4
        · rw [(ha.orient_eq_zero_iff hij).2 (.inr rfl), mul_zero]
        · linarith [ha.orient_neg h3 h4]
    have hσx : 0 ≤ σ * orient (a i) (a j) x := by
      rw [hw'.affineMap_eq, mul_sum]
      refine sum_nonneg fun e _ => ?_
      by_cases he : w' e = 0
      · simp [he]
      · rw [mul_left_comm]
        exact mul_nonneg (hw'.nonneg e) (hσF e ((hwF e).1 he))
    -- a label of `C` on the other side
    obtain ⟨d, hd, hσd⟩ : ∃ d ∈ C, 0 < σ * orient (a i) (a j) (a d) := by
      by_contra H
      push Not at H
      refine hσx.not_gt ?_
      rw [hw.affineMap_eq, mul_sum]
      refine sum_neg' (fun e _ => ?_) ⟨c, mem_univ c, ?_⟩
      · by_cases he : w e = 0
        · simp [he]
        · rw [mul_left_comm]
          exact mul_nonpos_of_nonneg_of_nonpos (hw.nonneg e) (H e ((hwC e).1 he))
      · rw [mul_left_comm]
        exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw.nonneg c) ((hwC c).2 hc).symm) hσc
    -- the segment from `c` to `d` crosses the segment from `i` to `j`
    obtain ⟨y, v, v', hv, hv', hvij, hvcd⟩ : ∃ (y : Plane) (v v' : Fin (m + 2) → ℝ), IsRep a v y ∧
        IsRep a v' y ∧ (∀ e, v e ≠ 0 ↔ e ∈ ({i, j} : Finset _)) ∧
          ∀ e, v' e ≠ 0 ↔ e ∈ ({c, d} : Finset _) := by
      have hcross (e f : Fin (m + 2)) (h1 : i < e) (h2 : e < j) (h3 : f < i ∨ j < f) :
          ∃ (y : Plane) (v v' : Fin (m + 2) → ℝ), IsRep a v y ∧
          IsRep a v' y ∧ (∀ g, v g ≠ 0 ↔ g ∈ ({i, j} : Finset _)) ∧
            ∀ g, v' g ≠ 0 ↔ g ∈ ({e, f} : Finset _) := by
        rcases h3 with h3 | h3
        · obtain ⟨y, v, v', hv, hv', h4, h5⟩ := ha.exists_crossing h3 h1 h2
          exact ⟨y, v', v, hv', hv, h5, fun g => (h4 g).trans (by rw [pair_comm])⟩
        · exact ha.exists_crossing h1 h2 h3
      rcases hsep with ⟨-, h2, h3⟩ | ⟨-, h2⟩
      · refine hcross c d h2 h3 ?_
        by_contra H
        push Not at H
        have h4 := ha.orient_neg h2 h3
        have hσ : 0 < σ := by
          by_contra h5
          exact hσc.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h5) h4.le)
        have h5 : 0 < orient (a i) (a j) (a d) := by
          by_contra h6
          exact hσd.not_ge (mul_nonpos_of_nonneg_of_nonpos hσ.le (not_lt.1 h6))
        rcases H.1.eq_or_lt with rfl | h6
        · exact h5.ne' ((ha.orient_eq_zero_iff hij).2 (.inl rfl))
        rcases H.2.eq_or_lt with rfl | h7
        · exact h5.ne' ((ha.orient_eq_zero_iff hij).2 (.inr rfl))
        · exact lt_asymm h5 (ha.orient_neg h6 h7)
      · have h4 := ha.orient_pos hij h2
        have hσ : σ < 0 := by
          by_contra h5
          exact hσc.not_ge (mul_nonneg (not_lt.1 h5) h4.le)
        have h5 : orient (a i) (a j) (a d) < 0 := by
          by_contra h6
          exact hσd.not_ge (mul_nonpos_of_nonpos_of_nonneg hσ.le (not_lt.1 h6))
        have h6 : i < d := by
          by_contra h6
          rcases (not_lt.1 h6).eq_or_lt with rfl | h7
          · exact h5.ne ((ha.orient_eq_zero_iff hij).2 (.inl rfl))
          · exact lt_asymm h5 (ha.orient_pos hij (.inl h7))
        have h7 : d < j := by
          by_contra h7
          rcases (not_lt.1 h7).eq_or_lt with rfl | h8
          · exact h5.ne ((ha.orient_eq_zero_iff hij).2 (.inr rfl))
          · exact lt_asymm h5 (ha.orient_pos hij (.inr h8))
        obtain ⟨y, v, v', hv, hv', h8, h9⟩ := hcross d c h6 h7 h2
        exact ⟨y, v, v', hv, hv', h8, fun g => (h9 g).trans (by rw [pair_comm])⟩
    have hsub : ∀ e, v' e ≠ 0 → e ∈ C := fun e he => by
      have := (hvcd e).1 he
      rw [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have h1 := (Subdivision.isCellFace_of_isRep hijS hC hv hvij hv' hsub).mem_of_isRep hv
      (fun e => (hvij e).1) hv' hsub c ((hvcd c).2 (mem_insert_self c _))
    rw [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl <;> contradiction

/-! ### All dissections are regular -/

/-- The heights of a dissection: the sum of the functions `|orient|` of its diagonals. -/
noncomputable def polygonHeight (a : Fin (m + 2) → Plane) (N : Finset (Diagonal (m + 2)))
    (i : Fin (m + 2)) : ℝ :=
  ∑ p ∈ N, |orient (a (firstEnd p)) (a (secondEnd p)) (a i)|

/-- The two ends of a chord that does not cross a diagonal are not on different sides of the
diagonal. -/
theorem IsConvexPolygon.mul_orient_nonneg (ha : IsConvexPolygon a) (p : Diagonal (m + 2)) (hij : i < j)
    (h1 : ¬Crosses p.1 (i, j)) (h2 : ¬Crosses (i, j) p.1) :
    0 ≤ orient (a (firstEnd p)) (a (secondEnd p)) (a i) *
      orient (a (firstEnd p)) (a (secondEnd p)) (a j) := by
  have hp := firstEnd_lt_secondEnd p
  have hcase (c : Fin (m + 2)) : 0 ≤ orient (a (firstEnd p)) (a (secondEnd p)) (a c) ∨
      (firstEnd p < c ∧ c < secondEnd p) := by
    by_contra H
    push Not at H
    obtain ⟨H1, H2⟩ := H
    rcases lt_or_ge (firstEnd p) c with h | h
    · rcases (H2 h).eq_or_lt with h' | h'
      · exact H1.ne ((ha.orient_eq_zero_iff hp).2 (.inr h'.symm))
      · exact lt_asymm H1 (ha.orient_pos hp (.inr h'))
    · rcases h.eq_or_lt with h' | h'
      · exact H1.ne ((ha.orient_eq_zero_iff hp).2 (.inl h'))
      · exact lt_asymm H1 (ha.orient_pos hp (.inl h'))
  have hcase' (c : Fin (m + 2)) : orient (a (firstEnd p)) (a (secondEnd p)) (a c) ≤ 0 ∨
      c < firstEnd p ∨ secondEnd p < c := by
    by_contra H
    push Not at H
    obtain ⟨H1, H2, H3⟩ := H
    rcases H2.eq_or_lt with h' | h'
    · exact H1.ne' ((ha.orient_eq_zero_iff hp).2 (.inl h'.symm))
    rcases H3.eq_or_lt with h'' | h''
    · exact H1.ne' ((ha.orient_eq_zero_iff hp).2 (.inr h''))
    · exact lt_asymm H1 (ha.orient_neg h' h'')
  rcases hcase i with hi | ⟨hi, hi'⟩
  · rcases hcase j with hj | ⟨hj, hj'⟩
    · exact mul_nonneg hi hj
    · rcases hcase' i with h3 | h3 | h3
      · exact mul_nonneg_of_nonpos_of_nonpos h3 (ha.orient_neg hj hj').le
      · exact (h2 ⟨h3, hj, hj'⟩).elim
      · exact absurd (h3.trans hij) (lt_asymm hj')
  · rcases hcase' j with h3 | h3 | h3
    · exact mul_nonneg_of_nonpos_of_nonpos (ha.orient_neg hi hi').le h3
    · exact absurd (hi.trans hij) (lt_asymm h3)
    · exact (h1 ⟨hi, hi', h3⟩).elim

/-- Affine functions below a sum of functions `|orient|`, with equality at given points. -/
private theorem exists_support_of_sign (s : Finset (Diagonal (m + 2))) (Q : Finset (Fin (m + 2)))
    (h : ∀ q ∈ s, ∃ ε : ℝ, |ε| ≤ 1 ∧ ∀ i ∈ Q, ε * orient (a (firstEnd q)) (a (secondEnd q)) (a i) =
      |orient (a (firstEnd q)) (a (secondEnd q)) (a i)|) :
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ polygonHeight a s i) ∧ ∀ i ∈ Q, ℓ (a i) =
        polygonHeight a s i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => le_rfl, fun _ _ => rfl⟩
  | insert q s hq ih =>
    obtain ⟨ℓ, h1, h2⟩ := ih fun q' hq' => h q' (mem_insert_of_mem hq')
    obtain ⟨ε, hε, hεQ⟩ := h q (mem_insert_self q s)
    have hadd (i : Fin (m + 2)) : polygonHeight a (insert q s) i =
        |orient (a (firstEnd q)) (a (secondEnd q)) (a i)| + polygonHeight a s i := sum_insert hq
    refine ⟨ε • orient (a (firstEnd q)) (a (secondEnd q)) + ℓ, fun i => ?_, fun i hi => ?_⟩
    · rw [hadd]
      refine add_le_add ((le_abs_self _).trans ?_) (h1 i)
      change |ε * _| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hε
    · rw [hadd, ← h2 i hi, ← hεQ i hi]
      rfl

/-- **The two triangles at a diagonal of a triangulation.** -/
private theorem exists_quadrilateral {M : Triangulation m} {i j : ℕ} (h : IsArc M i j) (hij : i + 2 ≤ j)
    (hj : j ≤ m + 1) (h0 : (i, j) ≠ (0, m + 1)) : ∃ k l, i < k ∧ k < j ∧ IsArc M i k ∧ IsArc M k j ∧
      ((l < i ∧ IsArc M l i ∧ IsArc M l j) ∨ (j < l ∧ l ≤ m + 1 ∧ IsArc M i l ∧ IsArc M j l)) := by
  classical
  set r := bracket M
  have hc : r.IsChord i j := h.isChord
  have hex : ∃ k, i < k ∧ k < j ∧ r k = j := ⟨j - 1, by omega, by omega,
    le_antisymm (hc.2.2 _ (by omega) (by omega)) (by have := r.lt (j - 1); omega)⟩
  obtain ⟨hk, hmin⟩ := And.intro (Nat.find_spec hex) fun i => Nat.find_min (m := i) hex
  set k := Nat.find hex
  have hik : r.IsChord i k := ⟨hk.1, hk.2.1.le.trans hc.2.1, fun e he hek => by
    by_contra H
    have h1 := r.nested hek (not_le.1 H)
    have h2 := hc.2.2 e he (hek.trans hk.2.1)
    exact hmin e hek ⟨he, hek.trans hk.2.1, le_antisymm h2 (hk.2.2.ge.trans h1)⟩⟩
  have hkj : r.IsChord k j := by
    have := r.isChord_apply k
    rwa [hk.2.2] at this
  have him : i ≤ m := by omega
  rcases hc.2.1.eq_or_lt with h1 | h1
  · have hi0 : i ≠ 0 := by
      rintro rfl
      rw [r.zero] at h1
      exact h0 (by rw [h1])
    have h2 := BracketVector.isChord_leftEnd_apply (r := r) hi0 him
    rw [← h1] at h2
    exact ⟨k, r.leftEnd i, hk.1, hk.2.1, isArc_iff.2 hik, isArc_iff.2 hkj, .inl
      ⟨(BracketVector.leftEnd_spec hi0 him).1, isArc_iff.2 (BracketVector.isChord_leftEnd hi0 him),
        isArc_iff.2 h2⟩⟩
  · have h2 : r j ≤ r i := r.nested hc.1 h1
    refine ⟨k, r j, hk.1, hk.2.1, isArc_iff.2 hik, isArc_iff.2 hkj, .inr
      ⟨r.lt j, h2.trans (r.le him), isArc_iff.2 ⟨hc.1.trans (r.lt j), h2, fun e he hej => ?_⟩,
        isArc_iff.2 (r.isChord_apply j)⟩⟩
    rcases lt_trichotomy e j with h3 | rfl | h3
    · exact (hc.2.2 e he h3).trans (r.lt j).le
    · exact le_rfl
    · exact r.nested h3 hej

/-- **Every dissection of a convex polygon comes from a regular subdivision.** -/
theorem cellDiagonals_regularSubdivision (ha : IsConvexPolygon a)
    {N : Finset (Diagonal (m + 2))} (hN : IsDissection N) :
    cellDiagonals (regularSubdivision a (polygonHeight a N)) = N := by
  classical
  -- the diagonals of the dissection are cells
  have hsub (p : Diagonal (m + 2)) (hp : p ∈ N) :
      {firstEnd p, secondEnd p} ∈ (regularSubdivision a (polygonHeight a N)).cells := by
    have hpp := firstEnd_lt_secondEnd p
    obtain ⟨ℓ, h1, h2⟩ := exists_support_of_sign (a := a) (N.erase p) {firstEnd p, secondEnd p}
      fun q hq => by
        have hq := mem_of_mem_erase hq
        rcases mul_nonneg_iff.1 (ha.mul_orient_nonneg q hpp (hN q hq p hp) (hN p hp q hq)) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨1, by simp, fun i hi => ?_⟩
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · rw [one_mul, abs_of_nonneg h1]
          · rw [one_mul, abs_of_nonneg h2]
        · refine ⟨-1, by simp, fun i hi => ?_⟩
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · rw [neg_one_mul, abs_of_nonpos h1]
          · rw [neg_one_mul, abs_of_nonpos h2]
    have hadd (i : Fin (m + 2)) : polygonHeight a N i =
        |orient (a (firstEnd p)) (a (secondEnd p)) (a i)| + polygonHeight a (N.erase p) i :=
      (add_sum_erase _ _ hp).symm
    refine mem_regularSubdivision_iff.2 ⟨insert_nonempty _ _, ℓ, fun i => ?_, fun i =>
        ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [hadd]
      linarith [h1 i, abs_nonneg (orient (a (firstEnd p)) (a (secondEnd p)) (a i))]
    · have h3 := (ha.orient_eq_zero_iff hpp).2 (by simpa using hi)
      rw [hadd, h3, abs_zero, zero_add, h2 i hi]
    · rw [hadd] at hi
      have h3 := abs_nonneg (orient (a (firstEnd p)) (a (secondEnd p)) (a i))
      have h4 := (ha.orient_eq_zero_iff hpp).1 (abs_eq_zero.1 (le_antisymm (by linarith [h1 i]) h3))
      simpa using h4
  refine Subset.antisymm (fun p hp => ?_) fun p hp => mem_cellDiagonals.2 (hsub p hp)
  by_contra hpN
  have hpp := firstEnd_lt_secondEnd p
  have hpc := mem_cellDiagonals.1 hp
  -- the dissection with the diagonal `p` is contained in a triangulation
  have hD : IsDissection (insert p N) := by
    have h1 := isDissection_cellDiagonals ha (regularSubdivision a (polygonHeight a N))
    exact h1.mono (insert_subset hp fun q hq => mem_cellDiagonals.2 (hsub q hq))
  obtain ⟨M, hM⟩ := exists_triangulation_of_isDissection hD
  have hNM (q : Diagonal (m + 2)) (hq : q ∈ N) : q ∈ M.1 := hM (mem_insert_of_mem hq)
  obtain ⟨k', l', hik', hkj', hik, hkj, hl⟩ := exists_quadrilateral
      (isArc_of_mem (hM (mem_insert_self p N)))
    p.2.1 (Nat.lt_succ_iff.1 p.2.2.1) p.2.2.2
  set i := firstEnd p with hi
  set j := secondEnd p with hj
  have hj2 := j.2
  have hl' : l' < m + 2 := by
    rcases hl with hl | hl
    · have : l' < (i : ℕ) := hl.1
      have := i.2
      omega
    · omega
  have hkj'' : k' < (j : ℕ) := hkj'
  let k : Fin (m + 2) := ⟨k', by omega⟩
  let l : Fin (m + 2) := ⟨l', hl'⟩
  have hik2 : i < k := hik'
  have hkj2 : k < j := hkj'
  -- signs at the ends of an arc
  have hsign (q : Diagonal (m + 2)) (hq : q ∈ N) (u v : Fin (m + 2)) (h : IsArc M u v) :
      0 ≤ orient (a (firstEnd q)) (a (secondEnd q)) (a u) *
        orient (a (firstEnd q)) (a (secondEnd q)) (a v) :=
    ha.mul_orient_nonneg q h.lt ((isArc_of_mem (hNM q hq)).not_crosses h)
      (h.not_crosses (isArc_of_mem (hNM q hq)))
  obtain ⟨L, -, hL⟩ := exists_support_of_sign (a := a) N {i, j, k, l} fun q hq => by
    set o := fun c => orient (a (firstEnd q)) (a (secondEnd q)) (a c) with ho
    have h1 : 0 ≤ o i * o j := hsign q hq i j (isArc_of_mem (hM (mem_insert_self p N)))
    have h2 : 0 ≤ o i * o k := hsign q hq i k hik
    have h3 : 0 ≤ o j * o k := by rw [mul_comm]; exact hsign q hq k j hkj
    have h4 : 0 ≤ o i * o l ∧ 0 ≤ o j * o l := by
      rcases hl with ⟨-, h5, h6⟩ | ⟨-, -, h5, h6⟩
      · exact ⟨by rw [mul_comm]; exact hsign q hq l i h5, by rw [mul_comm]; exact hsign q hq l j h6⟩
      · exact ⟨hsign q hq i l h5, hsign q hq j l h6⟩
    have hne : o i ≠ 0 ∨ o j ≠ 0 := by
      by_contra H
      push Not at H
      have hqq := firstEnd_lt_secondEnd q
      have h5 := (ha.orient_eq_zero_iff hqq).1 H.1
      have h6 := (ha.orient_eq_zero_iff hqq).1 H.2
      refine hpN ?_
      have : p = q := by
        rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
        · exact (hpp.ne (h5.trans h6.symm)).elim
        · exact Subtype.ext (Prod.ext (congrArg Fin.val h5) (congrArg Fin.val h6))
        · exact absurd (h5 ▸ h6 ▸ hpp) (lt_asymm hqq)
        · exact (hpp.ne (h5.trans h6.symm)).elim
      exact this ▸ hq
    have key (e : ℝ) (he : e ≠ 0) (h : ∀ c ∈ ({i, j, k, l} : Finset _), 0 ≤ e * o c) :
        ∃ ε : ℝ, |ε| ≤ 1 ∧ ∀ c ∈ ({i, j, k, l} : Finset _), ε * o c = |o c| := by
      rcases lt_or_gt_of_ne he with he | he
      · exact ⟨-1, by simp, fun c hc => by
          rw [neg_one_mul, abs_of_nonpos (nonpos_of_mul_nonneg_right (h c hc) he)]⟩
      · exact ⟨1, by simp, fun c hc => by
          rw [one_mul, abs_of_nonneg (nonneg_of_mul_nonneg_right (h c hc) he)]⟩
    rcases hne with he | he
    · refine key _ he fun c hc => ?_
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact mul_self_nonneg _
      · exact h1
      · exact h2
      · exact h4.1
    · refine key _ he fun c hc => ?_
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rw [mul_comm]; exact h1
      · exact mul_self_nonneg _
      · exact h3
      · exact h4.2
  -- the crossing point of the diagonals of the quadrilateral
  obtain ⟨z, w, w', hw, hw', hwij, hwkl⟩ : ∃ (z : Plane) (w w' : Fin (m + 2) → ℝ), IsRep a w z ∧
      IsRep a w' z ∧ (∀ c, w c ≠ 0 ↔ c ∈ ({i, j} : Finset _)) ∧
        ∀ c, w' c ≠ 0 ↔ c ∈ ({k, l} : Finset _) := by
    rcases hl with ⟨hl, -⟩ | ⟨hl, -⟩
    · obtain ⟨z, w, w', hw, hw', h1, h2⟩ := ha.exists_crossing (i := l) hl hik2 hkj2
      exact ⟨z, w', w, hw', hw, h2, fun c => (h1 c).trans (by rw [pair_comm])⟩
    · exact ha.exists_crossing (l := l) hik2 hkj2 hl
  obtain ⟨-, ℓ, hℓ, hcell⟩ := mem_regularSubdivision_iff.1 hpc
  have h1 : ℓ z = L z := by
    rw [hw.affineMap_eq, hw.affineMap_eq]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    · have h2 := (hwij c).1 hc
      rw [(hcell c).1 h2, hL c (by
        rw [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl <;> simp)]
  have h2 : ∑ c, w' c * (L (a c) - ℓ (a c)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← hw'.affineMap_eq, ← hw'.affineMap_eq, h1, sub_self]
  have h3 := (sum_eq_zero_iff_of_nonneg fun c _ => by
    by_cases hc : w' c = 0
    · simp [hc]
    · have h4 := (hwkl c).1 hc
      rw [hL c (by
        rw [mem_insert, mem_singleton] at h4
        rcases h4 with rfl | rfl <;> simp)]
      exact mul_nonneg (hw'.nonneg c) (by linarith [hℓ c])).1 h2 k (mem_univ k)
  have h4 : ℓ (a k) = polygonHeight a N k := by
    have h5 := (mul_eq_zero.1 h3).resolve_left ((hwkl k).2 (mem_insert_self k _))
    rw [← hL k (by simp)]
    linarith
  have h5 := (hcell k).2 h4
  rw [mem_insert, mem_singleton] at h5
  exact h5.elim hik2.ne' hkj2.ne

/-- **All subdivisions of a convex polygon are regular.** -/
theorem IsConvexPolygon.isRegular (ha : IsConvexPolygon a) (hm : 1 ≤ m) (S : Subdivision a) :
    S.IsRegular :=
  have h := cellDiagonals_regularSubdivision ha (isDissection_cellDiagonals ha S)
  ⟨polygonHeight a (cellDiagonals S),
    le_antisymm ((le_iff_cellDiagonals ha hm).2 h.ge) ((le_iff_cellDiagonals ha hm).2 h.le)⟩

/-- **The regular subdivisions of a convex polygon are the dissections**, with the opposite order.
-/
noncomputable def polygonSubdivisionOrderIso (ha : IsConvexPolygon a) (hm : 1 ≤ m) :
    {S : Subdivision a // S.IsRegular} ≃o ({N : Finset (Diagonal (m + 2)) // IsDissection N})ᵒᵈ where
  toEquiv := Equiv.ofBijective
    (fun S => OrderDual.toDual ⟨cellDiagonals S.1, isDissection_cellDiagonals ha S.1⟩)
    ⟨fun S T h => by
      have h : cellDiagonals S.1 = cellDiagonals T.1 := congrArg (fun N => (OrderDual.ofDual N).1) h
      exact Subtype.ext (le_antisymm ((le_iff_cellDiagonals ha hm).2 h.ge)
        ((le_iff_cellDiagonals ha hm).2 h.le)),
    fun N => ⟨⟨regularSubdivision a (polygonHeight a (OrderDual.ofDual N).1), _, rfl⟩,
      congrArg OrderDual.toDual
        (Subtype.ext (cellDiagonals_regularSubdivision ha (OrderDual.ofDual N).2))⟩⟩
  map_rel_iff' {_ _} := (le_iff_cellDiagonals ha hm).symm

/-- **The secondary polytope of a convex polygon is an associahedron**: the secondary polytope of
the vertices of a convex `(m + 2)`-gon and the associahedron have isomorphic face posets. -/
noncomputable def secondaryPolygonOrderIso (μ : Measure Plane) [μ.IsAddHaarMeasure]
    (ha : IsConvexPolygon a) (hm : 1 ≤ m) :
    {F : Set (Fin (m + 2) → ℝ) // F ∈ PaperLib.polytopeFaces (secondaryPolytope μ a)} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)} :=
  (secondaryFaceOrderIso μ (ha.affineSpan_eq_top hm)).symm.trans
    ((polygonSubdivisionOrderIso ha hm).trans (associahedronFaceOrderIso hm))

end TopComb.Subdivisions
