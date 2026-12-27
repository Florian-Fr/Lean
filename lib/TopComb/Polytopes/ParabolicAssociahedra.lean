module

public import TopComb.Convex.Parabola
public import TopComb.Convex.TriangleAreas
public import TopComb.Polytopes.ParabolaTriangulations
public import TopComb.Subdivisions.SecondaryImages

/-!
# Associahedra in coordinates

Let `a i = (i, i ^ 2)` for `0 ≤ i ≤ n`, the vertices of a convex polygon, and let `p 0, …, p n` be
points of a vector space. The polytope `parabolaImage n p` is the convex hull of the vectors of the
triangulations of the polygon, `∑ area(i, j, k) • (p i + p j + p k)`, a linear image of the
secondary polytope of the polygon.

* `TopComb.Polytopes.parabolaImage_eq_convexHull`: the triangulations are given by binary trees.
* `TopComb.Polytopes.diagonalMinimum_le_treeVector`, `treeVector_diagonalForm_eq_iff`: the value of
  the functional of a diagonal `(i, j)` at the triangulations is at least `diagonalMinimum (j - i)`,
  with equality if and only if the triangulation contains the diagonal.
* `TopComb.Polytopes.sum_smul_mem_parabolaImage`: **these inequalities and three equations describe
  the polytope.**
* `TopComb.Polytopes.volume_real_convexHull_parabolaPoints`,
  `TopComb.Polytopes.setAverage_convexHull_parabolaPoints`: the area and the barycenter of the
  polygon.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.11 and Proposition 9.12.
* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
-/

@[expose] public section

namespace TopComb.Polytopes

open MeasureTheory Finset Module Convex TopComb.Subdivisions
open Set (range)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The points `(i, i ^ 2)` for `0 ≤ i ≤ n`. -/
noncomputable def parabolaPoints (n : ℕ) (i : Fin (n + 1)) : Plane := parabola i

/-- The points `(i, i ^ 2)` are the vertices of a convex polygon. -/
theorem isConvexPolygon_parabolaPoints (m : ℕ) :
    IsConvexPolygon (m := m) (parabolaPoints (m + 1)) :=
  isConvexPolygon_parabola m

/-- The convex hull of the points `∑ area(i, j, k) • (p i + p j + p k)` for the triangulations of
the polygon with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`. -/
noncomputable def parabolaImage (n : ℕ) (p : ℕ → V) : Set V :=
  secondaryImage volume (parabolaPoints n) fun i => p i

/-- The area of a triangle with vertices on the parabola. -/
theorem volume_real_triangle_parabola {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    volume.real (convexHull ℝ {parabola i, parabola j, parabola k}) = parabolaArea (i, j, k) := by
  have h := parabolaArea_pos (x := (i, j, k)) hij hjk
  rw [volume_real_convexHull_triangle, ← abs_of_pos h, ← abs_two (α := ℝ), ← abs_div]
  congr 1
  simp only [parabola_zero, parabola_one, parabolaArea]
  ring

/-! ### Triangulations and trees -/

open scoped Classical in
/-- The point of a triangulation as a sum over the triangles. -/
theorem gkzPoint_eq_sum_triangles {ι : Type*} [Fintype ι] {a : ι → Plane} (p : ι → V)
    {T : Subdivision a} (hT : T.IsTriangulation) :
    gkzPoint volume a p T = ∑ C with C ∈ T.cells ∧ C.card = 3,
      volume.real (convexHull ℝ (a '' (C : Set ι))) • ∑ i ∈ C, p i := by
  have h1 : gkzPoint volume a p T = ∑ C with C ∈ T.cells,
      volume.real (convexHull ℝ (a '' (C : Set ι))) • ∑ i ∈ C, p i := by
    simp_rw [gkzPoint, gkzVector, sum_smul, sum_filter, ite_and, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    split_ifs
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    · simp
  rw [h1, ← filter_filter]
  refine (sum_filter_of_ne fun C hC h => ?_).symm
  by_contra hcard
  refine h ?_
  rw [measureReal_def, measure_convexHull_eq_zero volume, ENNReal.toReal_zero, zero_smul]
  intro hspan
  have h2 : a '' (C : Set ι) = range fun i : C => a i := Set.image_eq_range a _
  rw [h2, (hT C (mem_filter.1 hC).2).affineSpan_eq_top_iff_card_eq_finrank_add_one,
    Fintype.card_coe, finrank_euclideanSpace_fin] at hspan
  exact hcard hspan

/-- **The point of the triangulation given by a tree** is the vector of the tree. -/
theorem gkzPoint_treeSubdivision {m : ℕ} (hm : 1 ≤ m) (p : ℕ → V) {t : BinaryTree Unit}
    (ht : t.numNodes = m) :
    gkzPoint volume (parabolaPoints (m + 1)) (fun i => p i) (treeSubdivision _ t) =
      treeVector p t 0 := by
  classical
  have ha := isConvexPolygon_parabolaPoints m
  rw [gkzPoint_eq_sum_triangles _ (isTriangulation_treeSubdivision ha hm ht), treeVector]
  symm
  have hex (x : ℕ × ℕ × ℕ) (hx : x ∈ triangles t 0) : ∃ i j k : Fin (m + 2), i < j ∧ j < k ∧
      x = ((i : ℕ), (j : ℕ), (k : ℕ)) := by
    have := le_of_mem_triangles hx
    exact ⟨⟨x.1, by omega⟩, ⟨x.2.1, by omega⟩, ⟨x.2.2, by omega⟩, this.2.1, this.2.2.1, rfl⟩
  let Φ : ℕ × ℕ × ℕ → Finset (Fin (m + 2)) := fun x =>
    univ.filter fun c => (c : ℕ) = x.1 ∨ (c : ℕ) = x.2.1 ∨ (c : ℕ) = x.2.2
  have hΦ (i j k : Fin (m + 2)) : Φ ((i : ℕ), (j : ℕ), (k : ℕ)) = {i, j, k} := by
    ext c
    simp [Φ, Fin.ext_iff]
  refine sum_nbij Φ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := hex x hx
    rw [hΦ, mem_filter]
    exact ⟨mem_univ _, (mem_treeSubdivision_iff ha hm ht hij hjk).2 hx,
      card_eq_three.2 ⟨i, j, k, hij.ne, (hij.trans hjk).ne, hjk.ne, rfl⟩⟩
  · intro x hx y hy hxy
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := hex x hx
    obtain ⟨i', j', k', hij', hjk', rfl⟩ := hex y hy
    rw [hΦ, hΦ] at hxy
    have h1 (c : Fin (m + 2)) : c = i ∨ c = j ∨ c = k ↔ c = i' ∨ c = j' ∨ c = k' := by
      simpa using Finset.ext_iff.1 hxy c
    have e1 := (h1 i).1 (.inl rfl)
    have e2 := (h1 j).1 (.inr (.inl rfl))
    have e3 := (h1 k).1 (.inr (.inr rfl))
    simp only [Fin.ext_iff, Fin.lt_def] at *
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
  · intro C hC
    obtain ⟨-, hC, hcard⟩ := mem_filter.1 (mem_coe.1 hC)
    let e := C.orderEmbOfFin hcard
    have hCe : C = {e 0, e 1, e 2} := by
      ext c
      have hc : c ∈ C ↔ c ∈ range e := by
        rw [← mem_coe]
        exact iff_of_eq (congrArg (c ∈ ·) (range_orderEmbOfFin C hcard).symm)
      rw [hc, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        fin_cases y
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
      · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    refine ⟨((e 0 : ℕ), (e 1 : ℕ), (e 2 : ℕ)), ?_, (hΦ _ _ _).trans hCe.symm⟩
    exact (mem_treeSubdivision_iff ha hm ht h01 h12).1 (hCe ▸ hC)
  · intro x hx
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := hex x hx
    rw [hΦ, coe_insert, coe_insert, coe_singleton, Set.image_insert_eq, Set.image_pair,
      sum_insert (by simp [hij.ne, (hij.trans hjk).ne]), sum_pair hjk.ne, ← add_assoc]
    congr 1
    exact (volume_real_triangle_parabola hij hjk).symm

/-- **The polytope is the convex hull of the vectors of the trees with `n - 1` nodes.** -/
theorem parabolaImage_eq_convexHull (hn : 2 ≤ n) (p : ℕ → V) :
    parabolaImage n p = convexHull ℝ ((fun t => treeVector p t 0) '' {t | t.numNodes + 1 = n}) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [parabolaImage, secondaryImage]
  congr 1
  rw [← (bijOn_treeSubdivision (isConvexPolygon_parabolaPoints m) hm).image_eq, Set.image_image]
  have : {t : BinaryTree Unit | t.numNodes + 1 = m + 1} = {t | t.numNodes = m} := by
    ext t; simp
  rw [this]
  exact Set.image_congr fun t ht => gkzPoint_treeSubdivision hm p ht

theorem treeVector_mem_parabolaImage (hn : 2 ≤ n) (p : ℕ → V) {t : BinaryTree Unit}
    (ht : t.numNodes + 1 = n) : treeVector p t 0 ∈ parabolaImage n p := by
  rw [parabolaImage_eq_convexHull hn]
  exact subset_convexHull ℝ _ ⟨t, ht, rfl⟩

theorem isPolytope_parabolaImage (n : ℕ) (p : ℕ → V) : IsPolytope (parabolaImage n p) :=
  isPolytope_secondaryImage _ _ _

/-- A lower bound for the vectors of the trees holds on the polytope. -/
theorem le_apply_of_mem_parabolaImage (hn : 2 ≤ n) {p : ℕ → V} (f : V →ₗ[ℝ] ℝ) {H : ℕ → ℝ}
    (hf : ∀ i ≤ n, f (p i) = H i) {c : ℝ} (hc : ∀ t, t.numNodes + 1 = n → c ≤ treeVector H t 0)
    {x : V} (hx : x ∈ parabolaImage n p) : c ≤ f x := by
  rw [parabolaImage_eq_convexHull hn] at hx
  refine convexHull_min (t := {x | c ≤ f x}) ?_ (convex_halfSpace_ge f.isLinear _) hx
  rintro _ ⟨t, ht, rfl⟩
  have ht : t.numNodes + 1 = n := ht
  rw [Set.mem_ofPred_eq, map_treeVector]
  exact (hc t ht).trans_eq (treeVector_congr fun i _ h => (hf i (by omega)).symm)

/-- An equation for the vectors of the trees holds on the polytope. -/
theorem apply_eq_of_mem_parabolaImage (hn : 2 ≤ n) {p : ℕ → V} (f : V →ₗ[ℝ] ℝ) {H : ℕ → ℝ}
    (hf : ∀ i ≤ n, f (p i) = H i) {c : ℝ} (hc : ∀ t, t.numNodes + 1 = n → treeVector H t 0 = c)
    {x : V} (hx : x ∈ parabolaImage n p) : f x = c := by
  refine le_antisymm (neg_le_neg_iff.1 ?_)
    (le_apply_of_mem_parabolaImage hn f hf (fun t ht => (hc t ht).ge) hx)
  refine le_apply_of_mem_parabolaImage hn (-f) (H := fun i => (-1) * H i)
    (fun i hi => by simp [hf i hi]) (fun t ht => ?_) hx
  rw [treeVector_mul, hc t ht, neg_one_mul]

/-! ### Moments of the triangulations with all vertices -/

theorem treeVector_one_zero {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    treeVector (fun _ => (1 : ℝ)) t 0 = 3 * (n + 1).choose 3 := by
  rw [treeVector_one, cast_choose_three, ← ht]
  push_cast
  ring

theorem treeVector_id_zero {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    treeVector (fun i => (i : ℝ)) t 0 = ((n : ℝ) ^ 4 - n ^ 2) / 4 := by
  rw [treeVector_id, ← ht]
  push_cast
  ring

theorem treeVector_sq_zero {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    treeVector (fun i => (i : ℝ) ^ 2) t 0 = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30 := by
  rw [treeVector_sq, ← ht]
  push_cast
  ring

/-! ### The functional of a diagonal -/

/-- The heights `diagonalForm i j` give the subdivision with the single diagonal `(i, j)`. -/
theorem cellDiagonals_diagonalForm {m : ℕ} (d : Diagonal (m + 2)) :
    cellDiagonals (regularSubdivision (parabolaPoints (m + 1))
      fun i => diagonalForm d.1.1 d.1.2 i) = {d} := by
  have ha := isConvexPolygon_parabolaPoints m
  have hd : IsDissection ({d} : Finset (Diagonal (m + 2))) := fun p hp q hq h => by
    rw [mem_singleton.1 hp, mem_singleton.1 hq] at h
    exact h.1.false
  have hij : (0 : ℝ) < (d.1.2 : ℝ) - d.1.1 := by
    have := d.2.1
    exact sub_pos.2 (by exact_mod_cast (by omega : d.1.1 < d.1.2))
  set o := orient (parabolaPoints (m + 1) (firstEnd d))
    (parabolaPoints (m + 1) (secondEnd d)) with ho
  have h : (fun i : Fin (m + 2) => diagonalForm d.1.1 d.1.2 i) = fun i =>
      (2 * ((d.1.2 : ℝ) - d.1.1))⁻¹ * polygonHeight (parabolaPoints (m + 1)) {d} i +
        (-(2 * ((d.1.2 : ℝ) - d.1.1))⁻¹ • o) (parabolaPoints (m + 1) i) := funext fun i => by
    have h1 : o (parabolaPoints (m + 1) i) =
        -(((d.1.2 : ℝ) - d.1.1) * (((i : ℝ) - d.1.1) * (d.1.2 - i))) := by
      rw [ho, orient_apply]
      simp only [parabolaPoints, parabola_zero, parabola_one, firstEnd, secondEnd]
      ring
    have h2 : polygonHeight (parabolaPoints (m + 1)) {d} i = |o (parabolaPoints (m + 1) i)| :=
      sum_singleton _ _
    have h3 : (-(2 * ((d.1.2 : ℝ) - d.1.1))⁻¹ • o) (parabolaPoints (m + 1) i) =
      -(2 * ((d.1.2 : ℝ) - d.1.1))⁻¹ * o (parabolaPoints (m + 1) i) := rfl
    rw [h2, h3, h1, abs_neg, abs_mul, abs_of_pos hij, diagonalForm]
    generalize ((i : ℝ) - d.1.1) * (d.1.2 - i) = u
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, max_eq_right hu]
      field_simp
      ring
    · rw [abs_of_nonpos hu, max_eq_left hu]
      field_simp
      ring
  rw [h, regularSubdivision_smul_add (by positivity)]
  exact cellDiagonals_regularSubdivision ha hd

private theorem lowerHullIntegral_diagonalForm {m : ℕ} (hm : 1 ≤ m) (d : Diagonal (m + 2)) :
    lowerHullIntegral volume (parabolaPoints (m + 1)) (fun i => diagonalForm d.1.1 d.1.2 i) =
      diagonalMinimum (d.1.2 - d.1.1) ∧ ∀ t, t.numNodes = m →
        (diagonalMinimum (d.1.2 - d.1.1) ≤ treeVector (diagonalForm d.1.1 d.1.2) t 0 ∧
          (treeVector (diagonalForm d.1.1 d.1.2) t 0 = diagonalMinimum (d.1.2 - d.1.1) ↔
            d.1 ∈ chords t 0)) := by
  have ha := isConvexPolygon_parabolaPoints m
  have hspan := ha.affineSpan_eq_top hm
  have hval {t : BinaryTree Unit} (ht : t.numNodes = m) :
      ∑ i, gkzVector volume (treeSubdivision (parabolaPoints (m + 1)) t) i *
        diagonalForm d.1.1 d.1.2 i = treeVector (diagonalForm d.1.1 d.1.2) t 0 := by
    rw [← gkzPoint_treeSubdivision hm _ ht]
    rfl
  have hmem {t : BinaryTree Unit} (ht : t.numNodes = m) :
      treeVector (diagonalForm d.1.1 d.1.2) t 0 = lowerHullIntegral volume (parabolaPoints (m + 1))
        (fun i => diagonalForm d.1.1 d.1.2 i) ↔ d.1 ∈ chords t 0 := by
    rw [← hval ht, lowerHullIntegral_eq_iff volume hspan (isTriangulation_treeSubdivision ha hm ht),
      le_iff_cellDiagonals ha hm, cellDiagonals_diagonalForm, singleton_subset_iff,
      cellDiagonals_treeSubdivision ha, mem_treeDiagonals]
  have hd : IsDissection ({d} : Finset (Diagonal (m + 2))) := fun p hp q hq h => by
    rw [mem_singleton.1 hp, mem_singleton.1 hq] at h
    exact h.1.false
  obtain ⟨s, hs, hds⟩ := hd.exists_subset_treeDiagonals
  have hds := mem_treeDiagonals.1 (hds (mem_singleton_self d))
  have h1 := (hmem hs).2 hds
  rw [treeVector_diagonalForm hds] at h1
  refine ⟨h1.symm, fun t ht => ⟨?_, ?_⟩⟩
  · rw [h1, ← hval ht]
    exact lowerHullIntegral_le volume (isTriangulation_treeSubdivision ha hm ht) _
  · rw [h1]
    exact hmem ht

/-- **The value of the functional of a diagonal at a triangulation** is smallest for the
triangulations that contain the diagonal; the side `(0, n)` is allowed. -/
theorem treeVector_diagonalForm_eq_iff {t : BinaryTree Unit} {i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j ≤ t.numNodes + 1) :
    treeVector (diagonalForm i j) t 0 = diagonalMinimum (j - i) ↔ (i, j) ∈ chords t 0 := by
  refine ⟨fun h => ?_, treeVector_diagonalForm⟩
  by_cases h0 : (i, j) = (0, t.numNodes + 1)
  · have := root_mem_chords (t := t) (by omega) 0
    rwa [zero_add, ← h0] at this
  · exact ((lowerHullIntegral_diagonalForm (m := t.numNodes) (by omega)
      ⟨(i, j), hij, by omega, h0⟩).2 t rfl).2.1 h

theorem diagonalMinimum_le_treeVector {t : BinaryTree Unit} {i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j ≤ t.numNodes + 1) : diagonalMinimum (j - i) ≤ treeVector (diagonalForm i j) t 0 := by
  by_cases h0 : (i, j) = (0, t.numNodes + 1)
  · have := root_mem_chords (t := t) (by omega) 0
    rw [zero_add, ← h0] at this
    exact (treeVector_diagonalForm this).ge
  · exact ((lowerHullIntegral_diagonalForm (m := t.numNodes) (by omega)
      ⟨(i, j), hij, by omega, h0⟩).2 t rfl).1

/-- For every diagonal there is a triangulation that contains it. -/
theorem exists_mem_chords {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ n) :
    ∃ t : BinaryTree Unit, t.numNodes + 1 = n ∧ (i, j) ∈ chords t 0 := by
  obtain ⟨t, ht, h⟩ := IsChordSet.exists_subset_chords (a := 0) (b := n) (N := {(i, j)})
    ⟨by simp only [mem_singleton, forall_eq]; omega, fun p hp q hq h => by
      rw [mem_singleton.1 hp, mem_singleton.1 hq] at h
      exact h.1.false⟩ (by omega)
  exact ⟨t, by omega, h (mem_singleton_self _)⟩

/-! ### The description by inequalities -/

theorem treeVector_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (H : κ → ℕ → ℝ)
    (t : BinaryTree Unit) (a : ℕ) : treeVector (fun i => ∑ q ∈ s, w q * H q i) t a =
      ∑ q ∈ s, w q * treeVector (H q) t a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [treeVector_zero]
  | insert q s hq ih => simp_rw [sum_insert hq, treeVector_add, ih, treeVector_mul]

/-- **The description of the polytope by equations and inequalities.** Let the sum of the
coefficients `y i`, their first and their second moment be the values for the triangulations, and
let the inequalities of all diagonals hold. Then `∑ y i • p i` belongs to the polytope. -/
theorem sum_smul_mem_parabolaImage (hn : 2 ≤ n) (p : ℕ → V) (y : Fin (n + 1) → ℝ)
    (h0 : ∑ i, y i = 3 * (n + 1).choose 3) (h1 : ∑ i, y i * (i : ℝ) = ((n : ℝ) ^ 4 - n ^ 2) / 4)
    (h2 : ∑ i, y i * (i : ℝ) ^ 2 = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30)
    (h3 : ∀ i j : ℕ, i + 2 ≤ j → j ≤ n → (i, j) ≠ (0, n) →
      diagonalMinimum (j - i) ≤ ∑ k, y k * diagonalForm i j k) :
    ∑ i, y i • p i ∈ parabolaImage n p := by
  by_contra hx
  have hP := isPolytope_parabolaImage n p
  obtain ⟨f, u, hfu, huf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hP.isCompact.isClosed hx
  obtain ⟨α, β, γ, N, w, hN, hN0, hw, hf⟩ := exists_eq_sum_diagonalForm (by omega : 0 < n)
    fun k => f (p k)
  obtain ⟨t, ht, hNt⟩ := hN.exists_subset_chords (by omega)
  rw [zero_add] at ht
  have h4 := huf _ (treeVector_mem_parabolaImage hn p ht)
  have h5 : f (treeVector p t 0) = treeVector (fun k => (α * 1 + β * (k : ℝ) + γ * (k : ℝ) ^ 2) +
      ∑ q ∈ N, w q * diagonalForm q.1 q.2 k) t 0 := by
    refine (map_treeVector (f : V →ₗ[ℝ] ℝ) p t 0).trans (treeVector_congr fun k _ hk => ?_)
    rw [mul_one]
    exact hf k (by omega)
  rw [treeVector_add, treeVector_add, treeVector_add, treeVector_mul, treeVector_mul,
    treeVector_mul, treeVector_sum, treeVector_one_zero ht, treeVector_id_zero ht,
    treeVector_sq_zero ht] at h5
  have h6 : f (∑ i, y i • p i) = α * ∑ i, y i + β * ∑ i, y i * (i : ℝ) +
      γ * ∑ i, y i * (i : ℝ) ^ 2 + ∑ q ∈ N, w q * ∑ k, y k * diagonalForm q.1 q.2 k := by
    simp_rw [map_sum, map_smul, smul_eq_mul, mul_sum]
    rw [sum_comm (s := N), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h7 : f (p i) = _ := hf i (Nat.lt_succ_iff.1 i.2)
    rw [h7, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun q _ => by ring
  have h7 : ∑ q ∈ N, w q * treeVector (diagonalForm q.1 q.2) t 0 ≤
      ∑ q ∈ N, w q * ∑ k, y k * diagonalForm q.1 q.2 k := by
    refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (hw q)
    have h8 := hN.le q hq
    rw [treeVector_diagonalForm (hNt hq)]
    exact h3 q.1 q.2 h8.2.1 h8.2.2 fun h => hN0 (h ▸ hq)
  rw [h0, h1, h2] at h6
  linarith

/-- The points with the same sum of the coefficients and the same moments form the affine hull. -/
theorem sum_smul_mem_affineSpan_parabolaImage (hn : 2 ≤ n) (p : ℕ → V) (y : Fin (n + 1) → ℝ)
    (h0 : ∑ i, y i = 3 * (n + 1).choose 3) (h1 : ∑ i, y i * (i : ℝ) = ((n : ℝ) ^ 4 - n ^ 2) / 4)
    (h2 : ∑ i, y i * (i : ℝ) ^ 2 = (6 * (n : ℝ) ^ 5 - 5 * n ^ 3 - n) / 30) :
    ∑ i, y i • p i ∈ affineSpan ℝ (parabolaImage n p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have ha := isConvexPolygon_parabolaPoints m
  obtain ⟨t, ht, -⟩ := exists_mem_chords (n := m + 1) (i := 0) (j := 2) (by omega) hn
  have ht' : t.numNodes = m := by omega
  set g := gkzVector volume (treeSubdivision (parabolaPoints (m + 1)) t) with hg
  have hgH (H : ℕ → ℝ) : ∑ i, g i * H i = treeVector H t 0 := by
    rw [← gkzPoint_treeSubdivision hm _ ht']
    rfl
  have hz : (y - g : Fin (m + 2) → ℝ) ∈ dependences (parabolaPoints (m + 1)) := by
    rw [mem_dependences]
    have e0 := hgH fun _ => 1
    have e1 := hgH fun i => (i : ℝ)
    have e2 := hgH fun i => (i : ℝ) ^ 2
    rw [treeVector_one_zero ht, ← h0] at e0
    rw [treeVector_id_zero ht, ← h1] at e1
    rw [treeVector_sq_zero ht, ← h2] at e2
    simp only [mul_one] at e0
    constructor
    · simp only [Pi.sub_apply, sum_sub_distrib]
      exact sub_eq_zero.2 e0.symm
    · ext l
      fin_cases l
      · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
        simpa [parabolaPoints, sub_eq_zero] using e1.symm
      · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
        simpa [parabolaPoints, sub_eq_zero] using e2.symm
  have hv := gkzPoint_treeSubdivision hm p ht'
  have h3 : ∑ i, (y - g) i • p i ∈ vectorSpan ℝ (parabolaImage (m + 1) p) := by
    rw [parabolaImage, vectorSpan_secondaryImage volume (ha.affineSpan_eq_top hm)]
    exact ⟨_, hz, Fintype.linearCombination_apply _ _ _⟩
  have h4 := AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan])
    (subset_affineSpan ℝ _ (treeVector_mem_parabolaImage hn p ht))
  convert h4 using 1
  rw [← hv, gkzPoint, vadd_eq_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, sub_smul, sub_add_cancel]

/-! ### Affinely independent points -/

section AffineIndependent

variable {p : ℕ → V}

/-- **The dimension** for affinely independent points. -/
theorem affineDim_parabolaImage (hn : 2 ≤ n) (hp : AffineIndependent ℝ fun i : Fin (n + 1) => p i) :
    affineDim (parabolaImage n p) + 2 = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := affineDim_secondaryImage volume
    ((isConvexPolygon_parabolaPoints m).affineSpan_eq_top (by omega)) hp
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at h
  rw [parabolaImage]
  omega

variable [FiniteDimensional ℝ V]

/-- **The vertices** for affinely independent points are the vectors of the trees. -/
theorem bijOn_treeVector_extremePoints (hn : 2 ≤ n)
    (hp : AffineIndependent ℝ fun i : Fin (n + 1) => p i) :
    Set.BijOn (fun t => treeVector p t 0) {t | t.numNodes + 1 = n}
      ((parabolaImage n p).extremePoints ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have ha := isConvexPolygon_parabolaPoints m
  have h1 := bijOn_gkzPoint_extremePoints volume (ha.affineSpan_eq_top hm) hp
  have h2 : {T : Subdivision (parabolaPoints (m + 1)) | T.IsRegular ∧ T.IsTriangulation} =
      {T | T.IsTriangulation} := Set.ext fun T => and_iff_right (ha.isRegular hm T)
  rw [h2] at h1
  have h3 : {t : BinaryTree Unit | t.numNodes + 1 = m + 1} = {t | t.numNodes = m} := by
    ext t; simp
  rw [h3]
  exact (h1.comp (bijOn_treeSubdivision ha hm)).congr fun t ht => gkzPoint_treeSubdivision hm p ht

/-- **The polytope is an associahedron** for affinely independent points. -/
theorem nonempty_orderIso_associahedron {m : ℕ} (hm : 1 ≤ m)
    (hp : AffineIndependent ℝ fun i : Fin (m + 1 + 1) => p i) :
    Nonempty ({F : Set V // F ∈ PaperLib.polytopeFaces (parabolaImage (m + 1) p)} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (associahedron m)}) :=
  ⟨secondaryImagePolygonOrderIso volume (isConvexPolygon_parabolaPoints m) hm hp⟩

/-- **The facets** for affinely independent points: they belong to the diagonals `(i, j)`, and the
functional of the diagonal has the value `diagonalMinimum (j - i)` on the facet. -/
theorem isFacet_parabolaImage_iff (hn : 2 ≤ n) (hp : AffineIndependent ℝ fun i : Fin (n + 1) => p i)
    (f : ℕ → ℕ → V →ₗ[ℝ] ℝ)
    (hf : ∀ i j k, i + 2 ≤ j → j ≤ n → k ≤ n → f i j (p k) = diagonalForm i j k) {F : Set V} :
    IsFacet (parabolaImage n p) F ↔ ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ (i, j) ≠ (0, n) ∧
      F = {x ∈ parabolaImage n p | f i j x = diagonalMinimum (j - i)} := by
  have hdim := affineDim_parabolaImage hn hp
  rcases hn.eq_or_lt with rfl | hn3
  · constructor
    · intro h
      have := h.2.2.2
      omega
    · rintro ⟨i, j, h1, h2, h3, -⟩
      exact (h3 (Prod.ext (by omega) (by omega))).elim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmin (i j : ℕ) (h1 : i + 2 ≤ j) (h2 : j ≤ m + 1) :
      {x ∈ parabolaImage (m + 1) p | ∀ y ∈ parabolaImage (m + 1) p, f i j x ≤ f i j y} =
        {x ∈ parabolaImage (m + 1) p | f i j x = diagonalMinimum (j - i)} := by
    have hle {x : V} (hx : x ∈ parabolaImage (m + 1) p) : diagonalMinimum (j - i) ≤ f i j x :=
      le_apply_of_mem_parabolaImage hn (f i j) (fun k hk => hf i j k h1 h2 hk)
        (fun t ht => diagonalMinimum_le_treeVector h1 (by omega)) hx
    obtain ⟨t, ht, hc⟩ := exists_mem_chords h1 h2
    have hval : f i j (treeVector p t 0) = diagonalMinimum (j - i) := by
      rw [map_treeVector, ← treeVector_diagonalForm hc]
      exact treeVector_congr fun k _ hk => hf i j k h1 h2 (by omega)
    ext x
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h y hy => h.trans_le (hle hy)⟩
    exact le_antisymm ((h _ (treeVector_mem_parabolaImage hn p ht)).trans_eq hval) (hle hx)
  have key := isFacet_secondaryImage_polygon_iff volume (isConvexPolygon_parabolaPoints m)
    (by omega) (p := fun i => p i) (show 1 ≤ affineDim (parabolaImage (m + 1) p) by omega)
    (fun d => f d.1.1 d.1.2) (fun d => by
      rw [← cellDiagonals_diagonalForm d]
      congr 2
      exact funext fun i => hf _ _ _ d.2.1 (Nat.lt_succ_iff.1 d.2.2.1) (Nat.lt_succ_iff.1 i.2))
    (F := F)
  refine key.trans ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    have h1 := d.2.2.1
    exact ⟨d.1.1, d.1.2, d.2.1, by omega, d.2.2.2, hmin _ _ d.2.1 (by omega)⟩
  · rintro ⟨i, j, h1, h2, h3, rfl⟩
    exact ⟨⟨(i, j), h1, by omega, h3⟩, (hmin i j h1 h2).symm⟩

end AffineIndependent

/-! ### The area and the barycenter of the polygon -/

private theorem moment_eq {m : ℕ} (hm : 1 ≤ m) (ℓ : Plane →ᵃ[ℝ] ℝ) (H : ℕ → ℝ)
    (hℓ : ∀ i : ℕ, ℓ (parabola i) = H i) {t : BinaryTree Unit} (ht : t.numNodes = m) :
    3 * ∫ x in convexHull ℝ (range (parabolaPoints (m + 1))), ℓ x = treeVector H t 0 := by
  have ha := isConvexPolygon_parabolaPoints m
  have hT := isTriangulation_treeSubdivision ha hm ht
  have h1 := sum_gkzVector_mul_eq volume hT fun i => ℓ (parabolaPoints (m + 1) i)
  have h2 : ∑ i, gkzVector volume (treeSubdivision (parabolaPoints (m + 1)) t) i *
      ℓ (parabolaPoints (m + 1) i) = treeVector H t 0 := by
    rw [← gkzPoint_treeSubdivision hm _ ht]
    exact sum_congr rfl fun i _ => by rw [parabolaPoints, hℓ]; rfl
  rw [h2, finrank_euclideanSpace_fin] at h1
  rw [h1]
  congr 1
  · norm_num
  · refine setIntegral_congr_fun (isCompact_convexHull_range _).measurableSet fun x hx => ?_
    exact ((treeSubdivision (parabolaPoints (m + 1)) t).isRep_coords hx).affineMap_eq ℓ

/-- **The area of the polygon** with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`. -/
theorem volume_real_convexHull_parabolaPoints (hn : 2 ≤ n) :
    volume.real (convexHull ℝ (range (parabolaPoints n))) = (n + 1).choose 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, -⟩ := exists_mem_chords (n := m + 1) (i := 0) (j := 2) (by omega) hn
  have h := moment_eq (by omega : 1 ≤ m) (AffineMap.const ℝ Plane 1) (fun _ => 1) (fun _ => rfl)
    (t := t) (by omega)
  rw [treeVector_one_zero ht] at h
  simp only [AffineMap.const_apply, setIntegral_const, smul_eq_mul, mul_one] at h
  linarith

/-- **The barycenter of the polygon** with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`. -/
theorem setAverage_convexHull_parabolaPoints (hn : 2 ≤ n) :
    ⨍ x in convexHull ℝ (range (parabolaPoints n)), x =
      !₂[(n : ℝ) / 2, (6 * (n : ℝ) ^ 2 + 1) / 15] := by
  have hV := volume_real_convexHull_parabolaPoints hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, -⟩ := exists_mem_chords (n := m + 1) (i := 0) (j := 2) (by omega) hn
  have hint : IntegrableOn (fun x : Plane => x) (convexHull ℝ (range (parabolaPoints (m + 1)))) :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_convexHull_range _)
  have hcoord (l : Fin 2) (H : ℕ → ℝ) (hH : ∀ i : ℕ, parabola i l = H i) :
      3 * (∫ x in convexHull ℝ (range (parabolaPoints (m + 1))), x) l = treeVector H t 0 := by
    rw [← moment_eq (by omega : 1 ≤ m)
      (EuclideanSpace.proj l : Plane →L[ℝ] ℝ).toLinearMap.toAffineMap H hH (t := t) (by omega)]
    congr 1
    exact ((EuclideanSpace.proj l : Plane →L[ℝ] ℝ).integral_comp_comm hint).symm
  have h0 := hcoord 0 (fun i => (i : ℝ)) fun i => rfl
  have h1 := hcoord 1 (fun i => (i : ℝ) ^ 2) fun i => rfl
  rw [treeVector_id_zero ht] at h0
  rw [treeVector_sq_zero ht] at h1
  have hpos : (0 : ℝ) < ((m + 1 + 1).choose 3 : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [setAverage_eq, hV]
  clear hint hcoord
  generalize ∫ x in convexHull ℝ (range (parabolaPoints (m + 1))), x = I at h0 h1 ⊢
  have hc := cast_choose_three (m + 1)
  ext l
  fin_cases l
  · change ((m + 1 + 1).choose 3 : ℝ)⁻¹ * I 0 = ((m + 1 : ℕ) : ℝ) / 2
    rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', hc]
    linear_combination h0 / 3
  · change ((m + 1 + 1).choose 3 : ℝ)⁻¹ * I 1 = (6 * ((m + 1 : ℕ) : ℝ) ^ 2 + 1) / 15
    rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', hc]
    linear_combination h1 / 3

end TopComb.Polytopes
