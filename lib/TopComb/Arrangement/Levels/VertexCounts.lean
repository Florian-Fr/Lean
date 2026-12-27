module

public import TopComb.Arrangement.Levels.CellVertices
public import TopComb.Arrangement.Levels.Perturbation
public import TopComb.Probability.ConfigurationCounts

/-!
# Clarkson's theorem on levels

An arrangement of `n` nonvertical hyperplanes in dimension `d` has at most
`6 C(n, ⌊d/2⌋) (k + 1) ^ ⌈d/2⌉` vertices of level at most `k`, that is, vertices with at most `k`
hyperplanes strictly below them. The arrangement need not be simple.

For a simple arrangement the vertex `v` becomes a vertex of level zero in the arrangement of a
random sample of the hyperplanes if the `d` hyperplanes through `v` belong to the sample and none of
the hyperplanes below `v` does. The number of vertices of level zero is bounded by the number of
vertices of a cell. Arrangements that are not simple are perturbed.

## Main results

* `AffineArrangement.IsGeneralPosition.ncard_vertices_level_le_exp`: the bound for simple
  arrangements, with the constant `2 e`.
* `AffineArrangement.IsNonvertical.ncard_vertices_level_zero_le`: at most `2 C(n, ⌊d/2⌋)` vertices
  of level zero, for all arrangements.
* `AffineArrangement.IsNonvertical.ncard_vertices_level_le`: **Clarkson's theorem on levels** for
  all arrangements. The vertices are the faces of dimension zero;
  `AffineArrangement.IsNonvertical.ncard_vertex_points_level_le` is the version for points.
* `AffineArrangement.IsNonvertical.ncard_vertices_level_le_plane`: at most `3 (k + 1) n` vertices of
  level at most `k` in the plane.
* `AffineArrangement.IsGeneralPosition.ncard_vertices_level_mul_choose_le`: the inequality for
  random samples of size `r`.

## References

* K. L. Clarkson, P. W. Shor, *Applications of random sampling in computational geometry, II*,
  Discrete Comput. Geom. 4 (1989), 387–421.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.3.1.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {u v : V}

/-! ### Vertices as points -/

omit [IsStrictOrderedRing K] in
/-- The faces of dimension zero of a simple arrangement are the points on `d` hyperplanes. -/
theorem IsGeneralPosition.faceDim_signVector_eq_zero_iff (hf : IsGeneralPosition f) :
    faceDim f (signVector f v) = 0 ↔ (zeroIndices f v).card = finrank K V := by
  have h1 := hf.faceDim_add_card (σ := signVector f v) ⟨v, rfl⟩
  have h2 : (Finset.univ.filter fun i => signVector f v i = 0) = zeroIndices f v := by
    ext i
    rw [Finset.mem_filter_univ, signVector_eq_zero_iff, mem_zeroIndices]
  rw [h2] at h1
  omega

omit [IsStrictOrderedRing K] in
/-- A face of dimension zero is a point. -/
theorem injOn_signVector [FiniteDimensional K V] :
    Set.InjOn (signVector f) {x | faceDim f (signVector f x) = 0} := by
  intro x hx y _ h
  have h1 : (faceSpan f (signVector f x)).direction = ⊥ := Submodule.finrank_eq_zero.1 hx
  have h2 := AffineSubspace.vsub_mem_direction
    (faceSet_subset_faceSpan (f := f) (σ := signVector f x) rfl)
    (faceSet_subset_faceSpan (f := f) (σ := signVector f x) h.symm)
  rwa [h1, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h2

/-- Vertices as points and vertices as faces: for every property of the level there are as many
points `x` that form a face of dimension zero as faces of dimension zero. -/
theorem ncard_vertex_points [FiniteDimensional K V] (p : ℕ → Prop) :
    {x | faceDim f (signVector f x) = 0 ∧ p (level f u x)}.ncard =
      {σ ∈ faces f | faceDim f σ = 0 ∧ p (faceLevel f u σ)}.ncard := by
  have h : Set.InjOn (signVector f) {x | faceDim f (signVector f x) = 0 ∧ p (level f u x)} :=
    injOn_signVector.mono fun x hx => hx.1
  rw [← h.ncard_image]
  congr 1
  ext σ
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨x, rfl⟩, h1, level_eq_faceLevel (f := f) (u := u) (x := x) ▸ h2⟩
  · rintro ⟨⟨x, rfl⟩, h1, h2⟩
    exact ⟨x, ⟨h1, level_eq_faceLevel (f := f) (u := u) (x := x) ▸ h2⟩, rfl⟩

/-! ### Samples of a simple arrangement -/

section Sample

variable [DecidableEq ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] in
theorem IsGeneralPosition.restrict_val (hf : IsGeneralPosition f) (S : Finset ι) :
    IsGeneralPosition fun i : S => f i := hf.comp_injective Subtype.val_injective

omit [IsStrictOrderedRing K] in
/-- **Vertices that are active in a sample**: if the hyperplanes through `v` belong to `S` and the
hyperplanes strictly below `v` do not, then `v` is a vertex of level zero of the arrangement of the
hyperplanes in `S`. -/
theorem vertex_level_zero_of_subset {S : Finset ι} (h1 : zeroIndices f v ⊆ S)
    (h2 : Disjoint (below f u v) S) :
    (zeroIndices (fun i : S => f i) v).card = (zeroIndices f v).card ∧
      level (fun i : S => f i) u v = 0 := by
  constructor
  · rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_map, mem_zeroIndices, Function.Embedding.subtype_apply, Subtype.exists,
      exists_and_left, exists_prop]
    constructor
    · rintro ⟨j, h, hj, rfl⟩
      exact h
    · exact fun h => ⟨i, h, h1 (mem_zeroIndices.2 h), rfl⟩
  · rw [level_comp_val, Finset.disjoint_iff_inter_eq_empty.1 h2, Finset.card_empty]

omit [IsStrictOrderedRing K] in
/-- The number of the vertices of a set `I` that are active in the sample `S` is at most the number
of vertices of level zero of the arrangement of `S`. -/
private theorem card_active_le [FiniteDimensional K V] (hf : IsGeneralPosition f) {I : Finset V}
    (hI : ∀ v ∈ I, (zeroIndices f v).card = finrank K V) (S : Finset ι) :
    (I.filter fun v => zeroIndices f v ⊆ S ∧ Disjoint (below f u v) S).card ≤
      {v | (zeroIndices (fun i : S => f i) v).card = finrank K V ∧
        level (fun i : S => f i) u v = 0}.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun v hv => ?_) ((hf.restrict_val S).finite_vertices.subset
    fun v hv => hv.1)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
  obtain ⟨h4, h5⟩ := vertex_level_zero_of_subset (f := f) (u := u) h2 h3
  exact ⟨h4.trans (hI v h1), h5⟩

end Sample

namespace IsGeneralPosition

/-- **Clarkson's theorem for simple arrangements**: at most
`2 e C(n, ⌊d/2⌋) (k + 1) ^ ⌈d/2⌉` vertices have level at most `k`. -/
theorem ncard_vertices_level_le_exp [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hu : IsNonvertical f u) (k : ℕ) :
    ({v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.ncard : ℝ) ≤
      2 * Real.exp 1 * (Fintype.card ι).choose (finrank K V / 2) *
        (k + 1) ^ (finrank K V - finrank K V / 2) := by
  classical
  have hfin : {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.Finite :=
    hf.finite_vertices.subset fun v hv => hv.1
  have hI : ∀ v ∈ hfin.toFinset, (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k :=
    fun v hv => hfin.mem_toFinset.1 hv
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have h1 := FiniteSample.card_le_of_forall_card_le_choose (V := Finset.univ) (I := hfin.toFinset)
    (B := zeroIndices f) (L := below f u) (b := finrank K V) (k := k) (m := finrank K V / 2)
    (c := 2) (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
    (fun _ _ => disjoint_zeroIndices_below) (fun v hv => (hI v hv).1.le) (fun v hv => (hI v hv).2)
    (Nat.div_le_self _ _) fun S _ => by
      have h2 := (card_active_le (u := u) hf (fun v hv => (hI v hv).1) S).trans
        ((hf.restrict_val S).ncard_vertices_level_zero_le (hu.comp _))
      rw [Fintype.card_coe] at h2
      exact_mod_cast h2
  rw [Finset.card_univ, mul_comm (Real.exp 1)] at h1
  exact h1

/-- **Vertices of small level in the plane**: a simple arrangement of `n` nonvertical lines has at
most `e (k + 1) n` vertices of level at most `k`. -/
theorem ncard_vertices_level_le_exp_plane (hd : finrank K V = 2) (hf : IsGeneralPosition f)
    (hu : IsNonvertical f u) (k : ℕ) :
    ({v | (zeroIndices f v).card = 2 ∧ level f u v ≤ k}.ncard : ℝ) ≤
      Real.exp 1 * Fintype.card ι * (k + 1) := by
  classical
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have hfin : {v | (zeroIndices f v).card = 2 ∧ level f u v ≤ k}.Finite :=
    hf.finite_vertices.subset fun v hv => hv.1.trans hd.symm
  have hI : ∀ v ∈ hfin.toFinset, (zeroIndices f v).card = 2 ∧ level f u v ≤ k :=
    fun v hv => hfin.mem_toFinset.1 hv
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have h1 := FiniteSample.card_le_of_forall_card_le_choose (V := Finset.univ) (I := hfin.toFinset)
    (B := zeroIndices f) (L := below f u) (b := 2) (k := k) (m := 1)
    (c := 1) (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
    (fun _ _ => disjoint_zeroIndices_below) (fun v hv => (hI v hv).1.le) (fun v hv => (hI v hv).2)
    one_le_two fun S _ => by
      have h2 := card_active_le (u := u) hf (fun v hv => (hI v hv).1.trans hd.symm) S
      rw [hd] at h2
      have h3 := h2.trans ((hf.restrict_val S).ncard_vertices_level_zero_le_card hd (hu.comp _))
      rw [Fintype.card_coe] at h3
      rw [one_mul, Nat.choose_one_right]
      exact_mod_cast h3
  simpa using h1

omit [IsStrictOrderedRing K] in
/-- **The inequality for samples of size `r`**: let `M` be an upper bound for the numbers of
vertices of level zero in the arrangements of any `r ≥ d` of the hyperplanes. Then the number of
vertices of level at most `k` is at most `M / P(k)`, where `P(k) = C(n - d - k, r - d) / C(n, r)`.
-/
theorem ncard_vertices_level_mul_choose_le [FiniteDimensional K V] [DecidableEq ι]
    (hf : IsGeneralPosition f) {k r M : ℕ} (hr : finrank K V ≤ r)
    (hM : ∀ S : Finset ι, S.card = r → {v | (zeroIndices (fun i : S => f i) v).card = finrank K V ∧
      level (fun i : S => f i) u v = 0}.ncard ≤ M) :
    {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.ncard *
      (Fintype.card ι - finrank K V - k).choose (r - finrank K V) ≤
        M * (Fintype.card ι).choose r := by
  have hfin : {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.Finite :=
    hf.finite_vertices.subset fun v hv => hv.1
  have hI : ∀ v ∈ hfin.toFinset, (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k :=
    fun v hv => hfin.mem_toFinset.1 hv
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Finset.card_univ]
  exact FiniteSample.card_mul_choose_le (V := Finset.univ) (I := hfin.toFinset)
    (B := zeroIndices f) (L := below f u) (fun _ _ => Finset.subset_univ _)
    (fun _ _ => Finset.subset_univ _) (fun _ _ => disjoint_zeroIndices_below)
    (fun v hv => (hI v hv).1) (fun v hv => (hI v hv).2) hr fun S _ hS =>
      (card_active_le (u := u) hf (fun v hv => (hI v hv).1) S).trans (hM S hS)

end IsGeneralPosition

/-! ### All arrangements -/

/-- The set of the vertices of a simple arrangement, as faces and as points. -/
private theorem ncard_vertices_eq [FiniteDimensional K V] (hf : IsGeneralPosition f) (k : ℕ) :
    {σ ∈ faces f | faceDim f σ = 0 ∧ faceLevel f u σ ≤ k}.ncard =
      {v | (zeroIndices f v).card = finrank K V ∧ level f u v ≤ k}.ncard := by
  rw [← ncard_vertex_points fun m => m ≤ k]
  simp only [hf.faceDim_signVector_eq_zero_iff]

/-- **Vertices of level zero**: an arrangement of `n` nonvertical hyperplanes in dimension `d` has
at most `2 C(n, ⌊d/2⌋)` vertices of level zero. The arrangement need not be simple. -/
theorem IsNonvertical.ncard_vertices_level_zero_le [FiniteDimensional K V]
    (hu : IsNonvertical f u) : {σ ∈ faces f | faceDim f σ = 0 ∧ faceLevel f u σ = 0}.ncard ≤
      2 * (Fintype.card ι).choose (finrank K V / 2) := by
  obtain ⟨g, hg, hgu, h⟩ := exists_simple_forall_ncard_faces_level_le hu
  refine (h fun j m => j = 0 ∧ m = 0).trans ?_
  rw [← ncard_vertex_points fun m => m = 0]
  simp only [hg.faceDim_signVector_eq_zero_iff]
  exact hg.ncard_vertices_level_zero_le hgu

/-- **Clarkson's theorem on levels** (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 6.3.1).
An arrangement of `n` nonvertical hyperplanes in dimension `d` has at most
`6 C(n, ⌊d/2⌋) (k + 1) ^ ⌈d/2⌉` vertices of level at most `k`. The arrangement need not be simple.
-/
theorem IsNonvertical.ncard_vertices_level_le [FiniteDimensional K V] (hu : IsNonvertical f u)
    (k : ℕ) : {σ ∈ faces f | faceDim f σ = 0 ∧ faceLevel f u σ ≤ k}.ncard ≤
      6 * (Fintype.card ι).choose (finrank K V / 2) *
        (k + 1) ^ (finrank K V - finrank K V / 2) := by
  obtain ⟨g, hg, hgu, h⟩ := exists_simple_forall_ncard_faces_level_le hu
  refine (h fun j m => j = 0 ∧ m ≤ k).trans ?_
  rw [ncard_vertices_eq hg]
  have h1 := hg.ncard_vertices_level_le_exp hgu k
  have h2 := Real.exp_one_lt_three
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  refine h1.trans ?_
  gcongr
  linarith

/-- **Clarkson's theorem on levels**, for the points that are vertices of the arrangement. -/
theorem IsNonvertical.ncard_vertex_points_level_le [FiniteDimensional K V] (hu : IsNonvertical f u)
    (k : ℕ) : {x | faceDim f (signVector f x) = 0 ∧ level f u x ≤ k}.ncard ≤
      6 * (Fintype.card ι).choose (finrank K V / 2) *
        (k + 1) ^ (finrank K V - finrank K V / 2) := by
  rw [ncard_vertex_points fun m => m ≤ k]
  exact hu.ncard_vertices_level_le k

/-- **Vertices of small level in the plane**: an arrangement of `n` nonvertical lines has at most
`3 (k + 1) n` vertices of level at most `k`. -/
theorem IsNonvertical.ncard_vertices_level_le_plane (hd : finrank K V = 2) (hu : IsNonvertical f u)
    (k : ℕ) : {σ ∈ faces f | faceDim f σ = 0 ∧ faceLevel f u σ ≤ k}.ncard ≤
      3 * (k + 1) * Fintype.card ι := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨g, hg, hgu, h⟩ := exists_simple_forall_ncard_faces_level_le hu
  refine (h fun j m => j = 0 ∧ m ≤ k).trans ?_
  rw [ncard_vertices_eq hg, hd]
  have h1 := hg.ncard_vertices_level_le_exp_plane hd hgu k
  have h2 := Real.exp_one_lt_three
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  refine h1.trans ?_
  rw [mul_right_comm]
  gcongr

end TopComb.AffineArrangement
