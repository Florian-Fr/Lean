module

public import TopComb.Convex.VertexFacetProduct
public import TopComb.Polytopes.CubeSymmetries
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The convex hull of the normalized sign vectors

Let `B_m` be the set of the unit vectors `v / ‖v‖`, where `v` runs through the nonzero vectors with
coordinates in `{-1, 0, 1}`, and let `C_m` be its convex hull. The facets of the polytope `C_m` are
the images of one simplex under the symmetries of the cube. The vertices of this simplex are the
vectors `v_k = (e₀ + ⋯ + e_k) / √(k + 1)` for `k < m`, and `u = (√(i + 1) - √i)_{i < m}` is
an outer normal vector with `⟪u, v_k⟫ = 1`.

The coordinates are numbered from `0`, so that `v_k` is the vector `v_{k + 1}` of the source.

## Main definitions

* `TopComb.normalizedSignVectors m`, `TopComb.signVectorHull m`: the sets `B_m` and `C_m`.
* `TopComb.prefixVector k`, `TopComb.prefixSimplex m`: the vectors `v_k` and their convex hull.
* `TopComb.prefixNormal m`: the normal vector `u`.

## Main results

* `TopComb.image_signVectorHull`: `C_m` is invariant under the symmetries of the cube.
* `TopComb.inner_prefixNormal_eq_one_iff`: on `B_m` the function `⟪u, ·⟫` is at most `1`, with
  equality exactly for the vectors `v_k`.
* `TopComb.linearIndependent_prefixVector`, `TopComb.prefixSimplex_mem_polytopeFacets`: the vectors
  `v_k` are linearly independent, and they span a facet.
* `TopComb.eq_sum_smul_prefixVector`: the expansion of a vector in the basis of the `v_k`.
* `TopComb.polytopeFacets_signVectorHull`: every facet is the image of this facet under a symmetry
  of the cube.

## References

* I. Bárány, N. Simányi, *A Note on the Size of the Largest Ball Inside a Convex Polytope*,
  arXiv:math/0505301
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace TopComb

variable {m : ℕ}

/-! ### Definitions -/

/-- The set `B_m` of the unit vectors in the directions of the nonzero vectors with coordinates in
`{-1, 0, 1}`. -/
noncomputable def normalizedSignVectors (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  (fun v => ‖v‖⁻¹ • v) '' {v | v ≠ 0 ∧ ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1}

/-- The convex hull `C_m` of the normalized sign vectors. -/
noncomputable def signVectorHull (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  convexHull ℝ (normalizedSignVectors m)

/-- The unit vector `(e₀ + ⋯ + e_k) / √(k + 1)`. -/
noncomputable def prefixVector (k : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => if i ≤ k then (√((k : ℝ) + 1))⁻¹ else 0

/-- The convex hull of the vectors `(e₀ + ⋯ + e_k) / √(k + 1)` for `k < m`. -/
noncomputable def prefixSimplex (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  convexHull ℝ (Set.range prefixVector)

/-- The vector with the coordinates `√(i + 1) - √i`. -/
noncomputable def prefixNormal (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => √((i : ℝ) + 1) - √i

/-! ### Symmetry -/

theorem finite_normalizedSignVectors (m : ℕ) : (normalizedSignVectors m).Finite := by
  refine Set.Finite.image _ (Set.Finite.subset
    ((Set.Finite.pi' fun _ : Fin m => Set.toFinite ({-1, 0, 1} : Set ℝ)).image (WithLp.toLp 2)) ?_)
  exact fun v hv => ⟨v.ofLp, fun i => by simpa using hv.2 i, rfl⟩

theorem norm_eq_one_of_mem_normalizedSignVectors {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ normalizedSignVectors m) : ‖b‖ = 1 := by
  obtain ⟨v, hv, rfl⟩ := hb
  simpa using norm_smul_inv_norm (𝕜 := ℝ) hv.1

private theorem map_mem_normalizedSignVectors
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ normalizedSignVectors m) :
    g b ∈ normalizedSignVectors m := by
  obtain ⟨v, ⟨hv0, hv⟩, rfl⟩ := hb
  refine ⟨g v, ⟨by simpa using hv0, ?_⟩, by simp⟩
  obtain ⟨σ, ε, rfl⟩ := mem_cubeSymmetries_iff.1 hg
  intro i
  rcases Int.units_eq_one_or (ε i) with h | h <;> rcases hv (σ.symm i) with h' | h' | h' <;>
    simp [h, h']

/-- The set of the normalized sign vectors is invariant under the symmetries of the cube (Lemma 1 of
arXiv:math/0505301). -/
theorem image_normalizedSignVectors
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    g '' normalizedSignVectors m = normalizedSignVectors m := by
  refine Set.Subset.antisymm ?_ fun b hb => ⟨g.symm b, ?_, by simp⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact map_mem_normalizedSignVectors hg hb
  · exact map_mem_normalizedSignVectors ((cubeSymmetries m).inv_mem hg) hb

/-- The convex hull of the normalized sign vectors is invariant under the symmetries of the cube
(Lemma 1 of arXiv:math/0505301). -/
theorem image_signVectorHull
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    g '' signVectorHull m = signVectorHull m := by
  have h := g.toLinearEquiv.toLinearMap.image_convexHull (normalizedSignVectors m)
  exact h.trans (congrArg (convexHull ℝ) (image_normalizedSignVectors hg))

theorem map_mem_signVectorHull
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ signVectorHull m) : g x ∈ signVectorHull m :=
  image_signVectorHull hg ▸ Set.mem_image_of_mem g hx

theorem neg_mem_signVectorHull {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ signVectorHull m) :
    -x ∈ signVectorHull m := by
  refine map_mem_signVectorHull (g := LinearIsometryEquiv.neg ℝ) ?_ hx
  refine mem_cubeSymmetries_iff.2 ⟨1, fun _ => -1, ?_⟩
  refine LinearIsometryEquiv.ext fun y => ?_
  ext i
  simp [show (Equiv.symm (1 : Equiv.Perm (Fin m))) i = i from rfl]

/-! ### The normal vector -/

private theorem sqrt_sub_sqrt_lt {a b : ℕ} (h : a < b) :
    √((b : ℝ) + 1) - √b < √((a : ℝ) + 1) - √a := by
  have key (c : ℕ) : √((c : ℝ) + 1) - √c = (√((c : ℝ) + 1) + √c)⁻¹ := by
    have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (c : ℝ) + 1)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) c)
    have h3 : 0 < √((c : ℝ) + 1) := by positivity
    have h4 := Real.sqrt_nonneg (c : ℝ)
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination h1 - h2
  rw [key, key]
  have h' : (a : ℝ) < b := by exact_mod_cast h
  gcongr

/-- A sum of `c` numbers of the form `√(i + 1) - √i` is at most `√c`, with equality only for the
indices `0, …, c - 1`. -/
private theorem sum_sqrt_sub_sqrt_le (s : Finset ℕ) :
    ∑ i ∈ s, (√((i : ℝ) + 1) - √i) ≤ √(s.card : ℝ) ∧
      (∑ i ∈ s, (√((i : ℝ) + 1) - √i) = √(s.card : ℝ) → s = Finset.range s.card) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have hle : s.card ≤ a := by
      simpa using Finset.card_le_card fun x hx => Finset.mem_range.2 (ha x hx)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
    push_cast
    rcases hle.eq_or_lt with h | h
    · refine ⟨by rw [← h]; linarith [ih.1], fun h1 => ?_⟩
      have h2 := ih.2 (by rw [← h] at h1; linarith)
      rw [Finset.range_add_one, h2, Finset.card_range, h]
    · have h1 := sqrt_sub_sqrt_lt h
      exact ⟨by linarith [ih.1], fun h2 => absurd h2 (by linarith [ih.1])⟩

private theorem prefixNormal_pos (i : Fin m) : 0 < prefixNormal m i :=
  sub_pos.2 (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (lt_add_one _))

private theorem sum_ite_le (k : Fin m) (f : ℕ → ℝ) :
    ∑ i : Fin m, (if i ≤ k then f i else 0) = ∑ i ∈ Finset.range (k + 1), f i := by
  have h := Fin.sum_univ_eq_sum_range (fun i => if i ≤ (k : ℕ) then f i else 0) m
  simp only [Fin.val_fin_le] at h
  rw [h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The normal vector has the inner product `1` with the vectors `(e₀ + ⋯ + e_k) / √(k + 1)`
(equation (1) of arXiv:math/0505301). -/
theorem inner_prefixNormal_prefixVector (k : Fin m) : ⟪prefixNormal m, prefixVector k⟫ = 1 := by
  have h1 : ⟪prefixNormal m, prefixVector k⟫ =
      ∑ i : Fin m, if i ≤ k then (√((k : ℝ) + 1))⁻¹ * (√((i : ℕ) + 1 : ℝ) - √(i : ℕ)) else 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, prefixNormal, prefixVector,
      ite_mul, zero_mul]
  have h2 := Finset.sum_range_sub (fun i : ℕ => √(i : ℝ)) (k + 1)
  push_cast at h2
  rw [h1, sum_ite_le k fun i => (√((k : ℝ) + 1))⁻¹ * (√((i : ℝ) + 1) - √(i : ℝ)),
    ← Finset.mul_sum, h2, Real.sqrt_zero, sub_zero]
  exact inv_mul_cancel₀ (by positivity)

theorem prefixVector_mem (k : Fin m) : prefixVector k ∈ normalizedSignVectors m := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => if i ≤ k then 1 else 0
  have hn : ‖v‖ = √((k : ℝ) + 1) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have h := sum_ite_le k fun _ => 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    push_cast at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ k <;> simp [v, hi]
  refine ⟨v, ⟨fun h => ?_, fun i => ?_⟩, ?_⟩
  · rw [h, norm_zero] at hn
    exact absurd hn (by positivity)
  · by_cases hi : i ≤ k <;> simp [v, hi]
  · ext i
    change ‖v‖⁻¹ * v i = _
    rw [hn]
    by_cases hi : i ≤ k <;> simp [v, hi, prefixVector]

private theorem inner_prefixNormal_aux {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ normalizedSignVectors m) :
    ⟪prefixNormal m, b⟫ ≤ 1 ∧ (⟪prefixNormal m, b⟫ = 1 → ∃ k, prefixVector k = b) := by
  classical
  obtain ⟨v, ⟨hv0, hv⟩, rfl⟩ := hb
  let s : Finset (Fin m) := Finset.univ.filter fun i => v i ≠ 0
  let t : Finset ℕ := s.map Fin.valEmbedding
  have hn : ‖v‖ = √(t.card : ℝ) := by
    rw [EuclideanSpace.norm_eq, Finset.card_map, Finset.card_filter]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hv i with h | h | h <;> simp [h]
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hterm (i : Fin m) : prefixNormal m i * v i ≤ if v i ≠ 0 then prefixNormal m i else 0 := by
    have := prefixNormal_pos i
    rcases hv i with h | h | h <;> simp [h]
    linarith
  have hsum : ∑ i, (if v i ≠ 0 then prefixNormal m i else 0) =
      ∑ i ∈ t, (√((i : ℝ) + 1) - √i) := by
    rw [Finset.sum_map, Finset.sum_filter]
    rfl
  have hinner : ⟪prefixNormal m, v⟫ = ∑ i, prefixNormal m i * v i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have h1 : ⟪prefixNormal m, v⟫ ≤ ∑ i ∈ t, (√((i : ℝ) + 1) - √i) := by
    rw [hinner, ← hsum]
    exact Finset.sum_le_sum fun i _ => hterm i
  obtain ⟨h2, h3⟩ := sum_sqrt_sub_sqrt_le t
  rw [← hn] at h2 h3
  simp only [real_inner_smul_right]
  rw [inv_mul_le_iff₀ hpos, mul_one, inv_mul_eq_one₀ hpos.ne']
  refine ⟨h1.trans h2, fun h => ?_⟩
  have ht := h3 (h2.antisymm (h ▸ h1))
  have hc : 0 < t.card := by
    rw [hn] at hpos
    exact_mod_cast Real.sqrt_pos.1 hpos
  have hmem (i : Fin m) : v i ≠ 0 ↔ (i : ℕ) < t.card := by
    rw [← Finset.mem_range, ← ht]
    simp only [t, s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨a, h, ha⟩ => Fin.ext ha ▸ h⟩
  have hcm : t.card ≤ m := by
    rw [Finset.card_map]
    exact s.card_le_univ.trans_eq (Fintype.card_fin m)
  have hone (i : Fin m) (hi : v i ≠ 0) : v i = 1 := by
    have h4 : ∑ i, prefixNormal m i * v i = ∑ i, if v i ≠ 0 then prefixNormal m i else 0 := by
      rw [← hinner, hsum]
      exact h1.antisymm (h ▸ h2)
    have h5 := (Finset.sum_eq_sum_iff_of_le fun i _ => hterm i).1 h4 i (Finset.mem_univ i)
    rw [ite_eq_left (by exact hi)] at h5
    exact (mul_eq_left₀ (prefixNormal_pos i).ne').1 h5
  refine ⟨⟨t.card - 1, by omega⟩, ?_⟩
  ext i
  have hcast : ((t.card - 1 : ℕ) : ℝ) + 1 = t.card := by
    exact_mod_cast Nat.sub_add_cancel hc
  change (if i ≤ ⟨t.card - 1, _⟩ then (√(((t.card - 1 : ℕ) : ℝ) + 1))⁻¹ else 0) = ‖v‖⁻¹ * v i
  rw [hcast, ← hn]
  by_cases hi : v i = 0
  · have := (hmem i).not.1 (not_not.2 hi)
    rw [ite_eq_right (by change ¬ (i : ℕ) ≤ t.card - 1; omega), hi, mul_zero]
  · have := (hmem i).1 hi
    rw [ite_eq_left (by change (i : ℕ) ≤ t.card - 1; omega), hone i hi, mul_one]

/-- On the normalized sign vectors the function `⟪u, ·⟫` is at most `1`, where
`u = (√(i + 1) - √i)`. -/
theorem inner_prefixNormal_le_one {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ normalizedSignVectors m) : ⟪prefixNormal m, b⟫ ≤ 1 :=
  (inner_prefixNormal_aux hb).1

/-- On the normalized sign vectors the maximum of the function `⟪u, ·⟫` is attained exactly at the
vectors `(e₀ + ⋯ + e_k) / √(k + 1)` (proof of Lemma 2 of arXiv:math/0505301). -/
theorem inner_prefixNormal_eq_one_iff {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ normalizedSignVectors m) :
    ⟪prefixNormal m, b⟫ = 1 ↔ b ∈ Set.range prefixVector :=
  ⟨(inner_prefixNormal_aux hb).2, by
    rintro ⟨k, rfl⟩
    exact inner_prefixNormal_prefixVector k⟩

theorem inner_prefixNormal_le_one_of_mem {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ signVectorHull m) : ⟪prefixNormal m, x⟫ ≤ 1 :=
  convexHull_min (fun _ hb => inner_prefixNormal_le_one hb)
    (convex_halfSpace_le (innerₛₗ ℝ (prefixNormal m)).isLinear 1) hx

theorem inner_map_prefixNormal_le_one
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ signVectorHull m) :
    ⟪g (prefixNormal m), x⟫ ≤ 1 := by
  have h := inner_prefixNormal_le_one_of_mem
    (map_mem_signVectorHull ((cubeSymmetries m).inv_mem hg) hx)
  rwa [← LinearIsometryEquiv.inner_map_map g, show g (g⁻¹ x) = x from g.apply_symm_apply x] at h

/-! ### The basis -/

/-- **Expansion in the basis of the prefix vectors.** The coefficient of
`(e₀ + ⋯ + e_k) / √(k + 1)` in `w` is `√(k + 1) (w k - w (k + 1))`, where `w m` is read as `0`
(proof of Lemma 3 of arXiv:math/0505301). -/
theorem eq_sum_smul_prefixVector (w : EuclideanSpace ℝ (Fin m)) :
    w = ∑ k : Fin m, (√((k : ℝ) + 1) *
      (w k - if h : (k : ℕ) + 1 < m then w ⟨k + 1, h⟩ else 0)) • prefixVector k := by
  let W : ℕ → ℝ := fun i => if h : i < m then w ⟨i, h⟩ else 0
  have hW (i : Fin m) : W i = w i := by simp [W]
  ext i
  have h1 : (∑ k : Fin m, (√((k : ℝ) + 1) *
      (w k - if h : (k : ℕ) + 1 < m then w ⟨k + 1, h⟩ else 0)) • prefixVector k) i =
      ∑ k : Fin m, if (i : ℕ) ≤ (k : ℕ) then W k - W (k + 1) else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (√((k : ℝ) + 1) * (w k - W (k + 1))) * (if i ≤ k then (√((k : ℝ) + 1))⁻¹ else 0) = _
    rw [← hW k]
    by_cases h : i ≤ k
    · rw [ite_eq_left h, ite_eq_left (Fin.le_def.1 h)]
      field_simp
    · rw [ite_eq_right h, ite_eq_right (Fin.le_def.not.1 h), mul_zero]
  have h2 (n : ℕ) (hn : (i : ℕ) ≤ n) :
      ∑ k ∈ Finset.range n, (if (i : ℕ) ≤ k then W k - W (k + 1) else 0) = W i - W n := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact Finset.sum_eq_zero fun k hk => ite_eq_right (not_le.2 (Finset.mem_range.1 hk))
    | succ n hn ih => rw [Finset.sum_range_succ, ih, ite_eq_left hn]; ring
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) ≤ k then W k - W (k + 1) else 0) m,
    h2 m i.2.le, hW]
  simp [W]

theorem span_range_prefixVector (m : ℕ) :
    Submodule.span ℝ (Set.range (prefixVector (m := m))) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  rw [eq_sum_smul_prefixVector w]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- The vectors `(e₀ + ⋯ + e_k) / √(k + 1)` are linearly independent (Lemma 2 of
arXiv:math/0505301). -/
theorem linearIndependent_prefixVector (m : ℕ) :
    LinearIndependent ℝ (prefixVector (m := m)) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (span_range_prefixVector m).ge (by simp)

/-- A vector with nonincreasing nonnegative coordinates is a nonnegative combination of the vectors
`(e₀ + ⋯ + e_k) / √(k + 1)`, and the sum of the coefficients is its inner product with `u`. -/
theorem exists_nonneg_combination_prefixVector {w : EuclideanSpace ℝ (Fin m)} (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) : ∃ c : Fin m → ℝ, (∀ k, 0 ≤ c k) ∧
      ∑ k, c k • prefixVector k = w ∧ ∑ k, c k = ⟪prefixNormal m, w⟫ := by
  refine ⟨_, fun k => ?_, (eq_sum_smul_prefixVector w).symm, ?_⟩
  · refine mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 ?_)
    split_ifs with h
    · exact hw (Fin.le_def.2 (Nat.le_succ _))
    · exact hw0 k
  · conv_rhs => rw [eq_sum_smul_prefixVector w]
    simp only [inner_sum, real_inner_smul_right, inner_prefixNormal_prefixVector, mul_one]

/-- A vector with nonincreasing nonnegative coordinates and `⟪u, w⟫ = 1` lies in the simplex of the
vectors `(e₀ + ⋯ + e_k) / √(k + 1)`. -/
theorem mem_prefixSimplex {w : EuclideanSpace ℝ (Fin m)} (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) (h : ⟪prefixNormal m, w⟫ = 1) : w ∈ prefixSimplex m := by
  obtain ⟨c, hc, h1, h2⟩ := exists_nonneg_combination_prefixVector hw hw0
  rw [← h1]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hc k) (h2.trans h) fun k _ =>
    subset_convexHull ℝ _ (Set.mem_range_self k)

/-! ### Facets -/

theorem prefixSimplex_subset (m : ℕ) : prefixSimplex m ⊆ signVectorHull m :=
  convexHull_mono (Set.range_subset_iff.2 prefixVector_mem)

theorem signVectorHull_nonempty (hm : 0 < m) : (signVectorHull m).Nonempty :=
  ⟨_, subset_convexHull ℝ _ (prefixVector_mem ⟨0, hm⟩)⟩

theorem zero_mem_signVectorHull (hm : 0 < m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ signVectorHull m := by
  obtain ⟨x, hx⟩ := signVectorHull_nonempty hm
  have h := (convex_convexHull ℝ _) hx (neg_mem_signVectorHull hx)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at h

private theorem isExposed_inner_eq_one {n : EuclideanSpace ℝ (Fin m)}
    (hn : ∀ x ∈ signVectorHull m, ⟪n, x⟫ ≤ 1) :
    IsExposed ℝ (signVectorHull m) {x ∈ signVectorHull m | ⟪n, x⟫ = 1} := by
  rintro ⟨x, hx⟩
  refine ⟨innerSL ℝ n, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, innerSL_apply_apply]
  exact and_congr_right fun hy => ⟨fun h z hz => (hn z hz).trans_eq h.symm,
    fun h => (hn y hy).antisymm (hx.2 ▸ h x hx.1)⟩

/-- The simplex of the vectors `(e₀ + ⋯ + e_k) / √(k + 1)` is the face of `C_m` with the outer
normal vector `u = (√(i + 1) - √i)` (Lemma 2 of arXiv:math/0505301). -/
theorem prefixSimplex_eq (m : ℕ) :
    prefixSimplex m = {x ∈ signVectorHull m | ⟪prefixNormal m, x⟫ = 1} := by
  refine Set.Subset.antisymm (fun x hx => ⟨prefixSimplex_subset m hx, ?_⟩) ?_
  · refine convexHull_min ?_
      (convex_hyperplane (innerₛₗ ℝ (prefixNormal m)).isLinear (1 : ℝ)) hx
    rintro _ ⟨k, rfl⟩
    exact inner_prefixNormal_prefixVector k
  · have hfin := finite_normalizedSignVectors m
    have h := isExposed_inner_eq_one (m := m) fun _ => inner_prefixNormal_le_one_of_mem
    refine IsExposed.subset_of_inter_subset (V := hfin.toFinset)
      (by rw [hfin.coe_toFinset]; exact h) (convex_convexHull ℝ _) ?_
    rintro x ⟨⟨-, hx⟩, hxB⟩
    rw [hfin.coe_toFinset] at hxB
    exact subset_convexHull ℝ _ ((inner_prefixNormal_eq_one_iff hxB).1 hx)

/-- The images of the simplex under the symmetries of the cube, as faces of `C_m`. -/
theorem image_prefixSimplex_eq
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    g '' prefixSimplex m = {x ∈ signVectorHull m | ⟪g (prefixNormal m), x⟫ = 1} := by
  rw [prefixSimplex_eq]
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨map_mem_signVectorHull hg hy, by rwa [LinearIsometryEquiv.inner_map_map]⟩
  · rintro ⟨hx, h⟩
    refine ⟨g.symm x, ⟨map_mem_signVectorHull ((cubeSymmetries m).inv_mem hg) hx, ?_⟩, by simp⟩
    rwa [← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]

private theorem isExposed_image_prefixSimplex
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    IsExposed ℝ (signVectorHull m) (g '' prefixSimplex m) := by
  rw [image_prefixSimplex_eq hg]
  exact isExposed_inner_eq_one fun _ => inner_map_prefixNormal_le_one hg

/-- Every nonempty proper exposed face of `C_m` is contained in the image of the simplex of the
vectors `(e₀ + ⋯ + e_k) / √(k + 1)` under a symmetry of the cube. -/
theorem exists_subset_image_prefixSimplex {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsExposed ℝ (signVectorHull m) A) (hne : A.Nonempty) (hAC : A ≠ signVectorHull m) :
    ∃ g ∈ cubeSymmetries m, A ⊆ g '' prefixSimplex m := by
  obtain ⟨l, hl⟩ := hA hne
  obtain ⟨x, hx⟩ := hne.intrinsicInterior (hA.convex (convex_convexHull ℝ _))
  have hxA := intrinsicInterior_subset hx
  have hxC := hxA
  rw [hl] at hxC
  obtain ⟨hxC, hmax⟩ := hxC
  -- The functional is positive on the face.
  have hlx : 0 < l x := by
    by_contra! hle
    refine hAC (hA.subset.antisymm fun y hy => ?_)
    rw [hl]
    refine ⟨hy, fun z hz => ?_⟩
    have h1 := (hmax _ (neg_mem_signVectorHull hy)).trans hle
    rw [map_neg] at h1
    linarith [(hmax z hz).trans hle]
  obtain ⟨g, hg, w, hw, hw0, rfl⟩ := exists_cubeSymmetry_antitone x
  have hinner : ⟪g (prefixNormal m), g w⟫ = ⟪prefixNormal m, w⟫ :=
    LinearIsometryEquiv.inner_map_map g _ _
  set t := ⟪prefixNormal m, w⟫ with ht
  have hw_ne : w ≠ 0 := by
    rintro rfl
    simp at hlx
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ?_ fun h => hw_ne ?_
    · rw [ht]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (prefixNormal_pos i).le
    · obtain ⟨c, hc, h1, h2⟩ := exists_nonneg_combination_prefixVector hw hw0
      rw [← ht, ← h] at h2
      rw [← h1]
      exact Finset.sum_eq_zero fun k hk => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun k _ => hc k).1 h2 k hk, zero_smul]
  -- The radial projection to the image of the simplex shows `⟪g u, x⟫ = 1`.
  have hproj : t⁻¹ • w ∈ prefixSimplex m := by
    refine mem_prefixSimplex (fun i j hij => ?_) (fun i => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hw hij) (inv_pos.2 htpos).le
    · exact mul_nonneg (inv_pos.2 htpos).le (hw0 i)
    · rw [real_inner_smul_right, ← ht, inv_mul_cancel₀ htpos.ne']
  have h1 : 1 ≤ t := by
    have h := hmax _ (map_mem_signVectorHull hg (prefixSimplex_subset m hproj))
    rw [map_smul, map_smul, smul_eq_mul, inv_mul_le_iff₀ htpos] at h
    exact le_of_mul_le_mul_right (by simpa using h) hlx
  have h2 : t = 1 := h1.antisymm' (hinner ▸ inner_map_prefixNormal_le_one hg hxC)
  refine ⟨g, hg, fun y hy => ?_⟩
  rw [image_prefixSimplex_eq hg]
  refine ⟨hA.subset hy, ?_⟩
  have h3 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (C := A) (c := g w)
    (g := AffineMap.const ℝ _ 1 - (innerₛₗ ℝ (g (prefixNormal m))).toAffineMap)
    (fun z hz => by
      simpa [sub_nonneg] using inner_map_prefixNormal_le_one hg (hA.subset hz)) hx
    (by simp [← ht, h2]) hy
  simp only [FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
    innerₛₗ_apply_apply] at h3
  linarith

private theorem image_prefixSimplex_mem_polytopeFacets (hm : 0 < m)
    {g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)} (hg : g ∈ cubeSymmetries m) :
    g '' prefixSimplex m ∈ polytopeFacets (signVectorHull m) := by
  have hexp := isExposed_image_prefixSimplex hg
  refine ⟨hexp, ⟨_, Set.mem_image_of_mem g
    (subset_convexHull ℝ _ (Set.mem_range_self ⟨0, hm⟩))⟩, fun h => ?_, fun B hB hBC hAB => ?_⟩
  · have h0 := zero_mem_signVectorHull hm
    rw [← h, image_prefixSimplex_eq hg] at h0
    simpa using h0.2
  · obtain ⟨h, hh, hBh⟩ := exists_subset_image_prefixSimplex hB
      (Set.Nonempty.mono hAB ⟨_, Set.mem_image_of_mem g
        (subset_convexHull ℝ _ (Set.mem_range_self ⟨0, hm⟩))⟩) hBC
    -- The normal vectors agree, since the vectors `g v_k` span the space.
    have h1 : g.symm (h (prefixNormal m)) - prefixNormal m = 0 := by
      refine InnerProductSpace.ext_inner_right_basis
        (Module.Basis.mk (linearIndependent_prefixVector m) (span_range_prefixVector m).ge)
        fun k => ?_
      have h3 := subset_convexHull ℝ _ (Set.mem_range_self (f := prefixVector) k)
      have h4 := hBh (hAB (Set.mem_image_of_mem g h3))
      rw [image_prefixSimplex_eq hh] at h4
      rw [Module.Basis.mk_apply, inner_sub_left, inner_prefixNormal_prefixVector, inner_zero_left,
        ← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply, h4.2, sub_self]
    have h2 : h (prefixNormal m) = g (prefixNormal m) :=
      (g.apply_symm_apply _).symm.trans (congrArg g (sub_eq_zero.1 h1))
    refine hAB.antisymm (hBh.trans_eq ?_)
    rw [image_prefixSimplex_eq hh, image_prefixSimplex_eq hg, h2]

/-- The simplex of the vectors `(e₀ + ⋯ + e_k) / √(k + 1)` is a facet of `C_m` (Lemma 2 of
arXiv:math/0505301). -/
theorem prefixSimplex_mem_polytopeFacets (hm : 0 < m) :
    prefixSimplex m ∈ polytopeFacets (signVectorHull m) := by
  simpa using image_prefixSimplex_mem_polytopeFacets hm (cubeSymmetries m).one_mem

/-- **The facets of the convex hull of the normalized sign vectors** are the images of the simplex
with the vertices `(e₀ + ⋯ + e_k) / √(k + 1)`, `k < m`, under the symmetries of the cube (Lemma 3 of
arXiv:math/0505301). -/
theorem mem_polytopeFacets_signVectorHull_iff (hm : 0 < m)
    {F : Set (EuclideanSpace ℝ (Fin m))} :
    F ∈ polytopeFacets (signVectorHull m) ↔ ∃ g ∈ cubeSymmetries m, g '' F = prefixSimplex m := by
  constructor
  · rintro ⟨hF, hne, hFC, hmax⟩
    obtain ⟨g, hg, hsub⟩ := exists_subset_image_prefixSimplex hF hne hFC
    obtain ⟨hexp, -, hgC, -⟩ := image_prefixSimplex_mem_polytopeFacets hm hg
    refine ⟨g⁻¹, (cubeSymmetries m).inv_mem hg, ?_⟩
    rw [hmax _ hexp hgC hsub]
    change g.symm '' (g '' _) = _
    rw [← Set.image_comp]
    simp
  · rintro ⟨g, hg, h⟩
    have h1 := image_prefixSimplex_mem_polytopeFacets hm ((cubeSymmetries m).inv_mem hg)
    rw [← h] at h1
    change g.symm '' (g '' _) ∈ _ at h1
    rw [← Set.image_comp] at h1
    simpa using h1

end TopComb
