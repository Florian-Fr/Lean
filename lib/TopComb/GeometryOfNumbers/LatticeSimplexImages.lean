module

public import TopComb.GeometryOfNumbers.LatticeSimplexBases

/-!
# Lattice simplices as images of the standard simplex

An affine lattice transformation of `ℝ^ι` is a map `x ↦ U x + z` with a matrix `U ∈ GL(ι, ℤ)` and a
vector `z ∈ ℤ^ι`.

* `affineLatticeMap U z`: the map `x ↦ U x + z`;
* `LatticeSimplex.ofGL`: the image of the simplex `{x ≥ 0 | ∑ i, x i ≤ m}` as a multiple `m` of a
  unimodular lattice simplex;
* `exists_latticeSimplex_iff_exists_image`: a set is the underlying set of a multiple `m ≥ 1` of a
  unimodular lattice simplex if and only if it is the image of the simplex
  `{x ≥ 0 | ∑ i, x i ≤ m}` under an affine lattice transformation.
-/

@[expose] public section

open Finset Function Module Matrix

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Affine lattice transformations**: the map `x ↦ U x + z` of `ℝ^ι` for `U ∈ GL(ι, ℤ)` and
`z ∈ ℤ^ι`. -/
def affineLatticeMap (U : GL ι ℤ) (z : ι → ℤ) (x : ι → ℝ) : ι → ℝ :=
  (U : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ) *ᵥ x + fun i => (z i : ℝ)

theorem affineLatticeMap_apply (U : GL ι ℤ) (z : ι → ℤ) (x : ι → ℝ) (i : ι) :
    affineLatticeMap U z x i = ∑ j, (U i j : ℝ) * x j + z i := rfl

namespace LatticeSimplex

/-- The simplex is convex. -/
theorem convex_carrier {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (D : LatticeSimplex κ ι m) :
    Convex ℝ D.carrier := fun x hx y hy a b ha hb hab q => by
  have h : D.height q (a • x + b • y) = a * D.height q x + b * D.height q y := by
    have h1 : ∑ i, (D.coef q i : ℝ) * (a • x + b • y) i =
        a * ∑ i, (D.coef q i : ℝ) * x i + b * ∑ i, (D.coef q i : ℝ) * y i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [height, height, height, h1]
    linear_combination -(D.const q : ℝ) * hab
  rw [h]
  exact add_nonneg (mul_nonneg ha (hx q)) (mul_nonneg hb (hy q))

theorem sum_inv_mul (U : GL ι ℤ) (i k : ι) : ∑ j, U⁻¹ i j * U j k = if i = k then 1 else 0 := by
  have h := congrFun (congrFun U.inv_mul i) k
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

theorem sum_mul_inv (U : GL ι ℤ) (i k : ι) : ∑ j, U i j * U⁻¹ j k = if i = k then 1 else 0 := by
  have h := congrFun (congrFun U.mul_inv i) k
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- The lattice simplex with the vertices `z` and `z + m * U e_j`. -/
def ofGL (m : ℕ) (U : GL ι ℤ) (z : ι → ℤ) : LatticeSimplex (Option ι) ι m where
  vertex q := q.elim z fun j k => z k + m * U k j
  coef q := q.elim (fun k => -∑ j, U⁻¹ j k) fun j k => U⁻¹ j k
  const q := q.elim (m + ∑ j, ∑ k, U⁻¹ j k * z k) fun j => -∑ k, U⁻¹ j k * z k
  sum_coef i := by simp [Fintype.sum_option]
  sum_const := by simp [Fintype.sum_option]
  sum_coef_mul i k := by
    have h1 : ∑ j, U⁻¹ j i * (z k + m * U k j) =
        (∑ j, U⁻¹ j i) * z k + m * ∑ j, U k j * U⁻¹ j i := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
    rw [h1, sum_mul_inv]
    simp only [eq_comm (a := i), mul_ite, mul_one, mul_zero]
    ring
  sum_const_mul k := by
    have h1 : ∑ j, -(∑ l, U⁻¹ j l * z l) * (z k + m * U k j) =
        -((∑ j, ∑ l, U⁻¹ j l * z l) * z k) - m * ∑ l, (∑ j, U k j * U⁻¹ j l) * z l := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm (s := univ) (t := univ) (f := fun l j => (m : ℤ) * (U k j * U⁻¹ j l * z l)),
        ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_neg_distrib, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by ring
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
    rw [h1]
    simp only [sum_mul_inv, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    ring
  eval_vertex q p := by
    have h1 (i j : ι) : ∑ k, U⁻¹ i k * (z k + m * U k j) =
        ∑ k, U⁻¹ i k * z k + if i = j then (m : ℤ) else 0 := by
      have h2 : (if i = j then (m : ℤ) else 0) = m * if i = j then 1 else 0 := by simp
      rw [h2, ← sum_inv_mul U, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have h3 (v : ι → ℤ) : ∑ k, -(∑ j, U⁻¹ j k) * v k = -∑ j, ∑ k, U⁻¹ j k * v k := by
      rw [sum_comm, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by rw [neg_mul, sum_mul]
    cases q <;> cases p <;>
      simp only [Option.elim_none, Option.elim_some, h3, h1, sum_add_distrib, sum_ite_eq',
        mem_univ, ite_true, reduceCtorEq, ite_false, Option.some.injEq] <;> ring
  dvd_sub q p k := by
    cases q <;> cases p <;> simp only [Option.elim_none, Option.elim_some]
    · simp
    · exact ⟨-U k _, by ring⟩
    · exact ⟨U k _, by ring⟩
    · rename_i a b; exact ⟨U k a - U k b, by ring⟩

/-- The simplex `ofGL m U z` is the image of the simplex `{x ≥ 0 | ∑ i, x i ≤ m}`. -/
theorem carrier_ofGL {m : ℕ} (hm : 0 < m) (U : GL ι ℤ) (z : ι → ℤ) :
    (ofGL m U z).carrier = affineLatticeMap U z '' cornerSimplex ι m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hconv : Convex ℝ (affineLatticeMap U z '' cornerSimplex ι m) := by
    have h1 := ((isAntiBlocking_cornerSimplex (ι := ι) hm').convex.linear_image
      (Matrix.mulVecLin ((U : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)))).translate fun i => (z i : ℝ)
    rw [Set.image_image] at h1
    convert h1 using 1
    exact Set.image_congr fun x _ => add_comm _ _
  refine subset_antisymm ((ofGL m U z).carrier_subset hm hconv fun q => ?_) ?_
  · cases q with
    | none =>
      refine ⟨0, (isAntiBlocking_cornerSimplex hm').zero_mem, funext fun i => ?_⟩
      rw [affineLatticeMap_apply]; simp [realVertex, ofGL]
    | some j =>
      refine ⟨Pi.single j m, ?_, funext fun i => ?_⟩
      · rw [← convexHull_eq_cornerSimplex hm']
        exact subset_convexHull ℝ _ (.inr ⟨j, rfl⟩)
      · rw [affineLatticeMap_apply]
        simp [realVertex, ofGL, Pi.single_apply]; ring
  · rintro _ ⟨x, ⟨h0, h1⟩, rfl⟩
    have h2 (j : ι) : (ofGL m U z).height (some j) (affineLatticeMap U z x) = x j := by
      have h3 (k : ι) : ∑ i, ((U⁻¹ j i : ℤ) : ℝ) * U i k = if j = k then 1 else 0 := by
        exact_mod_cast sum_inv_mul U j k
      calc (ofGL m U z).height (some j) (affineLatticeMap U z x)
          = ∑ i, ((U⁻¹ j i : ℤ) : ℝ) * (∑ k, (U i k : ℝ) * x k + z i) +
              ((-∑ k, U⁻¹ j k * z k : ℤ) : ℝ) := rfl
        _ = ∑ k, (∑ i, ((U⁻¹ j i : ℤ) : ℝ) * U i k) * x k := by
            simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
            rw [sum_comm]
            push_cast
            rw [add_neg_cancel_right]
            exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
        _ = x j := by simp only [h3, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    intro q
    cases q with
    | some j => rw [h2]; exact h0 j
    | none =>
      have h3 := (ofGL m U z).sum_height (affineLatticeMap U z x)
      rw [Fintype.sum_option, sum_congr rfl fun j _ => h2 j] at h3
      linarith

end LatticeSimplex

/-- **Lattice simplices and affine lattice transformations.** A set is the underlying set of a
multiple `m ≥ 1` of a unimodular lattice simplex if and only if it is the image of the simplex
`{x ≥ 0 | ∑ i, x i ≤ m}` under an affine lattice transformation. -/
theorem exists_latticeSimplex_iff_exists_image {m : ℕ} (hm : 0 < m) {P : Set (ι → ℝ)} :
    (∃ D : LatticeSimplex (Option ι) ι m, P = D.carrier) ↔
      ∃ (U : GL ι ℤ) (z : ι → ℤ), P = affineLatticeMap U z '' cornerSimplex ι m := by
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨u, hu⟩ := D.exists_basis hm
    have := (Pi.basisFun ℤ ι).invertibleToMatrix u
    let U : GL ι ℤ := unitOfInvertible ((Pi.basisFun ℤ ι).toMatrix u)
    have hU (k j : ι) : U k j = u j k := by
      change (Pi.basisFun ℤ ι).toMatrix u k j = _
      simp [Basis.toMatrix_apply]
    have hv (q : Option ι) :
        (LatticeSimplex.ofGL m U (D.vertex none)).vertex q = D.vertex q := by
      cases q with
      | none => rfl
      | some j =>
        rw [hu]
        ext k
        change D.vertex none k + m * U k j = _
        rw [hU]; simp
    refine ⟨U, D.vertex none, ?_⟩
    rw [← LatticeSimplex.carrier_ofGL hm]
    have hv' (q : Option ι) :
        (LatticeSimplex.ofGL m U (D.vertex none)).realVertex q = D.realVertex q :=
      funext fun i => congrArg (Int.cast : ℤ → ℝ) (congrFun (hv q) i)
    refine subset_antisymm (D.carrier_subset hm (LatticeSimplex.convex_carrier _) fun q => ?_)
      (LatticeSimplex.carrier_subset _ hm D.convex_carrier fun q => ?_)
    · rw [← hv']; exact LatticeSimplex.realVertex_mem _ q
    · rw [hv']; exact D.realVertex_mem q
  · rintro ⟨U, z, rfl⟩
    exact ⟨_, (LatticeSimplex.carrier_ofGL hm U z).symm⟩

end TopComb.GeometryOfNumbers
