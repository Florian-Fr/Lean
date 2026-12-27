module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.Projective.ModTwoPowers
public import TopComb.OrderedCellComplexes.DeterminantBound
public import TopComb.OrderedCellComplexes.PowerClasses
public import TopComb.OrderedCellComplexes.ProductSpaces

/-!
# Numbers of cells of tori, projective spaces and products of spheres

Every simplicial cell complex homeomorphic to the torus `Tⁿ`, to the projective space `ℝPⁿ` or
`ℂPⁿ`, or to `(S²)ⁿ` has at least `2ⁿ` cells of the top dimension. For the torus the number of cells
of dimension `n` is moreover at least the rank of the determinant of `n × n` matrices.

Simplicial cell complexes are described by `TopComb.GeneralizedComplex`, as in
`TopComb.OrderedCellComplexes.ModTwoBound`; a cell of dimension `m` is a cell with `m + 1` vertices.

## Main results

* `TopComb.two_pow_le_card_cells_torus`, `TopComb.detRank_le_card_cells_torus`,
  `TopComb.pow_le_factorial_mul_card_cells_torus`;
* `TopComb.two_pow_le_card_cells_realProjectiveSpace`;
* `TopComb.two_pow_le_card_cells_complexProjectiveSpace`;
* `TopComb.two_pow_le_card_cells_pi_sphere`, `TopComb.detRank_le_card_cells_pi_sphere`: products of
  `n` spheres of dimension `d`, for `d ≥ 1` and for odd `d`;
* `TopComb.two_pow_le_card_cells_pi_sphere_two`: the space `(S²)ⁿ`.

## References

* S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of `ℝⁿ`*,
  arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Metric TauCeti
open scoped LinearAlgebra.Projectivization

namespace TopComb

/-! ### Cohomology classes of projective spaces -/

/-- The real projective space `ℝPⁿ` has `n` classes of degree one modulo two with nonzero
product. -/
theorem exists_cupProd_ne_zero_realProjectiveSpace (n : ℕ) :
    ∃ α : Fin n → RingCohomology (TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ZMod 2) 1,
      cupProd (fun _ ↦ 1) α ≠ 0 := by
  cases n with
  | zero =>
    exact ⟨fun i ↦ i.elim0, degreeZeroUnit_ne_zero (X := TopCat.of (ℙ ℝ (Fin (0 + 1) → ℝ)))
      (Projectivization.mk ℝ (fun _ ↦ 1) fun h ↦ one_ne_zero (congrFun h 0)) _⟩
  | succ n =>
    exact ⟨_, cupProd_map_homeomorph_ne_zero
      (RealProjectiveSpace.homeomorphProjectivization (n + 1)).symm
      (cupProd_const_ne_zero_of_power
        ((Geometry.antipodal_power_iff (n + 1) n).2 n.lt_succ_self))⟩

/-- The complex projective space `ℂPⁿ` has `n` classes of degree two modulo two with nonzero
product. -/
theorem exists_cupProd_ne_zero_complexProjectiveSpace (n : ℕ) :
    ∃ α : Fin n → RingCohomology (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) (ZMod 2) 2,
      cupProd (fun _ ↦ 2) α ≠ 0 := by
  cases n with
  | zero =>
    exact ⟨fun i ↦ i.elim0, degreeZeroUnit_ne_zero (X := TopCat.of (ℙ ℂ (Fin (0 + 1) → ℂ)))
      (Projectivization.mk ℂ (fun _ ↦ 1) fun h ↦ one_ne_zero (congrFun h 0)) _⟩
  | succ n =>
    obtain ⟨u, hu⟩ := Geometry.complex_power_generators (n + 1)
    have h1 := Geometry.reduction_of_generator _ (hu n n.lt_succ_self)
    rw [Geometry.integralCastCoeff_power] at h1
    obtain ⟨y, hy⟩ := exists_cupProd_ne_zero_of_posPower two_ne_zero _ n h1
    exact ⟨_, cupProd_map_homeomorph_ne_zero
      (ComplexProjectiveSpace.homeomorphProjectivization (n + 1)).symm hy⟩

/-! ### Numbers of cells -/

variable {V : Type} (K : GeneralizedComplex V) {n : ℕ}

/-- The bound `2ⁿ` for classes of equal degree. -/
theorem two_pow_le_card_cells_of_cupProd_const_ne_zero {X : Type} [TopologicalSpace X]
    (e : K.Space ≃ₜ X) {d : ℕ} (hd : d ≠ 0) (α : Fin n → RingCohomology (TopCat.of X) (ZMod 2) d)
    (hα : cupProd (fun _ ↦ d) α ≠ 0) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n * d + 1} := by
  have h := two_pow_le_card_cells_of_cupProd_ne_zero K e (fun _ ↦ hd) α hα
  rwa [show ∑ _ : Fin n, d = n * d by simp] at h

/-- **The torus.** Every simplicial cell complex homeomorphic to `Tⁿ = (ℝ/ℤ)ⁿ` has at least `2ⁿ`
cells of dimension `n`. This is a corollary of Theorem 1.1 of arXiv:2509.22333. -/
theorem two_pow_le_card_cells_torus (e : K.Space ≃ₜ (Fin n → UnitAddCircle)) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_torus (ZMod 2) n
  have h := two_pow_le_card_cells_of_cupProd_const_ne_zero K e one_ne_zero α hα
  rwa [mul_one] at h

/-- **The torus and the rank of the determinant.** Every simplicial cell complex homeomorphic to
`Tⁿ = (ℝ/ℤ)ⁿ` has at least `rank(detₙ)` cells of dimension `n`. This is a corollary of Theorem 1.3
of arXiv:2509.22333. -/
theorem detRank_le_card_cells_torus (e : K.Space ≃ₜ (Fin n → UnitAddCircle)) :
    (detRank ℝ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_torus ℝ n
  have h := detRank_le_card_cells_of_cupProd_ne_zero K e odd_one α hα
  rwa [mul_one] at h

/-- Every simplicial cell complex homeomorphic to `Tⁿ = (ℝ/ℤ)ⁿ` has at least `nⁿ⁻¹ / (n - 1)!` cells
of dimension `n`. This is a corollary of Theorem 1.3 of arXiv:2509.22333. -/
theorem pow_le_factorial_mul_card_cells_torus (e : K.Space ≃ₜ (Fin n → UnitAddCircle)) :
    (n ^ (n - 1) : ℕ∞) ≤
      (n - 1).factorial * ENat.card {σ : K.Cell // (K.vert σ).card = n + 1} :=
  pow_le_factorial_mul_of_detRank_le (detRank_le_card_cells_torus K e)

/-- **Real projective space.** Every simplicial cell complex homeomorphic to `ℝPⁿ` has at least `2ⁿ`
cells of dimension `n`. This is a corollary of Theorem 1.1 of arXiv:2509.22333. -/
theorem two_pow_le_card_cells_realProjectiveSpace (e : K.Space ≃ₜ ℙ ℝ (Fin (n + 1) → ℝ)) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_realProjectiveSpace n
  have h := two_pow_le_card_cells_of_cupProd_const_ne_zero K e one_ne_zero α hα
  rwa [mul_one] at h

/-- **Complex projective space.** Every simplicial cell complex homeomorphic to `ℂPⁿ` has at least
`2ⁿ` cells of dimension `2n`. This is a corollary of Theorem 1.1 of arXiv:2509.22333. -/
theorem two_pow_le_card_cells_complexProjectiveSpace (e : K.Space ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = 2 * n + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_complexProjectiveSpace n
  have h := two_pow_le_card_cells_of_cupProd_const_ne_zero K e two_ne_zero α hα
  rwa [mul_comm] at h

/-- **Products of spheres.** Every simplicial cell complex homeomorphic to the product of `n`
spheres of dimension `d ≥ 1` has at least `2ⁿ` cells of dimension `nd`. -/
theorem two_pow_le_card_cells_pi_sphere {d : ℕ} (hd : d ≠ 0)
    (e : K.Space ≃ₜ (Fin n → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n * d + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_pi_sphere (ZMod 2)
    (E := EuclideanSpace ℝ (Fin (d + 1))) hd (by simp) n
  exact two_pow_le_card_cells_of_cupProd_const_ne_zero K e hd α hα

/-- **Products of spheres of odd dimension.** Every simplicial cell complex homeomorphic to the
product of `n` spheres of odd dimension `d` has at least `rank(detₙ)` cells of dimension `nd`. -/
theorem detRank_le_card_cells_pi_sphere {d : ℕ} (hd : Odd d)
    (e : K.Space ≃ₜ (Fin n → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    (detRank ℝ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = n * d + 1} := by
  obtain ⟨α, hα⟩ := exists_cupProd_ne_zero_pi_sphere ℝ
    (E := EuclideanSpace ℝ (Fin (d + 1))) hd.pos.ne' (by simp) n
  exact detRank_le_card_cells_of_cupProd_ne_zero K e hd α hα

/-- **The space `(S²)ⁿ`.** Every simplicial cell complex homeomorphic to `(S²)ⁿ` has at least `2ⁿ`
cells of dimension `2n`. This is a corollary of Theorem 1.1 of arXiv:2509.22333. -/
theorem two_pow_le_card_cells_pi_sphere_two
    (e : K.Space ≃ₜ (Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = 2 * n + 1} := by
  have h := two_pow_le_card_cells_pi_sphere K two_ne_zero e
  rwa [mul_comm] at h

end TopComb
