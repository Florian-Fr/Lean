module

public import TopComb.LittleCubes.CubeEpicycles
public import TopComb.ConfigurationBundle.TowerMap

/-!
# Pairs of little cubes for the points of a sphere

For `d = k + 1` and a point `s` of the sphere `S^{d-1}` let `sphereCubes s` be the pair of little
cubes with centres `(1/2, …, 1/2) ± s/4` and half side `1/(8d)`. This is a `ℤ/2`-map
`S^{d-1} → C_d(2)`, and it is a homotopy inverse of the map that takes a pair of cubes to the
direction from the centre of the second cube to the centre of the first one
(`cubesSphereEquiv`).
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Examples TopComb.WreathTower TopComb.InverseBundle

namespace TopComb.ConfigurationProducts

variable {k : ℕ}

/-- The centres `(1/2, …, 1/2) + s/4` and `(1/2, …, 1/2) - s/4`. -/
def sphereCentres (s : Sphere k) (i : Fin 2) (a : Fin (k + 1)) : ℝ :=
  1 / 2 + ![1, -1] i * (s.1 a / 4)

variable (k) in
/-- The half side `1/(8d)`. -/
def sphereHalfSide : ℝ := (8 * (k + 1 : ℝ))⁻¹

theorem sphereHalfSide_pos : 0 < sphereHalfSide k := by
  unfold sphereHalfSide
  positivity

theorem card_mul_sphereHalfSide : (k + 1 : ℝ) * sphereHalfSide k = 1 / 8 := by
  unfold sphereHalfSide
  field_simp

theorem sphereHalfSide_le : sphereHalfSide k ≤ 1 / 8 := by
  have h := card_mul_sphereHalfSide (k := k)
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sphereHalfSide_pos (k := k)).le
  linarith

theorem abs_coord_le (s : Sphere k) (a : Fin (k + 1)) : |s.1 a| ≤ 1 :=
  (PiLp.norm_apply_le s.1 a).trans_eq (norm_eq_of_mem_sphere s)

theorem exists_abs_coord_ge (s : Sphere k) : ∃ a, 4 * sphereHalfSide k ≤ |s.1 a| := by
  by_contra! h
  have h1 : ∑ a, s.1 a ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere s, one_pow]
  have h2 : ∑ a, s.1 a ^ 2 ≤ ∑ _a : Fin (k + 1), 4 * sphereHalfSide k :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [← sq_abs, sq]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coord_le s a)).trans (h a).le
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at h2
  linarith [card_mul_sphereHalfSide (k := k)]

theorem sphereHalfSide_le_cubeRadius (s : Sphere k) :
    sphereHalfSide k ≤ cubeRadius (sphereCentres s) := by
  have h0 := sphereHalfSide_le (k := k)
  have h1 (a) := abs_le.1 (abs_coord_le s a)
  have h2 : 2 * sphereHalfSide k ≤ dist (sphereCentres s 0) (sphereCentres s 1) := by
    obtain ⟨a, ha⟩ := exists_abs_coord_ge s
    refine le_trans ?_ (dist_le_pi_dist _ _ a)
    rw [Real.dist_eq, show sphereCentres s 0 a - sphereCentres s 1 a = s.1 a / 2 by
      simp only [sphereCentres, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring, abs_div, abs_two]
    linarith
  refine le_cubeRadius_iff.2 ⟨by linarith, fun i a ↦ ?_, fun i a ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [sphereCentres] <;> linarith [h1 a]
  · fin_cases i <;> simp [sphereCentres] <;> linarith [h1 a]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h2
    · exact h2.trans_eq (dist_comm _ _)
    · exact absurd rfl hij

/-- **The pair of little cubes with centres `(1/2, …, 1/2) ± s/4` and half side `1/(8d)`.** -/
def sphereCubes (s : Sphere k) : CubeConfiguration (Fin (k + 1)) 2 :=
  equalCubes (sphereCentres s) (sphereHalfSide k) sphereHalfSide_pos
    (sphereHalfSide_le_cubeRadius s)

theorem continuous_sphereCubes : Continuous (sphereCubes (k := k)) := by
  refine Continuous.equalCubes (continuous_pi fun i ↦ continuous_pi fun a ↦ ?_) continuous_const _ _
  have h : Continuous fun s : Sphere k ↦ s.1 a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val
  exact continuous_const.add (continuous_const.mul (h.div_const 4))

theorem sphereCubes_neg (s : Sphere k) :
    sphereCubes ((-1 : ℤˣ) • s) = (-1 : ℤˣ) • sphereCubes s := by
  rw [neg_one_smul_cubes, sphereCubes, sphereCubes, equalCubes_smul]
  refine equalCubes_congr (funext fun i ↦ funext fun a ↦ ?_) rfl
  rw [TauCeti.Sphere.neg_one_smul]
  fin_cases i <;> simp [sphereCentres, neg_div]

variable (k) in
/-- The equivariant map `S^{d-1} → C_d(2)`. -/
def sphereCubesMap : EquivariantMap ℤˣ (Sphere k) (CubeConfiguration (Fin (k + 1)) 2) :=
  ⟨⟨sphereCubes, continuous_sphereCubes⟩, map_smul_of_neg_one sphereCubes_neg⟩

/-- The direction from the centre of the second cube to the centre of the first one is `s`. -/
theorem twoCubesEquivSphere_sphereCubes (s : Sphere k) :
    (twoCubesEquivSphere k).toFun (sphereCubes s) = s := by
  let x := evCentres (Fin (k + 1)) 2 (sphereCubes s)
  have h (i) : (x.point i).ofLp = sphereCentres s i :=
    congrFun (CubeConfiguration.centres_equalCubes _ _ sphereHalfSide_pos
      (sphereHalfSide_le_cubeRadius s)) i
  have hx : x.point 0 - x.point 1 = (1 / 2 : ℝ) • s.1 := by
    ext a
    change (x.point 0).ofLp a - (x.point 1).ofLp a = 1 / 2 * s.1 a
    rw [h, h]
    simp only [sphereCentres, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change pairDirection x = s
  refine Subtype.ext ?_
  change ‖x.point 0 - x.point 1‖⁻¹ • (x.point 0 - x.point 1) = s.1
  rw [hx, norm_smul, norm_eq_of_mem_sphere s, smul_smul]
  norm_num

/-- An equivariant right inverse of an equivariant homotopy equivalence is a homotopy inverse. -/
def _root_.EquivariantHomotopyEquiv.ofRightInverse {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (φ : EquivariantHomotopyEquiv G X Y)
    (ψ : EquivariantMap G Y X) (h : φ.toFun.comp ψ = EquivariantMap.id G Y) :
    EquivariantHomotopyEquiv G X Y where
  toFun := φ.toFun
  invFun := ψ
  left_inv := by
    have h1 : EquivariantHomotopic (φ.invFun.comp ((φ.toFun.comp ψ).comp φ.toFun))
        (ψ.comp φ.toFun) := (φ.left_inv.comp_right (ψ.comp φ.toFun)).trans (.refl _)
    rw [h, EquivariantMap.id_comp] at h1
    exact h1.symm.trans φ.left_inv
  right_inv := h ▸ .refl _

variable (k) in
/-- **The `ℤ/2`-homotopy equivalence `C_d(2) → S^{d-1}`**, `d = k + 1`, with the homotopy inverse
`sphereCubes`. -/
def cubesSphereEquiv :
    EquivariantHomotopyEquiv ℤˣ (CubeConfiguration (Fin (k + 1)) 2) (Sphere k) :=
  (twoCubesEquivSphere k).ofRightInverse (sphereCubesMap k)
    (EquivariantMap.ext twoCubesEquivSphere_sphereCubes)

theorem cubesSphereEquiv_invFun (s : Sphere k) :
    (cubesSphereEquiv k).invFun s = sphereCubes s := rfl

end TopComb.ConfigurationProducts
