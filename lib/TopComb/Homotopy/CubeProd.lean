module

public import TopComb.Homotopy.Cube
public import TopComb.Homotopy.SlabGlue

@[expose] public section

/-!
# Products of cubes are cubes

For the sup norm, `[-1,1]^m × [-1,1]^n = [-1,1]^{m+n}` through `Fin.append`, and the boundary of the
product, `∂[-1,1]^m × [-1,1]^n ∪ [-1,1]^m × ∂[-1,1]^n`, is the boundary of the cube. This is the
adapter used to read `N₁ × N₂ = Cube n₀ × Cube n₁` (the `r = 2` local theorems) and products of
disks in general as one cube, so that the slab API (`TopComb.Slab`) and the cube HEP apply.

* `TopComb.norm_finAppend`: `‖Fin.append u v‖ = max ‖u‖ ‖v‖`.
* `TopComb.finAppendHomeomorph m n : (Fin m → ℝ) × (Fin n → ℝ) ≃ₜ (Fin (m + n) → ℝ)`.
* `TopComb.cubeProdHomeomorph m n : Cube m × Cube n ≃ₜ Cube (m + n)` (as subtypes), with
  `TopComb.cubeProdHomeomorph_mem_cubeBd_iff`: the image lies on `∂[-1,1]^{m+n}` iff one factor lies
  on its boundary.
* `TopComb.finAppendIsometry m n : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin (m + n) → ℝ)`: the same map
  as a linear isometry (sup norms on both sides), with `image_closedBall` / `image_sphere`.
* Slab version (`TopComb.Slab`): `slabProdHomeomorph m n : I × (Cube m × Cube n) ≃ₜ I × Cube (m + n)`
  (identity on `I`), `ProdBd m n` the boundary of the product slab, and
  `bdProdHomeomorph m n : ProdBd m n ≃ₜ Bd (m + n)` preserving the time coordinate, hence bottom,
  top, and sides.
-/

namespace TopComb

open Set Metric

variable {m n : ℕ}

/-- **The sup norm of a concatenation** is the maximum of the sup norms. -/
theorem norm_finAppend (u : Fin m → ℝ) (v : Fin n → ℝ) :
    ‖(Fin.append u v : Fin (m + n) → ℝ)‖ = max ‖u‖ ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (norm_le_pi_norm u j).trans (le_max_left _ _)
    · rw [Fin.append_right]
      exact (norm_le_pi_norm v j).trans (le_max_right _ _)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    · have := norm_le_pi_norm (Fin.append u v : Fin (m + n) → ℝ) (Fin.castAdd n j)
      rwa [Fin.append_left] at this
    · have := norm_le_pi_norm (Fin.append u v : Fin (m + n) → ℝ) (Fin.natAdd m j)
      rwa [Fin.append_right] at this

variable (m n) in
/-- `ℝᵐ × ℝⁿ ≃ₜ ℝ^{m+n}` by concatenation of coordinates. -/
def finAppendHomeomorph : (Fin m → ℝ) × (Fin n → ℝ) ≃ₜ (Fin (m + n) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem finAppendHomeomorph_apply (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    finAppendHomeomorph m n p = Fin.append p.1 p.2 := rfl

theorem norm_finAppendHomeomorph (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    ‖finAppendHomeomorph m n p‖ = max ‖p.1‖ ‖p.2‖ :=
  norm_finAppend p.1 p.2

variable (m n) in
/-- **A product of cubes is a cube**: `[-1,1]^m × [-1,1]^n ≃ₜ [-1,1]^{m+n}` (sup norm), by
concatenation of coordinates. -/
def cubeProdHomeomorph : Cube m × Cube n ≃ₜ Cube (m + n) where
  toFun p := ⟨Fin.append (p.1 : Fin m → ℝ) (p.2 : Fin n → ℝ), by
    rw [mem_closedBall_zero_iff, norm_finAppend]
    exact max_le (mem_closedBall_zero_iff.1 p.1.2) (mem_closedBall_zero_iff.1 p.2.2)⟩
  invFun x := (⟨fun i => (x : Fin (m + n) → ℝ) (Fin.castAdd n i), by
      rw [mem_closedBall_zero_iff]
      have h := mem_closedBall_zero_iff.1 x.2
      rw [← (finAppendHomeomorph m n).apply_symm_apply x, norm_finAppendHomeomorph] at h
      exact (le_max_left _ _).trans h⟩,
    ⟨fun j => (x : Fin (m + n) → ℝ) (Fin.natAdd m j), by
      rw [mem_closedBall_zero_iff]
      have h := mem_closedBall_zero_iff.1 x.2
      rw [← (finAppendHomeomorph m n).apply_symm_apply x, norm_finAppendHomeomorph] at h
      exact (le_max_right _ _).trans h⟩)
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((finAppendHomeomorph m n).continuous.comp
      (show Continuous fun p : Cube m × Cube n => ((p.1 : Fin m → ℝ), (p.2 : Fin n → ℝ)) by
        fun_prop)) _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
    · exact continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val

@[simp]
theorem coe_cubeProdHomeomorph (p : Cube m × Cube n) :
    (cubeProdHomeomorph m n p : Fin (m + n) → ℝ) = Fin.append (p.1 : Fin m → ℝ) (p.2 : Fin n → ℝ) :=
  rfl

/-- **Boundary of a product of cubes**: the image lies on `∂[-1,1]^{m+n}` exactly when one of the
factors lies on its boundary. -/
theorem cubeProdHomeomorph_mem_cubeBd_iff (p : Cube m × Cube n) :
    (cubeProdHomeomorph m n p : Fin (m + n) → ℝ) ∈ CubeBd (m + n) ↔
      (p.1 : Fin m → ℝ) ∈ CubeBd m ∨ (p.2 : Fin n → ℝ) ∈ CubeBd n := by
  rw [coe_cubeProdHomeomorph, CubeBd, CubeBd, CubeBd, mem_sphere_zero_iff_norm,
    mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_finAppend]
  have h1 := mem_closedBall_zero_iff.1 p.1.2
  have h2 := mem_closedBall_zero_iff.1 p.2.2
  constructor
  · intro h
    rcases max_choice ‖(p.1 : Fin m → ℝ)‖ ‖(p.2 : Fin n → ℝ)‖ with hm | hm <;> rw [hm] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · rw [h]
      exact max_eq_left h2
    · rw [h]
      exact max_eq_right h1

variable (m n) in
/-- **Concatenation as a linear isometry** `ℝᵐ × ℝⁿ ≃ₗᵢ ℝ^{m+n}` (sup norms; the norm of a product
is the max). -/
noncomputable def finAppendIsometry : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin (m + n) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  map_add' p q := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  norm_map' p := by
    change ‖(Fin.append p.1 p.2 : Fin (m + n) → ℝ)‖ = ‖p‖
    rw [norm_finAppend, Prod.norm_def]

@[simp]
theorem finAppendIsometry_apply (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    finAppendIsometry m n p = Fin.append p.1 p.2 := rfl

/-- The isometry carries the unit ball of the product onto `[-1,1]^{m+n}`. -/
theorem finAppendIsometry_image_closedBall :
    finAppendIsometry m n '' closedBall 0 1 = Cube (m + n) := by
  rw [LinearIsometryEquiv.image_closedBall, map_zero]

/-- The isometry carries the unit sphere of the product onto `∂[-1,1]^{m+n}`. -/
theorem finAppendIsometry_image_sphere :
    finAppendIsometry m n '' sphere 0 1 = CubeBd (m + n) := by
  rw [LinearIsometryEquiv.image_sphere, map_zero]

/-- The unit ball of `ℝᵐ × ℝⁿ` (sup norm) is `[-1,1]^m × [-1,1]^n`. -/
theorem closedBall_prod_eq : (closedBall (0 : (Fin m → ℝ) × (Fin n → ℝ)) 1) = Cube m ×ˢ Cube n := by
  rw [← closedBall_prod_same]
  rfl

namespace Slab

open scoped unitInterval

variable (m n) in
/-- The product slab `I × ([-1,1]^m × [-1,1]^n)` is the slab `I × [-1,1]^{m+n}` (identity on `I`). -/
def slabProdHomeomorph : I × (Cube m × Cube n) ≃ₜ I × Cube (m + n) :=
  (Homeomorph.refl I).prodCongr (cubeProdHomeomorph m n)

@[simp]
theorem slabProdHomeomorph_apply (x : I × (Cube m × Cube n)) :
    slabProdHomeomorph m n x = (x.1, cubeProdHomeomorph m n x.2) := rfl

variable (m n) in
/-- The boundary of the product slab: bottom, top, and the two kinds of sides. -/
def ProdBd : Set (I × (Cube m × Cube n)) :=
  {x | x.1 = 0 ∨ x.1 = 1 ∨ (x.2.1 : Fin m → ℝ) ∈ CubeBd m ∨ (x.2.2 : Fin n → ℝ) ∈ CubeBd n}

theorem slabProdHomeomorph_mem_Bd_iff (x : I × (Cube m × Cube n)) :
    slabProdHomeomorph m n x ∈ Bd (m + n) ↔ x ∈ ProdBd m n := by
  change x.1 = 0 ∨ x.1 = 1 ∨ (cubeProdHomeomorph m n x.2 : Fin (m + n) → ℝ) ∈ CubeBd (m + n) ↔ _
  rw [cubeProdHomeomorph_mem_cubeBd_iff]
  rfl

variable (m n) in
/-- **The boundary of the product slab is the slab boundary** `Bd (m + n)`. The time coordinate is
unchanged, so bottom goes to bottom, top to top, sides to sides. -/
def bdProdHomeomorph : ProdBd m n ≃ₜ Bd (m + n) :=
  (slabProdHomeomorph m n).subtype fun x => (slabProdHomeomorph_mem_Bd_iff x).symm

@[simp]
theorem coe_bdProdHomeomorph (x : ProdBd m n) :
    (bdProdHomeomorph m n x : I × Cube (m + n)) = (x.1.1, cubeProdHomeomorph m n x.1.2) := rfl

/-- The time coordinate is preserved (so bottom ↔ bottom, top ↔ top). -/
theorem bdProdHomeomorph_fst (x : ProdBd m n) : (bdProdHomeomorph m n x).1.1 = x.1.1 := rfl

end Slab

end TopComb
