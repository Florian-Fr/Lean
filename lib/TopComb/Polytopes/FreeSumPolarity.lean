module

public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.PolarPairing

/-!
# Polarity of free sums and products

For sets `P` and `Q` in two spaces the free sum `freeSum P Q` is the convex hull of `P × {0}` and
`{0} × Q` in the product of the spaces.

* `TopComb.Polytopes.isFreeSumPair_prod`: if `0` is a relative interior point of `P` and of `Q`,
  then `P × {0}` and `{0} × Q` form a free sum pair.
* `TopComb.Polytopes.prodPairing`: the pairing of the products of two spaces given by two pairings.
* `TopComb.Polytopes.polar_freeSum`: **the polar of the free sum is the product of the polars**.
* `TopComb.Polytopes.polar_prod`: **the polar of the product is the free sum of the polars**.
* `TopComb.Polytopes.freeSum_Icc_eq_bipyramid`: the free sum with `[-1, 1]` is the bipyramid over
  `P × {0}` with the apexes `(0, 1)` and `(0, -1)`; `prod_Icc_eq_polar_bipyramid`: **the prism over
  `P` is the polar of the bipyramid over the polar of `P`**.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {P : Set E} {Q : Set E'}

/-- The **free sum** of two sets: the convex hull of `P × {0}` and `{0} × Q`. -/
def freeSum (P : Set E) (Q : Set E') : Set (E × E') := convexHull ℝ (P ×ˢ {0} ∪ {0} ×ˢ Q)

theorem isPolytope_freeSum (hP : IsPolytope P) (hQ : IsPolytope Q) : IsPolytope (freeSum P Q) :=
  isPolytope_convexHull_union (isPolytope_prod hP (isPolytope_singleton 0))
    (isPolytope_prod (isPolytope_singleton 0) hQ)

/-- `P × {0}` and `{0} × Q` form a free sum pair if `0` is a relative interior point of `P` and
of `Q`. -/
theorem isFreeSumPair_prod (hP : 0 ∈ intrinsicInterior ℝ P) (hQ : 0 ∈ intrinsicInterior ℝ Q) :
    IsFreeSumPair (P ×ˢ {0} : Set (E × E')) ({0} ×ˢ Q) 0 where
  left_mem := by
    rw [intrinsicInterior_prod_eq, intrinsicInterior_singleton]
    exact ⟨hP, rfl⟩
  right_mem := by
    rw [intrinsicInterior_prod_eq, intrinsicInterior_singleton]
    exact ⟨rfl, hQ⟩
  disjoint := by
    have h1 : vectorSpan ℝ (P ×ˢ {0} : Set (E × E')) ≤ LinearMap.ker (LinearMap.snd ℝ E E') := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h2 : x.2 = 0 := hx.2
      have h3 : y.2 = 0 := hy.2
      simp [h2, h3]
    have h1' : vectorSpan ℝ ({0} ×ˢ Q : Set (E × E')) ≤ LinearMap.ker (LinearMap.fst ℝ E E') := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have h2 : x.1 = 0 := hx.1
      have h3 : y.1 = 0 := hy.1
      simp [h2, h3]
    refine Disjoint.mono h1 h1' (Submodule.disjoint_def.2 fun x hx hy => Prod.ext hy hx)

section Pairing

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (B' : E' →ₗ[ℝ] F' →ₗ[ℝ] ℝ)

/-- The pairing of `E × E'` and `F × F'` that is the sum of two pairings. -/
def prodPairing : E × E' →ₗ[ℝ] F × F' →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => B x.1 y.1 + B' x.2 y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp] theorem prodPairing_apply (x : E × E') (y : F × F') :
    prodPairing B B' x y = B x.1 y.1 + B' x.2 y.2 := rfl

theorem flip_prodPairing : (prodPairing B B').flip = prodPairing B.flip B'.flip := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

instance isPerfPair_prodPairing [B.IsPerfPair] [B'.IsPerfPair] :
    (prodPairing B B').IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : B x.1 = 0 := LinearMap.ext fun y => by
      simpa using LinearMap.congr_fun hx (y, 0)
    have h2 : B' x.2 = 0 := LinearMap.ext fun y => by
      simpa using LinearMap.congr_fun hx (0, y)
    exact Prod.ext ((LinearMap.IsPerfPair.bijective_left B).1 (h1.trans (map_zero B).symm))
      ((LinearMap.IsPerfPair.bijective_left B').1 (h2.trans (map_zero B').symm))
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : B.flip x.1 = 0 := LinearMap.ext fun y => by
      simpa using LinearMap.congr_fun hx (y, 0)
    have h2 : B'.flip x.2 = 0 := LinearMap.ext fun y => by
      simpa using LinearMap.congr_fun hx (0, y)
    exact Prod.ext ((LinearMap.IsPerfPair.bijective_right B).1 (h1.trans (map_zero B.flip).symm))
      ((LinearMap.IsPerfPair.bijective_right B').1 (h2.trans (map_zero B'.flip).symm))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The polar of a free sum is the product of the polars.** -/
theorem polar_freeSum (P : Set E) (Q : Set E') :
    (prodPairing B B').oneSidedPolar (freeSum P Q) = B.oneSidedPolar P ×ˢ B'.oneSidedPolar Q := by
  rw [freeSum, LinearMap.oneSidedPolar_convexHull]
  ext ⟨y, y'⟩
  simp only [LinearMap.mem_oneSidedPolar, mem_prod]
  constructor
  · intro h
    exact ⟨fun x hx => by simpa using h (x, 0) (Or.inl ⟨hx, rfl⟩),
      fun x hx => by simpa using h (0, x) (Or.inr ⟨rfl, hx⟩)⟩
  · rintro ⟨h, h'⟩ ⟨x, x'⟩ (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
    · have h1 : x' = 0 := hx'
      simpa [h1] using h x hx
    · have h1 : x = 0 := hx
      simpa [h1] using h' x' hx'

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [B.IsPerfPair] [B'.IsPerfPair]

/-- **The polar of a product is the free sum of the polars**, for polytopes with `0` in the
interior. -/
theorem polar_prod (hP : IsPolytope P) (hQ : IsPolytope Q) (h0 : 0 ∈ interior P)
    (h0' : 0 ∈ interior Q) :
    (prodPairing B B').oneSidedPolar (P ×ˢ Q) =
      freeSum (B.oneSidedPolar P) (B'.oneSidedPolar Q) := by
  have h1 := polar_freeSum B.flip B'.flip (B.oneSidedPolar P) (B'.oneSidedPolar Q)
  rw [polar_polar B hP (interior_subset h0), polar_polar B' hQ (interior_subset h0'),
    ← flip_prodPairing] at h1
  have h2 : IsPolytope (freeSum (B.oneSidedPolar P) (B'.oneSidedPolar Q)) :=
    isPolytope_freeSum (isPolytope_polar B hP h0) (isPolytope_polar B' hQ h0')
  have h3 : (0 : F × F') ∈ freeSum (B.oneSidedPolar P) (B'.oneSidedPolar Q) :=
    subset_convexHull ℝ _ (Or.inl ⟨LinearMap.zero_mem_oneSidedPolar B P, rfl⟩)
  have h4 := polar_polar (prodPairing B B').flip h2 h3
  rwa [h1, LinearMap.flip_flip] at h4

end Pairing

/-! ### Prisms and bipyramids -/

section Prism

/-- The multiplication of real numbers as a pairing of `ℝ` with itself. -/
abbrev mulPairing : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ

instance isPerfPair_mulPairing : mulPairing.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_ <;>
  · rw [injective_iff_map_eq_zero]
    intro x hx
    simpa using LinearMap.congr_fun hx 1

theorem flip_mulPairing : mulPairing.flip = mulPairing := by
  ext
  simp

/-- The interval `[-1, 1]` is its own polar. -/
theorem polar_Icc : mulPairing.oneSidedPolar (Icc (-1 : ℝ) 1) = Icc (-1) 1 := by
  ext y
  rw [LinearMap.mem_oneSidedPolar]
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    simp only [LinearMap.mul_apply'] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ x ⟨h3, h4⟩
    rw [LinearMap.mul_apply']
    nlinarith

/-- The free sum with the interval `[-1, 1]` is a bipyramid. -/
theorem freeSum_Icc_eq_bipyramid (P : Set E) :
    freeSum P (Icc (-1 : ℝ) 1) = bipyramid (P ×ˢ {0}) (0, 1) (0, -1) := by
  rw [bipyramid_eq_convexHull_union_segment, freeSum]
  congr 2
  rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1), segment_symm,
    ← _root_.Prod.image_mk_segment_right,
    singleton_prod]

/-- The points `(0, 1)` and `(0, -1)` are apexes of a bipyramid over `P × {0}` if `0` is a relative
interior point of `P`. -/
theorem isBipyramidPair_prod (hP : 0 ∈ intrinsicInterior ℝ P) :
    IsBipyramidPair (P ×ˢ {0} : Set (E × ℝ)) (0, 1) (0, -1) := by
  have h1 : ∀ x ∈ affineSpan ℝ (P ×ˢ {0} : Set (E × ℝ)), x.2 = 0 := fun x hx =>
    eq_of_mem_affineSpan (F := P ×ˢ {0}) (l := LinearMap.snd ℝ E ℝ) (c := 0) (fun _ hy => hy.2) hx
  refine ⟨fun h => one_ne_zero (h1 _ h), fun h => ?_, 0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, by ext <;> simp⟩, (isFreeSumPair_prod (Q := Icc (-1 : ℝ) 1) hP ?_).left_mem⟩
  · have := h1 _ h
    norm_num at this
  · refine interior_subset_intrinsicInterior ?_
    rw [interior_Icc]
    norm_num

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair]

/-- **The prism over `P` is the polar of the bipyramid over the polar of `P`** (G. M. Ziegler,
*Lectures on Polytopes*, Example 0.5). -/
theorem prod_Icc_eq_polar_bipyramid (hP : IsPolytope P) (h0 : 0 ∈ P) :
    P ×ˢ Icc (-1 : ℝ) 1 = (prodPairing B mulPairing).flip.oneSidedPolar
      (bipyramid (B.oneSidedPolar P ×ˢ {0}) (0, 1) (0, -1)) := by
  rw [← freeSum_Icc_eq_bipyramid, flip_prodPairing, polar_freeSum, polar_polar B hP h0,
    flip_mulPairing, polar_Icc]

end Prism

end TopComb.Polytopes
