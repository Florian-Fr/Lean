module

public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Projective maps

A linear map `T : E × ℝ → F × ℝ` induces the partial map
`x ↦ (B x + z) / (a x + α)` from `E` to `F`, where `T (x, t) = (B x + t z, a x + t α)`. Points `x`
of `E` are identified with the points `(x, 1)` of height one; the map sends `x` to the point of
height one on the line through `T (x, 1)`. It is used on the open half-space on which the
denominator is positive. If `T` is bijective, the map is a *projective transformation*.

* `TopComb.projectiveDenom T`: the denominator, an affine function on `E`;
  `TopComb.projectiveDomain T`: the open half-space on which it is positive;
  `TopComb.projectiveMap T`: the map. It takes the value `0` at the zeros of the denominator.
* A set `P` is *admissible* for `T` if `P ⊆ projectiveDomain T`; for a convex hull it suffices that
  the denominator is positive on the generating points (`convexHull_subset_projectiveDomain_iff`).
* `TopComb.projectiveMap_comp`, `TopComb.projectivePartialEquiv`: composition and inverse correspond
  to those of the linear maps; `TopComb.projectiveOpenPartialHomeomorph`: a projective
  transformation is a homeomorphism between the two half-spaces.
* `TopComb.image_projectiveMap_convexHull`: projective maps commute with convex hulls of sets on
  which the denominator is positive. In particular the image of a polytope is a polytope
  (`Convex.IsPolytope.image_projectiveMap`).
* `TopComb.projectiveBlock`: the linear map with given `B`, `z`, `a`, `α`.

The existence of projective transformations with given properties is the subject of
`TopComb.Convex.ProjectiveTransformation`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.6.
-/

@[expose] public section

open Set

namespace TopComb

section Algebra

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- The denominator of the projective map induced by a linear map `T`: the height of `T (x, 1)`, an
affine function of `x`. -/
def projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) : E →ᵃ[ℝ] ℝ where
  toFun x := (T (x, 1)).2
  linear := LinearMap.snd ℝ F ℝ ∘ₗ T ∘ₗ LinearMap.inl ℝ E ℝ
  map_vadd' p v := by
    have h : ((v + p, 1) : E × ℝ) = (v, 0) + (p, 1) := by simp
    rw [vadd_eq_add, h, map_add]
    rfl

/-- The open half-space on which the denominator is positive. The projective map induced by `T` is
used on this set. -/
def projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ) : Set E := {x | 0 < projectiveDenom T x}

/-- **The projective map induced by a linear map** `T : E × ℝ → F × ℝ`: the point `x` is sent to the
point `y` such that `(y, 1)` is a multiple of `T (x, 1)`; it has the form
`x ↦ (B x + z) / (a x + α)` (G. M. Ziegler, *Lectures on Polytopes*, Section 2.6). If the
denominator vanishes, the value is `0`. -/
noncomputable def projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) (x : E) : F :=
  (projectiveDenom T x)⁻¹ • (T (x, 1)).1

variable {T : E × ℝ →ₗ[ℝ] F × ℝ} {P S : Set E} {x y : E}

theorem projectiveDenom_apply (T : E × ℝ →ₗ[ℝ] F × ℝ) (x : E) :
    projectiveDenom T x = (T (x, 1)).2 := rfl

@[simp] theorem mem_projectiveDomain : x ∈ projectiveDomain T ↔ 0 < projectiveDenom T x := Iff.rfl

/-- The projective map sends `x` to the point of height one on the line through `T (x, 1)`. -/
theorem map_prod_one (h : projectiveDenom T x ≠ 0) :
    T (x, 1) = projectiveDenom T x • (projectiveMap T x, (1 : ℝ)) := by
  rw [projectiveMap, Prod.smul_mk, smul_inv_smul₀ h, smul_eq_mul, mul_one, projectiveDenom_apply]

/-- An affine function on `E` is the restriction of a linear function on `E × ℝ` to height one. -/
theorem exists_linearMap_apply_prod_one (g : E →ᵃ[ℝ] ℝ) :
    ∃ φ : E × ℝ →ₗ[ℝ] ℝ, ∀ x, φ (x, 1) = g x := by
  refine ⟨g.linear.coprod (LinearMap.toSpanSingleton ℝ ℝ (g 0)), fun x => ?_⟩
  have := g.map_vadd 0 x
  rw [vadd_eq_add, vadd_eq_add, add_zero] at this
  rw [this]
  simp

/-- The restriction of a linear function on `E × ℝ` to height one is an affine function on `E`. -/
theorem exists_affineMap_eq_apply_prod_one (φ : E × ℝ →ₗ[ℝ] ℝ) :
    ∃ g : E →ᵃ[ℝ] ℝ, ∀ x, g x = φ (x, 1) :=
  ⟨projectiveDenom ((0 : E × ℝ →ₗ[ℝ] E).prod φ), fun _ => rfl⟩

theorem projectiveDenom_eq_of_map {d : ℝ} {w : F} (h : T (x, 1) = d • (w, (1 : ℝ))) :
    projectiveDenom T x = d := by
  rw [projectiveDenom_apply, h, Prod.smul_snd, smul_eq_mul, mul_one]

theorem projectiveMap_eq_of_map {d : ℝ} {w : F} (hd : d ≠ 0) (h : T (x, 1) = d • (w, (1 : ℝ))) :
    projectiveMap T x = w := by
  rw [projectiveMap, projectiveDenom_eq_of_map h, h, Prod.smul_fst, inv_smul_smul₀ hd]

theorem convex_projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ) : Convex ℝ (projectiveDomain T) :=
  (convex_Ioi (0 : ℝ)).affine_preimage (projectiveDenom T)

/-- **Admissibility is a condition on the vertices**: the denominator is positive on the convex hull
of `S` if and only if it is positive on `S`. -/
theorem convexHull_subset_projectiveDomain_iff :
    convexHull ℝ S ⊆ projectiveDomain T ↔ ∀ v ∈ S, 0 < projectiveDenom T v :=
  (convex_projectiveDomain T).convexHull_subset_iff

/-! ### Composition and inverse -/

@[simp] theorem projectiveDenom_id (x : E) : projectiveDenom (LinearMap.id : E × ℝ →ₗ[ℝ] _) x = 1 :=
  rfl

@[simp] theorem projectiveMap_id (x : E) : projectiveMap (LinearMap.id : E × ℝ →ₗ[ℝ] _) x = x :=
  projectiveMap_eq_of_map one_ne_zero (one_smul ℝ _).symm

theorem map_map_prod_one (T' : F × ℝ →ₗ[ℝ] G × ℝ) (h : projectiveDenom T x ≠ 0) :
    T' (T (x, 1)) = projectiveDenom T x • T' (projectiveMap T x, 1) := by
  rw [map_prod_one h, map_smul]

/-- The denominators multiply under composition. -/
theorem projectiveDenom_comp (T' : F × ℝ →ₗ[ℝ] G × ℝ) (h : projectiveDenom T x ≠ 0) :
    projectiveDenom (T' ∘ₗ T) x = projectiveDenom T x * projectiveDenom T' (projectiveMap T x) := by
  rw [projectiveDenom_apply, LinearMap.comp_apply, map_map_prod_one T' h]
  rfl

/-- **Projective maps are closed under composition**: the composition is induced by the composition
of the linear maps. -/
theorem projectiveMap_comp (T' : F × ℝ →ₗ[ℝ] G × ℝ) (h : projectiveDenom T x ≠ 0) :
    projectiveMap (T' ∘ₗ T) x = projectiveMap T' (projectiveMap T x) := by
  rw [projectiveMap, projectiveDenom_comp T' h, LinearMap.comp_apply, map_map_prod_one T' h,
    Prod.smul_fst, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ h]
  rfl

/-- On the domain of `T`, the domain of the composition is the preimage of the domain of `T'`. -/
theorem mem_projectiveDomain_comp (T' : F × ℝ →ₗ[ℝ] G × ℝ) (h : x ∈ projectiveDomain T) :
    x ∈ projectiveDomain (T' ∘ₗ T) ↔ projectiveMap T x ∈ projectiveDomain T' := by
  rw [mem_projectiveDomain, mem_projectiveDomain, projectiveDenom_comp T' (ne_of_gt h),
    mul_pos_iff_of_pos_left h]

/-- A nonzero multiple of a linear map induces the same projective map. -/
theorem projectiveMap_smul {c : ℝ} (hc : c ≠ 0) (T : E × ℝ →ₗ[ℝ] F × ℝ) :
    projectiveMap (c • T) = projectiveMap T := by
  funext x
  have h : projectiveDenom (c • T) x = c * projectiveDenom T x := rfl
  rw [projectiveMap, h, LinearMap.smul_apply, Prod.smul_fst, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ hc, projectiveMap]

/-- A positive multiple of a linear map has the same domain. -/
theorem projectiveDomain_smul {c : ℝ} (hc : 0 < c) (T : E × ℝ →ₗ[ℝ] F × ℝ) :
    projectiveDomain (c • T) = projectiveDomain T := by
  ext x
  exact mul_pos_iff_of_pos_left hc

section Equiv

variable (T : (E × ℝ) ≃ₗ[ℝ] (F × ℝ))

theorem symm_map_prod_one (h : projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x ≠ 0) :
    T.symm (projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) x, (1 : ℝ)) =
      (projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x)⁻¹ • (x, (1 : ℝ)) := by
  rw [LinearEquiv.symm_apply_eq, map_smul, eq_inv_smul_iff₀ h]
  exact (map_prod_one h).symm

/-- The denominator of the inverse transformation. -/
theorem projectiveDenom_symm (h : projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x ≠ 0) :
    projectiveDenom (T.symm : F × ℝ →ₗ[ℝ] E × ℝ) (projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) x) =
      (projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x)⁻¹ :=
  projectiveDenom_eq_of_map (symm_map_prod_one T h)

/-- **The inverse of a projective transformation** is induced by the inverse linear map. -/
theorem projectiveMap_symm (h : projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) x ≠ 0) :
    projectiveMap (T.symm : F × ℝ →ₗ[ℝ] E × ℝ) (projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) x) = x :=
  projectiveMap_eq_of_map (inv_ne_zero h) (symm_map_prod_one T h)

/-- **A projective transformation** as a bijection between the open half-spaces on which the
denominators of `T` and of its inverse are positive. -/
@[simps]
noncomputable def projectivePartialEquiv : PartialEquiv E F where
  toFun := projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ)
  invFun := projectiveMap (T.symm : F × ℝ →ₗ[ℝ] E × ℝ)
  source := projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ)
  target := projectiveDomain (T.symm : F × ℝ →ₗ[ℝ] E × ℝ)
  map_source' x h := by
    rw [mem_projectiveDomain, projectiveDenom_symm T (ne_of_gt h)]
    exact inv_pos.2 h
  map_target' x h := by
    have := projectiveDenom_symm T.symm (ne_of_gt h)
    rw [LinearEquiv.symm_symm] at this
    rw [mem_projectiveDomain, this]
    exact inv_pos.2 h
  left_inv' x h := projectiveMap_symm T (ne_of_gt h)
  right_inv' x h := projectiveMap_symm T.symm (ne_of_gt h)

/-- A projective transformation maps its domain bijectively onto the domain of the inverse. -/
theorem bijOn_projectiveMap : BijOn (projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ))
    (projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ)) (projectiveDomain (T.symm : F × ℝ →ₗ[ℝ] E × ℝ)) :=
  (projectivePartialEquiv T).bijOn

end Equiv

/-- An injective linear map induces an injective map on its domain. -/
theorem injOn_projectiveMap (hT : Function.Injective T) :
    InjOn (projectiveMap T) (projectiveDomain T) := by
  intro x hx y hy h
  have hx' : T ((projectiveDenom T x)⁻¹ • (x, (1 : ℝ))) = (projectiveMap T x, 1) := by
    rw [map_smul, map_prod_one (ne_of_gt hx), inv_smul_smul₀ (ne_of_gt hx)]
  have hy' : T ((projectiveDenom T y)⁻¹ • (y, (1 : ℝ))) = (projectiveMap T y, 1) := by
    rw [map_smul, map_prod_one (ne_of_gt hy), inv_smul_smul₀ (ne_of_gt hy)]
  have h1 := hT (hx'.trans ((congrArg (fun w => (w, (1 : ℝ))) h).trans hy'.symm))
  have h2 := congrArg Prod.snd h1
  simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h2
  have h3 := congrArg Prod.fst h1
  simp only [Prod.smul_fst, h2] at h3
  exact smul_right_injective E (inv_ne_zero (ne_of_gt hy)) h3

/-! ### Convex combinations and convex hulls -/

/-- The value of a projective map at a convex combination: it is again a convex combination of the
values, with other weights. -/
theorem projectiveMap_combo (hx : x ∈ projectiveDomain T) (hy : y ∈ projectiveDomain T) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ (0 < a → 0 < u) ∧ (0 < b → 0 < v) ∧
      projectiveMap T (a • x + b • y) = u • projectiveMap T x + v • projectiveMap T y := by
  have hD : 0 < a * projectiveDenom T x + b * projectiveDenom T y :=
    convex_Ioi (0 : ℝ) hx hy ha hb hab
  set D := a * projectiveDenom T x + b * projectiveDenom T y with hDdef
  have hx0 : 0 < projectiveDenom T x := hx
  have hy0 : 0 < projectiveDenom T y := hy
  refine ⟨a * projectiveDenom T x / D, b * projectiveDenom T y / D, by positivity, by positivity,
    by rw [← add_div, div_self hD.ne'], fun h => by positivity, fun h => by positivity, ?_⟩
  refine projectiveMap_eq_of_map hD.ne' ?_
  have h1 : ((a • x + b • y, 1) : E × ℝ) = a • (x, 1) + b • (y, 1) := by simp [hab]
  rw [h1, map_add, map_smul, map_smul, map_prod_one hx0.ne', map_prod_one hy0.ne']
  ext
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_smul]
    congr 2 <;> field_simp
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hDdef]

/-- Each convex combination of two values of a projective map is the value at a convex combination
of the points. -/
theorem exists_projectiveMap_eq_combo (hx : x ∈ projectiveDomain T) (hy : y ∈ projectiveDomain T)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      projectiveMap T (a • x + b • y) = u • projectiveMap T x + v • projectiveMap T y := by
  have hx0 : 0 < projectiveDenom T x := hx
  have hy0 : 0 < projectiveDenom T y := hy
  have hS : 0 < u / projectiveDenom T x + v / projectiveDenom T y := by
    rcases hu.eq_or_lt with rfl | hu'
    · obtain rfl : v = 1 := by linarith
      positivity
    · positivity
  set S := u / projectiveDenom T x + v / projectiveDenom T y with hSdef
  have hab : u / projectiveDenom T x / S + v / projectiveDenom T y / S = 1 := by
    rw [← add_div, div_self hS.ne']
  refine ⟨u / projectiveDenom T x / S, v / projectiveDenom T y / S, by positivity, by positivity,
    hab, projectiveMap_eq_of_map (inv_ne_zero hS.ne') ?_⟩
  have h1 : (((u / projectiveDenom T x / S) • x + (v / projectiveDenom T y / S) • y, 1) : E × ℝ) =
      (u / projectiveDenom T x / S) • (x, 1) + (v / projectiveDenom T y / S) • (y, 1) := by
    simp [hab]
  rw [h1, map_add, map_smul, map_smul, map_prod_one hx0.ne', map_prod_one hy0.ne']
  ext
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_smul]
    congr 2 <;> field_simp
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
    field_simp
    exact huv

/-- The points of the domain whose values lie in a convex set form a convex set. -/
theorem convex_inter_preimage_projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) {C : Set F}
    (hC : Convex ℝ C) : Convex ℝ (projectiveDomain T ∩ projectiveMap T ⁻¹' C) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, v, hu, hv, huv, -, -, h⟩ := projectiveMap_combo hx.1 hy.1 ha hb hab
  exact ⟨convex_projectiveDomain T hx.1 hy.1 ha hb hab, by
    rw [mem_preimage, h]
    exact hC hx.2 hy.2 hu hv huv⟩

/-- The image of a convex set in the domain is convex. -/
theorem _root_.Convex.image_projectiveMap (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T) :
    Convex ℝ (projectiveMap T '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
  obtain ⟨a, b, ha, hb, hab, h⟩ := exists_projectiveMap_eq_combo (hT hx) (hT hy) hu hv huv
  exact ⟨_, hP hx hy ha hb hab, h⟩

/-- **Projective maps commute with convex hulls** of sets on which the denominator is positive. -/
theorem image_projectiveMap_convexHull (hS : S ⊆ projectiveDomain T) :
    projectiveMap T '' convexHull ℝ S = convexHull ℝ (projectiveMap T '' S) := by
  refine Subset.antisymm ?_ (convexHull_min (image_mono (subset_convexHull ℝ S)) ?_)
  · rw [image_subset_iff]
    have h : S ⊆ projectiveDomain T ∩ projectiveMap T ⁻¹' convexHull ℝ (projectiveMap T '' S) :=
      fun x hx => ⟨hS hx, subset_convexHull ℝ _ (mem_image_of_mem _ hx)⟩
    exact (convexHull_min h
      (convex_inter_preimage_projectiveMap T (convex_convexHull ℝ _))).trans inter_subset_right
  · exact (convex_convexHull ℝ S).image_projectiveMap
      (convexHull_subset_projectiveDomain_iff.2 fun x hx => hS hx)

/-- **The image of a polytope under a projective map is a polytope**, if the denominator is positive
on it. -/
theorem _root_.Convex.IsPolytope.image_projectiveMap (hP : Convex.IsPolytope P)
    (hT : P ⊆ projectiveDomain T) : Convex.IsPolytope (projectiveMap T '' P) := by
  classical
  obtain ⟨V, rfl⟩ := hP
  refine ⟨V.image (projectiveMap T), ?_⟩
  rw [Finset.coe_image, image_projectiveMap_convexHull ((subset_convexHull ℝ _).trans hT)]

/-! ### Formulas -/

/-- The linear map `(x, t) ↦ (B x + t z, a x + t α)`, with the block matrix `(B z; a α)`. -/
def projectiveBlock (B : E →ₗ[ℝ] F) (z : F) (a : Module.Dual ℝ E) (α : ℝ) :
    E × ℝ →ₗ[ℝ] F × ℝ :=
  (B.coprod (LinearMap.toSpanSingleton ℝ F z)).prod (a.coprod (LinearMap.toSpanSingleton ℝ ℝ α))

section Block

variable (B : E →ₗ[ℝ] F) (z : F) (a : Module.Dual ℝ E) (α : ℝ)

@[simp] theorem projectiveBlock_apply (w : E × ℝ) :
    projectiveBlock B z a α w = (B w.1 + w.2 • z, a w.1 + w.2 * α) := rfl

/-- Every linear map `E × ℝ → F × ℝ` is given by a block matrix. -/
theorem exists_eq_projectiveBlock (T : E × ℝ →ₗ[ℝ] F × ℝ) :
    ∃ B z a α, T = projectiveBlock B z a α := by
  refine ⟨LinearMap.fst ℝ F ℝ ∘ₗ T ∘ₗ LinearMap.inl ℝ E ℝ, (T (0, 1)).1,
    LinearMap.snd ℝ F ℝ ∘ₗ T ∘ₗ LinearMap.inl ℝ E ℝ, (T (0, 1)).2, ?_⟩
  ext <;> simp [Prod.mk_zero_zero]

theorem projectiveDenom_projectiveBlock (x : E) :
    projectiveDenom (projectiveBlock B z a α) x = a x + α := by
  simp [projectiveDenom_apply]

/-- **The formula for a projective map**: `x ↦ (B x + z) / (a x + α)`. -/
theorem projectiveMap_projectiveBlock (x : E) :
    projectiveMap (projectiveBlock B z a α) x = (a x + α)⁻¹ • (B x + z) := by
  simp [projectiveMap, projectiveDenom_projectiveBlock]

/-- Adding a constant to a projective map: `x ↦ (B x + z) / (a x + α) + z'` is the projective map of
the matrix `(B + z' a, z + α z'; a, α)`. -/
theorem projectiveMap_projectiveBlock_add (z' : F) {x : E} (hx : a x + α ≠ 0) :
    projectiveMap (projectiveBlock (B + a.smulRight z') (z + α • z') a α) x =
      (a x + α)⁻¹ • (B x + z) + z' := by
  have h : B x + a x • z' + (z + α • z') = (B x + z) + (a x + α) • z' := by module
  rw [projectiveMap_projectiveBlock, LinearMap.add_apply, LinearMap.smulRight_apply, h, smul_add,
    inv_smul_smul₀ hx]

end Block

end Algebra

section Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_projectiveDenom (T : E × ℝ →ₗ[ℝ] F × ℝ) : Continuous (projectiveDenom T) :=
  (projectiveDenom T).continuous_of_finiteDimensional

theorem isOpen_projectiveDomain (T : E × ℝ →ₗ[ℝ] F × ℝ) : IsOpen (projectiveDomain T) :=
  isOpen_lt continuous_const (continuous_projectiveDenom T)

theorem continuousOn_projectiveMap (T : E × ℝ →ₗ[ℝ] F × ℝ) :
    ContinuousOn (projectiveMap T) (projectiveDomain T) := by
  refine ((continuous_projectiveDenom T).continuousOn.inv₀ fun x hx => ne_of_gt hx).smul ?_
  exact ((continuous_fst.comp T.continuous_of_finiteDimensional).comp
    (continuous_id.prodMk continuous_const)).continuousOn

/-- A projective transformation is a homeomorphism between the open half-spaces on which the
denominators of the transformation and of its inverse are positive. -/
noncomputable def projectiveOpenPartialHomeomorph [FiniteDimensional ℝ F]
    (T : (E × ℝ) ≃ₗ[ℝ] (F × ℝ)) : OpenPartialHomeomorph E F where
  toPartialEquiv := projectivePartialEquiv T
  open_source := isOpen_projectiveDomain _
  open_target := isOpen_projectiveDomain _
  continuousOn_toFun := continuousOn_projectiveMap _
  continuousOn_invFun := continuousOn_projectiveMap _

end Topology

end TopComb
