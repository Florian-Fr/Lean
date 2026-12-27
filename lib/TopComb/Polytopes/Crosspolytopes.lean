module

public import TopComb.Polytope.Cube
public import TopComb.Polytopes.Bipyramids
public import TopComb.Polytopes.PiFaces
public import TopComb.Polytopes.PolarPairing

/-!
# Cubes and crosspolytopes

The cube `cube n = [-1, 1]ⁿ` and the crosspolytope `crosspolytope n`, the set of the points `x` with
`∑ |x i| ≤ 1`, are polar to each other.

* `TopComb.Polytopes.cube_eq_convexHull`, `crosspolytope_eq_convexHull`: **the cube is the convex
  hull of the sign vectors, and the crosspolytope is the convex hull of the points `±e_i`** (for
  `1 ≤ n`).
* `TopComb.Polytopes.polar_cube`, `polar_crosspolytope`: **the two polytopes are polar to each
  other** with respect to the dot product; `isCombinatoriallyPolar_cube`.
* `TopComb.Polytopes.isSimple_cube`, `isSimplicial_crosspolytope`: **the cube is simple and the
  crosspolytope is simplicial**.
* `TopComb.Polytopes.extremePoints_cube`, `ncard_extremePoints_cube`, `ncard_facets_cube`: the cube
  has `2 ^ n` vertices and `2 n` facets.
* `TopComb.Polytopes.crosspolytope_succ`: the crosspolytope of dimension `n + 1` is a bipyramid over
  that of dimension `n`; `cube_succ`: the cube of dimension `n + 1` is a prism over that of
  dimension `n`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Examples 0.4 and 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {n : ℕ}

/-! ### Cubes -/

theorem cube_eq_pi (n : ℕ) : cube n = univ.pi fun _ => Icc (-1 : ℝ) 1 := by
  ext x
  simp only [mem_cube, abs_le, mem_univ_pi, Set.mem_Icc]

theorem Icc_eq_segment : Icc (-1 : ℝ) 1 = segment ℝ (-1) 1 :=
  (segment_eq_Icc (by norm_num)).symm

/-- **The cube is the convex hull of the sign vectors** (G. M. Ziegler, *Lectures on Polytopes*,
Example 0.4). -/
theorem cube_eq_convexHull (n : ℕ) :
    cube n = convexHull ℝ {x : Fin n → ℝ | ∀ i, x i = 1 ∨ x i = -1} := by
  have h : {x : Fin n → ℝ | ∀ i, x i = 1 ∨ x i = -1} = univ.pi fun _ => {1, -1} := by
    ext x
    simp
  rw [h, convexHull_pi, cube_eq_pi]
  simp only [convexHull_pair, segment_symm ℝ (1 : ℝ), ← Icc_eq_segment]

/-- The vertices of the cube are the sign vectors. -/
theorem extremePoints_cube (n : ℕ) :
    (cube n).extremePoints ℝ = {x : Fin n → ℝ | ∀ i, x i = 1 ∨ x i = -1} := by
  rw [cube_eq_pi, extremePoints_pi, Icc_eq_segment, extremePoints_segment_eq]
  ext x
  simp only [mem_univ_pi, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, or_comm]

theorem ncard_extremePoints_cube (n : ℕ) : ((cube n).extremePoints ℝ).ncard = 2 ^ n := by
  rw [cube_eq_pi, ncard_extremePoints_pi, Icc_eq_segment, extremePoints_segment_eq,
    ncard_pair (by norm_num), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem ncard_facets_cube (n : ℕ) : {H | IsFacet (cube n) H}.ncard = 2 * n := by
  rw [cube_eq_pi, Icc_eq_segment, ncard_facets_pi (fun _ => isPolytope_segment _ _)
    fun _ => ⟨_, left_mem_segment ℝ _ _⟩, ncard_facets_segment (by norm_num), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem zero_mem_interior_cube (n : ℕ) : (0 : Fin n → ℝ) ∈ interior (cube n) :=
  mem_interior.2 ⟨_, Metric.ball_subset_closedBall, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩

theorem affineDim_cube (n : ℕ) : affineDim (cube n) = n := by
  rw [affineDim_eq_finrank ⟨0, zero_mem_interior_cube n⟩, Module.finrank_fin_fun]

/-- **The cube is a simple polytope** (G. M. Ziegler, *Lectures on Polytopes*, Example 0.4). -/
theorem isSimple_cube (n : ℕ) : IsSimple (cube n) := by
  rw [cube_eq_pi, Icc_eq_segment]
  exact isSimple_pi (fun _ => isPolytope_segment _ _) (fun _ => ⟨_, left_mem_segment ℝ _ _⟩)
    fun _ => isSimple_of_affineDim_le_two (isPolytope_segment _ _)
      ((affineDim_segment (by norm_num)).le.trans one_le_two)

/-! ### Crosspolytopes -/

/-- The **crosspolytope** of dimension `n`: the points `x` with `∑ |x i| ≤ 1`. -/
def crosspolytope (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, |x i| ≤ 1}

theorem mem_crosspolytope {x : Fin n → ℝ} : x ∈ crosspolytope n ↔ ∑ i, |x i| ≤ 1 := Iff.rfl

theorem convex_crosspolytope (n : ℕ) : Convex ℝ (crosspolytope n) := by
  intro x hx y hy a b ha hb hab
  calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

theorem single_mem_crosspolytope (i : Fin n) : (Pi.single i 1 : Fin n → ℝ) ∈ crosspolytope n := by
  rw [mem_crosspolytope, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem neg_mem_crosspolytope {x : Fin n → ℝ} (hx : x ∈ crosspolytope n) :
    -x ∈ crosspolytope n := by
  rw [mem_crosspolytope] at hx ⊢
  simpa using hx

/-- **The crosspolytope is the convex hull of the points `±e_i`** (G. M. Ziegler, *Lectures on
Polytopes*, Example 0.4). -/
theorem crosspolytope_eq_convexHull (hn : 1 ≤ n) :
    crosspolytope n = convexHull ℝ (range (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) ∪
      range fun i => -Pi.single i 1) := by
  set S : Set (Fin n → ℝ) := range (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) ∪
      range fun i => -Pi.single i 1
  apply Subset.antisymm
  · intro x hx
    have hc := convex_convexHull ℝ S
    have h1 : ∀ i, (Pi.single i 1 : Fin n → ℝ) ∈ convexHull ℝ S := fun i =>
      subset_convexHull ℝ S (Or.inl ⟨i, rfl⟩)
    have h2 : ∀ i, (-Pi.single i 1 : Fin n → ℝ) ∈ convexHull ℝ S := fun i =>
      subset_convexHull ℝ S (Or.inr ⟨i, rfl⟩)
    have h0 : (0 : Fin n → ℝ) ∈ convexHull ℝ S := by
      have h3 := hc (h1 ⟨0, hn⟩) (h2 ⟨0, hn⟩) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
      simpa using h3
    let w : Option (Fin n) → ℝ := fun o => o.elim (1 - ∑ i, |x i|) fun i => |x i|
    let z : Option (Fin n) → (Fin n → ℝ) := fun o =>
      o.elim 0 fun i => if 0 ≤ x i then Pi.single i 1 else -Pi.single i 1
    have h4 : ∑ o, w o • z o ∈ convexHull ℝ S := by
      refine hc.sum_mem (fun o _ => ?_) ?_ fun o _ => ?_
      · cases o with
        | none => exact sub_nonneg.2 hx
        | some i => exact abs_nonneg _
      · rw [Fintype.sum_option]
        exact sub_add_cancel _ _
      · cases o with
        | none => exact h0
        | some i =>
          change (if 0 ≤ x i then Pi.single i 1 else -Pi.single i 1) ∈ convexHull ℝ S
          split_ifs
          exacts [h1 i, h2 i]
    have h5 : ∑ o, w o • z o = x := by
      rw [Fintype.sum_option]
      change (1 - ∑ i, |x i|) • (0 : Fin n → ℝ) +
        ∑ i, |x i| • (if 0 ≤ x i then Pi.single i 1 else -Pi.single i 1) = x
      rw [smul_zero, zero_add]
      conv_rhs => rw [← Finset.univ_sum_single x]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [abs_of_nonneg h, ← Pi.single_smul, smul_eq_mul, mul_one]
      · rw [abs_of_neg (not_le.1 h), neg_smul_neg, ← Pi.single_smul, smul_eq_mul, mul_one]
    rwa [h5] at h4
  · refine convexHull_min ?_ (convex_crosspolytope n)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact single_mem_crosspolytope i
    · exact neg_mem_crosspolytope (single_mem_crosspolytope i)

/-! ### Polarity -/

instance isPerfPair_dotProductBilin (n : ℕ) :
    (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ).IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_ <;>
  · rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    simpa using LinearMap.congr_fun hx (Pi.single i 1)

/-- **The polar of the cube is the crosspolytope** (G. M. Ziegler, *Lectures on Polytopes*,
Example 0.4). -/
theorem polar_cube (n : ℕ) :
    (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ).oneSidedPolar (cube n) =
      crosspolytope n := by
  ext y
  rw [LinearMap.mem_oneSidedPolar, mem_crosspolytope]
  constructor
  · intro h
    have h1 := h (fun i => if 0 ≤ y i then 1 else -1) (mem_cube.2 fun i => by
      split_ifs <;> simp)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h1
    dsimp only
    split_ifs with h2
    · rw [abs_of_nonneg h2, one_mul]
    · rw [abs_of_neg (not_le.1 h2), neg_one_mul]
  · intro h x hx
    change ∑ i, x i * y i ≤ 1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    calc x i * y i ≤ |x i * y i| := le_abs_self _
      _ = |x i| * |y i| := abs_mul _ _
      _ ≤ 1 * |y i| := mul_le_mul_of_nonneg_right (mem_cube.1 hx i) (abs_nonneg _)
      _ = |y i| := one_mul _

theorem flip_dotProductBilin (n : ℕ) :
    (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ).flip = dotProductBilin ℝ ℝ :=
  LinearMap.ext fun x => LinearMap.ext fun y => dotProduct_comm y x

/-- **The polar of the crosspolytope is the cube** (G. M. Ziegler, *Lectures on Polytopes*,
Example 0.4). -/
theorem polar_crosspolytope (n : ℕ) :
    (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ).oneSidedPolar
      (crosspolytope n) = cube n := by
  have h := polar_polar (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (isPolytope_cube n) (zero_mem_cube n)
  rwa [flip_dotProductBilin, polar_cube] at h

/-- The crosspolytope is a polytope. -/
theorem isPolytope_crosspolytope (n : ℕ) : IsPolytope (crosspolytope n) := by
  rw [← polar_cube]
  exact isPolytope_polar _ (isPolytope_cube n) (zero_mem_interior_cube n)

theorem zero_mem_interior_crosspolytope (n : ℕ) : (0 : Fin n → ℝ) ∈ interior (crosspolytope n) := by
  rw [← polar_cube]
  exact zero_mem_interior_polar _ (isPolytope_cube n).isBounded

theorem affineDim_crosspolytope (n : ℕ) : affineDim (crosspolytope n) = n := by
  rw [affineDim_eq_finrank ⟨0, zero_mem_interior_crosspolytope n⟩, Module.finrank_fin_fun]

/-- The cube and the crosspolytope have opposite face lattices. -/
theorem isCombinatoriallyPolar_cube (n : ℕ) :
    IsCombinatoriallyPolar (cube n) (crosspolytope n) := by
  have h := polarFaceOrderIso (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (isPolytope_cube n) (zero_mem_interior_cube n)
  rw [polar_cube] at h
  exact ⟨h⟩

/-- **The crosspolytope is a simplicial polytope** (G. M. Ziegler, *Lectures on Polytopes*,
Example 0.4). -/
theorem isSimplicial_crosspolytope (n : ℕ) : IsSimplicial (crosspolytope n) :=
  ((isCombinatoriallyPolar_cube n).isSimple_iff (isPolytope_cube n)
    (isPolytope_crosspolytope n)).1 (isSimple_cube n)

/-! ### Iterated bipyramids and prisms -/

/-- The linear map that appends a coordinate. -/
def snocLinearMap (n : ℕ) : (Fin n → ℝ) × ℝ →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := Fin.snoc x.1 x.2
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snocLinearMap_apply (x : (Fin n → ℝ) × ℝ) :
    snocLinearMap n x = Fin.snoc (α := fun _ => ℝ) x.1 x.2 := rfl

theorem injective_snocLinearMap (n : ℕ) : Function.Injective (snocLinearMap n) := by
  intro x y h
  refine Prod.ext (funext fun i => ?_) ?_
  · simpa [snocLinearMap_apply] using congrFun h i.castSucc
  · simpa [snocLinearMap_apply] using congrFun h (Fin.last n)

/-- **The cube of dimension `n + 1` is the prism over the cube of dimension `n`**, up to the
identification of `ℝⁿ × ℝ` with `ℝⁿ⁺¹` (G. M. Ziegler, *Lectures on Polytopes*, Example 0.5). -/
theorem cube_succ (n : ℕ) : cube (n + 1) = snocLinearMap n '' (cube n ×ˢ Icc (-1) 1) := by
  ext x
  constructor
  · intro hx
    rw [mem_cube] at hx
    refine ⟨(fun i => x i.castSucc, x (Fin.last n)), ⟨mem_cube.2 fun i => hx _,
      abs_le.1 (hx _)⟩, ?_⟩
    exact Fin.snoc_init_self (α := fun _ => ℝ) x
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [mem_cube] at hy ⊢
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [snocLinearMap_apply] using abs_le.2 ht
    · simpa [snocLinearMap_apply] using hy j

/-- **The crosspolytope of dimension `n + 1` is the bipyramid over the crosspolytope of dimension
`n`** in the hyperplane where the last coordinate is `0`, with the apexes `±e_{n + 1}` (G. M.
Ziegler, *Lectures on Polytopes*, Example 0.5). -/
theorem crosspolytope_succ (n : ℕ) :
    crosspolytope (n + 1) = bipyramid (snocLinearMap n '' (crosspolytope n ×ˢ {0}))
      (Pi.single (Fin.last n) 1) (-Pi.single (Fin.last n) 1) := by
  apply Subset.antisymm
  · rw [crosspolytope_eq_convexHull (Nat.succ_pos n)]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    have h1 : ∀ i : Fin n, snocLinearMap n (Pi.single i 1, 0) = Pi.single i.castSucc 1 := by
      intro i
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [snocLinearMap_apply, (Fin.castSucc_lt_last i).ne']
      · simp [snocLinearMap_apply, Pi.single_apply]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine subset_convexHull ℝ _ ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨_, ⟨single_mem_crosspolytope j, mem_singleton 0⟩, h1 j⟩
    · refine subset_convexHull ℝ _ ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Or.inr (Or.inr rfl)
      · refine Or.inl ⟨-(Pi.single j 1, 0), ⟨neg_mem_crosspolytope (single_mem_crosspolytope j),
          neg_zero⟩, ?_⟩
        rw [map_neg, h1]
  · refine convexHull_min (union_subset ?_ ?_) (convex_crosspolytope _)
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht : t = 0 := ht
      subst ht
      rw [mem_crosspolytope] at hy
      rw [mem_crosspolytope, Fin.sum_univ_castSucc]
      simpa [snocLinearMap_apply] using hy
    · exact insert_subset (single_mem_crosspolytope _)
        (singleton_subset_iff.2 (neg_mem_crosspolytope (single_mem_crosspolytope _)))

/-- The points `±e_{n + 1}` satisfy the condition on the apexes of a bipyramid. -/
theorem isBipyramidPair_crosspolytope (n : ℕ) :
    IsBipyramidPair (snocLinearMap n '' (crosspolytope n ×ˢ {0}))
      (Pi.single (Fin.last n) 1) (-Pi.single (Fin.last n) 1) := by
  set P := snocLinearMap n '' (crosspolytope n ×ˢ {0})
  have hP : IsPolytope P := by
    have h1 : IsPolytope (crosspolytope n ×ˢ ({0} : Set ℝ)) :=
      isPolytope_prod (isPolytope_crosspolytope n) (isPolytope_singleton 0)
    obtain ⟨S, hS⟩ := h1
    classical
    exact ⟨S.image (snocLinearMap n), by
      rw [Finset.coe_image, ← LinearMap.image_convexHull, hS]⟩
  have h1 : ∀ x ∈ affineSpan ℝ P, x (Fin.last n) = 0 := fun x hx =>
    eq_of_mem_affineSpan (F := P) (l := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.last n))
      (c := 0) (by
        rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
        have ht : t = 0 := ht
        simp [snocLinearMap_apply, ht]) hx
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ P :=
    ⟨0, ⟨interior_subset (zero_mem_interior_crosspolytope n), rfl⟩, map_zero _⟩
  refine ⟨fun h => ?_, fun h => ?_, 0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by simp⟩, ?_⟩
  · simpa using h1 _ h
  · simpa using h1 _ h
  · have h2 := (tfae_mem_intrinsicInterior hP h0 rfl).out 1 3
    refine h2.2 fun l c hl hc => ?_
    rw [map_zero] at hc
    subst hc
    have hneg : ∀ x ∈ P, -x ∈ P := by
      rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have ht : t = 0 := ht
      exact ⟨-(y, t), ⟨neg_mem_crosspolytope hy, by simp [ht]⟩, map_neg _ _⟩
    intro x hx
    have h3 := hl _ (hneg x hx)
    rw [map_neg] at h3
    exact le_antisymm (hl x hx) (by linarith)

end TopComb.Polytopes
