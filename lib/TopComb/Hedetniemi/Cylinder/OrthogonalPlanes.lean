module

public import TopComb.Hedetniemi.Product.NullFamily
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Families of planes over spheres

Two linear isometric embeddings `e`, `T` of `U` in `E` with `e z ⟂ T z` for all `z` give the planes
spanned by `e z` and `T z` over the unit sphere of `U`, with the orthogonal projections
(`orthogonalPlanes`). For an even number `L` with `s ≤ L ≤ J` such embeddings of `ℝˢ` in `ℝᴶ` are
obtained from a complex structure of `ℝᴸ` (`exists_planeFamily`).
-/

@[expose] public section

noncomputable section
open Set Metric Topology Module
open scoped InnerProductSpace
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi

variable {U E F : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The planes spanned by `e z` and `T z` for `z` in the unit sphere, with the orthogonal
projections to them. -/
def orthogonalPlanes (e T : U →ₗᵢ[ℝ] E) (h : ∀ z, ⟪e z, T z⟫_ℝ = 0) :
    PlaneFamily (UnitSphere U) E where
  ι := ⟨fun z => (EuclideanSpace.proj (0 : Fin 2)).smulRight (e z.val) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (T z.val),
    ((ContinuousLinearMap.smulRightL ℝ V E (EuclideanSpace.proj 0)).continuous.comp
      (e.continuous.comp continuous_subtype_val)).add
        ((ContinuousLinearMap.smulRightL ℝ V E (EuclideanSpace.proj 1)).continuous.comp
          (T.continuous.comp continuous_subtype_val))⟩
  π := ⟨fun z => (innerSL ℝ (e z.val)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (innerSL ℝ (T z.val)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
    (((ContinuousLinearMap.smulRightL ℝ E V).flip _).continuous.comp
      ((innerSL ℝ).continuous.comp (e.continuous.comp continuous_subtype_val))).add
        (((ContinuousLinearMap.smulRightL ℝ E V).flip _).continuous.comp
          ((innerSL ℝ).continuous.comp (T.continuous.comp continuous_subtype_val)))⟩
  π_ι z v := by
    have hz : ‖z.val‖ = 1 := norm_eq_of_mem_sphere z
    have h1 : ⟪e z.val, e z.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, e.norm_map, hz, one_pow]
    have h2 : ⟪T z.val, T z.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, T.norm_map, hz, one_pow]
    have h3 := h z.val
    have h4 : ⟪T z.val, e z.val⟫_ℝ = 0 := (real_inner_comm _ _).trans h3
    change ⟪e z.val, v 0 • e z.val + v 1 • T z.val⟫_ℝ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ⟪T z.val, v 0 • e z.val + v 1 • T z.val⟫_ℝ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = v
    simp only [inner_add_right, real_inner_smul_right, h1, h2, h3, h4, mul_one, mul_zero, add_zero,
      zero_add]
    ext i
    fin_cases i <;> simp
  ι_neg z := by
    ext v
    change v 0 • e (-z.val) + v 1 • T (-z.val) = -(v 0 • e z.val + v 1 • T z.val)
    rw [map_neg, map_neg, smul_neg, smul_neg, neg_add]
  π_neg z := by
    refine ContinuousLinearMap.ext fun x => ?_
    let a : V := EuclideanSpace.single 0 1
    let c : V := EuclideanSpace.single 1 1
    change ⟪e (-z.val), x⟫_ℝ • a + ⟪T (-z.val), x⟫_ℝ • c =
      -(⟪e z.val, x⟫_ℝ • a + ⟪T z.val, x⟫_ℝ • c)
    rw [map_neg, map_neg, inner_neg_left, inner_neg_left, neg_smul, neg_smul, neg_add]

/-- A finite-dimensional real inner product space embeds isometrically in every such space of at
least the same dimension. -/
lemma exists_linearIsometry [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
    (h : finrank ℝ U ≤ finrank ℝ E) : Nonempty (U →ₗᵢ[ℝ] E) := by
  let u := stdOrthonormalBasis ℝ U
  let e := stdOrthonormalBasis ℝ E
  let f : U →ₗ[ℝ] E := u.toBasis.constr ℝ fun i => e (Fin.castLE h i)
  have hf : f ∘ u.toBasis = e ∘ Fin.castLE h :=
    funext fun i => u.toBasis.constr_basis ℝ _ i
  exact ⟨f.isometryOfOrthonormal (v := u.toBasis) (by simp)
    (by rw [hf]; exact e.orthonormal.comp _ (Fin.castLE_injective h))⟩

/-- The rotation `(x, y) ↦ (-y, x)` of `F × F` with the Euclidean norm. -/
def quarterTurn (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    WithLp 2 (F × F) →ₗᵢ[ℝ] WithLp 2 (F × F) where
  toFun x := WithLp.toLp 2 (-x.snd, x.fst)
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
    exact neg_add _ _
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
    exact (smul_neg _ _).symm
  norm_map' x := by
    change ‖WithLp.toLp 2 (-x.snd, x.fst)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖-x.snd‖ ^ 2 + ‖x.fst‖ ^ 2 = _
    rw [norm_neg, add_comm]

lemma inner_quarterTurn (x : WithLp 2 (F × F)) : ⟪x, quarterTurn F x⟫_ℝ = 0 := by
  change ⟪x.fst, -x.snd⟫_ℝ + ⟪x.snd, x.fst⟫_ℝ = 0
  rw [inner_neg_right, real_inner_comm, neg_add_cancel]

/-- For an even number `L` with `s ≤ L ≤ J` there is a family of planes in `ℝᴶ` over the unit sphere
of `ℝˢ`. -/
theorem exists_planeFamily {s L J : ℕ} (hL : Even L) (hs : s ≤ L) (hJ : L ≤ J) :
    Nonempty (PlaneFamily (UnitSphere (Height.W s)) (Height.W J)) := by
  obtain ⟨l, rfl⟩ := hL
  have hd : finrank ℝ (WithLp 2 (Height.W l × Height.W l)) = l + l := by
    rw [(WithLp.linearEquiv 2 ℝ (Height.W l × Height.W l)).finrank_eq, finrank_prod,
      finrank_euclideanSpace, Fintype.card_fin]
  have : FiniteDimensional ℝ (WithLp 2 (Height.W l × Height.W l)) :=
    (WithLp.linearEquiv 2 ℝ (Height.W l × Height.W l)).symm.finiteDimensional
  obtain ⟨i⟩ := exists_linearIsometry (U := Height.W s) (E := WithLp 2 (Height.W l × Height.W l))
    (by rw [hd, finrank_euclideanSpace, Fintype.card_fin]; exact hs)
  obtain ⟨j⟩ := exists_linearIsometry (U := WithLp 2 (Height.W l × Height.W l)) (E := Height.W J)
    (by rw [hd, finrank_euclideanSpace, Fintype.card_fin]; exact hJ)
  refine ⟨orthogonalPlanes (j.comp i) (j.comp ((quarterTurn (Height.W l)).comp i)) fun z => ?_⟩
  exact (j.inner_map_map _ _).trans (inner_quarterTurn _)

end TopComb.Hedetniemi
