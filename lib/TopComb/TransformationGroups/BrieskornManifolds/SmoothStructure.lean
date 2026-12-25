module

public import TopComb.TransformationGroups.BrieskornManifolds.LevelSetCharts
public import TopComb.TransformationGroups.BrieskornVariety
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Brieskorn manifolds as closed smooth manifolds

Bredon, *Introduction to Compact Transformation Groups*, Section V.9 (p. 279). For positive integers
`aᵢ`, `i ∈ ι`, the space `W_a = {z ∈ ℂ^ι | ‖z‖ = 1, ∑ zᵢ^{aᵢ} = 0}` is a regular level set of
`z ↦ (∑ zᵢ^{aᵢ}, ‖z‖²)`, and so a closed smooth submanifold of `ℂ^ι` of dimension `n = 2 |ι| - 3`.

* `TopComb.Brieskorn.isRegularLevel_defFun`: the level is regular;
* the instances `ChartedSpace (Euc n) (Brieskorn a)` and `IsManifold (𝓡 n) ∞ (Brieskorn a)`, for
  `[∀ i, NeZero (a i)]` and `[Fact (2 * Fintype.card ι = n + 3)]`;
* `TopComb.Brieskorn.contMDiff_coe`, `TopComb.Brieskorn.contMDiff_iff`: the inclusion in `ℂ^ι` is
  smooth, and maps into `W_a` are smooth if and only if they are smooth as maps into `ℂ^ι`;
* `TopComb.Brieskorn.tangentIncl`, `TopComb.Brieskorn.injective_tangentIncl`,
  `TopComb.Brieskorn.exists_tangentIncl_eq_iff`: the inclusion is an immersion, with the tangent
  space `{v | ∑ aᵢ zᵢ^{aᵢ-1} vᵢ = 0, Re ⟨z, v⟩ = 0}`.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)

/-- **The defining map** `z ↦ (∑ zᵢ^{aᵢ}, ‖z‖²)` of the Brieskorn manifold `W_a`. -/
def defFun (z : EuclideanSpace ℂ ι) : ℂ × ℝ := (∑ i, z i ^ a i, ‖z‖ ^ 2)

omit [DecidableEq ι] in
theorem brieskornSet_eq : brieskornSet a = {z | defFun a z = (0, 1)} := by
  ext z
  change ‖z‖ = 1 ∧ ∑ i, z i ^ a i = 0 ↔ (∑ i, z i ^ a i, ‖z‖ ^ 2) = ((0, 1) : ℂ × ℝ)
  rw [Prod.mk.injEq, and_comm, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- The derivative of the defining map. -/
def defDeriv (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] ℂ × ℝ :=
  ((∑ i, ((a i : ℂ) * z i ^ (a i - 1)) •
    (EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ)).restrictScalars ℝ).prod
    (2 • innerSL ℝ z)

omit [DecidableEq ι] in
theorem defDeriv_fst (z v : EuclideanSpace ℂ ι) :
    (defDeriv a z v).1 = ∑ i, (a i : ℂ) * z i ^ (a i - 1) * v i := by
  simp [defDeriv]

omit [DecidableEq ι] in
theorem defDeriv_snd (z v : EuclideanSpace ℂ ι) :
    (defDeriv a z v).2 = 2 * ∑ i, (conj (z i) * v i).re := by
  have h : inner ℝ z v = ∑ i, (conj (z i) * v i).re :=
    (PiLp.inner_apply z v).trans (Finset.sum_congr rfl fun i _ =>
      (Complex.inner _ _).trans (congrArg Complex.re (mul_comm _ _)))
  rw [← h]
  change (2 • innerSL ℝ z) v = _
  rw [_root_.smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

omit [DecidableEq ι] in
theorem hasFDerivAt_defFun (z : EuclideanSpace ℂ ι) :
    HasFDerivAt (defFun a) (defDeriv a z) z := by
  refine HasFDerivAt.prodMk (HasFDerivAt.restrictScalars ℝ ?_)
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  refine HasFDerivAt.fun_sum fun i _ => ?_
  rw [← nsmul_eq_mul]
  exact ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).hasFDerivAt (x := z)).pow (a i)

omit [DecidableEq ι] in
theorem contDiff_defFun : ContDiff ℝ ∞ (defFun a) := by
  refine ContDiff.prodMk (ContDiff.sum fun i _ => ?_) (contDiff_norm_sq ℝ)
  exact (((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ).contDiff).pow _

variable {a}

/-- **Regularity**: the derivative of the defining map is onto at the points of `W_a`. The first
component is onto by a coordinate `zᵢ ≠ 0`; the vector `(zᵢ/aᵢ)` is in its kernel, and the second
component is positive on it. -/
theorem surjective_defDeriv (ha : ∀ i, a i ≠ 0) {z : EuclideanSpace ℂ ι}
    (hz : z ∈ brieskornSet a) : Surjective (defDeriv a z) := by
  have ha' : ∀ i, (a i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (ha i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    have : z = 0 := by ext i; exact h i
    simpa [this] using hz.1
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => (a i : ℂ)⁻¹ * z i
  have hu1 : (defDeriv a z u).1 = 0 := by
    rw [defDeriv_fst, ← hz.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a i : ℂ) * z i ^ (a i - 1) * ((a i : ℂ)⁻¹ * z i) = _
    have := ha' i
    field_simp
    exact pow_sub_one_mul (ha i) _
  have hu2 : 0 < (defDeriv a z u).2 := by
    have h : ∀ i, (conj (z i) * u i).re = (a i : ℝ)⁻¹ * ‖z i‖ ^ 2 := fun i => by
      change (conj (z i) * ((a i : ℂ)⁻¹ * z i)).re = _
      rw [mul_left_comm, mul_comm (conj (z i)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [defDeriv_snd]
    refine mul_pos two_pos (Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩)
    · rw [h]
      positivity
    · rw [h]
      have : (0 : ℝ) < a i₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (ha i₀))
      have := norm_pos_iff.2 hi₀
      positivity
  rintro ⟨w, r⟩
  let e : EuclideanSpace ℂ ι :=
    EuclideanSpace.single i₀ (((a i₀ : ℂ) * z i₀ ^ (a i₀ - 1))⁻¹ * w)
  have he : (defDeriv a z e).1 = w := by
    rw [defDeriv_fst, Finset.sum_eq_single i₀]
    · change _ * (EuclideanSpace.single i₀ _ : EuclideanSpace ℂ ι) i₀ = w
      rw [PiLp.single_apply, ite_eq_left rfl, mul_inv_cancel_left₀]
      exact mul_ne_zero (ha' _) (pow_ne_zero _ hi₀)
    · intro i _ hi
      change _ * (EuclideanSpace.single i₀ _ : EuclideanSpace ℂ ι) i = 0
      rw [PiLp.single_apply, ite_eq_right hi, mul_zero]
    · simp
  refine ⟨e + ((r - (defDeriv a z e).2) / (defDeriv a z u).2) • u, ?_⟩
  rw [map_add, map_smul]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.smul_fst, hu1, he, smul_zero, add_zero]
  · rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hu2.ne']
    ring

/-- **`(0, 1)` is a regular value** of `z ↦ (∑ zᵢ^{aᵢ}, ‖z‖²)`, for positive exponents. -/
theorem isRegularLevel_defFun (ha : ∀ i, a i ≠ 0) :
    Manifold.IsRegularLevel (defFun a) ((0, 1) : ℂ × ℝ) where
  contDiff := contDiff_defFun a
  surjective z hz := by
    rw [(hasFDerivAt_defFun a z).fderiv]
    exact surjective_defDeriv ha ((brieskornSet_eq a).symm ▸ hz)

section Smooth

variable {n : ℕ} [ha : ∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]

omit [DecidableEq ι] in
include hn in
theorem finrank_sub_eq :
    finrank ℝ (EuclideanSpace ℂ ι) - finrank ℝ (ℂ × ℝ) = n := by
  rw [finrank_euclideanSpace_complex, finrank_prod, Complex.finrank_real_complex, finrank_self,
    hn.out]
  rfl

/-- **The Brieskorn manifold** `W_a` as a manifold modelled on `ℝⁿ`, `n = 2 |ι| - 3`, by the
implicit function theorem. -/
instance : ChartedSpace (Euc n) (Brieskorn a) :=
  (isRegularLevel_defFun fun i => (ha i).ne).euclideanCharts n finrank_sub_eq (brieskornSet_eq a)

/-- **The Brieskorn manifold is a smooth manifold.** -/
instance : IsManifold (𝓡 n) ∞ (Brieskorn a) :=
  (isRegularLevel_defFun fun i => (ha i).ne).isManifold_euclideanCharts n finrank_sub_eq
    (brieskornSet_eq a)

/-- The inclusion of `W_a` in `ℂ^ι` is smooth. -/
theorem contMDiff_coe :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ (Subtype.val : Brieskorn a → _) :=
  (isRegularLevel_defFun fun i => (ha i).ne).contMDiff_coe_euclideanCharts n finrank_sub_eq
    (brieskornSet_eq a)

/-- **Maps into the Brieskorn manifold** are smooth if and only if they are smooth as maps into
`ℂ^ι`. -/
theorem contMDiff_iff {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Brieskorn a} :
    ContMDiff I (𝓡 n) ∞ f ↔ ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ fun x => (f x).1 :=
  ⟨fun h => contMDiff_coe.comp h, fun h =>
    (isRegularLevel_defFun fun i => (ha i).ne).contMDiff_mk_euclideanCharts n finrank_sub_eq
      (brieskornSet_eq a) h fun x => (f x).2⟩

/-- **The differential of the inclusion** of `W_a` in `ℂ^ι` at `z`, as a linear map `ℝⁿ → ℂ^ι`. -/
def tangentIncl (z : Brieskorn a) : Euc n →L[ℝ] EuclideanSpace ℂ ι :=
  mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℂ ι) (Subtype.val : Brieskorn a → _) z

/-- The inclusion of `W_a` in `ℂ^ι` is an immersion. -/
theorem injective_tangentIncl (z : Brieskorn a) : Injective (tangentIncl (n := n) z) :=
  ((isRegularLevel_defFun fun i => (ha i).ne).injective_and_mem_range_euclideanCharts n
    finrank_sub_eq (brieskornSet_eq a) z).1

/-- **The tangent space of `W_a`** at `z`, as a subspace of `ℂ^ι`, consists of the vectors `v` with
`∑ aᵢ zᵢ^{aᵢ-1} vᵢ = 0` and `Re ⟨z, v⟩ = 0`. -/
theorem exists_tangentIncl_eq_iff (z : Brieskorn a) (v : EuclideanSpace ℂ ι) :
    (∃ b, tangentIncl (n := n) z b = v) ↔ defDeriv a z v = 0 := by
  rw [← (hasFDerivAt_defFun a z).fderiv]
  exact ((isRegularLevel_defFun fun i => (ha i).ne).injective_and_mem_range_euclideanCharts n
    finrank_sub_eq (brieskornSet_eq a) z).2 v

theorem defDeriv_tangentIncl (z : Brieskorn a) (b : Euc n) :
    defDeriv a z (tangentIncl z b) = 0 :=
  (exists_tangentIncl_eq_iff (n := n) z _).1 ⟨b, rfl⟩

end Smooth

end Brieskorn

end TopComb
