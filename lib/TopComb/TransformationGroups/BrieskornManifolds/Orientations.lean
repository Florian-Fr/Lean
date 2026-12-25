module

public import TopComb.TransformationGroups.BrieskornManifolds.CoordinateInvolution
public import TopComb.TransformationGroups.BrieskornManifolds.NormalOrientation

/-!
# Orientations of Brieskorn manifolds

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (pp. 339–340). The normal
bundle of the Brieskorn manifold `W_a` in `ℂ^ι` is trivial, and so is that of the fixed set of the
involution `T` that changes the sign of `z_k`, `a_k = 2`. So both are orientable, for all positive
exponents.

* `TopComb.Brieskorn.tangentIncl_mfderiv_signChange`: the differential of `T` changes the sign of
  the coordinate `v_k` of a tangent vector;
* `TopComb.Brieskorn.nonempty_orientation`: an orientation of `W_a`;
* `TopComb.Brieskorn.nonempty_fixedOrientation`: an orientation of the fixed set of `T`, as a
  manifold of dimension `n - 2`.

The two orientations are independent of each other: each of them can be reversed.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology

open scoped ContDiff Manifold

namespace TopComb

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-- The multiplication of the coordinate `z_k` by `c` as a linear map of `ℂ^ι`. -/
def coordMulL (k : ι) (c : ℂ) : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := coordMul k c
      map_add' := fun x y => by
        ext i
        change (if i = k then c * (x i + y i) else x i + y i) =
          (if i = k then c * x i else x i) + if i = k then c * y i else y i
        split_ifs
        exacts [mul_add _ _ _, rfl]
      map_smul' := fun r x => by
        ext i
        change (if i = k then c * (r • x i) else r • x i) = r • if i = k then c * x i else x i
        split_ifs
        exacts [mul_smul_comm _ _ _, rfl] }

theorem coordMulL_apply (k : ι) (c : ℂ) (z : EuclideanSpace ℂ ι) :
    coordMulL k c z = coordMul k c z :=
  rfl

variable {n : ℕ} [ha : ∀ i, NeZero (a i)] [hn : Fact (2 * Fintype.card ι = n + 3)]

/-- **The differential of the involution `T`** changes the sign of the coordinate `v_k`. -/
theorem tangentIncl_mfderiv_signChange {k : ι} (hk : a k = 2) (z : Brieskorn a) (b : Euc n) :
    tangentIncl (signChange hk z) (mfderiv (𝓡 n) (𝓡 n) (signChange hk) z b : Euc n) =
      coordMul k (-1) (tangentIncl z b) := by
  have h1 := mfderiv_comp z ((contMDiff_coe (n := n) (signChange hk z)).mdifferentiableAt (by simp))
    ((contMDiff_signChange (n := n) hk z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp z
    ((coordMulL k (-1)).differentiableAt.mdifferentiableAt (x := z.1))
    ((contMDiff_coe (n := n) z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, (coordMulL k (-1)).fderiv] at h2
  exact congrArg (fun L : Euc n →L[ℝ] EuclideanSpace ℂ ι => L b) (h1.symm.trans h2)

/-- The tangent vectors of the fixed set of `T` are the tangent vectors `v` of `W_a` with
`v_k = 0`. -/
theorem mfderiv_signChange_eq_iff {k : ι} (hk : a k = 2) {z : Brieskorn a}
    (hz : signChange hk z = z) (b : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) (signChange hk) z b : Euc n) = b ↔ tangentIncl z b k = 0 := by
  have h := tangentIncl_mfderiv_signChange hk z b
  rw [show tangentIncl (n := n) (signChange hk z) = tangentIncl z from congrArg _ hz] at h
  refine (injective_tangentIncl (n := n) z).eq_iff.symm.trans ?_
  rw [h]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := congrArg (fun v : EuclideanSpace ℂ ι => v k) h1
    simp only [coordMul_apply, ite_true, neg_one_mul] at h2
    exact self_eq_neg.1 h2.symm
  · ext i
    rw [coordMul_apply]
    split_ifs with hi
    · rw [hi, h1, mul_zero]
    · rfl

omit [DecidableEq ι] ha hn in
theorem continuous_defDeriv : Continuous (defDeriv a) := by
  rw [show defDeriv a = fderiv ℝ (defFun a) from
    funext fun z => (hasFDerivAt_defFun a z).fderiv.symm]
  exact (contDiff_defFun a).continuous_fderiv (by simp)

/-- **Brieskorn manifolds are orientable.** -/
theorem nonempty_orientation [NeZero n] :
    Nonempty (FixedOrientation (𝓡 n) (id : Brieskorn a → Brieskorn a) n) := by
  refine nonempty_fixedOrientation_of_ker (fun _ => rfl) contMDiff_id (contMDiff_coe (n := n))
    (Λ := fun z => defDeriv a z.1) (continuous_defDeriv.comp continuous_subtype_val)
    (fun z _ => injective_tangentIncl z) (fun z _ => surjective_defDeriv (fun i => (ha i).ne) z.2)
    (fun z _ v => ?_) ?_
  · rw [← exists_tangentIncl_eq_iff (n := n)]
    exact exists_congr fun b => and_iff_right (by rw [mfderiv_id]; rfl)
  · rw [finrank_euclideanSpace_complex, finrank_prod, Complex.finrank_real_complex, finrank_self,
      hn.out]
    omega

/-- **The fixed set of the involution `T`** of the Brieskorn manifold `W_a`, `z_k ↦ -z_k`,
`a_k = 2`, is orientable, as a manifold of dimension `n - 2 ≥ 1`. -/
theorem nonempty_fixedOrientation [NeZero (n - 2)] {k : ι} (hk : a k = 2) :
    Nonempty (FixedOrientation (𝓡 n) (signChange (a := a) hk) (n - 2)) := by
  let p : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    (EuclideanSpace.proj k : EuclideanSpace ℂ ι →L[ℂ] ℂ).restrictScalars ℝ
  have hΛ : Continuous fun z : Brieskorn a => (defDeriv a z.1).prod p :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := EuclideanSpace ℂ ι) (F := ℂ × ℝ) (G := ℂ)
      ℝ).continuous.comp
      ((continuous_defDeriv.comp continuous_subtype_val).prodMk (continuous_const (y := p)))
  refine nonempty_fixedOrientation_of_ker (signChange_signChange hk) (contMDiff_signChange hk)
    (contMDiff_coe (n := n)) (Λ := fun z => (defDeriv a z.1).prod p)
    hΛ
    (fun z _ => injective_tangentIncl z) (fun z hz => ?_) (fun z hz v => ?_) ?_
  · rintro ⟨w, c⟩
    obtain ⟨v, hv⟩ := surjective_defDeriv (fun i => (ha i).ne) z.2 w
    have hs : (EuclideanSpace.single k (c - v k) : EuclideanSpace ℂ ι) k = c - v k :=
      (PiLp.single_apply ..).trans (ite_eq_left rfl)
    refine ⟨v + EuclideanSpace.single k (c - v k), Prod.ext ?_ ?_⟩
    · change defDeriv a z.1 (v + EuclideanSpace.single k (c - v k)) = w
      rw [map_add, hv, defDeriv_single hk ((signChange_eq_iff hk).1 hz), add_zero]
    · change v k + (EuclideanSpace.single k (c - v k) : EuclideanSpace ℂ ι) k = c
      rw [hs, add_sub_cancel]
  · have h : (defDeriv a z.1).prod p v = 0 ↔ defDeriv a z.1 v = 0 ∧ v k = 0 := Prod.mk_eq_zero
    rw [h, ← exists_tangentIncl_eq_iff (n := n)]
    constructor
    · rintro ⟨b, h1, rfl⟩
      exact ⟨⟨b, rfl⟩, (mfderiv_signChange_eq_iff hk hz b).1 h1⟩
    · rintro ⟨⟨b, rfl⟩, h1⟩
      exact ⟨b, (mfderiv_signChange_eq_iff hk hz b).2 h1, rfl⟩
  · have : n - 2 ≠ 0 := NeZero.ne _
    rw [finrank_euclideanSpace_complex, finrank_prod, finrank_prod, Complex.finrank_real_complex,
      finrank_self, hn.out]
    omega

end Brieskorn

end TopComb
