module

public import TopComb.FinslerVolume.NormVolume
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
import TopComb.MetricCurves.FinslerLength

/-!
# The Euclidean norm of the inscribed ellipsoid of largest volume

The unit ball of a norm `p` on `ℝⁿ` contains exactly one ellipsoid of largest volume. The Euclidean
norm `johnNorm p`, whose unit ball is this ellipsoid, is therefore well defined: it is the smallest
Euclidean norm `≥ p` in the sense of volume.

## Main results

* `norm_eq_of_isInscribed`: uniqueness of the ellipsoid of largest volume. Two parametrizations
  `L`, `L'` by the Euclidean unit ball differ by an isometry.
* `le_johnNorm`, `johnNorm_comp`: the norm `johnNorm p` is at least `p`, and it is natural with
  respect to linear automorphisms.
* `IsNormVolume.apply_johnNorm`: every volume of norms has at `johnNorm p` the value
  `inscribedVolume p`.
* `continuousOn_johnNorm`: the norm `johnNorm p` depends continuously on `p`.

For the uniqueness, John's theorem gives contact points `uᵢ` with `∑ cᵢ uᵢ ⊗ uᵢ = 1`. If `A` is the
change between two parametrizations, then `|det A| = 1` and `∑ ‖A eₖ‖² ≤ n`, so the vectors `A eₖ`
are orthonormal by Hadamard's inequality.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 5.5.15
* F. John, *Extremum problems with inequalities as subsidiary conditions*, 1948
-/

@[expose] public section

open Module Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p : Seminorm ℝ (𝔼 n)}

/-! ### Uniqueness of the inscribed ellipsoid of largest volume -/

/-- Positive numbers with product at least `1` and sum at most their number are all equal to
`1`. -/
theorem eq_one_of_prod_of_sum {ι : Type*} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    (hprod : 1 ≤ ∏ i, t i) (hsum : ∑ i, t i ≤ Fintype.card ι) (i : ι) : t i = 1 := by
  by_contra hne
  have h1 : ∑ i, Real.log (t i) < ∑ i, (t i - 1) :=
    Finset.sum_lt_sum (fun j _ ↦ Real.log_le_sub_one_of_pos (ht j))
      ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (ht i) hne⟩
  rw [← Real.log_prod fun j _ ↦ (ht j).ne', Finset.sum_sub_distrib] at h1
  have h2 := Real.log_nonneg hprod
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  linarith

/-- The linear map `L` parametrizes an ellipsoid of largest volume in the unit ball of `p`: it maps
the Euclidean unit ball into the unit ball of `p`, and it has the largest possible determinant. -/
def IsInscribed (p : Seminorm ℝ (𝔼 n)) (L : 𝔼 n →L[ℝ] 𝔼 n) : Prop :=
  (∀ x, p (L x) ≤ ‖x‖) ∧ |L.det| = maxDet p (normSeminorm ℝ (𝔼 n))

theorem exists_isInscribed (hp : IsDefinite p) : ∃ L, IsInscribed p L := by
  obtain ⟨L, hL, h1, -⟩ := exists_maxDet hp (IsDefinite.normSeminorm (𝔼 n))
  exact ⟨LinearMap.toContinuousLinearMap L, fun x ↦ hL x, by
    rw [← h1, LinearMap.det_toContinuousLinearMap]⟩

theorem IsInscribed.det_ne_zero (hp : IsDefinite p) {L : 𝔼 n →L[ℝ] 𝔼 n} (hL : IsInscribed p L) :
    L.det ≠ 0 :=
  abs_pos.1 (hL.2.symm ▸ maxDet_pos hp (IsDefinite.normSeminorm (𝔼 n)))

/-- A linear map `A` with `|det A| ≥ 1` and `∑ ‖A eₖ‖² ≤ n` is an isometry. -/
theorem norm_map_eq_of_det_of_sum {A : 𝔼 n →ₗ[ℝ] 𝔼 n} (hdet : 1 ≤ |LinearMap.det A|)
    (hsum : ∑ k, ‖A (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ n) (x : 𝔼 n) : ‖A x‖ = ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : |LinearMap.det A| = ‖b.toBasis.det fun k ↦ A (b k)‖ := by
    have h := b.toBasis.det_comp A b.toBasis
    rw [Basis.det_self, mul_one] at h
    rw [← h, Real.norm_eq_abs]
    simp [Function.comp_def]
  have h2 : 1 ≤ ∏ k, ‖A (b k)‖ := (hdet.trans_eq h1).trans (b.norm_det_le_prod_norm _)
  have hpos (k) : 0 < ‖A (b k)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h.symm] at h2
    exact zero_lt_one.not_ge h2
  have h3 (k) : ‖A (b k)‖ ^ 2 = 1 := by
    refine eq_one_of_prod_of_sum (t := fun k ↦ ‖A (b k)‖ ^ 2) (fun k ↦ pow_pos (hpos k) 2) ?_
      (by rwa [Fintype.card_fin]) k
    rw [Finset.prod_pow]
    exact one_le_pow₀ h2
  have h4 (k) : ‖A (b k)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h3 k)
  have h5 : ‖b.toBasis.det fun k ↦ A (b k)‖ = 1 := by
    refine le_antisymm ((b.norm_det_le_prod_norm _).trans_eq ?_) (hdet.trans_eq h1)
    exact Finset.prod_eq_one fun k _ ↦ h4 k
  have ho : Orthonormal ℝ fun k ↦ A (b k) :=
    (b.norm_det_eq_one_iff_orthonormal fun k ↦ (h4 k).le).1 h5
  have h6 : A x = ∑ k, b.repr x k • A (b k) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul A _ _
  have h7 : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h6, ← real_inner_self_eq_norm_sq, ho.inner_sum, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [b, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h7

/-- **Uniqueness of the ellipsoid of largest volume** in the unit ball of a norm: two
parametrizations of such ellipsoids by the Euclidean unit ball differ by an isometry. -/
theorem norm_eq_of_isInscribed (hp : IsDefinite p) {L L' : 𝔼 n →L[ℝ] 𝔼 n} (hL : IsInscribed p L)
    (hL' : IsInscribed p L') {x y : 𝔼 n} (h : L x = L' y) : ‖x‖ = ‖y‖ := by
  obtain ⟨V, _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  have : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hd := hL.det_ne_zero hp
  let Le : 𝔼 n ≃L[ℝ] 𝔼 n :=
    (LinearMap.equivOfDetNeZero (L : 𝔼 n →ₗ[ℝ] 𝔼 n) hd).toContinuousLinearEquiv
  have hLe (x) : Le x = L x := rfl
  let T : 𝔼 n ≃L[ℝ] V := Le.trans e
  have hT (x) : ‖T x‖ = p (L x) := he _
  have hdetsymm : LinearMap.det (Le.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) = L.det⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp, ← LinearMap.det_id (M := 𝔼 n) (A := ℝ)]
    congr 1
    ext1 x
    exact Le.symm_apply_apply x
  -- `T` is an ellipsoid of largest volume in the sense of John's theorem.
  have hTmax : T.IsMaxVolumeEllipsoid := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun S hS ↦ ?_⟩
    · rw [one_mul]
      exact (hT x).trans_le (hL.1 x)
    · let S' : 𝔼 n →ₗ[ℝ] 𝔼 n := (e.symm : V →ₗ[ℝ] 𝔼 n) ∘ₗ (S : 𝔼 n →ₗ[ℝ] V)
      have h1 := abs_det_le_maxDet hp (IsDefinite.normSeminorm (𝔼 n)) (L := S') fun x ↦ by
        change p (e.symm (S x)) ≤ ‖x‖
        rw [← he, e.apply_symm_apply]
        simpa using S.le_of_opNorm_le hS x
      have h2 : (((T.symm : V →L[ℝ] 𝔼 n).comp S : 𝔼 n →L[ℝ] 𝔼 n) : 𝔼 n →ₗ[ℝ] 𝔼 n) =
          (Le.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) ∘ₗ S' := rfl
      rw [ContinuousLinearMap.det, h2, LinearMap.det_comp, hdetsymm, norm_mul, norm_inv,
        Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hd), mul_one, hL.2]
      exact h1
  obtain ⟨m, u, c, hu, hc, hcsum, hid⟩ := hTmax.exists_sum_rankOne_eq_id
  let A : 𝔼 n →ₗ[ℝ] 𝔼 n := (Le.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) ∘ₗ (L' : 𝔼 n →ₗ[ℝ] 𝔼 n)
  have hA (x) : L (A x) = L' x := Le.apply_symm_apply (L' x)
  have hAdet : |LinearMap.det A| = 1 := by
    rw [LinearMap.det_comp, hdetsymm, abs_mul, abs_inv, hL.2]
    exact (congrArg _ hL'.2).trans
      (inv_mul_cancel₀ (maxDet_pos hp (IsDefinite.normSeminorm (𝔼 n))).ne')
  -- The identity `∑ cᵢ uᵢ ⊗ uᵢ = 1`, applied to vectors.
  have hsq (z : 𝔼 n) : ∑ i, c i * ⟪u i, z⟫ ^ 2 = ‖z‖ ^ 2 := by
    have h1 := congrArg (fun B : 𝔼 n →L[ℝ] 𝔼 n ↦ ⟪B z, z⟫) hid
    simp only [sum_apply, smul_apply,
      InnerProductSpace.rankOne_apply, sum_inner, real_inner_smul_left,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  have hbound (i) : ‖LinearMap.adjoint A (u i)‖ ≤ 1 := by
    set w := LinearMap.adjoint A (u i)
    have h1 := hTmax.norm_innerSL_comp_symm_le_one (hu i).1 (hu i).2
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 (T (A w))
    have h3 : ⟪u i, A w⟫ = ‖w‖ * ‖w‖ := by
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_mul_norm]
    rw [ContinuousLinearMap.comp_apply] at h2
    have h4 : (T.symm : V →L[ℝ] 𝔼 n) (T (A w)) = A w := T.symm_apply_apply _
    rw [h4, innerSL_apply_apply, h3, hT, hA, one_mul, Real.norm_of_nonneg (by positivity)] at h2
    nlinarith [h2.trans (hL'.1 w), norm_nonneg w]
  have hsum : ∑ k, ‖A (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ n := by
    calc ∑ k, ‖A (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2
        = ∑ k, ∑ i, c i * ⟪u i, A (EuclideanSpace.basisFun (Fin n) ℝ k)⟫ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ (hsq _).symm
      _ = ∑ i, c i * ‖LinearMap.adjoint A (u i)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_left]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [LinearMap.adjoint_inner_left, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i, c i * 1 := by
          gcongr with i
          · exact (hc i).le
          · exact pow_le_one₀ (norm_nonneg _) (hbound i)
      _ = n := by simp [hcsum]
  have hiso := norm_map_eq_of_det_of_sum hAdet.ge hsum y
  have hxy : x = A y := Le.injective ((hLe x).trans (h.trans (hA y).symm))
  rw [hxy, hiso]

/-! ### The Euclidean norm of the ellipsoid -/

open Classical in
/-- The Euclidean norm whose unit ball is the ellipsoid of largest volume in the unit ball of the
norm `p`. -/
noncomputable def johnNorm (p : Seminorm ℝ (𝔼 n)) : Seminorm ℝ (𝔼 n) :=
  if hp : IsDefinite p then
    (normSeminorm ℝ (𝔼 n)).comp (Ring.inverse (exists_isInscribed hp).choose).toLinearMap
  else p

/-- For an operator with nonzero determinant the ring inverse is the inverse map. -/
theorem inverse_apply_eq {L : 𝔼 n →L[ℝ] 𝔼 n} (hL : L.det ≠ 0) :
    IsUnit L ∧ (∀ x, Ring.inverse L (L x) = x) ∧ ∀ x, L (Ring.inverse L x) = x := by
  let Le : 𝔼 n ≃L[ℝ] 𝔼 n :=
    (LinearMap.equivOfDetNeZero (L : 𝔼 n →ₗ[ℝ] 𝔼 n) hL).toContinuousLinearEquiv
  have hu : IsUnit L := ⟨⟨L, Le.symm, by
    ext1 x
    exact Le.apply_symm_apply x, by
    ext1 x
    exact Le.symm_apply_apply x⟩, rfl⟩
  exact ⟨hu, fun x ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel L hu) x,
    fun x ↦ DFunLike.congr_fun (Ring.mul_inverse_cancel L hu) x⟩

/-- The norm `johnNorm p` in an arbitrary parametrization of the ellipsoid. -/
theorem johnNorm_apply (hp : IsDefinite p) {L : 𝔼 n →L[ℝ] 𝔼 n} (hL : IsInscribed p L) (x : 𝔼 n) :
    johnNorm p (L x) = ‖x‖ := by
  rw [johnNorm, dite_eq_left hp]
  have h0 := (exists_isInscribed hp).choose_spec
  change ‖Ring.inverse (exists_isInscribed hp).choose (L x)‖ = ‖x‖
  exact norm_eq_of_isInscribed hp h0 hL ((inverse_apply_eq (h0.det_ne_zero hp)).2.2 _)

theorem johnNorm_eq_norm_inverse (hp : IsDefinite p) {L : 𝔼 n →L[ℝ] 𝔼 n} (hL : IsInscribed p L)
    (v : 𝔼 n) : johnNorm p v = ‖Ring.inverse L v‖ := by
  conv_lhs => rw [← (inverse_apply_eq (hL.det_ne_zero hp)).2.2 v]
  exact johnNorm_apply hp hL _

/-- The norm `johnNorm p` is Euclidean: it is the norm of the image under a linear automorphism. -/
theorem exists_johnNorm_eq (hp : IsDefinite p) :
    ∃ B : 𝔼 n →ₗ[ℝ] 𝔼 n, (∀ v, johnNorm p v = ‖B v‖) ∧ LinearMap.det B ≠ 0 ∧
      |LinearMap.det B| = inscribedVolume p := by
  obtain ⟨L, hL⟩ := exists_isInscribed hp
  have hd := hL.det_ne_zero hp
  obtain ⟨B, hLB, -, hB⟩ := exists_inverse (A := (L : 𝔼 n →ₗ[ℝ] 𝔼 n)) hd
  refine ⟨B, fun v ↦ ?_, by rw [hB]; exact inv_ne_zero hd, ?_⟩
  · rw [← johnNorm_apply hp hL (B v)]
    exact congrArg _ (DFunLike.congr_fun hLB v).symm
  · rw [hB, abs_inv, inscribedVolume]
    exact congrArg _ hL.2

theorem isDefinite_johnNorm (hp : IsDefinite p) : IsDefinite (johnNorm p) := fun v hv ↦ by
  obtain ⟨B, hB, hd, -⟩ := exists_johnNorm_eq hp
  rw [hB, norm_eq_zero] at hv
  exact injective_of_det_ne_zero hd (hv.trans (map_zero B).symm)

/-- The norm `johnNorm p` is greater than or equal to `p`. -/
theorem le_johnNorm (hp : IsDefinite p) : p ≤ johnNorm p := fun v ↦ by
  obtain ⟨L, hL⟩ := exists_isInscribed hp
  have h := (inverse_apply_eq (hL.det_ne_zero hp)).2.2 v
  rw [johnNorm_eq_norm_inverse hp hL]
  conv_lhs => rw [← h]
  exact hL.1 _

/-- Every volume of norms has at `johnNorm p` the inscribed Euclidean volume of `p` as its value. -/
theorem IsNormVolume.apply_johnNorm {ν : Seminorm ℝ (𝔼 n) → ℝ} (hν : IsNormVolume ν)
    (hp : IsDefinite p) : ν (johnNorm p) = inscribedVolume p := by
  obtain ⟨B, hB, hd, hdet⟩ := exists_johnNorm_eq hp
  have h : johnNorm p = (normSeminorm ℝ (𝔼 n)).comp B := Seminorm.ext hB
  rw [h, hν.comp (IsDefinite.normSeminorm _) hd, hν.euclidean, mul_one, hdet]

/-- The norm `johnNorm p` is natural with respect to linear automorphisms. -/
theorem johnNorm_comp (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n} (hA : LinearMap.det A ≠ 0) :
    johnNorm (p.comp A) = (johnNorm p).comp A := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have hpA := hp.comp (injective_of_det_ne_zero hA)
  obtain ⟨L, hL⟩ := exists_isInscribed hpA
  -- If `L` parametrizes the ellipsoid of `p ∘ A`, then `A ∘ L` parametrizes that of `p`.
  have hAL : IsInscribed p ((LinearMap.toContinuousLinearMap A).comp L) := by
    refine ⟨hL.1, ?_⟩
    have h1 : ((LinearMap.toContinuousLinearMap A).comp L).det = LinearMap.det A * L.det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      rfl
    rw [h1, abs_mul, hL.2, maxDet_comp_left hp hE hA,
      mul_inv_cancel_left₀ (abs_pos.2 hA).ne']
  ext v
  have h2 := (inverse_apply_eq (hL.det_ne_zero hpA)).2.2 v
  rw [Seminorm.comp_apply, johnNorm_eq_norm_inverse hpA hL]
  have h3 := johnNorm_apply hp hAL (Ring.inverse L v)
  rw [← h3]
  exact congrArg (fun w ↦ johnNorm p (A w)) h2

/-! ### Continuity -/

theorem tendsto_norm_inverse_apply {L : ℕ → 𝔼 n →L[ℝ] 𝔼 n} {L₀ : 𝔼 n →L[ℝ] 𝔼 n} {v : ℕ → 𝔼 n}
    {v₀ : 𝔼 n} (hu : IsUnit L₀) (hL : Tendsto L atTop (𝓝 L₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ ‖Ring.inverse (L k) (v k)‖) atTop (𝓝 ‖Ring.inverse L₀ v₀‖) := by
  have hinv : Tendsto (fun k ↦ Ring.inverse (L k)) atTop (𝓝 (Ring.inverse L₀)) := by
    obtain ⟨u, rfl⟩ := hu
    exact (NormedRing.inverse_continuousAt u).tendsto.comp hL
  have h1 := (hinv.sub_const (Ring.inverse L₀)).norm
  rw [sub_self, norm_zero] at h1
  have h2 : Tendsto (fun k ↦ ‖Ring.inverse (L k) - Ring.inverse L₀‖ * ‖v k‖) atTop (𝓝 0) := by
    simpa using h1.mul hv.norm
  have h3 : Tendsto (fun k ↦ (Ring.inverse (L k) - Ring.inverse L₀) (v k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ ContinuousLinearMap.le_opNorm _ _) h2
  have h4 : Tendsto (fun k ↦ Ring.inverse L₀ (v k)) atTop (𝓝 (Ring.inverse L₀ v₀)) :=
    ((Ring.inverse L₀).continuous.tendsto v₀).comp hv
  have h5 := (h3.add h4).norm
  rw [zero_add] at h5
  refine h5.congr fun k ↦ ?_
  rw [sub_apply, sub_add_cancel]

/-- **The ellipsoid of largest volume depends continuously on the norm.** If `P x` is a norm on `ℝⁿ`
for `x` in an open set `Ω`, such that `P x v` is continuous in `(x, v)`, then `johnNorm (P x) v` is
continuous in `(x, v)`. -/
theorem continuousOn_johnNorm {P : 𝔼 n → Seminorm ℝ (𝔼 n)} {Ω : Set (𝔼 n)} (hΩ : IsOpen Ω)
    (hdef : ∀ x ∈ Ω, IsDefinite (P x))
    (hP : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ P z.1 z.2) (Ω ×ˢ univ)) :
    ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ johnNorm (P z.1) z.2) (Ω ×ˢ univ) := by
  have hF : MetricCurves.IsFinsler (fun x v ↦ P x v) Ω :=
    ⟨hP, fun x k v ↦ map_smul_eq_mul (P x) k v, fun x hx v hv ↦ (hdef x hx).pos hv⟩
  rintro ⟨x₀, v₀⟩ ⟨hx₀ : x₀ ∈ Ω, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hp₀ := hdef x₀ hx₀
  have hE := IsDefinite.normSeminorm (𝔼 n)
  obtain ⟨c, hc, C', -, hcb⟩ := hp₀.exists_bounds
  refine tendsto_of_seq_tendsto fun z hz ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hzx : Tendsto (fun k ↦ (z (ns k)).1) atTop (𝓝 x₀) :=
    (continuous_fst.tendsto (x₀, v₀)).comp (hz.comp hns)
  have hzv : Tendsto (fun k ↦ (z (ns k)).2) atTop (𝓝 v₀) :=
    (continuous_snd.tendsto (x₀, v₀)).comp (hz.comp hns)
  have hev {C : ℝ} (hC : 1 < C) : ∀ᶠ k in atTop, (z (ns k)).1 ∈ Ω ∧
      ∀ v, P (z (ns k)).1 v ≤ C * P x₀ v ∧ P x₀ v ≤ C * P (z (ns k)).1 v :=
    (hzx.eventually (hΩ.mem_nhds hx₀)).and (hzx.eventually (hF.eventually_le_mul hΩ hx₀ hC))
  have hL (k : ℕ) : ∃ L : 𝔼 n →L[ℝ] 𝔼 n, (z (ns k)).1 ∈ Ω → IsInscribed (P (z (ns k)).1) L := by
    by_cases h : (z (ns k)).1 ∈ Ω
    · obtain ⟨L, hL⟩ := exists_isInscribed (hdef _ h)
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose L hL using hL
  -- The parametrizations stay in a compact set, so a subsequence converges.
  have hbdd : ∀ᶠ k in atTop, L k ∈ closedBall (0 : 𝔼 n →L[ℝ] 𝔼 n) (c⁻¹ * 2) := by
    filter_upwards [hev one_lt_two] with k hk
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    rw [mul_assoc, le_inv_mul_iff₀ hc]
    refine (hcb _).1.trans ((hk.2 _).2.trans ?_)
    have h1 := (hL k hk.1).1 y
    linarith
  have : ProperSpace (𝔼 n →L[ℝ] 𝔼 n) := FiniteDimensional.proper ℝ _
  obtain ⟨L₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : 𝔼 n →L[ℝ] 𝔼 n)
    (c⁻¹ * 2)).tendsto_subseq' hbdd.frequently
  have hφ' := hφ.tendsto_atTop
  have hdetlim : Tendsto (fun k ↦ |(L (φ k)).det|) atTop (𝓝 |L₀.det|) :=
    ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := 𝔼 n)).abs.tendsto L₀).comp hlim
  -- The limit parametrizes the ellipsoid of the norm at `x₀`.
  have hL₀ : IsInscribed (P x₀) L₀ := by
    have h1 (y : 𝔼 n) : P x₀ (L₀ y) ≤ ‖y‖ := by
      have h2 : Tendsto (fun k ↦ P (z (ns (φ k))).1 (L (φ k) y)) atTop (𝓝 (P x₀ (L₀ y))) := by
        have h3 : ContinuousAt (fun z : 𝔼 n × 𝔼 n ↦ P z.1 z.2) (x₀, L₀ y) :=
          hP.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
        have h4 : Tendsto (fun k ↦ L (φ k) y) atTop (𝓝 (L₀ y)) :=
          ((ContinuousLinearMap.apply ℝ (𝔼 n) y).continuous.tendsto L₀).comp hlim
        exact h3.tendsto.comp ((hzx.comp hφ').prodMk_nhds h4)
      refine le_of_tendsto h2 ?_
      filter_upwards [hφ'.eventually (hev one_lt_two)] with k hk using (hL _ hk.1).1 y
    refine ⟨h1, le_antisymm ?_ ?_⟩
    · exact abs_det_le_maxDet hp₀ hE (L := (L₀ : 𝔼 n →ₗ[ℝ] 𝔼 n)) h1
    · -- Admissible maps for `x₀` are admissible near `x₀` after a contraction.
      obtain ⟨S, hS, h2, -⟩ := exists_maxDet hp₀ hE
      rw [← h2]
      have key {C : ℝ} (hC : 1 < C) : (C⁻¹) ^ n * |LinearMap.det S| ≤ |L₀.det| := by
        have hC0 : 0 < C := one_pos.trans hC
        refine ge_of_tendsto hdetlim ?_
        filter_upwards [hφ'.eventually (hev hC)] with k hk
        rw [(hL _ hk.1).2]
        have h3 := abs_det_le_maxDet (hdef _ hk.1) hE (L := C⁻¹ • S) fun y ↦ by
          change P _ (C⁻¹ • S y) ≤ ‖y‖
          rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC0]
          refine (hk.2 _).1.trans ?_
          gcongr
          exact hS y
        rwa [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul,
          abs_of_pos (by positivity)] at h3
      have hlim' : Tendsto (fun C : ℝ ↦ (C⁻¹) ^ n * |LinearMap.det S|) (𝓝[>] 1)
          (𝓝 |LinearMap.det S|) := by
        have h3 : ContinuousAt (fun C : ℝ ↦ (C⁻¹) ^ n * |LinearMap.det S|) 1 :=
          ((continuousAt_inv₀ one_ne_zero).pow n).mul continuousAt_const
        have h4 := h3.tendsto
        rw [inv_one, one_pow, one_mul] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim' ?_
      filter_upwards [self_mem_nhdsWithin] with C hC using key hC
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun k ↦ ‖Ring.inverse (L (φ k)) (z (ns (φ k))).2‖) atTop
      (𝓝 ‖Ring.inverse L₀ v₀‖) :=
    tendsto_norm_inverse_apply (inverse_apply_eq (hL₀.det_ne_zero hp₀)).1 hlim (hzv.comp hφ')
  rw [← johnNorm_eq_norm_inverse hp₀ hL₀] at h1
  refine h1.congr' ?_
  filter_upwards [hφ'.eventually (hev one_lt_two)] with k hk
  exact (johnNorm_eq_norm_inverse (hdef _ hk.1) (hL _ hk.1) _).symm

end TopComb.FinslerVolume
