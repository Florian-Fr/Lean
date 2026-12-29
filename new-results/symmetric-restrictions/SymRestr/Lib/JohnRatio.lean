module

public import TopComb.FinslerVolume.JohnNorm
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# John's theorem for norms, and limits of inscribed ellipsoids

A linear map `L` with `p(Lx) ≤ |x|` and the largest possible `|det L|` parametrizes the ellipsoid of
largest volume in the unit ball of the norm `p` (`TopComb.FinslerVolume.IsInscribed`).

* `SymRestr.norm_le_sqrt_mul_of_isInscribed`: John's theorem, `|x| ≤ √n p(Lx)`;
* `SymRestr.isInscribed_of_tendsto`: a limit of such maps for norms that converge to a norm `p₀` is
  such a map for `p₀`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Module TopComb.FinslerVolume

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p : Seminorm ℝ (𝔼 n)}

/-- **John's theorem** in the symmetric case: the ball of radius `√n` in the ellipsoid norm contains
the unit ball. -/
theorem norm_le_sqrt_mul_of_isInscribed (hp : IsDefinite p) {L : 𝔼 n →L[ℝ] 𝔼 n}
    (hL : IsInscribed p L) (x : 𝔼 n) : ‖x‖ ≤ √n * p (L x) := by
  obtain ⟨V, _, _, e, he⟩ := hp.exists_continuousLinearEquiv
  have : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hd := hL.det_ne_zero hp
  let Le : 𝔼 n ≃L[ℝ] 𝔼 n :=
    (LinearMap.equivOfDetNeZero (L : 𝔼 n →ₗ[ℝ] 𝔼 n) hd).toContinuousLinearEquiv
  let T : 𝔼 n ≃L[ℝ] V := Le.trans e
  have hT (x) : ‖T x‖ = p (L x) := he _
  have hdetsymm : LinearMap.det (Le.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) = L.det⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp, ← LinearMap.det_id (M := 𝔼 n) (A := ℝ)]
    congr 1
    ext1 x
    exact Le.symm_apply_apply x
  have hTmax : T.IsMaxVolumeEllipsoid := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_, fun S hS => ?_⟩
    · rw [one_mul]
      exact (hT x).trans_le (hL.1 x)
    · let S' : 𝔼 n →ₗ[ℝ] 𝔼 n := (e.symm : V →ₗ[ℝ] 𝔼 n) ∘ₗ (S : 𝔼 n →ₗ[ℝ] V)
      have h1 := abs_det_le_maxDet hp (IsDefinite.normSeminorm (𝔼 n)) (L := S') fun x => by
        change p (e.symm (S x)) ≤ ‖x‖
        rw [← he, e.apply_symm_apply]
        simpa using S.le_of_opNorm_le hS x
      have h2 : (((T.symm : V →L[ℝ] 𝔼 n).comp S : 𝔼 n →L[ℝ] 𝔼 n) : 𝔼 n →ₗ[ℝ] 𝔼 n) =
          (Le.symm : 𝔼 n →ₗ[ℝ] 𝔼 n) ∘ₗ S' := rfl
      rw [ContinuousLinearMap.det, h2, LinearMap.det_comp, hdetsymm, norm_mul, norm_inv,
        Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hd), mul_one, hL.2]
      exact h1
  have h := hTmax.norm_le_sqrt_finrank_mul_norm_apply x
  rwa [hT, finrank_euclideanSpace_fin] at h

/-- **Limits of inscribed ellipsoids.** Let the norms `p z` converge to the norm `p₀`, in the sense
that eventually `p z ≤ C p₀` and `p₀ ≤ C p z` for every `C > 1`. If the maps `L z` parametrize the
ellipsoids of largest volume of `p z` and converge to `L₀`, then `L₀` parametrizes the ellipsoid of
largest volume of `p₀`. -/
theorem isInscribed_of_tendsto {Z : Type*} {l : Filter Z} [l.NeBot] {p : Z → Seminorm ℝ (𝔼 n)}
    {p₀ : Seminorm ℝ (𝔼 n)} (hp : ∀ z, IsDefinite (p z)) (hp₀ : IsDefinite p₀)
    (hlim : ∀ C : ℝ, 1 < C → ∀ᶠ z in l, ∀ v, p z v ≤ C * p₀ v ∧ p₀ v ≤ C * p z v)
    {L : Z → 𝔼 n →L[ℝ] 𝔼 n} (hL : ∀ z, IsInscribed (p z) (L z)) {L₀ : 𝔼 n →L[ℝ] 𝔼 n}
    (hL₀ : Tendsto L l (𝓝 L₀)) : IsInscribed p₀ L₀ := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have hone {f : ℝ → ℝ} (hf : ContinuousAt f 1) {a : ℝ} (h : ∀ C, 1 < C → a ≤ f C) : a ≤ f 1 := by
    refine ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with C hC using h C hC
  have h1 (y : 𝔼 n) : p₀ (L₀ y) ≤ ‖y‖ := by
    have h2 : Tendsto (fun z => p₀ (L z y)) l (𝓝 (p₀ (L₀ y))) :=
      (hp₀.continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (𝔼 n) y).continuous.tendsto L₀).comp hL₀)
    have h3 := hone (f := fun C => C * ‖y‖) (by fun_prop) (a := p₀ (L₀ y)) fun C hC => by
      refine le_of_tendsto h2 ?_
      filter_upwards [hlim C hC] with z hz
      exact (hz _).2.trans (mul_le_mul_of_nonneg_left ((hL z).1 y) (by linarith))
    simpa using h3
  refine ⟨h1, le_antisymm (abs_det_le_maxDet hp₀ hE (L := (L₀ : 𝔼 n →ₗ[ℝ] 𝔼 n)) h1) ?_⟩
  obtain ⟨S, hS, h2, -⟩ := exists_maxDet hp₀ hE
  rw [← h2]
  have hdetlim : Tendsto (fun z => |(L z).det|) l (𝓝 |L₀.det|) :=
    ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := 𝔼 n)).abs.tendsto L₀).comp hL₀
  have h3 := hone (f := fun C => C ^ n * |L₀.det|) (by fun_prop) (a := |LinearMap.det S|)
    fun C hC => by
      have hC0 : 0 < C := one_pos.trans hC
      refine ge_of_tendsto (hdetlim.const_mul (C ^ n)) ?_
      filter_upwards [hlim C hC] with z hz
      rw [(hL z).2]
      have h3 := abs_det_le_maxDet (hp z) hE (L := C⁻¹ • S) fun y => by
        change p z (C⁻¹ • S y) ≤ ‖y‖
        rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC0]
        refine (hz _).1.trans ?_
        gcongr
        exact hS y
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, abs_of_pos (by positivity),
        inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
      exact h3
  simpa using h3

end SymRestr
