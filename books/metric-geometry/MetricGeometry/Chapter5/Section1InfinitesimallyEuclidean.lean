module

public import TopComb.RiemannianMetrics.AlmostEuclidean
public import TopComb.RiemannianMetrics.AnglesOfCurves
public import TopComb.RiemannianMetrics.ConstantCurvature
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chapter 5, Section 1: Riemannian metrics are infinitesimally Euclidean

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1.5, pp. 145–147.

The surface `Ω` is a Riemannian manifold with a two-dimensional model. A coordinate system is a map
`φ` from `ℝ × ℝ` to `Ω` near a point `z` where the coordinate vectors are linearly independent;
`coordVector I φ z v` is the tangent vector `v₁ X + v₂ Y` at `φ z`. The limits of Lemmas 5.1.13 and
5.1.16 are uniform in the vector `V`, and both distances are taken between points near `p`.
Exercise 5.1.15 asks for proofs of `lemma_5_1_13_vectors`, `lemma_5_1_13_distances` and
`lemma_5_1_14`.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Quotients of functions whose difference is small compared with the denominator tend to one. -/
private theorem tendsto_div_of_abs_sub_le {X : Type*} {l : Filter X} {a b : X → ℝ}
    (hb : ∀ᶠ x in l, 0 < b x) (h : ∀ ε > 0, ∀ᶠ x in l, |a x - b x| ≤ ε * b x) :
    Tendsto (fun x ↦ a x / b x) l (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hb, h (ε / 2) (half_pos hε)] with x hx hx'
  rw [Real.dist_eq, div_sub_one hx.ne', abs_div, abs_of_pos hx, div_lt_iff₀ hx]
  exact hx'.trans_lt (by nlinarith)

section Coordinates

variable [I.Boundaryless] {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω]
  [IsManifold I ∞ Ω] [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

private theorem mfderiv_riemannianExp_of_eq_zero {p : Ω} {a : TangentSpace I p} (ha : a = 0)
    (z : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I Ω p) a z = z := by
  subst ha
  exact mfderiv_riemannianExp_apply_zero p z

/-- **Lemma 5.1.12** (p. 146): for every point `p` there is a coordinate system `φ` of a
neighbourhood of `p` with `φ(0, 0) = p` and `E = G = 1`, `F = 0` at `(0, 0)`. -/
theorem lemma_5_1_12 (hE : Module.finrank ℝ E = 2) (p : Ω) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) Ω ∞, (0, 0) ∈ φ.source ∧ φ (0, 0) = p ∧
      coeffE I φ (0, 0) = 1 ∧ coeffF I φ (0, 0) = 0 ∧ coeffG I φ (0, 0) = 1 := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) p
  have hE' : Module.finrank ℝ (TangentSpace I p) = 2 := hE
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hE')
  let A : (ℝ × ℝ) ≃L[ℝ] TangentSpace I p :=
    ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.trans
        b.repr.symm.toLinearEquiv)).toContinuousLinearEquiv
  have hA (x y : ℝ) : A (x, y) = x • b 0 + y • b 1 := by
    have : A (x, y) = b.repr.symm (WithLp.toLp 2 ![x, y]) := rfl
    rw [this, ← OrthonormalBasis.sum_repr_symm]
    simp
  obtain ⟨φ, hφ, hφA⟩ := hU.exists_partialDiffeomorph_riemannianExp_comp A
    (A.continuous.isOpen_preimage _ isOpen_ball) (fun _ h ↦ h)
  have hA0 : A (0, 0) = 0 := map_zero A
  have h0 : φ (0, 0) = p := by rw [hφA, Function.comp_apply, hA0, riemannianExp_zero]
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I Ω p) (A (0, 0)) := by
    rw [hA0]
    exact (contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt (by simp)
  have hv (u : ℝ × ℝ) : (coordVector I φ (0, 0) u : E) = A u := by
    rw [hφA]
    refine (coordVector_comp (ψ := A) (z := (0, 0)) hexp A.differentiableAt u).trans ?_
    rw [A.fderiv]
    exact mfderiv_riemannianExp_of_eq_zero hA0 (A u)
  have hc (u w : ℝ × ℝ) : coordMetric I φ (0, 0) u w = inner ℝ (A u) (A w) :=
    inner_congr_point h0 (hv u) (hv w)
  refine ⟨φ, by rw [hφ, mem_preimage, hA0]; exact mem_ball_self hr, h0, ?_, ?_, ?_⟩
  · rw [coeffE, hc, hA]
    simp [b.norm_eq_one]
  · rw [coeffF, hc, hA, hA]
    simp [b.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide)]
  · rw [coeffG, hc, hA]
    simp [b.norm_eq_one]

end Coordinates

section Comparison

variable [I.Boundaryless] {Ω : Type*} [MetricSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)] [IsRiemannianManifold I Ω]
  {φ : ℝ × ℝ → Ω} {z : ℝ × ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I Ω] in
/-- **Lemma 5.1.16** (p. 147): the Riemannian length `|V|` of a vector with the coordinates `v` at a
point near `φ z` is close to the Euclidean length of `v` for the scalar product that is given by the
metric coefficients at `z`. The limit is uniform in `v`. -/
theorem lemma_5_1_16 (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 φ z)
    (hinj : Function.Injective (coordVector I φ z)) :
    Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ‖coordVector I φ q.1 q.2‖ / √(coeffE I φ z * q.2.1 ^ 2 +
          2 * coeffF I φ z * q.2.1 * q.2.2 + coeffG I φ z * q.2.2 ^ 2))
      (𝓝 z ×ˢ 𝓟 {0}ᶜ) (𝓝 1) := by
  have key (v : ℝ × ℝ) : √(coeffE I φ z * v.1 ^ 2 + 2 * coeffF I φ z * v.1 * v.2 +
      coeffG I φ z * v.2 ^ 2) = ‖coordVector I φ z v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (coordVector I φ z v)), ← coordMetric_self, coordMetric_prod]
    congr 1
    ring
  simp only [key]
  refine tendsto_div_of_abs_sub_le ?_ fun ε hε ↦ ?_
  · filter_upwards [prod_mem_prod univ_mem (mem_principal_self _)] with q hq
    exact norm_pos_iff.2 fun h ↦ hq.2 (hinj (h.trans (map_zero _).symm))
  · filter_upwards [prod_mem_prod (eventually_abs_norm_coordVector_sub_le hφ hinj hε)
      (mem_principal_self _)] with q hq using hq.1 q.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I Ω] in
/-- **Lemma 5.1.13**, first part (p. 146): if `E = G = 1` and `F = 0` at `z`, then the Riemannian
length of a vector with the coordinates `v` at a point near `φ z` is close to the Euclidean length
of `v`. The limit is uniform in `v`. -/
theorem lemma_5_1_13_vectors (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 φ z) (hE : coeffE I φ z = 1)
    (hF : coeffF I φ z = 0) (hG : coeffG I φ z = 1) :
    Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ‖coordVector I φ q.1 q.2‖ / √(q.2.1 ^ 2 + q.2.2 ^ 2)) (𝓝 z ×ˢ 𝓟 {0}ᶜ) (𝓝 1) := by
  have hinj := (injective_coordVector_iff hE hF).2 (by rw [hG]; exact one_ne_zero)
  simpa [hE, hF, hG] using lemma_5_1_16 hφ hinj

/-- **Lemma 5.1.13**, second part (p. 146): if `E = G = 1` and `F = 0` at `z`, then the Riemannian
distance of two points near `φ z` is close to the Euclidean distance of their coordinates. -/
theorem lemma_5_1_13_distances (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 φ z) (hE : coeffE I φ z = 1)
    (hF : coeffF I φ z = 0) (hG : coeffG I φ z = 1) :
    Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        dist (φ q.1) (φ q.2) / √((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2))
      (𝓝 (z, z) ⊓ 𝓟 {q | q.1 ≠ q.2}) (𝓝 1) := by
  have hinj := (injective_coordVector_iff hE hF).2 (by rw [hG]; exact one_ne_zero)
  have key (q : (ℝ × ℝ) × (ℝ × ℝ)) : √((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) =
      ‖coordVector I φ z (q.1 - q.2)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (coordVector I φ z (q.1 - q.2))), ← coordMetric_self,
      coordMetric_prod, hE, hF, hG]
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [key]
  refine tendsto_div_of_abs_sub_le ?_ fun ε hε ↦ ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with q hq
    exact norm_pos_iff.2 fun h ↦ hq (sub_eq_zero.1 (hinj (h.trans (map_zero _).symm)))
  · exact mem_inf_of_left (eventually_abs_dist_sub_norm_coordVector_le hφ hinj hε)

/-- **Lemma 5.1.14** (p. 146): the angle between two curves that start at `p` with the nonzero
velocities `v` and `w` exists and is the Riemannian angle between `v` and `w`. Only one-sided
derivatives at the initial point are assumed. -/
theorem lemma_5_1_14 {p : Ω} {γ₁ γ₂ : ℝ → Ω} {v w : TangentSpace I p} (h₁ : γ₁ 0 = p)
    (h₂ : γ₂ 0 = p) (hv : v ≠ 0) (hw : w ≠ 0)
    (hγ₁ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₁ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hγ₂ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ₂ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    HasAngle γ₁ γ₂ (Real.arccos (inner ℝ v w / (√(inner ℝ v v) * √(inner ℝ w w)))) := by
  have h := hasAngle_of_hasMFDerivWithinAt h₁ h₂ hv hw hγ₁ hγ₂
  rwa [InnerProductGeometry.angle, norm_eq_sqrt_real_inner v, norm_eq_sqrt_real_inner w] at h

end Comparison

end MetricGeometry
