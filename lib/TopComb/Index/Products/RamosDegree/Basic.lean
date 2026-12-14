module

public import TopComb.Index.Products.RamosDegree.Chart
public import TopComb.Obstruction.DegreeCalculus
public import PaperLib.Analysis.BrouwerDegree.Sphere
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Degree parity on a product of upper hemispheres

Section 2 of arXiv:1902.00935 defines the parity invariant by normalizing a map on the
boundary of a product of hemispheres. The chart identifies that product with the unit ball
for a product norm. Lemma 2.1 identifies its boundary degree with Brouwer degree on this ball.
The parity is independent of the linear identification of the target with the coordinate
space. For a map that is a local homeomorphism at its finitely many zeros, it is the parity
of the number of zeros.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb

section BoundaryDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuousOn_norm_inv_smul {f : E → E} {s : Set E} (hf : ContinuousOn f s)
    (hne : ∀ x ∈ s, f x ≠ 0) : ContinuousOn (fun x => ‖f x‖⁻¹ • f x) s :=
  (hf.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hne x hx)).smul hf

theorem normalize_mem_sphere {y : E} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Normalization of a nowhere-zero map on the unit sphere. -/
def normalizedSphereMap (f : E → E) (hf : ContinuousOn f (sphere (0 : E) 1))
    (hne : ∀ x ∈ sphere (0 : E) 1, f x ≠ 0) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  BrouwerDegree.sphereMapOfMapsTo (fun x => ‖f x‖⁻¹ • f x)
    (continuousOn_norm_inv_smul hf hne) (fun _ hx => normalize_mem_sphere (hne _ hx))

/-- Lemma 2.1 of arXiv:1902.00935 on a unit ball in any finite-dimensional real normed
space of positive dimension. The boundary sphere may be the sphere of a product norm. -/
theorem brouwerDegree_ball_eq_normalizedSphereDegree [FiniteDimensional ℝ E] [Nontrivial E]
    (f : E → E) (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hne : ∀ x ∈ sphere (0 : E) 1, f x ≠ 0) :
    brouwerDegree f (ball 0 1) 0 =
      (normalizedSphereMap f (hf.mono sphere_subset_closedBall) hne).sphereDegree := by
  refine BrouwerDegree.brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt
    zero_lt_one (hf.mono closure_ball_subset_closedBall) hne
    (continuousOn_norm_inv_smul (hf.mono sphere_subset_closedBall) hne)
    (fun _ hx => normalize_mem_sphere (hne _ hx)) ?_
  intro x hx
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  simp [hxnorm]

theorem mapsTo_smul_unitSphere {R : ℝ} (hR : 0 < R) :
    MapsTo (fun x : E => R • x) (sphere (0 : E) 1) (sphere (0 : E) R) := by
  intro _x hx
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
    mem_sphere_zero_iff_norm.mp hx, mul_one]

/-- The normalized boundary map of a positive-radius ball, parametrized by the unit sphere. -/
def normalizedBoundaryMap (f : E → E) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (sphere (0 : E) R))
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  normalizedSphereMap (fun x => f (R • x))
    (hf.comp (continuous_const.smul continuous_id).continuousOn (mapsTo_smul_unitSphere hR))
    (fun _x hx => hne _ (mapsTo_smul_unitSphere hR hx))

/-- Lemma 2.1 of arXiv:1902.00935 on a ball of arbitrary positive radius. -/
theorem brouwerDegree_ball_eq_normalizedBoundaryDegree
    [FiniteDimensional ℝ E] [Nontrivial E] (f : E → E) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall (0 : E) R))
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0) :
    brouwerDegree f (ball 0 R) 0 =
      (normalizedBoundaryMap f hR (hf.mono sphere_subset_closedBall) hne).sphereDegree := by
  have hc : ContinuousOn (fun x : E => f (R • x)) (sphere (0 : E) 1) :=
    (hf.mono sphere_subset_closedBall).comp
      (continuous_const.smul continuous_id).continuousOn (mapsTo_smul_unitSphere hR)
  have hn : ∀ x ∈ sphere (0 : E) 1, f (R • x) ≠ 0 :=
    fun x hx => hne _ (mapsTo_smul_unitSphere hR hx)
  refine BrouwerDegree.brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt hR
    (hf.mono closure_ball_subset_closedBall) hne (continuousOn_norm_inv_smul hc hn)
    (fun _ hx => normalize_mem_sphere (hn _ hx)) ?_
  intro x hx
  have hxnorm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
  simp [hxnorm, smul_smul, hR.ne']

end BoundaryDegree

namespace Products

variable {k N : ℕ}

theorem finrank_degreeSpace (n : Fin k → ℕ) :
    Module.finrank ℝ (DegreeSpace n) = ∑ i, n i := by
  simp only [DegreeSpace, Module.finrank_pi_fintype, finrank_euclideanSpace_fin]

theorem nontrivial_degreeSpace (n : Fin k → ℕ) (hn : 0 < ∑ i, n i) :
    Nontrivial (DegreeSpace n) := by
  exact Module.finrank_pos_iff.mp ((finrank_degreeSpace n).symm ▸ hn)

/-- Admissible equivariant maps in Section 2 of arXiv:1902.00935. The boundary condition
does not impose a discreteness or regularity condition on interior zeros. -/
structure IsAdmissible (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) : Prop where
  continuous : Continuous F
  equivariant : ∀ x i j, F (Function.update x i (-x i)) j =
    (if i ∈ χ j then -1 else 1) * F x j
  boundary_ne : ∀ x ∈ boundaryBset n, F x ≠ 0

/-- A target identification exists precisely when the target and product ball have the
same dimension. -/
def degreeTargetEquiv (n : Fin k → ℕ) (hN : N = ∑ i, n i) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n :=
  (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin N)) (DegreeSpace n) (by
    simpa only [DegreeSpace, Module.finrank_pi_fintype, finrank_euclideanSpace_fin] using
      hN)).toContinuousLinearEquiv

/-- A map written in the coordinates of the product of hemispheres. -/
def degreeMap (n : Fin k → ℕ) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) : DegreeSpace n → DegreeSpace n :=
  L ∘ F ∘ chartB n

theorem continuous_degreeMap (n : Fin k → ℕ)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    {F : SphereProduct n → EuclideanSpace ℝ (Fin N)} (hF : Continuous F) :
    Continuous (degreeMap n L F) := L.continuous.comp (hF.comp (continuous_chartB n))

/-- The degree parity of Section 2 of arXiv:1902.00935, using a linear target identification.
The value is independent of that identification. -/
def degParity (n : Fin k → ℕ) (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) : ZMod 2 :=
  (brouwerDegree (degreeMap n L F) (ball 0 1) 0 : ℤ)

/-- Changing the linear identification of the target does not affect degree parity. -/
theorem degParity_independent_targetEquiv (n : Fin k → ℕ)
    (L₁ L₂ : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) :
    degParity n L₁ F = degParity n L₂ F := by
  let T := L₁.symm.trans L₂
  have heq : degreeMap n L₂ F = T ∘ degreeMap n L₁ F := by
    funext w
    simp [degreeMap, T]
  unfold degParity
  rw [heq, brouwerDegree_linear_comp]
  rcases sign_det_continuousLinearEquiv_eq T with h | h <;>
    simp [h, ZMod.neg_eq_self_mod_two]

theorem degreeMap_ne_zero_on_sphere (n : Fin k → ℕ)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    {F : SphereProduct n → EuclideanSpace ℝ (Fin N)}
    (hF : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    ∀ w ∈ sphere (0 : DegreeSpace n) 1, degreeMap n L F w ≠ 0 := by
  intro w hw
  have hn := mem_sphere_zero_iff_norm.mp hw
  have hz := hF (chartB n w) ((chartB_mem_boundaryBset_iff n hn.le).mpr hn)
  change L (F (chartB n w)) ≠ 0
  exact fun h => hz (L.map_eq_zero_iff.mp h)

/-- The normalized boundary map in the product hemisphere coordinates. -/
def boundaryDegreeMap (n : Fin k → ℕ)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    C(sphere (0 : DegreeSpace n) 1, sphere (0 : DegreeSpace n) 1) :=
  normalizedSphereMap (degreeMap n L F) (continuous_degreeMap n L hF).continuousOn
    (degreeMap_ne_zero_on_sphere n L hne)

/-- Lemma 2.1 of arXiv:1902.00935 for the product of upper hemispheres. -/
theorem brouwerDegree_chartB_eq_sphereDegree (n : Fin k → ℕ) [Nontrivial (DegreeSpace n)]
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    brouwerDegree (degreeMap n L F) (ball 0 1) 0 =
      (boundaryDegreeMap n L F hF hne).sphereDegree :=
  brouwerDegree_ball_eq_normalizedSphereDegree (degreeMap n L F)
    (continuous_degreeMap n L hF).continuousOn (degreeMap_ne_zero_on_sphere n L hne)

/-- The Brouwer-degree definition has the normalized-boundary-degree parity printed in
Section 2 of arXiv:1902.00935. -/
theorem degParity_eq_boundaryDegree (n : Fin k → ℕ) [Nontrivial (DegreeSpace n)]
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    degParity n L F = ((boundaryDegreeMap n L F hF hne).sphereDegree : ZMod 2) := by
  unfold degParity
  rw [brouwerDegree_chartB_eq_sphereDegree n L F hF hne]

/-- The hemisphere chart preserves the zero set and its cardinality. -/
theorem chartB_bijOn_zeros (n : Fin k → ℕ)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) :
    Set.BijOn (chartB n) {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0}
      {x ∈ Bset n | F x = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w ⟨hw, hz⟩
    exact ⟨(chartB_mem_Bset_iff n (mem_ball_zero_iff.mp hw).le).mpr
      (mem_ball_zero_iff.mp hw), hz⟩
  · intro w hw v hv h
    have hproj := congrArg (projectionB n) h
    rwa [projectionB_chartB n (mem_ball_zero_iff.mp hw.1).le,
      projectionB_chartB n (mem_ball_zero_iff.mp hv.1).le] at hproj
  · rintro x ⟨hx, hz⟩
    have hxc : x ∈ closedBset n := fun i => (hx i).le
    refine ⟨projectionB n x, ⟨?_, ?_⟩, chartB_projectionB n hxc⟩
    · exact mem_ball_zero_iff.mpr ((projectionB_norm_lt_iff n hxc).mpr hx)
    · rwa [chartB_projectionB n hxc]

/-- Lemma 2.4, first sentence, of arXiv:1902.00935, with the local-homeomorphism condition
expressed in the hemisphere coordinates. -/
theorem degParity_eq_one_iff_odd_zeros (n : Fin k → ℕ)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hfin : {x ∈ Bset n | F x = 0}.Finite)
    (hloc : IsLocalHomeomorphOn (degreeMap n L F)
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0}) :
    degParity n L F = 1 ↔ Odd {x ∈ Bset n | F x = 0}.ncard := by
  have hz : {w ∈ ball (0 : DegreeSpace n) 1 | degreeMap n L F w = 0} =
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0} := by
    ext w
    simp [degreeMap]
  have hb := chartB_bijOn_zeros n F
  rw [degParity, ZMod.intCast_eq_one_iff_odd]
  rw [odd_brouwerDegree_iff isOpen_ball (continuous_degreeMap n L hF).continuousOn
    (hz ▸ hb.finite_iff_finite.mpr hfin) (hz ▸ hloc), hz, hb.ncard_eq]

/-- Counting the isolated local-homeomorphism zeros computes the degree parity, as in
Lemma 2.4 of arXiv:1902.00935. -/
theorem degParity_eq_ncard_zeros (n : Fin k → ℕ)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hfin : {x ∈ Bset n | F x = 0}.Finite)
    (hloc : IsLocalHomeomorphOn (degreeMap n L F)
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0}) :
    degParity n L F = ({x ∈ Bset n | F x = 0}.ncard : ZMod 2) := by
  have h := degParity_eq_one_iff_odd_zeros n L F hF hfin hloc
  rw [← ZMod.natCast_eq_one_iff_odd] at h
  exact (show ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ h

end Products
end TopComb
