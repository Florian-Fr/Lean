module

public import TopComb.Discontinuity.Approximation
public import TopComb.Discontinuity.SphericalJung
public import TopComb.Index.Invariants
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

@[expose] public section

/-!
# Continuous equivariant sphere maps from discontinuous functions

An equivariant function into an angular unit sphere whose modulus of discontinuity is below
the spherical Jung threshold admits a continuous equivariant sphere map on the same domain.
Local convex approximation gives a continuous vector-valued map, the Jung estimate excludes
zero, and radial projection gives the sphere map. This is the construction used in
Theorems 3.3, 3.11, and 4.3 of arXiv:2511.07636 on metrizable domains.
-/

noncomputable section

open Set Metric Topology

namespace TopComb.Discontinuity

variable {X E G : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sphere-map construction behind the lower bounds of arXiv:2511.07636. A strict bound
on the modulus supplies small local image diameters; compactness of the domain is not needed.
-/
theorem exists_continuous_equivariant_sphereMap [Group G] [Fintype G]
    [MulAction G X] [IsIsometricSMul G X] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (Φ : X → AngSphere E)
    (hΦ : ∀ (g : G) (x : X), (Φ (g • x) : E) = ρ g (Φ x))
    (hdim : 0 < Module.finrank ℝ E)
    (hdisc : Rips.modDisc Φ < ENNReal.ofReal (Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))) :
    ∃ h : C(X, AngSphere E), ∀ (g : G) (x : X), (h (g • x) : E) = ρ g (h x) := by
  classical
  obtain ⟨δ, hδ⟩ := iInf_lt_iff.mp hdisc
  obtain ⟨hloc, hlt⟩ := iInf_lt_iff.mp hδ
  have hfin : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt.le
  have hθ : δ.toReal < Real.arccos (-1 / (Module.finrank ℝ E : ℝ)) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hlt
  let Good (U : Set X) : Prop := ∀ x ∈ U, ∀ y ∈ U, dist (Φ x) (Φ y) ≤ δ.toReal
  have hmono : ∀ ⦃U V : Set X⦄, U ⊆ V → Good V → Good U :=
    fun _ _ hUV hV x hx y hy => hV x (hUV hx) y (hUV hy)
  have hinv (g : G) (U : Set X) (hU : Good U) : Good ((g • ·) '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have heq (z : X) : Φ (g • z) = AngSphere.map (ρ g).toLinearIsometry (Φ z) :=
      AngSphere.ext (hΦ g z)
    rw [heq x, heq y, (AngSphere.isometry_map (ρ g).toLinearIsometry).dist_eq]
    exact hU x hx y hy
  have hlocal (x : X) : ∃ r > 0, Good (ball x r) := by
    obtain ⟨U, hU, hdiam⟩ := hloc x
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr, fun y hy z hz => ?_⟩
    apply (edist_le_ofReal ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hfin]
    exact ediam_image_le_iff.mp hdiam y (hsub hy) z (hsub hz)
  obtain ⟨h, heq, hmem⟩ := exists_continuous_equivariant_mem_convexHull_goodBall
    ρ (fun x => (Φ x : E)) hΦ Good hmono hinv hlocal
  have hne (x : X) : h x ≠ 0 := by
    intro he
    obtain ⟨r, _, hgood, hconv⟩ := hmem x
    have hz := zero_notMem_convexHull_of_dist_le hdim (A := Φ '' ball x r) hθ
      (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact hgood y hy z hz)
    apply hz
    simpa only [Set.image_image, he] using hconv
  let k : C(X, AngSphere E) :=
    ⟨fun x => AngSphere.normalize (h x) (hne x),
      AngSphere.continuous_normalize.comp (h.continuous.subtype_mk hne)⟩
  refine ⟨k, fun g x => ?_⟩
  change ‖h (g • x)‖⁻¹ • h (g • x) = ρ g (‖h x‖⁻¹ • h x)
  rw [heq, (ρ g).norm_map, (ρ g).map_smul]

private def signRepresentation : ℤˣ →* (E ≃ₗᵢ[ℝ] E) where
  toFun g := if g = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := by simp
  map_mul' := by
    intro g h
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or h with rfl | rfl <;>
      ext x <;> simp [LinearIsometryEquiv.coe_mul]

/-- The involution form of the sphere-map construction, used in Theorems 3.3 and 3.11 of
arXiv:2511.07636. The target involution is the antipodal map. -/
theorem exists_continuous_odd_sphereMap (τ : X → X) (hi : Function.Involutive τ)
    (hτ : Isometry τ) (Φ : X → AngSphere E) (hΦ : ∀ x, Φ (τ x) = -Φ x)
    (hdim : 0 < Module.finrank ℝ E)
    (hdisc : Rips.modDisc Φ < ENNReal.ofReal (Real.arccos (-1 / (Module.finrank ℝ E : ℝ)))) :
    ∃ h : C(X, AngSphere E), ∀ x, h (τ x) = -h x := by
  classical
  let := Z2.ofInvolution τ hi
  let : IsIsometricSMul ℤˣ X := ⟨fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa only [one_smul, Function.id_def] using (isometry_id : Isometry (id : X → X))
    · simpa only [Z2.ofInvolution_neg_one_smul_eq hi] using hτ⟩
  have hΦ' (g : ℤˣ) (x : X) :
      (Φ (g • x) : E) = signRepresentation (E := E) g (Φ x) := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp [signRepresentation]
    · simp [Z2.ofInvolution_neg_one_smul hi, signRepresentation, hΦ]
  obtain ⟨h, heq⟩ := exists_continuous_equivariant_sphereMap
    (signRepresentation (E := E)) Φ hΦ' hdim hdisc
  refine ⟨h, fun x => AngSphere.ext ?_⟩
  simpa [Z2.ofInvolution_neg_one_smul hi, signRepresentation] using heq (-1) x

end TopComb.Discontinuity
