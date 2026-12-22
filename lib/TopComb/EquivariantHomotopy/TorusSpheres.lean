module

public import TopComb.EquivariantHomotopy.LinearDimensions
public import TopComb.EquivariantHomotopy.FixedHomotopy
public import TopComb.EquivariantHomotopy.TorusRigidity
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Rigidity of linear homotopy representations of a torus

The linear part of tom Dieck III(5.15)–(5.16), p. 217. An equivariant
homotopy equivalence of two linear spheres gives an isomorphism of
the underlying real representations. Conversely, normalizing the
isomorphism gives an equivariant homeomorphism of the spheres.
-/

@[expose] public section

noncomputable section

namespace TopComb.LinearSphere

open MulAction NormedSpace

variable {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MulAction G V] [MulAction G W]
  (h : IsLinearIsometricAction G V) (k : IsLinearIsometricAction G W)

omit [MulAction G W] in
theorem radial_ne_zero (e : V ≃L[ℝ] W) (x : h.sphere) : e x ≠ 0 := by
  intro he
  have h0 : (x : V) = 0 := e.injective (he.trans (map_zero e).symm)
  have hn := h.norm_coe_sphere x
  exact zero_ne_one (by rwa [h0, norm_zero] at hn)

/-- Apply a linear isomorphism and divide by the norm. -/
def radial (e : V ≃L[ℝ] W) : C(↥h.sphere, ↥k.sphere) where
  toFun x := ⟨normalize (e x), k.mem_sphere_iff.mpr (norm_normalize (radial_ne_zero h e x))⟩
  continuous_toFun := by
    have hc : Continuous fun x : h.sphere => e x := e.continuous.comp continuous_subtype_val
    exact ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (radial_ne_zero h e x))).smul hc).subtype_mk _

theorem radial_inverse (e : V ≃L[ℝ] W) (x : h.sphere) :
    radial k h e.symm (radial h k e x) = x := by
  apply Subtype.ext
  change normalize (e.symm (‖e x‖⁻¹ • e x)) = (x : V)
  rw [map_smul, e.symm_apply_apply, normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (radial_ne_zero h e x))),
    normalize_eq_self_of_norm_eq_one (h.norm_coe_sphere x)]

/-- A real linear equivalence induces a homeomorphism of the unit spheres. -/
def radialHomeomorph (e : V ≃L[ℝ] W) : h.sphere ≃ₜ k.sphere where
  toFun := radial h k e
  invFun := radial k h e.symm
  left_inv := radial_inverse h k e
  right_inv := radial_inverse k h e.symm
  continuous_toFun := (radial h k e).continuous
  continuous_invFun := (radial k h e.symm).continuous

theorem radialHomeomorph_smul (e : V ≃L[ℝ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) (g : G) (x : h.sphere) :
    radialHomeomorph h k e (g • x) = g • radialHomeomorph h k e x := by
  apply Subtype.ext
  change ‖e (g • (x : V))‖⁻¹ • e (g • (x : V)) = g • (‖e x‖⁻¹ • e x)
  rw [he, k.smul_real_smul, k.norm_smul_eq]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (ha : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)

/-- The continuous linear operators of a linear isometric action. -/
def operators : ContRepresentation ℝ G V where
  toMonoidHom :=
    { toFun g := LinearMap.toContinuousLinearMap
        { toFun := fun v => g • v
          map_add' := ha g
          map_smul' := h.smul_real_smul g }
      map_one' := ContinuousLinearMap.ext fun x => one_smul G x
      map_mul' g j := ContinuousLinearMap.ext fun x => mul_smul g j x }

theorem operators_fixed (H : Subgroup G) :
    TorusWeights.fixedDim (operators h ha) H = dim h ha H := by
  have he : ((operators h ha).restrict H.subtype).invariants = fixedSubspace h ha H := by
    ext x
    exact ⟨fun hx g hg => hx ⟨g, hg⟩, fun hx g => hx g g.property⟩
  rw [TorusWeights.fixedDim, he, dim]

variable [TopologicalSpace G] [ContinuousSMul G V]

theorem continuous_operators : Continuous (operators h ha) :=
  continuous_clm_apply.mpr fun x => (continuous_id.smul (continuous_const (y := x)))

end TopComb.LinearSphere

namespace TopComb.LinearSphere

variable {G V W : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [PreconnectedSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MulAction G V] [MulAction G W] [ContinuousSMul G V] [ContinuousSMul G W]
  (h : IsLinearIsometricAction G V) (k : IsLinearIsometricAction G W)
  (ha : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)
  (ka : ∀ (g : G) (u v : W), g • (u + v) = g • u + g • v)

include ha ka in
/-- Fixed-space homotopy equivalences of the unit spheres imply an isomorphism
of representations. This uses only the fixed sets for closed subgroups. -/
theorem linear_equiv_of_fixed_homotopy
    (he : ∀ H : Subgroup G, IsClosed (H : Set G) → Nonempty (ContinuousMap.HomotopyEquiv
      (MulAction.fixedPoints H h.sphere) (MulAction.fixedPoints H k.sphere))) :
    ∃ e : V ≃L[ℝ] W, ∀ (g : G) v, e (g • v) = g • e v := by
  apply TorusWeights.equiv_of_fixedDim (operators h ha) (operators k ka)
    (continuous_operators h ha) (continuous_operators k ka)
  intro χ
  rw [operators_fixed, operators_fixed]
  exact (spheres h ha _).1.congr (spheres k ka _).1 (he _ χ.isClosed_ker).some

include ha ka in
/-- For compact connected abelian groups, equivariantly homotopy equivalent
linear spheres are equivariantly homeomorphic via a normalized linear isomorphism. -/
theorem rigidity (f : GMap G h.sphere k.sphere) (g : GMap G k.sphere h.sphere)
    (hX : IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id h.sphere))
    (hY : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id k.sphere)) :
    ∃ e : V ≃L[ℝ] W, (∀ (a : G) v, e (a • v) = a • e v) ∧
      ∀ (a : G) x, radialHomeomorph h k e (a • x) = a • radialHomeomorph h k e x := by
  obtain ⟨e, he⟩ := linear_equiv_of_fixed_homotopy h k ha ka
    fun H _ => ⟨fixedHomotopyEquiv f g hX hY H⟩
  exact ⟨e, he, radialHomeomorph_smul h k e he⟩

end TopComb.LinearSphere
