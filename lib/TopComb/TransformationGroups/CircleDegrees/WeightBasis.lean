module

public import TopComb.TransformationGroups.CircleDegrees.WeightDegree
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Existence of weight bases

A finite-dimensional continuous unitary representation of a commutative group has an orthonormal
basis of common eigenvectors. For the circle the eigenvalues are powers of `z`. Hence the
orthogonal complement `V_C` of the space of fixed vectors has a weight basis.
-/

public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

section Moved

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- The complement `V_G` of the space of fixed vectors is invariant. -/
theorem map_mem_moved (g : G) {v : V} (hv : v ∈ moved ρ) : ρ g v ∈ moved ρ := fun u hu ↦ by
  rw [← hu g trivial, LinearIsometryEquiv.inner_map_map]
  exact hv u hu

end Moved

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {G : Type*} [CommGroup G] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- The action of `z` on `V_C`. -/
private def movedMap (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (z : G) : moved ρ →ₗ[ℂ] moved ρ :=
  ((ρ z).toLinearEquiv : V →ₗ[ℂ] V).restrict fun _ ↦ map_mem_moved z

omit [FiniteDimensional ℂ V] in
private theorem coe_movedMap (z : G) (v : moved ρ) : (movedMap ρ z v : V) = ρ z v := rfl

private theorem adjoint_movedMap (z : G) :
    LinearMap.adjoint (movedMap ρ z) = movedMap ρ z⁻¹ := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_movedMap, coe_movedMap,
    ← (ρ z).inner_map_map]
  congr 1
  change (ρ z * ρ z⁻¹) (x : V) = x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

omit [FiniteDimensional ℂ V] in
private theorem commute_movedMap (z w : G) : Commute (movedMap ρ z) (movedMap ρ w) :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    change (ρ z * ρ w) (v : V) = (ρ w * ρ z) (v : V)
    rw [← map_mul, ← map_mul, mul_comm]

/-- For a finite-dimensional continuous unitary representation of a commutative group `G` the
orthogonal complement `V_G` of the space of fixed vectors has an orthonormal basis of common
eigenvectors. The eigenvalues are continuous characters of `G`. -/
theorem exists_characterBasis [TopologicalSpace G] (hρ : ∀ v, Continuous fun z ↦ ρ z v) {n : ℕ}
    (hn : finrank ℂ (moved ρ) = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (moved ρ)) (χ : Fin n → G →ₜ* Circle),
      ∀ z i, ρ z (b i) = (χ i z : ℂ) • (b i : V) := by
  obtain ⟨b, d, hd⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (movedMap ρ) (fun z ↦ ⟨by
      rw [LinearMap.star_eq_adjoint, adjoint_movedMap]
      exact commute_movedMap _ _⟩) (fun z w _ ↦ commute_movedMap z w)
    (κ := Fin n) ((Fintype.card_fin n).trans hn.symm)
  have hd' (z : G) (i : Fin n) : ρ z (b i) = d z i • (b i : V) :=
    congrArg Subtype.val (hd z i)
  have h1 (i : Fin n) : ‖(b i : V)‖ = 1 := b.orthonormal.1 i
  have h0 (i : Fin n) : (b i : V) ≠ 0 := norm_ne_zero_iff.1 (by rw [h1 i]; exact one_ne_zero)
  have hnorm (z : G) (i : Fin n) : d z i ∈ Submonoid.unitSphere ℂ := by
    have h := (ρ z).norm_map (b i)
    rw [hd', norm_smul, h1, mul_one] at h
    exact mem_sphere_zero_iff_norm.2 h
  have hcont (i : Fin n) : Continuous fun z ↦ d z i := by
    have h : (fun z ↦ d z i) = fun z ↦ inner ℂ (b i : V) (ρ z (b i)) := funext fun z ↦ by
      rw [hd', inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
      simp
    rw [h]
    exact continuous_const.inner (hρ _)
  let χ (i : Fin n) : G →ₜ* Circle :=
    { toFun := fun z ↦ ⟨d z i, hnorm z i⟩
      map_one' := Subtype.ext (smul_left_injective ℂ (h0 i) (by
        change d 1 i • (b i : V) = (1 : ℂ) • (b i : V)
        rw [← hd', map_one, one_smul]
        rfl))
      map_mul' := fun z w ↦ Subtype.ext (smul_left_injective ℂ (h0 i) (by
        change d (z * w) i • (b i : V) = (d z i * d w i) • (b i : V)
        rw [← hd', map_mul, mul_comm, mul_smul, ← hd' z, ← map_smul, ← hd' w]
        rfl))
      continuous_toFun := (hcont i).subtype_mk _ }
  exact ⟨b, χ, hd'⟩

/-- **Weight bases.** For a finite-dimensional continuous unitary representation of the circle the
orthogonal complement `V_C` of the space of fixed vectors has an orthonormal basis of eigenvectors,
on which `z` acts as multiplication by powers `z ^ k`. -/
theorem exists_isWeightBasis {ρ : Circle →* (V ≃ₗᵢ[ℂ] V)}
    (hρ : ∀ v, Continuous fun z ↦ ρ z v) {n : ℕ} (hn : finrank ℂ (moved ρ) = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (moved ρ)) (k : Fin n → ℤ), IsWeightBasis ρ b k := by
  obtain ⟨b, χ, hb⟩ := exists_characterBasis hρ hn
  choose k hk _ using fun i ↦ ContinuousMonoidHom.existsUnique_circle_eq_zpow (χ i)
  exact ⟨b, k, fun z i ↦ by rw [← hk i z, hb z i]⟩

end TopComb.UnitaryRep
