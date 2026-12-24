module

public import TopComb.TransformationGroups.LashofLog
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Compact abelian Lie groups are products of tori and finite groups

T. tom Dieck, *Transformation Groups*, I(2.4); T. Bröcker, T. tom Dieck, *Representations of
Compact Lie Groups*, I(3.7). A compact abelian Lie group `A` is isomorphic, as a topological group,
to `Tᵏ × F` with a torus `Tᵏ` and a finite abelian group `F`
(`TopComb.exists_continuousMulEquiv_pi_circle_prod_finite`).

The identity component of `A` is a torus (`TopComb.Lashof.exists_coordinates`), and tori are
divisible groups. Therefore the identity of the torus `A₀` extends to a homomorphism
`r : A → A₀` (`TopComb.exists_extend_monoidHom_pi_circle`), which is continuous because `A₀` is
open. Its kernel `F` is a complement of `A₀`; it is discrete and compact, so finite.
-/

@[expose] public section

open Set Topology

namespace TopComb

section Divisible

/-- Every element of the circle has an `n`-th root, `n ≠ 0`. -/
theorem exists_circle_zpow_eq (z : Circle) {n : ℤ} (hn : n ≠ 0) : ∃ w : Circle, w ^ n = z := by
  refine ⟨Circle.exp (Complex.arg z / n), ?_⟩
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), Circle.exp_arg]

/-- A homomorphism from a subgroup of an abelian group to a torus extends to the whole group: tori
are divisible groups. -/
theorem exists_extend_monoidHom_pi_circle {A : Type*} [CommGroup A] (H : Subgroup A) {ι : Type*}
    (φ : H →* (ι → Circle)) : ∃ ψ : A →* (ι → Circle), ∀ h : H, ψ h = φ h := by
  let : DivisibleBy (Additive (ι → Circle)) ℤ :=
    _root_.divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
      choose w hw using fun i => exists_circle_zpow_eq (x.toMul i) hn
      exact ⟨Additive.ofMul w, congrArg Additive.ofMul (funext hw)⟩
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible
    (Additive (ι → Circle))).extension_property_addMonoidHom (MonoidHom.toAdditive H.subtype)
      (fun _ _ h => H.subtype_injective h) (MonoidHom.toAdditive φ)
  refine ⟨MonoidHom.toAdditive.symm ψ, fun h => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hψ (Additive.ofMul h))

end Divisible

section Splitting

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- An open subgroup of an abelian topological group that is isomorphic to a torus is a direct
factor: `A ≅ Tᵏ × F` for a discrete subgroup `F`. -/
theorem exists_continuousMulEquiv_pi_circle_prod_of_isOpen (H : Subgroup A)
    (hH : IsOpen (H : Set A)) {ι : Type*} (c : H ≃ₜ* (ι → Circle)) :
    ∃ F : Subgroup A, DiscreteTopology F ∧ IsClosed (F : Set A) ∧
      ∃ Φ : A ≃ₜ* (ι → Circle) × F, ∀ h : H, Φ h = (c h, 1) := by
  obtain ⟨ψ, hψ⟩ := exists_extend_monoidHom_pi_circle H (c : H →* (ι → Circle))
  have hψc : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    rw [← continuousWithinAt_iff_continuousAt (hH.mem_nhds H.one_mem),
      continuousWithinAt_iff_continuousAt_domRestrict _ H.one_mem]
    exact (c.continuous.congr fun h => (hψ h).symm).continuousAt
  let s : (ι → Circle) →* A := H.subtype.comp (c.symm : (ι → Circle) →* H)
  have hs : ∀ z, ψ (s z) = z := fun z => (hψ (c.symm z)).trans (c.apply_symm_apply z)
  have hsc : Continuous s := continuous_subtype_val.comp c.symm.continuous
  have hmem : ∀ a, a * (s (ψ a))⁻¹ ∈ ψ.ker := fun a => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
  refine ⟨ψ.ker, ?_, ?_, ⟨⟨⟨fun a => (ψ a, ⟨a * (s (ψ a))⁻¹, hmem a⟩),
    fun p => s p.1 * p.2, fun a => ?_, fun p => ?_⟩, fun a b => ?_⟩, ?_, ?_⟩, fun h => ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton_one]
    have : ({1} : Set ψ.ker) = Subtype.val ⁻¹' (H : Set A) := by
      ext ⟨a, ha⟩
      simp only [mem_singleton_iff, mem_preimage, SetLike.mem_coe]
      constructor
      · intro h
        have h1 : a = 1 := congrArg Subtype.val h
        exact h1 ▸ H.one_mem
      · intro h
        have h1 : c ⟨a, h⟩ = 1 := (hψ ⟨a, h⟩).symm.trans ha
        have h2 : (⟨a, h⟩ : H) = 1 := c.injective (h1.trans (map_one c).symm)
        have h3 : a = 1 := congrArg Subtype.val h2
        exact Subtype.ext h3
    rw [this]
    exact hH.preimage continuous_subtype_val
  · exact isClosed_singleton.preimage hψc
  · change s (ψ a) * (a * (s (ψ a))⁻¹) = a
    rw [mul_comm, inv_mul_cancel_right]
  · have h1 : ψ (s p.1 * p.2) = p.1 := by
      rw [map_mul, hs, MonoidHom.mem_ker.1 p.2.2, mul_one]
    refine Prod.ext h1 (Subtype.ext ?_)
    change s p.1 * p.2 * (s (ψ (s p.1 * p.2)))⁻¹ = p.2
    rw [h1, mul_comm (s p.1), mul_inv_cancel_right]
  · refine Prod.ext (map_mul ψ a b) (Subtype.ext ?_)
    change a * b * (s (ψ (a * b)))⁻¹ = a * (s (ψ a))⁻¹ * (b * (s (ψ b))⁻¹)
    rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]
  · exact hψc.prodMk ((continuous_id.mul (hsc.comp hψc).inv).subtype_mk _)
  · exact (hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  · refine Prod.ext (hψ h) (Subtype.ext ?_)
    change (h : A) * (s (ψ h))⁻¹ = 1
    rw [hψ]
    change (h : A) * ((c.symm (c h) : H) : A)⁻¹ = 1
    rw [c.symm_apply_apply, mul_inv_cancel]

/-- **Compact abelian Lie groups** (tom Dieck, *Transformation Groups*, I(2.4)): a compact abelian
Lie group is isomorphic, as a topological group, to the product of a torus and a finite abelian
group. The torus factor is the identity component. -/
theorem exists_continuousMulEquiv_pi_circle_prod_finite [CompactSpace A]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) :
    ∃ (k : ℕ) (F : Subgroup A), Finite F ∧ DiscreteTopology F ∧
      ∃ Φ : A ≃ₜ* (Fin k → Circle) × F,
        ∀ a, a ∈ Subgroup.connectedComponentOfOne A ↔ (Φ a).2 = 1 := by
  obtain ⟨k, ⟨c⟩⟩ := Lashof.exists_coordinates A hA
  have : LocallyConnectedSpace A := by
    obtain ⟨-, d, cs, -⟩ := hA
    let _ := cs
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) A
  obtain ⟨F, hF, hFc, Φ, hΦ⟩ := exists_continuousMulEquiv_pi_circle_prod_of_isOpen
    (Subgroup.connectedComponentOfOne A) isOpen_connectedComponent c
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  refine ⟨k, F, finite_of_compact_of_discrete, hF, Φ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · rw [hΦ ⟨a, ha⟩]
  · have h : Φ a = Φ (c.symm (Φ a).1 : Subgroup.connectedComponentOfOne A) := by
      rw [hΦ, c.apply_symm_apply, ← ha]
    rw [Φ.injective h]
    exact Subtype.property _

end Splitting

end TopComb
