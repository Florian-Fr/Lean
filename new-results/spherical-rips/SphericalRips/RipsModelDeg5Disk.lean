import SphericalRips.RipsModelDeg5Transfer
import SphericalRips.RipsAttHomPair
import SphericalRips.RipsModelHomA

/-!
# The disk bundles `SO(3) ×_H (P, ∂P)` of odd order in degree three

Let `H ⊆ SO(3)` be a finite subgroup of odd order `d` acting on a closed two-dimensional disk
`P` by linear maps, and let `(D, S) = SO(3) ×_H (P, ∂P)` (`SphericalRips.AttHom.attPair`). In the
manuscript (proof of Proposition `prop:Wpmodels`) `H = C₅` and `P = P°₅` is the pentagon, and the
Thom isomorphism gives `H₃(D, S) ≅ H₁(SO(3)/C₅) ≅ ℤ/10`. Here only the two properties of this
group used for the degree of `A → M₅` are proved, without the Thom isomorphism with twisted
coefficients:

* `H₃(D, S)` is killed by `2d`;
* `H₃(D, S)` is not killed by `d`

(`SphericalRips.ModelDeg5.attPair_three`), and the same for any space `Y` obtained from a closed
subset `Q` by attaching `(D, S)` (`SphericalRips.ModelDeg5.attach_three`, by excision).

The proof uses the covering `SO(3) × (P, ∂P) → (D, S)` with deck group `H`:

* `H₃(SO(3) × (P, ∂P)) ≅ H₁(SO(3))` by the product Thom isomorphism, and `H₁(SO(3))` has two
  elements, since `π₁(SO(3))` is the kernel `{±1}` of the simply connected covering
  `Spin(3) → SO(3)` (`SphericalRips.ModelDeg5.card_HOne_SO3`);
* the relative transfer `τ` satisfies `p_* τ = d` and `τ p_* = ∑_h h_* = d = 1` on this group of
  order two (`SphericalRips.ModelDeg5.transfer_props`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology TopComb.CriticalSphere
  CliffordAlgebra

namespace SphericalRips.ModelDeg5

open SphericalRips.AttHom
open SphericalRips.ModelHom hiding Rz

/-! ### The first homology of `SO(3)` -/

/-- The kernel of `Spin(3) → SO(3)` has two elements. -/
theorem card_ker_spin3 :
    Nat.card (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).ker = 2 := by
  let d := realCliffordSpinDoubleCoverZero (2 + 1)
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (2 + 1)
  have he : ((spin3) ⁻¹' {1}) = (d.rightHom ⁻¹' {e 1}) := by
    ext x
    simp [spin3, spinProjection, e, d]
  have hk : ∀ x, x ∈ (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).ker ↔
      x ∈ d.rightHom.ker := by
    intro x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_one e]
    exact Set.ext_iff.1 he x
  rw [Nat.card_congr (Equiv.subtypeEquivRight hk), ← d.range_inl_eq_ker_rightHom,
    ← Nat.card_congr (MonoidHom.ofInjective d.inl_injective).toEquiv]
  simp

/-- **`H₁(SO(3))` has two elements**: `π₁(SO(3))` is the kernel of the simply connected
covering `Spin(3) → SO(3)`, and `H₁` is its abelianization (Hurewicz). -/
theorem card_HOne_SO3 : Nat.card (HS (TopCat.of SO3) 1) = 2 := by
  have hquot : Topology.IsQuotientMap (spin3) :=
    Topology.IsQuotientMap.of_surjective_continuous (spinProjection_surjective 2)
      (spinProjection 2).continuous
  have hfin : Finite (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3).ker :=
    Nat.finite_of_card_ne_zero (by rw [card_ker_spin3]; norm_num)
  have hc := Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (f := (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3)) hquot
    (Set.toFinite _).isDiscrete
  let : SimplyConnectedSpace (realCliffordSpinGroupZero (2 + 1)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero _ (by norm_num)
  let e0 := hc.fundamentalGroupEquiv (x := (1 : SO3)) ⟨1, by simp⟩
  have hπ : Nat.card (FundamentalGroup SO3 1) = 2 := by
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr MulOpposite.opEquiv.symm, card_ker_spin3]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (FundamentalGroup SO3 1) := isCyclic_of_prime_card hπ
  let _ : CommGroup (FundamentalGroup SO3 1) := IsCyclic.commGroup
  let e1 := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of SO3) (1 : SO3)
  have h1 : Nat.card (HS (TopCat.of SO3) 1) =
      Nat.card (Additive (Group.Abelianization (FundamentalGroup SO3 1))) :=
    (Nat.card_congr e1.toEquiv).symm
  rw [h1, Nat.card_congr Additive.toMul,
    ← Nat.card_congr (Group.Abelianization.equivOfComm (H := FundamentalGroup SO3 1)).toEquiv, hπ]

/-! ### The disk bundle -/

section Disk

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : F → ℝ} (hμ : IsDiskGauge μ)

include hμ in
/-- `H₃(SO(3) × (P, ∂P)) ≅ H₁(SO(3))` has two elements, for a disk `P` of dimension two. -/
theorem card_diskPair_three (hF : finrank ℝ F = 2) :
    Nat.card (Hr (diskPair SO3 μ) 3) = 2 := by
  have := isIso_toThom hμ SO3 Rz 3
  let e := asIso (TopPair.singularHomologyMap (toThom hμ SO3) Rz 3) ≪≫
    prodThomPairSingularHomologyIso Rz SO3 F 1 3 (by rw [hF])
  exact (Nat.card_congr e.toLinearEquiv.toEquiv).trans card_HOne_SO3

/-- A group of order two is killed by two. -/
theorem two_nsmul_of_card_two {X : Type} [AddCommGroup X] (hX : Nat.card X = 2) (x : X) :
    2 • x = 0 := by
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
  rw [← hX]; exact card_nsmul_eq_zero'

/-- A group of order two has only one nonzero element. -/
theorem eq_of_card_two {X : Type} [AddCommGroup X] (hX : Nat.card X = 2) {a b : X}
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : X)).1 hX
  rw [hy a ha, hy b hb]

/-- An odd multiple of an element of order dividing two is the element. -/
theorem odd_nsmul_of_two {X : Type} [AddCommGroup X] {d : ℕ} (hd : Odd d) {x : X}
    (h2 : 2 • x = 0) : d • x = x := by
  obtain ⟨k, rfl⟩ := hd
  rw [add_nsmul, mul_nsmul, h2, nsmul_zero, zero_add, one_nsmul]

/-- The transfer argument: if `p_* ∘ τ = d` and `τ ∘ p_* = d` on a group of order two, with `d`
odd, then the target is killed by `2d` and not by `d`. -/
theorem transfer_props {X R : Type} [AddCommGroup X] [AddCommGroup R] (hX : Nat.card X = 2)
    {d : ℕ} (hd : Odd d) (π : X →+ R) (τ : R →+ X) (hπτ : ∀ y, π (τ y) = d • y)
    (hτπ : ∀ x, τ (π x) = d • x) :
    (∀ y : R, (2 * d) • y = 0) ∧ ∃ y : R, d • y ≠ 0 := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [mul_nsmul', ← hπτ, ← map_nsmul, two_nsmul_of_card_two hX, map_zero]
  · have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by rw [hX]; norm_num)
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h1 : τ (π x) = x := by rw [hτπ, odd_nsmul_of_two hd (two_nsmul_of_card_two hX x)]
    refine ⟨π x, fun h ↦ hx ?_⟩
    rw [← map_nsmul, odd_nsmul_of_two hd (two_nsmul_of_card_two hX x)] at h
    rw [← h1, h, map_zero]

variable (H : Subgroup SO3) [Finite H] (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)

omit [Finite H] in
include hμ in
/-- The pair `SO(3) × (P, ∂P)` covering `(D, S)` has `H₃` of order two. -/
theorem card_upPair_three (hF : finrank ℝ F = 2) : Nat.card (Hr (upPair H ρ hρ) 3) = 2 :=
  card_diskPair_three hμ hF

include hμ in
/-- **`H₃(D, S)` is killed by `2d` and not by `d`**, for `(D, S) = SO(3) ×_H (P, ∂P)` with `H`
of odd order `d` and `P` a disk of dimension two. -/
theorem attPair_three (hF : finrank ℝ F = 2) (hodd : Odd (Nat.card H)) :
    (∀ y : Hr (attPair H ρ hρ) 3, (2 * Nat.card H) • y = 0) ∧
      ∃ y : Hr (attPair H ρ hρ) 3, (Nat.card H) • y ≠ 0 := by
  let _ : Fintype H := Fintype.ofFinite H
  have hc := isQuotientCoveringMap_attMk H ρ hρ hμ
  have hX := card_upPair_three hμ H ρ hρ hF
  refine transfer_props hX hodd
    (TopPair.singularHomologyMap (coverPairMap (attMkHom H ρ hρ) (attSphere H ρ hρ)) Rz 3).hom
    (relTransferH (attMkHom H ρ hρ) hc (attSphere H ρ hρ) 3).hom
    (fun y ↦ cover_relTransferH _ hc _ 3 y) (fun x ↦ ?_)
  change relTransferH (attMkHom H ρ hρ) hc (attSphere H ρ hρ) 3
    (TopPair.singularHomologyMap (coverPairMap (attMkHom H ρ hρ) (attSphere H ρ hρ)) Rz 3 x) = _
  rw [relTransferH_cover]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun h _ ↦ eq_of_card_two hX ?_ hx
    intro h0
    exact hx (transl_injective _ hc _ h 3 (h0.trans (map_zero _).symm))

include hμ in
/-- **Excision**: if `Y` is obtained from a closed subset `Q` by attaching `(D, S)`, then
`H₃(Y, Q)` is killed by `2d` and not by `d`. -/
theorem attach_three (hF : finrank ℝ F = 2) (hodd : Odd (Nat.card H))
    {Y : _root_.TopCat.{0}} {Q : Set Y} {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ Y}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) :
    (∀ y : Hr (TopPair.ofSubset Q) 3, (2 * Nat.card H) • y = 0) ∧
      ∃ y : Hr (TopPair.ofSubset Q) 3, (Nat.card H) • y ≠ 0 := by
  have := isIso_attach_attPair H ρ hρ hμ hA Rz 3
  let e := asIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap Φ hA.mapsTo) Rz 3)
  have hinj : Function.Injective e.hom := e.toLinearEquiv.injective
  obtain ⟨h1, y, hy⟩ := attPair_three hμ H ρ hρ hF hodd
  refine ⟨fun z ↦ ?_, e.hom y, fun h ↦ hy (hinj ?_)⟩
  · obtain ⟨y', rfl⟩ : ∃ y', e.hom y' = z := ⟨e.inv z, by simp⟩
    rw [← map_nsmul, h1, map_zero]
  · rw [map_nsmul, h, map_zero]

end Disk

end SphericalRips.ModelDeg5
