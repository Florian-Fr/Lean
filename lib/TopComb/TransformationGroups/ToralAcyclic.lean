module

public import TopComb.TransformationGroups.ToralFinitistic
public import TopComb.Cech.FloydTorus
public import TopComb.Cech.CircleProduct

/-!
# Toral actions on integrally acyclic manifolds

Corollary IV.1.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 174, with integral coefficients: if a toral group `G` acts locally smoothly on a
paracompact manifold `M` which is acyclic over the integers, then `M^G` is acyclic over the
integers. The book derives it from Theorem IV.1.3 and Theorem III.10.14.

* `Cech.IsAcyclic.isIntCohomologyDisk`, `Cech.IsIntCohomologyDisk.isAcyclic`,
  `Cech.isAcyclic_iff_isIntCohomologyDisk`: a space is acyclic (`Cech.IsAcyclic`: nonempty, and
  `X → pt` is an isomorphism in integral Čech cohomology) exactly when it is an integral Čech
  cohomology `0`-disk relative to `∅`. For the converse, `Ȟ⁰(pt; ℤ) ≅ ℤ` (`Cech.pointEquiv`)
  is a direct summand of `Ȟ⁰(X; ℤ) ≅ ℤ` through a point of `X`, hence all of it
  (`Cech.isIso_pointCohomologyMap_zero`);
* `isAcyclic_fixedPoints_of_connectedSpace` (**Corollary IV.1.5**): the action of `G ≅ Tᵏ`
  (`exists_continuousMulEquiv_pi_circle`) transported to `Tᵏ` (`mulActionOfMulEquiv`) has
  finitely many isotropy groups, and `M` is `Tᵏ`-finitistic
  (`finitistic_orbitRel_quotient_of_mulEquiv`); Theorem III.10.14 for integral disks
  (`Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic`) with `n = 0` and `A = ∅` makes
  `M^G` an integral Čech cohomology `0`-disk.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits

namespace TopComb

universe u

namespace Cech

section Acyclic

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type u} [TopologicalSpace X]

/-- **An acyclic space is an integral Čech cohomology `0`-disk**: `Ȟ⁰(X; ℤ) ≅ Ȟ⁰(pt; ℤ) ≅ ℤ`
and `Ȟⁱ(X; ℤ) ≅ Ȟⁱ(pt; ℤ) = 0` for `i > 0`. -/
theorem IsAcyclic.isIntCohomologyDisk (h : IsAcyclic X) : IsIntCohomologyDisk X ∅ 0 := by
  obtain ⟨-, hiso⟩ := h
  intro i
  rcases i with _ | m
  · have e₁ := (asIso (pointCohomologyMap X intCoeff.{u} 0)).toLinearEquiv.symm
    have e₂ := pointEquiv (R := ℤ) intCoeff.{u}
    exact ⟨((e₁.trans e₂).trans ULift.moduleEquiv).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩
  · have : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (m + 1)) :=
      ModuleCat.subsingleton_of_isZero ((isZero_cohomology_point intCoeff.{u} m).of_iso
        (asIso (pointCohomologyMap X intCoeff.{u} (m + 1))).symm)
    have : Subsingleton (Fin (if m + 1 = 0 then 1 else 0) → ℤ) := by
      rw [show (if m + 1 = 0 then 1 else 0) = 0 by simp]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **`Ȟ⁰(pt; ℤ) → Ȟ⁰(X; ℤ)` is an isomorphism when `X` is nonempty and `Ȟ⁰(X; ℤ) ≅ ℤ`**: a
point `x` of `X` makes `Ȟ⁰(pt; ℤ) ≅ ℤ` a direct summand of `Ȟ⁰(X; ℤ) ≅ ℤ`; with generators `g`,
`w`, `g ↦ a • w` and `w ↦ b • g` with `ab = 1`, so `a = ±1`. -/
theorem isIso_pointCohomologyMap_zero [Nonempty X]
    (ψ : cohomology PUnit.{1} X ∅ intCoeff.{u} 0 ≃ₗ[ℤ] (Fin 1 → ℤ)) :
    IsIso (pointCohomologyMap X intCoeff.{u} 0) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  set i := pointCohomologyMap X intCoeff.{u} 0
  set s := cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} 0
    (continuous_const : Continuous fun _ : PUnit.{u + 1} => x) (fun _ _ => rfl)
    (empty_subset _)
  have hsi : i ≫ s = 𝟙 _ :=
    (cohomologyMap_comp (k := .rel) (M := intCoeff.{u}) (n := 0)
      (f := fun _ : PUnit.{u + 1} => x) (g := fun _ : X => PUnit.unit) continuous_const
      (fun _ _ => rfl) continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
      (empty_subset _) (empty_subset _) (empty_subset _)).symm.trans
        (cohomologyMap_eq_id .rel _ 0 continuous_const _ (funext fun _ => rfl)
          (empty_subset _))
  have hsi' : ∀ y, s.hom (i.hom y) = y := fun y => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsi) y
    simpa using this
  let φ : cohomology PUnit.{1} PUnit.{u + 1} ∅ intCoeff.{u} 0 ≃ₗ[ℤ] ℤ :=
    (pointEquiv (R := ℤ) intCoeff.{u}).trans ULift.moduleEquiv
  set g := φ.symm 1
  set w := ψ.symm fun _ => 1
  have hg : ∀ y, y = φ y • g := fun y => by
    apply φ.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
  have hw : ∀ z, z = ψ z 0 • w := fun z => by
    apply ψ.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    funext j
    rw [Subsingleton.elim j 0]
    simp
  set a := ψ (i.hom g) 0
  set b := φ (s.hom w)
  have hab : a * b = 1 := by
    have h1 : g = (a * b) • g := by
      conv_lhs => rw [← hsi' g, hw (i.hom g), map_zsmul, hg (s.hom w), smul_smul]
    have h2 := congrArg φ h1
    rw [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id] at h2
    exact h2.symm
  have haa : a * a = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with ha | ha <;> rw [ha] <;> rfl
  have hsurj : Function.Surjective i.hom := fun z => by
    refine ⟨(ψ z 0 * a) • g, ?_⟩
    conv_rhs => rw [hw z]
    rw [map_zsmul, hw (i.hom g), smul_smul, mul_assoc, haa, mul_one]
  have := (ModuleCat.epi_iff_surjective i).2 hsurj
  have := mono_pointCohomologyMap X intCoeff.{u} 0
  exact isIso_of_mono_of_epi i

/-- **An integral Čech cohomology `0`-disk is acyclic.** It is nonempty (its `Ȟ⁰` mod `2` has
rank `1`); in positive degrees both `Ȟⁱ(X; ℤ)` and `Ȟⁱ(pt; ℤ)` vanish. In degree `0`, a point
`x` of `X` makes `Ȟ⁰(pt; ℤ) ≅ ℤ` a direct summand of `Ȟ⁰(X; ℤ) ≅ ℤ`: with generators `g`, `w`,
`g ↦ a • w` and `w ↦ b • g` with `ab = 1`, so `a = ±1` and `Ȟ⁰(pt; ℤ) → Ȟ⁰(X; ℤ)` is onto. -/
theorem IsIntCohomologyDisk.isAcyclic (h : IsIntCohomologyDisk X ∅ 0) : IsAcyclic X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : Nonempty X := nonempty_of_isModCohomologyDisk (p := 2) (h.isModCohomologyDisk 2)
  refine ⟨hne, fun n => ?_⟩
  rcases n with _ | m
  · have := hne
    obtain ⟨ψ⟩ := h 0
    exact isIso_pointCohomologyMap_zero ψ
  · obtain ⟨ψ⟩ := h (m + 1)
    have : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} (m + 1)) := by
      have : Subsingleton (Fin (if m + 1 = 0 then 1 else 0) → ℤ) := by
        rw [show (if m + 1 = 0 then 1 else 0) = 0 by simp]
        infer_instance
      exact ψ.toEquiv.subsingleton
    exact isIso_of_source_target_iso_zero _ (isZero_cohomology_point intCoeff.{u} m).isoZero
      (ModuleCat.isZero_of_subsingleton _).isoZero

/-- **Acyclic spaces are the integral Čech cohomology `0`-disks.** -/
theorem isAcyclic_iff_isIntCohomologyDisk : IsAcyclic X ↔ IsIntCohomologyDisk X ∅ 0 :=
  ⟨IsAcyclic.isIntCohomologyDisk, IsIntCohomologyDisk.isAcyclic⟩

end Acyclic

end Cech

section Toral

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [ConnectedSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [MulAction G M]
  [ContinuousSMul G M]

/-- **Corollary IV.1.5** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary IV.1.5, p. 174). Let a toral group `G` (a compact connected commutative Lie group) act
locally smoothly on a paracompact manifold `M` modelled on `ℝⁿ`. If `M` is acyclic over the
integers, then so is `M^G`. -/
theorem isAcyclic_fixedPoints_of_connectedSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (h : Cech.IsAcyclic M) :
    Cech.IsAcyclic (fixedPoints G M) := by
  have := hG.isTopologicalGroup
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hG
  let _ := mulActionOfMulEquiv (M := M) e.toMulEquiv
  have := continuousSMul_mulActionOfMulEquiv (M := M) e
  have he : ∀ (g : G) (x : M), e g • x = g • x := mulActionOfMulEquiv_smul_apply e.toMulEquiv
  obtain ⟨hfin, hS⟩ := finitistic_orbitRel_quotient_of_mulEquiv hG hM (n := n)
    h.forall_isModCohomologyDisk e he
  have hX : Cech.TorusFinitistic k M := fun S hSc _ => (hS S hSc).2.2
  obtain ⟨r, hr, hD, -⟩ := Cech.torus_fixed_isIntCohomologyDisk_of_torusFinitistic hX hfin
    isClosed_empty (fun g => by simp) h.isIntCohomologyDisk
  obtain rfl : r = 0 := Nat.le_zero.1 hr
  rw [preimage_empty, fixedPoints_eq_of_mulEquiv e.toMulEquiv he] at hD
  exact hD.isAcyclic

end Toral

end TopComb
