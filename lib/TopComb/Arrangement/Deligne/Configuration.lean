module

public import TopComb.Arrangement.Deligne.Asphericity
public import TopComb.Arrangement.Deligne.Examples
public import TopComb.ConfigurationBundle.EquivariantStiefel
public import TopComb.Covering.PrincipalCharts

/-!
# Configuration spaces of the plane are aspherical

The space of the configurations of `n` different points in the plane `ℂ` with labels is the
complement of the complexified braid arrangement. The braid arrangement is simplicial, so by
Deligne's theorem the configuration space is aspherical, and its fundamental group, the pure braid
group, is the vertex group of the groupoid of galleries of the braid arrangement. This is a theorem
of E. Fadell and L. Neuwirth, who proved it by the fibrations that forget a point.

## Main results

* `AffineArrangement.isAspherical_injective`: the space of the injective maps `W → ℂ` is path
  connected and its homotopy groups in the dimensions `n ≥ 2` vanish, for every finite set `W`;
* `AffineArrangement.isEilenbergMacLaneSpaceOne_injective`: it is a space of type `K(π, 1)`, where
  `π` is the vertex group of the groupoid of galleries of the braid arrangement;
* `AffineArrangement.isAspherical_orderedConfiguration`,
  `AffineArrangement.isAspherical_unorderedConfiguration`: the spaces of the ordered and of the
  unordered configurations of `n` points of `ℂ` are aspherical.

## References

* E. Fadell, L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open TauCeti
open scoped ContinuousMap

namespace TopComb.AffineArrangement

open Gallery

variable {W : Type*}

/-- The linear forms `x ↦ x a - x b` on `ℝ ^ W` for `a < b`, whose kernels are the hyperplanes of
the braid arrangement. -/
noncomputable abbrev braidForms (W : Type*) [LinearOrder W] :
    {p : W × W // p.1 < p.2} → (W → ℝ) →ₗ[ℝ] ℝ :=
  fun i => (pairForm ℝ (braidPairs W) i).linear

/-- A point of `ℂ ^ W` lies in the complement of the complexified braid arrangement if and only if
its coordinates are different. -/
theorem mem_arrangementComplement_braidForms [LinearOrder W] {z : W → ℂ} :
    z ∈ arrangementComplement (fun i => complexify (LinearMap.ker (braidForms W i))) ↔
      Function.Injective z := by
  have h : ∀ i : {p : W × W // p.1 < p.2},
      z ∉ complexify (LinearMap.ker (braidForms W i)) ↔ z i.1.1 ≠ z i.1.2 := fun i => by
    rw [mem_complexify, LinearMap.mem_ker, LinearMap.mem_ker, Ne, Complex.ext_iff]
    exact not_congr (and_congr sub_eq_zero sub_eq_zero)
  rw [mem_arrangementComplement]
  refine ⟨fun h1 a b hab => ?_, fun h1 i => (h i).2 (h1.ne i.2.ne)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact (h ⟨(a, b), h2⟩).1 (h1 _) hab
  · exact (h ⟨(b, a), h2⟩).1 (h1 _) hab.symm

variable [Finite W]

/-- **The configuration space of the plane is a `K(π, 1)`.** The space of the injective maps from a
finite ordered set `W` to `ℂ` is an Eilenberg–Mac Lane space of type `K(π, 1)`, where `π` is the
vertex group at a region `C` of the groupoid of galleries of the braid arrangement. -/
theorem isEilenbergMacLaneSpaceOne_injective [LinearOrder W] (C : Region (braidForms W))
    (z : {z : W → ℂ // Function.Injective z}) :
    IsEilenbergMacLaneSpaceOne (gpt C ⟶ gpt C) {z : W → ℂ // Function.Injective z} z := by
  have := Fintype.ofFinite W
  let e : {z : W → ℂ // Function.Injective z} ≃ₜ
      arrangementComplement (fun i => complexify (LinearMap.ker (braidForms W i))) :=
    Homeomorph.setCongr (s := {z | Function.Injective z})
      (Set.ext fun _ => mem_arrangementComplement_braidForms.symm)
  exact (isSimplicial_pairForm_braidPairs.isEilenbergMacLaneSpaceOne_complexify C
    (e z)).of_homotopyEquiv e.symm.toHomotopyEquiv z

/-- **The configuration space of the plane is aspherical** (E. Fadell and L. Neuwirth): for a finite
set `W` the space of the injective maps `W → ℂ` is path connected and its homotopy groups in the
dimensions `n ≥ 2` vanish. -/
theorem isAspherical_injective (z : {z : W → ℂ // Function.Injective z}) :
    IsAspherical {z : W → ℂ // Function.Injective z} z := by
  have := Fintype.ofFinite W
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  let e : {z : W → ℂ // Function.Injective z} ≃ₜ
      arrangementComplement (fun i => complexify (LinearMap.ker (braidForms W i))) :=
    Homeomorph.setCongr (s := {z | Function.Injective z})
      (Set.ext fun _ => mem_arrangementComplement_braidForms.symm)
  exact (isSimplicial_pairForm_braidPairs.isAspherical_complexify (e z)).of_homotopyEquiv
    e.symm.toHomotopyEquiv z

/-- **The space of the ordered configurations** of `n` points of the plane is aspherical. -/
theorem isAspherical_orderedConfiguration {n : ℕ} (z : InverseBundle.OrderedConfiguration ℂ n) :
    IsAspherical (InverseBundle.OrderedConfiguration ℂ n) z :=
  isAspherical_injective (W := Fin n) z

/-- **The space of the unordered configurations** of `n` points of the plane, whose fundamental
group is the braid group on `n` strands, is aspherical. -/
theorem isAspherical_unorderedConfiguration {n : ℕ} (z : InverseBundle.OrderedConfiguration ℂ n) :
    IsAspherical (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))
      (InverseBundle.OrderedConfiguration ℂ n))) (Quotient.mk _ z) := by
  have : T2Space (InverseBundle.OrderedConfiguration ℂ n) :=
    inferInstanceAs (T2Space {x : Fin n → ℂ // Function.Injective x})
  have h : _root_.IsFreeAction (Equiv.Perm (Fin n)) (InverseBundle.OrderedConfiguration ℂ n) :=
    fun σ x h => Equiv.ext fun i => by
      have h1 := InverseBundle.OrderedConfiguration.point_smul_apply σ x i
      rw [h] at h1
      exact x.point_injective h1
  have hq := h.isQuotientCoveringMap_of_finite
  exact hq.isCoveringMap.isAspherical hq.surjective rfl (isAspherical_orderedConfiguration z)

end TopComb.AffineArrangement
