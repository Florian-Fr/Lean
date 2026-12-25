module

public import TopComb.FramedManifolds.LoopFibre
public import TopComb.Homotopy.RationalHurewicz
public import TopComb.EquivariantHomotopy.StableStem.SelfDegree
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Homotopy groups of odd spheres

For even `n` the groups `π_j(Sⁿ⁺³)`, `j > n + 3`, are torsion groups
(`TopComb.FramedManifolds.isAddTorsion_homotopyGroup_sph`). This is a theorem of J.-P. Serre. The
file proves it by induction together with the statement that an Eilenberg–Mac Lane space `K(ℤ, m)`,
`m` odd, has the rational cohomology of `Sᵐ`
(`TopComb.FramedManifolds.eilenbergMacLaneIsSphere_odd`).

In terms of framed manifolds (`TopComb.FramedManifolds.exists_pow_eq_one_homotopyGroup_onePoint`):
for `N > r ≥ 3`, `r` odd, some positive power of each element of `π_N(ℝʳ ∪ {∞})` is trivial.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti AlgebraicTopology Module Metric unitInterval
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

/-- An Eilenberg–Mac Lane space `K(ℤ, 1)` has the cohomology of the circle. -/
theorem eilenbergMacLaneIsSphere_one (k : Type) [Field k] : EilenbergMacLaneIsSphere k 1 := by
  intro Q q hQ
  have h₁ := isEilenbergMacLaneSpace_one_iff.1 hQ
  have h₂ := AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0
  let c : Sph 1 ≃ₜ AddCircle (1 : ℝ) :=
    EuclideanSpace.sphereHomeomorphCircle.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  have h₃ (i : ℕ) : Nonempty (AbsH k Q i ≃ₗ[k] AbsH k (Sph 1) i) := by
    obtain ⟨a⟩ := h₁.nonempty_singularHomologyIsoGroupHomology k i
    obtain ⟨b⟩ := h₂.nonempty_singularHomologyIsoGroupHomology k i
    exact ⟨((TopCat.of Q).singularCohomologyDualEquiv (k := k) i).trans
      ((a ≪≫ b.symm).toLinearEquiv.symm.dualMap.trans
        (((TopCat.of (AddCircle (1 : ℝ))).singularCohomologyDualEquiv (k := k) i).symm.trans
          (LinearEquiv.ofBijective _ (bijective_absPull_homeomorph c i))))⟩
  have h := hasSphereCohomology_sph (k := k) 1 one_pos
  refine ⟨(h₃ 1).some.finrank_eq.trans h.finrank_eq, fun i h₀ hi => ?_⟩
  have := h.subsingleton i h₀ hi
  exact (h₃ i).some.toEquiv.subsingleton

/-- **Eilenberg–Mac Lane spaces of odd degree** have the cohomology of a sphere with coefficients in
a field of characteristic zero. -/
theorem eilenbergMacLaneIsSphere_odd (k : Type) [Field k] [CharZero k] (l : ℕ) :
    EilenbergMacLaneIsSphere k (2 * l + 1) := by
  induction l with
  | zero => exact eilenbergMacLaneIsSphere_one k
  | succ l ih => exact ih.add_two (even_two_mul l)

/-- **The homotopy groups of odd spheres** are torsion groups above the dimension of the sphere. -/
theorem isAddTorsion_homotopyGroup_sph {n : ℕ} (hn : Even n) (s₀ : Sph (n + 3)) {j : ℕ}
    (hj : n + 3 < j + 1) :
    IsAddTorsion (Additive (HomotopyGroup (Fin (j + 1)) (Sph (n + 3)) s₀)) := by
  have hk : EilenbergMacLaneIsSphere ℚ (n + 1) := by
    obtain ⟨l, rfl⟩ := hn.two_dvd
    exact eilenbergMacLaneIsSphere_odd ℚ l
  let w := nConnectedCoverBasepoint (n + 3) (TopCat.of (Sph (n + 3))) s₀
  have h₁ : SimplyConnectedSpace (CoverSph s₀) := by
    have h : Subsingleton (HomotopyGroup (Fin 1) (CoverSph s₀) w) :=
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 3)
        (TopCat.of (Sph (n + 3))) s₀ w (by omega)
    have := HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton_congr.1 h
    exact simplyConnectedSpace_of_subsingleton_fundamentalGroup w
  have h₂ : ∀ i, i + 1 ≤ j + 1 →
      Subsingleton (((singularChains ℚ).obj (TopCat.of (CoverSph s₀))).homology (i + 1)) :=
    fun i _ => by
      have := subsingleton_absH_cover (k := ℚ) s₀ hn hk (i + 1) i.succ_ne_zero
      have := ((CoverSph s₀).singularCohomologyDualEquiv (k := ℚ) (i + 1)).symm.toEquiv.subsingleton
      exact (Module.subsingleton_dual_iff (V := HomH ℚ (CoverSph s₀) (i + 1)) ℚ).1 this
  have h₃ := isAddTorsion_homotopyGroup_of_subsingleton_rat_homology h₂ w j le_rfl
  let e := (nConnectedCoverHomotopyGroupMulEquiv (n + 3) (TopCat.of (Sph (n + 3))) s₀ (j + 1)
    hj).toAdditive
  exact IsAddTorsion.of_surjective (f := e.toAddMonoidHom) e.surjective h₃

/-- **Finiteness of the order**: let `r ≥ 3` be odd and `r < N`. Some positive power of each element
of `π_N(ℝʳ ∪ {∞})` is trivial. -/
theorem exists_pow_eq_one_homotopyGroup_onePoint {r N : ℕ} (hr : Odd r) (hr' : 3 ≤ r) (hN : r < N)
    [Nonempty (Fin N)]
    (a : HomotopyGroup (Fin N) (OnePoint (EuclideanSpace ℝ (Fin r))) OnePoint.infty) :
    ∃ m : ℕ, a ^ (m + 1) = 1 := by
  obtain ⟨l, rfl⟩ := hr
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  let h : OnePoint (EuclideanSpace ℝ (Fin (2 * (n + 1) + 1))) ≃ₜ Sph (2 * n + 3) :=
    onePointSphereHomeomorph (m := 2 * n + 1) finrank_euclideanSpace_fin
  let e := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (j + 1)) h (x := OnePoint.infty) rfl
  obtain ⟨m, hm, hm'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
    (isAddTorsion_homotopyGroup_sph (even_two_mul n) (h OnePoint.infty) (j := j) (by omega)
      (Additive.ofMul (e a)))
  refine ⟨m - 1, e.injective ?_⟩
  rw [Nat.sub_add_cancel hm, map_pow, map_one]
  exact congrArg Additive.toMul hm'

end TopComb.FramedManifolds
