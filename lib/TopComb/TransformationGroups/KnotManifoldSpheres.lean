module

public import TopComb.TransformationGroups.KnotManifoldPunctured
public import TopComb.Cech.ZeroConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cohomology spheres and complements of cells

The passage between the Čech cohomology spheres of `TopComb.Cech.IsModCohomologySphere` and
`TopComb.Cech.IsIntCohomologySphere` and the acyclic pairs of
`TopComb.TransformationGroups.KnotManifoldPairs`, used for Section V.11 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972).

* `Cech.HasSphereCohomology M Y n`: `Ȟⁱ(Y; M) = 0` for `i ≠ 0, n` and `Ȟⁿ(Y; M) ≅ M`; this holds for
  mod `p` and for integral cohomology `n`-spheres, `n ≥ 1`.
* `Cech.hasSphereCohomology_of_compl_cell`: it holds if `Y` has an open `n`-cell `U` such that
  `(Y - U, y)` is acyclic, in particular for the unit sphere
  (`Cech.hasSphereCohomology_unitSphere`).
* `Cech.isModCohomologySphere_of_hasSphereCohomology`,
  `Cech.isIntCohomologySphere_of_hasSphereCohomology`: the converse for spaces with
  `Ȟ⁰(Y, y) = 0`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology Metric Module

namespace TopComb.Cech

universe u v

variable {R : Type v} [CommRing R]

/-- **The cohomology of the `n`-sphere in positive degrees**: `Ȟⁱ(Y; M) = 0` for `i ≠ 0, n` and
`Ȟⁿ(Y; M) ≅ M`. -/
def HasSphereCohomology (M : ModuleCat.{max u v} R) (Y : Type u) [TopologicalSpace Y] (n : ℕ) :
    Prop :=
  (∀ i, i ≠ 0 → i ≠ n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) ∧
    Nonempty (cohomology PUnit.{1} Y ∅ M n ≃ₗ[R] M)

variable {M : ModuleCat.{max u v} R} {Y : Type u} [TopologicalSpace Y] {n : ℕ}

theorem hasSphereCohomology_of_compl_cell [CompactSpace Y] [T2Space Y] (hn : n ≠ 0) {U : Set Y}
    (hU : IsOpenCell n U) {y : Y} (hy : y ∉ U)
    (h : IsAcyclicPair M (Uᶜ : Set Y) (Subtype.val ⁻¹' {y})) : HasSphereCohomology M Y n :=
  ⟨fun _ hi₀ hi => subsingleton_cohomology_of_compl_cell hU hy h hi₀ hi,
    ⟨cohomologyEquivOfComplCell hU hy h hn⟩⟩

/-- The complement of a point of the unit sphere is an open cell. -/
theorem isOpenCell_compl_singleton_sphere (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : IsOpenCell n ({y}ᶜ : Set _) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨isOpen_compl_singleton, ⟨?_⟩⟩
  exact ((Homeomorph.setCongr (stereographic'_source y).symm).trans
    (stereographic' n y).toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic'_target y)).trans (Homeomorph.Set.univ _))

/-- **The unit sphere of `ℝⁿ⁺¹`** has the cohomology of the `n`-sphere for all coefficients. -/
theorem hasSphereCohomology_unitSphere {M : ModuleCat.{v} R} (hn : n ≠ 0) :
    HasSphereCohomology M (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n := by
  let y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine hasSphereCohomology_of_compl_cell hn (isOpenCell_compl_singleton_sphere n y) (y := y)
    (fun h => h rfl) fun i => subsingleton_cohomology_of_eq_univ ?_ .rel M i
  exact eq_univ_of_forall fun z => not_not.1 z.2

theorem hasSphereCohomology_of_homeomorph {Z : Type u} [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (h : HasSphereCohomology M Y n) : HasSphereCohomology M Z n := by
  refine ⟨fun i hi₀ hi => ?_, ⟨?_⟩⟩
  · have := h.1 i hi₀ hi
    exact (cohomologyIsoOfHomeomorph .rel M i e preimage_empty).toLinearEquiv.toEquiv.subsingleton
  · exact (cohomologyIsoOfHomeomorph .rel M n e preimage_empty).toLinearEquiv.trans h.2.some

section Mod

variable {p : ℕ} [Fact p.Prime]

theorem IsModCohomologySphere.preconnectedSpace (hn : n ≠ 0) (h : IsModCohomologySphere p Y n) :
    PreconnectedSpace Y := by
  by_contra hc
  have h2 := two_le_rankENat_cohomology_zero_of_not_preconnected p hc
  rw [h 0] at h2
  simp [Ne.symm hn] at h2

theorem IsModCohomologySphere.hasSphereCohomology (hn : n ≠ 0) (h : IsModCohomologySphere p Y n) :
    HasSphereCohomology (Smith.fieldCoeff.{0, u} (ZMod p)) Y n := by
  refine ⟨fun i hi₀ hi => ?_, ⟨?_⟩⟩
  · have h₁ := h i
    rw [ite_eq_right hi₀, ite_eq_right hi, add_zero] at h₁
    exact Smith.subsingleton_of_rankENat_eq_zero h₁
  · have h₁ := h n
    rw [ite_eq_right hn, ite_eq_left rfl, zero_add] at h₁
    have := finiteDimensional_of_rankENat_lt_top (by
      rw [h₁]
      exact ENat.natCast_lt_top 1)
    rw [rankENat_eq_finrank] at h₁
    exact LinearEquiv.ofFinrankEq _ _ ((Nat.cast_injective h₁).trans
      ((ULift.moduleEquiv (R := ZMod p) (M := ZMod p)).finrank_eq.trans (finrank_self _)).symm)

theorem isModCohomologySphere_of_hasSphereCohomology [T2Space Y] (hn : n ≠ 0) (y : Y)
    (h₀ : Subsingleton (cohomology PUnit.{1} Y {y} (Smith.fieldCoeff.{0, u} (ZMod p)) 0))
    (h : HasSphereCohomology (Smith.fieldCoeff.{0, u} (ZMod p)) Y n) :
    IsModCohomologySphere p Y n := fun i => by
  by_cases hi₀ : i = 0
  · subst hi₀
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hn), add_zero,
      rankENat_congr (LinearEquiv.ofBijective _
        (bijective_cohomologyRestriction_singleton_zero _ y h₀))]
    exact rankENat_cohomology_singleton_zero p y
  by_cases hi : i = n
  · subst hi
    rw [ite_eq_right hi₀, ite_eq_left rfl, zero_add, rankENat_congr h.2.some]
    change rankENat (ZMod p) (ULift.{u} (ZMod p)) = _
    rw [rankENat_eq_finrank, (ULift.moduleEquiv (R := ZMod p) (M := ZMod p)).finrank_eq,
      finrank_self]
  · have := h.1 i hi₀ hi
    rw [ite_eq_right hi₀, ite_eq_right hi, add_zero]
    exact rankENat_eq_zero

end Mod

section Integral

theorem IsIntCohomologySphere.hasSphereCohomology (hn : n ≠ 0) (h : IsIntCohomologySphere Y n) :
    HasSphereCohomology intCoeff.{u} Y n := by
  refine ⟨fun i hi₀ hi => h.subsingleton hi₀ hi, ⟨?_⟩⟩
  exact ((h n).some.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp [hn])))).trans
    ((LinearEquiv.funUnique (Fin 1) ℤ ℤ).trans ULift.moduleEquiv.symm)

/-- A space with the cohomology of the `n`-sphere in positive degrees and `Ȟ⁰(Y, y) = 0` is an
integral cohomology sphere; `Ȟ⁰` is compared with that of another cohomology sphere. -/
theorem isIntCohomologySphere_of_hasSphereCohomology [T2Space Y] (hn : n ≠ 0) (y : Y)
    (h₀ : Subsingleton (cohomology PUnit.{1} Y {y} intCoeff.{u} 0))
    (h : HasSphereCohomology intCoeff.{u} Y n) {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [Nonempty Z] {k : ℕ} (hk : k ≠ 0) (hZ : IsIntCohomologySphere Z k) :
    IsIntCohomologySphere Y n := fun i => by
  by_cases hi₀ : i = 0
  · subst hi₀
    have := hZ.preconnectedSpace hk
    let z : Z := Classical.arbitrary Z
    exact ⟨((cohomologyZeroEquiv _ y z h₀ (subsingleton_cohomology_zero_of_preconnected
      (singleton_nonempty z) _)).trans (hZ.zeroEquiv hk)).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp [Ne.symm hn])))⟩
  by_cases hi : i = n
  · subst hi
    exact ⟨((h.2.some.trans ULift.moduleEquiv).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (by simp [hi₀])))⟩
  · have := h.1 i hi₀ hi
    have : Subsingleton (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ) := by
      rw [ite_eq_right hi₀, ite_eq_right hi, add_zero]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Integral

end TopComb.Cech
