module

public import TopComb.Cech.EuclideanSpheres
public import TopComb.Cech.FixedSetCorollaries
public import TopComb.Cech.RationalSpheres
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Spheres are Čech cohomology spheres

The absolute Čech cohomology of the sphere `V⁺` (`OnePoint V`, `V` a finite-dimensional real
inner product space of dimension `n ≥ 1`) and of the unit sphere `Sⁿ` of a real inner product
space of dimension `n + 1`.

* **Cohomology relative to a point** (`Cech.bijective_restrictMap_singleton`): for a point `x₀`
  of a Hausdorff space `X`, the map `Ȟⁱ(X, x₀; M) → Ȟⁱ(X; M)` is bijective for `i ≥ 1`: the
  point is a retract of `X` (`Cech.surjective_cohomologyRestriction_singleton`), and `Ȟⁱ(pt) = 0`
  for `i ≥ 1`. In degree `0`, `Ȟ⁰(X; M) → Ȟ⁰(x₀; M)` is bijective when `Ȟ⁰(X, x₀; M) = 0`
  (`Cech.bijective_cohomologyRestriction_singleton_zero`).
* **Spheres** (`Cech.isModCohomologySphere_onePoint`, `Cech.isModCohomologySphere_sphere`): `V⁺`
  and the unit sphere `Sⁿ ⊆ E`, `dim E = n + 1`, `n ≥ 1`, are mod `p` Čech cohomology
  `n`-spheres, by `Ȟⁱ(V⁺, ∞; M) ≅ M` for `i = n` and `0` otherwise
  (`Cech.onePointSphereEquiv`) and the stereographic projection
  (`onePointHyperplaneHomeoUnitSphere`).
-/

noncomputable section

open Set CategoryTheory Limits Module OnePoint

namespace TopComb.Cech

universe u v

section Point

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (x₀ : X)

/-- **A point is a retract**: the restriction `Ȟⁿ(X; M) → Ȟⁿ(x₀; M)` is onto, since the
constant map `X → {x₀}` is a right inverse of the inclusion. -/
theorem surjective_cohomologyRestriction_singleton (n : ℕ) :
    Function.Surjective (cohomologyRestriction ({x₀} : Set X) M n).hom := by
  intro y
  let c : X → ({x₀} : Set X) := fun _ => ⟨x₀, rfl⟩
  have e := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) (A := ∅) (B := ∅)
    (C := ∅) (continuous_subtype_val (p := (· ∈ ({x₀} : Set X)))) (fun _ _ => rfl)
    (continuous_const : Continuous c) (fun _ _ => rfl)
    (continuous_const.comp continuous_subtype_val) (fun _ _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _)
  have hid : c ∘ Subtype.val = id := funext fun z => Subtype.ext z.2.symm
  rw [cohomologyMap_eq_id .rel M n _ _ hid] at e
  refine ⟨(cohomologyMap (G := PUnit.{1}) .rel M n (continuous_const : Continuous c)
    (fun _ _ => rfl) (empty_subset _)).hom y, ?_⟩
  exact (congrArg (fun φ => φ.hom y) e).symm

/-- **The cohomology of a one-point subspace vanishes in positive degrees.** -/
theorem subsingleton_cohomology_singleton (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥({x₀} : Set X) ∅ M (n + 1)) := by
  have : Unique ↥({x₀} : Set X) := Set.uniqueSingleton x₀
  have h := bijective_pointCohomologyMap (Y := ↥({x₀} : Set X)) M (n + 1)
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point.{u, v} M n)
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := h.2 a
    obtain ⟨b, rfl⟩ := h.2 b
    rw [Subsingleton.elim a b]⟩

variable [T2Space X]

/-- **The connecting map of the pair `(X, x₀)` vanishes**: `δ : Ȟⁿ(x₀; M) → Ȟⁿ⁺¹(X, x₀; M)` is
zero, since the restriction `Ȟⁿ(X) → Ȟⁿ(x₀)` is onto. -/
theorem closedConnecting_singleton_eq_zero (n : ℕ) :
    closedConnecting ({x₀} : Set X) M n isClosed_singleton = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨z, rfl⟩ := surjective_cohomologyRestriction_singleton M x₀ n y
  exact (exact_closedPair₂ ({x₀} : Set X) M n isClosed_singleton _).mpr ⟨z, rfl⟩

/-- **Cohomology relative to a point in positive degrees**: `Ȟⁱ(X, x₀; M) → Ȟⁱ(X; M)` is
bijective for `i ≥ 1`, `X` Hausdorff. -/
theorem bijective_restrictMap_singleton (n : ℕ) :
    Function.Bijective
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset ({x₀} : Set X)) M (n + 1)).hom := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_closedPair₃ ({x₀} : Set X) M n isClosed_singleton y).mp hy
    rw [closedConnecting_singleton_eq_zero]
    rfl
  · have := subsingleton_cohomology_singleton M x₀ n
    exact (exact_closedPair₁ ({x₀} : Set X) M (n + 1) isClosed_singleton z).mp
      (Subsingleton.elim _ _)

/-- **Degree `0` relative to a point**: if `Ȟ⁰(X, x₀; M) = 0`, the restriction
`Ȟ⁰(X; M) → Ȟ⁰(x₀; M)` is bijective. -/
theorem bijective_cohomologyRestriction_singleton_zero
    (h : Subsingleton (cohomology PUnit.{1} X {x₀} M 0)) :
    Function.Bijective (cohomologyRestriction ({x₀} : Set X) M 0).hom := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_,
    surjective_cohomologyRestriction_singleton M x₀ 0⟩
  obtain ⟨w, rfl⟩ := (exact_closedPair₁ ({x₀} : Set X) M 0 isClosed_singleton y).mp hy
  rw [Subsingleton.elim w 0, map_zero]

end Point

section Rank

variable {X : Type u} [TopologicalSpace X] (p : ℕ) [Fact p.Prime] (x₀ : X)

/-- **`Ȟ⁰(x₀; 𝔽_p)` has rank `1`.** -/
theorem rankENat_cohomology_singleton_zero :
    rankENat (ZMod p) (cohomology PUnit.{1} ↥({x₀} : Set X) ∅
      (Smith.fieldCoeff.{0, u} (ZMod p)) 0) = 1 := by
  have : Unique ↥({x₀} : Set X) := Set.uniqueSingleton x₀
  have h := bijective_pointCohomologyMap (Y := ↥({x₀} : Set X))
    (Smith.fieldCoeff.{0, u} (ZMod p)) 0
  rw [← rankENat_congr (LinearEquiv.ofBijective _ h)]
  exact le_antisymm (rankENat_cohomology_point_le.{u} p)
    (one_le_rankENat_cohomology_point_field.{u} (ZMod p))

end Rank

section Spheres

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (p : ℕ) [Fact p.Prime]

/-- **The sphere `V⁺` is a mod `p` Čech cohomology `n`-sphere** for `dim V = n ≥ 1`. -/
theorem isModCohomologySphere_onePoint {n : ℕ} (h : finrank ℝ V = n) (hn : n ≠ 0) :
    IsModCohomologySphere p (OnePoint V) n := by
  intro i
  rcases i with _ | i
  · have hs : Subsingleton (cohomology PUnit.{1} (OnePoint V) {∞}
        (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
      subsingleton_cohomology_onePoint _ h (Ne.symm hn)
    rw [rankENat_congr (LinearEquiv.ofBijective _
      (bijective_cohomologyRestriction_singleton_zero _ (∞ : OnePoint V) hs)),
      rankENat_cohomology_singleton_zero]
    simp [Ne.symm hn]
  · rw [← rankENat_congr (LinearEquiv.ofBijective _
      (bijective_restrictMap_singleton (Smith.fieldCoeff.{0, u} (ZMod p)) (∞ : OnePoint V) i))]
    by_cases hi : i + 1 = n
    · rw [← hi, rankENat_congr (onePointSphereEquiv _ (h.trans hi.symm))]
      simp [rankENat]
    · have := subsingleton_cohomology_onePoint (Smith.fieldCoeff.{0, u} (ZMod p)) h hi
      rw [rankENat_eq_zero]
      simp [hi]

/-- **The unit sphere `Sⁿ` of a real inner product space of dimension `n + 1` is a mod `p` Čech
cohomology `n`-sphere**, `n ≥ 1`. -/
theorem isModCohomologySphere_sphere {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) (hn : n ≠ 0) :
    IsModCohomologySphere p (Metric.sphere (0 : E) 1) n := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  exact (isModCohomologySphere_onePoint p (Submodule.finrank_orthogonal_span_singleton hv0)
    hn).of_homeomorph (onePointHyperplaneHomeoUnitSphere hv)

end Spheres

end TopComb.Cech
