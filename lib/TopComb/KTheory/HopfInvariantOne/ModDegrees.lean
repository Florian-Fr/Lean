module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Degrees and cohomology with coefficients

* `TopComb.cohomologyMap_eq_selfMapDegree_smul`: a self-map `f` of a space homeomorphic to a sphere
  of positive dimension `n` acts on `Hⁿ(-; K)`, `K` a commutative ring, as the multiplication by the
  degree of `f`.
* `TopComb.cohomologyMap_eq_smul_of_semiconj`: transport along homeomorphisms.
* `TopComb.cohomologyMap_eq_onePointDegree_smul`: the statement for the sphere `S^V`, `V` a complex
  vector space, and the degree `d(f)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Module
open scoped OnePoint

namespace TopComb

variable {K : Type} [CommRing K]

/-- **Degrees and cohomology with coefficients** for the standard sphere. -/
theorem cohomologyMap_sphere_eq_selfMapDegree_smul (n : ℕ)
    (f : C(TopCat.sphere.{0} (n + 1), TopCat.sphere.{0} (n + 1)))
    (u : CohomologyGroup K (TopCat.sphere.{0} (n + 1)) (n + 1)) :
    cohomologyMap (TopCat.ofHom f) (n + 1) u = selfMapDegree (n + 1) f • u := by
  obtain ⟨d, hd⟩ := ConeCohomology.exists_sphere_degree n (TopCat.ofHom f)
  have h1 : selfMapDegree (n + 1) f = d := by
    let o : CohomologyOrientation (TopCat.sphere.{0} (n + 1)) (n + 1) :=
      singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) n
    rw [selfMapDegree_eq o, mapDegree]
    have h2 : integralPullback f (n + 1) o.generator = d • o.generator :=
      ConeCohomology.singularCohomologyMap_eq_zsmul _ n d (hd (ModuleCat.of ℤ ℤ)) _
    rw [h2, map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply, smul_eq_mul,
      mul_one]
  rw [h1]
  refine ConeCohomology.singularCohomologyMap_eq_zsmul (l₁ := Linear.preadditiveIntLinear) _ n d
    (fun u ↦ ?_) u
  let e := singularCohomologyIntegralIso K (ModuleCat.of K K) (TopCat.sphere.{0} (n + 1)) (n + 1)
  apply e.toLinearEquiv.injective
  refine Eq.trans ?_ (map_zsmul e.toLinearEquiv d u).symm
  refine (ConcreteCategory.congr_hom
    (singularCohomologyIntegralIso_hom_naturality K (ModuleCat.of K K) _ (TopCat.ofHom f)
      (n + 1)) u).trans ?_
  exact ConeCohomology.singularCohomologyMap_eq_zsmul (k₁ := ℤ) _ n d (hd _) _

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

/-- If a self-map of a space acts on the cohomology as the multiplication by an integer, the same
holds for the corresponding map of a homeomorphic space. -/
theorem cohomologyMap_eq_smul_of_semiconj {n : ℕ} {d : ℤ} (h : U ≃ₜ V) {f : C(U, U)} {g : C(V, V)}
    (hfg : ∀ x, h (f x) = g (h x))
    (hd : ∀ v : CohomologyGroup K (TopCat.of V) n, cohomologyMap (TopCat.ofHom g) n v = d • v)
    (u : CohomologyGroup K (TopCat.of U) n) : cohomologyMap (TopCat.ofHom f) n u = d • u := by
  let a : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom h
  let b : TopCat.of V ⟶ TopCat.of U := TopCat.ofHom h.symm
  have hab : a ≫ b = 𝟙 _ := TopCat.hom_ext (ContinuousMap.ext h.symm_apply_apply)
  have h2 : TopCat.ofHom f ≫ a = a ≫ TopCat.ofHom g := TopCat.hom_ext (ContinuousMap.ext hfg)
  obtain ⟨v, rfl⟩ : ∃ v, cohomologyMap (K := K) a n v = u := by
    refine ⟨cohomologyMap b n u, ?_⟩
    have h3 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) a b n) u
    rw [hab, TopCat.singularCohomologyMap_id] at h3
    exact h3.symm
  have h4 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom f) a n) v
  rw [h2, TopCat.singularCohomologyMap_comp] at h4
  refine h4.symm.trans ((congrArg (cohomologyMap a n) (hd v)).trans ?_)
  exact map_zsmul (cohomologyMap (K := K) a n) d v

/-- **Degrees and cohomology with coefficients**: a self-map `f` of a space `U` which is
homeomorphic to the sphere of dimension `n + 1` acts on `Hⁿ⁺¹(U; K)` as the multiplication by the
degree. -/
theorem cohomologyMap_eq_selfMapDegree_smul {n : ℕ} (h : U ≃ₜ TopCat.sphere.{0} (n + 1))
    (f : C(U, U)) (u : CohomologyGroup K (TopCat.of U) (n + 1)) :
    cohomologyMap (TopCat.ofHom f) (n + 1) u = selfMapDegree (n + 1) f • u := by
  let g : C(TopCat.sphere.{0} (n + 1), TopCat.sphere.{0} (n + 1)) :=
    (h : C(_, _)).comp (f.comp (h.symm : C(_, _)))
  have h1 (x : U) : h (f x) = g (h x) := congrArg (fun y ↦ h (f y)) (h.symm_apply_apply x).symm
  rw [selfMapDegree_eq_of_semiconj h h1]
  exact cohomologyMap_eq_smul_of_semiconj h h1 (cohomologyMap_sphere_eq_selfMapDegree_smul n g) u

/-- A self-map `f` of the sphere `S^V`, `V ≠ 0` a complex vector space, acts on the top cohomology
`Hⁿ(S^V; K)`, `n = dim_ℝ V`, as the multiplication by the degree `d(f)`. -/
theorem cohomologyMap_eq_onePointDegree_smul {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (hn : finrank ℝ V = n)
    [Nontrivial V] (f : C(OnePoint V, OnePoint V))
    (u : CohomologyGroup K (TopCat.of (OnePoint V)) n) :
    cohomologyMap (TopCat.ofHom f) n u = onePointDegree f • u := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have h : 0 < finrank ℝ V := finrank_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hn ▸ h).ne'
  rw [onePointDegree_eq_selfMapDegree, hn]
  exact cohomologyMap_eq_selfMapDegree_smul ((onePointEquivSphereOfFinrankEq
    (ι := Fin (m + 1 + 1)) (by rw [hn, Fintype.card_fin])).trans Homeomorph.ulift.symm) f u

end TopComb
