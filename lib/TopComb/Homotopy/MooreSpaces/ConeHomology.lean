module

public import TopComb.Homotopy.MooreSpaces.ConeCover
public import TopComb.Homotopy.MooreSpaces.CoverHomology
public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
import TopComb.Homotopy.FiniteGeneration.ProductPair
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Homology and cohomology of the mapping cone of a self-map of a sphere

Let `f` be a self-map of the sphere `S^q`, `q ≥ 1`, of degree `d ≠ 0`, and let `cone f` be its
mapping cone `S^q ∪_f e^{q+1}`.

* `TopComb.MooreSpace.finite_homology_cone`: the integral homology groups of `cone f` are
  finitely generated.
* `TopComb.MooreSpace.zsmul_homology_cone_eq_zero`: the positive ones are annihilated by `d`.
* `TopComb.MooreSpace.simplyConnectedSpace_cone`: `cone f` is simply connected if `q ≥ 2`.
* `TopComb.MooreSpace.subsingleton_cohomology_cone`: `H^i(cone f; K) = 0` for `i > q + 1`.
* `TopComb.MooreSpace.exists_cohomology_cone_base_eq`: if `d` is zero in `K`, every class of
  `H^q(S^q; K)` is the restriction of a class of `H^q(cone f; K)` to the sphere `S^q ⊆ cone f`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits TauCeti AlgebraicTopology Metric Module
open scoped unitInterval

namespace TopComb.MooreSpace

/-- A homotopy equivalence induces bijections on cohomology. -/
theorem bijective_cohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (K : Type) [CommRing K] (n : ℕ) :
    Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom e.toFun) n) := by
  have h1 {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {g : C(U, V)} {h : C(V, U)}
      (H : (h.comp g).Homotopic (.id U)) (u : CohomologyGroup K (TopCat.of U) n) :
      cohomologyMap (TopCat.ofHom g) n (cohomologyMap (TopCat.ofHom h) n u) = u := by
    obtain ⟨F⟩ := H
    have F' : TopCat.Homotopy (TopCat.ofHom (h.comp g)) (TopCat.ofHom (.id U)) := F
    refine (ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (TopCat.ofHom g) (TopCat.ofHom h) n) u).symm.trans ?_
    refine (ConcreteCategory.congr_hom (F'.congr_singularCohomologyMap (ModuleCat.of K K) K
      (ModuleCat.of K K) (n := n)) u).trans ?_
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) u
  exact ⟨Function.LeftInverse.injective (h1 e.right_inv),
    Function.RightInverse.surjective (h1 e.left_inv)⟩

/-! ### The sphere -/

section Sphere

variable {m : ℕ}

/-- The unit sphere of `ℝ^{m+1}` is homeomorphic to its copy in the category of spaces. -/
def sphereHomeomorph (m : ℕ) :
    TopCat.sphere.{0} m ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := Homeomorph.ulift

theorem finite_homology_sphere (i : ℕ) : Module.Finite ℤ (((singularChains ℤ).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).homology i) :=
  @Module.Finite.of_surjective _ _ _ _ _ _ _ _ _ _ _
    (ModuleCat.finite_singularHomology_sphere (k := ℤ) (ModuleCat.of ℤ ℤ) m i) _
    ((sphereHomeomorph m).toHomotopyEquiv.bijective_singularHomologyMap ℤ i).2

theorem free_homology_sphere (i : ℕ) : Module.Free ℤ (((singularChains ℤ).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).homology i) :=
  @Module.Free.of_equiv' _ _ _ _ _ _ _ _
    (ModuleCat.free_singularHomology_sphere (k := ℤ) (ModuleCat.of ℤ ℤ) m i)
    (LinearEquiv.ofBijective _
      ((sphereHomeomorph m).toHomotopyEquiv.bijective_singularHomologyMap ℤ i))

theorem subsingleton_homology_sphere {i : ℕ} (hi : i + 1 ≠ m) :
    Subsingleton (((singularChains ℤ).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))).homology (i + 1)) :=
  @Function.Surjective.subsingleton _ _ _
    (ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_topCatSphere_of_ne
    (ModuleCat.of ℤ ℤ) hi))
    ((sphereHomeomorph m).toHomotopyEquiv.bijective_singularHomologyMap ℤ (i + 1)).2

variable (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
  sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))

/-- A self-map of the sphere `S^{m+1}` of degree `d` acts on the homology groups of positive
degree as multiplication by `d`. -/
theorem homologyMap_sphere_eq_zsmul (i : ℕ) (x : ((singularChains ℤ).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))).homology (i + 1)) :
    f.singularHomologyMap ℤ (i + 1) x = f.sphereDegree • x := by
  by_cases hi : i + 1 = m + 1
  · obtain rfl : i = m := by omega
    rw [f.singularHomologyMap_eq_sphereDegree_smul (by simp)]
    rfl
  · exact (subsingleton_homology_sphere hi).elim _ _

/-- A self-map of the sphere `S^{m+1}` of degree `d ≠ 0` is injective on homology. -/
theorem injective_homologyMap_sphere (hf : f.sphereDegree ≠ 0) (i : ℕ) :
    Function.Injective (f.singularHomologyMap ℤ i) := by
  rcases i with _ | i
  · have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by
          rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast (by omega : 1 < m + 2)) 0 zero_le_one)
    let X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    have h (x) : (X.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom (f.singularHomologyMap ℤ 0 x) =
        (X.singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom x := ConcreteCategory.congr_hom
      (singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ) (TopCat.ofHom f)) x
    exact fun x y hxy ↦
      (ConcreteCategory.bijective_of_isIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ))).1
        ((h x).symm.trans ((congrArg _ hxy).trans (h y)))
  · have := free_homology_sphere (m := m + 1) (i + 1)
    intro x y h
    rw [homologyMap_sphere_eq_zsmul, homologyMap_sphere_eq_zsmul] at h
    exact smul_right_injective _ hf ((int_smul_eq_zsmul _ _ x).trans
      (h.trans (int_smul_eq_zsmul _ _ y).symm))

/-- The cohomology of the sphere `S^m` vanishes in positive degrees different from `m`. -/
theorem subsingleton_cohomology_sphere (K : Type) [CommRing K] {i : ℕ} (hi : i + 1 ≠ m) :
    Subsingleton (CohomologyGroup K
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (i + 1)) :=
  @Function.Surjective.subsingleton _ _ _
    (ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_topCatSphere_of_ne K (ModuleCat.of K K) m i hi))
    (bijective_cohomologyMap (sphereHomeomorph m).symm.toHomotopyEquiv K (i + 1)).2

attribute [local instance 2000] ModuleCat.instLinear in
/-- A self-map of the sphere `S^{m+1}` of degree `d` acts on `H^{m+1}(S^{m+1}; M)` as
multiplication by `d`, for every abelian group `M`. -/
theorem singularCohomologyMap_sphere_eq_zsmul (M : ModuleCat.{0} ℤ)
    (v : (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ M (m + 1)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M) (TopCat.ofHom f)
      (m + 1) v = f.sphereDegree • v := by
  let S := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
  have hP (j : ℕ) (_ : j < m + 1) : Projective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).obj S) :=
    have : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj S) := free_homology_sphere j
    ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  have hb := S.singularKronecker_bijective_of_projective_homology_lt (R := ModuleCat.of ℤ ℤ) M
    (m + 1) hP
  refine hb.1 ?_
  refine (TopCat.singularKronecker_naturality (R := ModuleCat.of ℤ ℤ) (M := M) (TopCat.ofHom f) ℤ
    (m + 1) v).trans ?_
  have h2 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)) = f.sphereDegree • 𝟙 _ :=
    ModuleCat.hom_ext (f.singularHomologyMap_eq_sphereDegree_smul (by simp))
  rw [h2, map_zsmul, Preadditive.zsmul_comp, Category.id_comp]

/-- A self-map of the sphere `S^{m+1}` of degree `d` acts on `H^{m+1}(S^{m+1}; K)` as
multiplication by `d`. -/
theorem cohomologyMap_sphere_eq_zsmul (K : Type) [CommRing K]
    (u : CohomologyGroup K (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) (m + 1)) :
    cohomologyMap (TopCat.ofHom f) (m + 1) u = f.sphereDegree • u := by
  let S := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
  let R := ModuleCat.of K K
  let e := singularCohomologyIntegralIso K R S (m + 1)
  refine ConeCohomology.singularCohomologyMap_eq_zsmul (l₁ := Linear.preadditiveIntLinear)
    (TopCat.ofHom f) m f.sphereDegree (fun u ↦ ?_) u
  apply e.toLinearEquiv.injective
  refine Eq.trans ?_ (map_zsmul e.toLinearEquiv _ u).symm
  refine (ConcreteCategory.congr_hom
    (singularCohomologyIntegralIso_hom_naturality K R _ (TopCat.ofHom f) (m + 1)) u).trans ?_
  exact ConeCohomology.singularCohomologyMap_eq_zsmul (k₁ := ℤ) (TopCat.ofHom f) m _
    (singularCohomologyMap_sphere_eq_zsmul f (ModuleCat.of ℤ R)) _

end Sphere

/-! ### The mapping cone -/

section Cone

variable {m : ℕ} (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
  sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))

theorem nonempty_sphere (n : ℕ) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- The homology of the cell vanishes in positive degrees. -/
theorem subsingleton_homology_inner (i : ℕ) :
    Subsingleton (((singularChains ℤ).obj (TopCat.of (inner f))).homology (i + 1)) := by
  have := nonempty_sphere (m + 1)
  have := contractibleSpace_inner f
  exact ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) (TopCat.of (inner f))
      i.succ_ne_zero)

/-- The inclusion of the intersection in the outer part corresponds to `f` on homology. -/
theorem homologyMap_outerMap_inclusion (i : ℕ) (x) :
    (outerMap f).singularHomologyMap ℤ i ((ContinuousMap.inclusion inter_subset_left :
      C((outer f ∩ inner f : Set (cone f)), outer f)).singularHomologyMap ℤ i x) =
      f.singularHomologyMap ℤ i ((overlapMap f).singularHomologyMap ℤ i x) := by
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp]
  exact congrArg (fun g : C(_, _) ↦ g.singularHomologyMap ℤ i x)
    (ContinuousMap.ext (outerMap_inclusion f))

/-- The outer part of the cone carries all its homology in positive degrees, if the degree of `f`
is not zero. -/
theorem surjective_homologyMap_outer (hf : f.sphereDegree ≠ 0) (i : ℕ) :
    Function.Surjective ((ContinuousMap.subtypeVal (outer f)).singularHomologyMap ℤ (i + 1)) := by
  refine surjective_homologyMap_of_cover ℤ (isOpen_outer f) (isOpen_inner f)
    (outer_union_inner f) i (Function.Injective.of_comp
      (f := (outerMap f).singularHomologyMap ℤ i) ?_) (subsingleton_homology_inner f i)
  have h := (injective_homologyMap_sphere f hf i).comp
    ((overlapEquiv f).bijective_singularHomologyMap ℤ i).1
  exact fun x y hxy ↦ h ((homologyMap_outerMap_inclusion f i x).symm.trans
    (hxy.trans (homologyMap_outerMap_inclusion f i y)))

/-- **The homology of the mapping cone is annihilated by the degree** in positive degrees, if the
degree is not zero. -/
theorem zsmul_homology_cone_eq_zero (hf : f.sphereDegree ≠ 0) (i : ℕ)
    (x : ((singularChains ℤ).obj (TopCat.of (cone f))).homology (i + 1)) :
    f.sphereDegree • x = 0 := by
  obtain ⟨a, rfl⟩ := surjective_homologyMap_outer f hf i x
  obtain ⟨b, hb⟩ := ((overlapEquiv f).bijective_singularHomologyMap ℤ (i + 1)).2
    ((outerMap f).singularHomologyMap ℤ (i + 1) a)
  have h1 : (ContinuousMap.inclusion inter_subset_left :
      C((outer f ∩ inner f : Set (cone f)), outer f)).singularHomologyMap ℤ (i + 1) b =
        f.sphereDegree • a := by
    refine ((outerEquiv f).bijective_singularHomologyMap ℤ (i + 1)).1 ?_
    refine (homologyMap_outerMap_inclusion f (i + 1) b).trans ?_
    refine ((congrArg _ hb).trans (homologyMap_sphere_eq_zsmul f i _)).trans ?_
    exact (map_zsmul ((outerMap f).singularHomologyMap ℤ (i + 1)) _ a).symm
  refine ((map_zsmul ((ContinuousMap.subtypeVal (outer f)).singularHomologyMap ℤ (i + 1)) _
    a).symm.trans (congrArg _ h1.symm)).trans ?_
  have h2 : (ContinuousMap.subtypeVal (outer f)).comp (ContinuousMap.inclusion inter_subset_left :
      C((outer f ∩ inner f : Set (cone f)), outer f)) = (ContinuousMap.subtypeVal (inner f)).comp
        (ContinuousMap.inclusion inter_subset_right) := rfl
  rw [← ContinuousMap.singularHomologyMap_comp, h2, ContinuousMap.singularHomologyMap_comp]
  have := subsingleton_homology_inner f i
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- The mapping cone of a self-map of `S^{m+1}`, `m ≥ 1`, is simply connected. -/
theorem simplyConnectedSpace_cone (hm : 1 ≤ m) : SimplyConnectedSpace (cone f) := by
  have := nonempty_sphere (m + 1)
  have := contractibleSpace_inner f
  have h1 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by omega)
  have h2 : SimplyConnectedSpace (outer f) := (outerEquiv f).simplyConnectedSpace_iff.2 h1
  have h3 : SimplyConnectedSpace (outer f ∩ inner f : Set (cone f)) :=
    (overlapEquiv f).simplyConnectedSpace_iff.2 h1
  refine simplyConnectedSpace_of_interior_union (A := outer f) (B := inner f) ?_
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
  rw [(isOpen_outer f).interior_eq, (isOpen_inner f).interior_eq, outer_union_inner]

/-- **The homology of the mapping cone is finitely generated**, if the degree of the map is not
zero. -/
theorem finite_homology_cone (hm : 1 ≤ m) (hf : f.sphereDegree ≠ 0) (i : ℕ) :
    Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (cone f))).homology i) := by
  rcases i with _ | i
  · have := simplyConnectedSpace_cone f hm
    exact finite_homology_zero_of_pathConnectedSpace ℤ _
  · have := finite_homology_sphere (m := m + 1) (i + 1)
    have h := @Module.Finite.of_surjective _ _ _ _ _ _ _ _ _ _ _ this _
      ((outerEquiv f).symm.bijective_singularHomologyMap ℤ (i + 1)).2
    exact @Module.Finite.of_surjective _ _ _ _ _ _ _ _ _ _ _ h _
      (surjective_homologyMap_outer f hf i)

variable (K : Type) [CommRing K]

theorem subsingleton_cohomology_inner (i : ℕ) :
    Subsingleton (CohomologyGroup K (TopCat.of (inner f)) (i + 1)) := by
  have := nonempty_sphere (m + 1)
  have := contractibleSpace_inner f
  exact ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace (ModuleCat.of K K) K (ModuleCat.of K K)
      (TopCat.of (inner f)) i.succ_ne_zero)

/-- **The cohomology of the mapping cone** of a self-map of `S^{m+1}` vanishes in degrees greater
than `m + 2`. -/
theorem subsingleton_cohomology_cone {i : ℕ} (hi : m + 1 ≤ i) :
    Subsingleton (CohomologyGroup K (TopCat.of (cone f)) (i + 2)) :=
  subsingleton_cohomology_of_cover K (isOpen_outer f) (isOpen_inner f) (outer_union_inner f) (i + 1)
    (@Function.Surjective.subsingleton _ _ _ (subsingleton_cohomology_sphere K (by omega))
      (bijective_cohomologyMap (outerEquiv f) K (i + 2)).2)
    (subsingleton_cohomology_inner f K (i + 1))
    (@Function.Surjective.subsingleton _ _ _ (subsingleton_cohomology_sphere K (by omega))
      (bijective_cohomologyMap (overlapEquiv f) K (i + 1)).2)

/-- **Extension of the classes of the sphere to the mapping cone.** If the degree of the self-map
`f` of `S^{m+1}` is zero in the ring `K`, every class of `H^{m+1}(S^{m+1}; K)` is the restriction
of a class of the mapping cone. -/
theorem exists_cohomology_cone_base_eq (hf : (f.sphereDegree : K) = 0)
    (u : CohomologyGroup K (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) (m + 1)) :
    ∃ w : CohomologyGroup K (TopCat.of (cone f)) (m + 1),
      cohomologyMap (TopCat.ofHom (base f)) (m + 1) w = u := by
  have hcomp {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
      (g : C(V, W)) (h : C(U, V)) (v : CohomologyGroup K (TopCat.of W) (m + 1)) :
      cohomologyMap (TopCat.ofHom (g.comp h)) (m + 1) v =
        cohomologyMap (TopCat.ofHom h) (m + 1) (cohomologyMap (TopCat.ofHom g) (m + 1) v) :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (TopCat.ofHom h) (TopCat.ofHom g) (m + 1)) v
  obtain ⟨w, hw⟩ := exists_cohomology_eq_of_cover K (isOpen_outer f) (isOpen_inner f)
    (outer_union_inner f) (m + 1) (cohomologyMap (TopCat.ofHom (outerMap f)) (m + 1) u) (by
      rw [← hcomp, show (outerMap f).comp (ContinuousMap.inclusion inter_subset_left) =
        f.comp (overlapMap f) from ContinuousMap.ext (outerMap_inclusion f), hcomp,
        cohomologyMap_sphere_eq_zsmul, ← Int.cast_smul_eq_zsmul K, hf, zero_smul, map_zero])
  refine ⟨w, ?_⟩
  rw [show base f = (ContinuousMap.subtypeVal (outer f)).comp (outerBase f) from rfl, hcomp, hw,
    ← hcomp, show (outerMap f).comp (outerBase f) = ContinuousMap.id _ from
      ContinuousMap.ext (outerMap_outerBase f)]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ (m + 1)) u

end Cone

end TopComb.MooreSpace
