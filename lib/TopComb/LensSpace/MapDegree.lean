module

public import TopComb.GCW.HopfTheorem.MapDegree
public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# The cohomological degree of a self-map of a sphere

* `TopComb.mapDegree_eq_sphereDegree`: for a sphere of dimension at least `2`, with the same
  cohomological orientation on the source and on the target, the degree `TopComb.mapDegree` of
  the equivariant Hopf theorem is the homological degree `ContinuousMap.sphereDegree`. In
  particular it does not depend on the orientation.
* `TopComb.nonempty_sphere_cohomologyOrientation`: such orientations exist.
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric Module TauCeti

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ}

theorem nonempty_sphere_homotopyGroup_mulEquiv (hV : finrank ℝ V = n + 3)
    (x : sphere (0 : V) 1) :
    Nonempty (HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) x ≃* Multiplicative ℤ) :=
  ⟨AddEquiv.toMultiplicativeRight
    (homotopyGroupSphereAddEquiv ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)) x)⟩

theorem nonempty_sphere_cohomologyOrientation (hV : finrank ℝ V = n + 3) :
    Nonempty (CohomologyOrientation (sphere (0 : V) 1) (n + 2)) := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv hV x
  exact nonempty_cohomologyOrientation
    (fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt hV (by simpa using hk) x) i

/-- A self-map of a sphere of dimension at least `2` acts on the top cohomology group by
multiplication with its degree. -/
theorem integralPullback_eq_sphereDegree_smul [Nontrivial V] (hV : finrank ℝ V = n + 3)
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (u : integralCohomology (sphere (0 : V) 1) (n + 2)) :
    integralPullback f (n + 2) u = f.sphereDegree • u := by
  obtain ⟨x⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hc : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (sphere (0 : V) 1) x) :=
    fun k hk ↦ subsingleton_homotopyGroup_sphere_of_lt hV (by simpa using hk) x
  refine (bijective_singularKronecker hc).1 ?_
  have h1 := TopCat.singularKronecker_naturality (R := Z) (M := Z) (TopCat.ofHom f) ℤ (n + 2) u
  refine h1.trans ?_
  have h2 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj Z).map
      (TopCat.ofHom f)) = f.sphereDegree • 𝟙 _ :=
    ModuleCat.hom_ext (f.singularHomologyMap_eq_sphereDegree_smul (m := n + 1) hV)
  rw [h2, map_zsmul, Preadditive.zsmul_comp, Category.id_comp]

/-- **Comparison of degrees.** For a self-map of a sphere of dimension at least `2` with the same
orientation on both sides, the cohomological degree is the homological degree. -/
theorem mapDegree_eq_sphereDegree [Nontrivial V] (hV : finrank ℝ V = n + 3)
    (o : CohomologyOrientation (sphere (0 : V) 1) (n + 2))
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1)) : mapDegree o o f = f.sphereDegree := by
  rw [mapDegree, integralPullback_eq_sphereDegree_smul hV, map_zsmul,
    CohomologyOrientation.generator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end TopComb
