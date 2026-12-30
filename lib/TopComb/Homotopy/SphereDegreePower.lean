module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# Self-maps of spheres and powers in homotopy groups

Let `n ≥ 2` and let `α` be a self-map of `Sⁿ` of degree `d` that fixes the north pole `N`. For every
map `f : Sⁿ → X` the class of `f ∘ α` in `π_n(X, f(N))` is the `d`-th power of the class of `f`:
the class of `α` in `π_n(Sⁿ, N)` is the `d`-th power of the class of the identity by the theorem of
Hurewicz, and `f` induces a homomorphism.

* `TopComb.sphereIdentityClass`: the class of the identity.
* `TopComb.homotopyGroup_map_self_eq_zpow`: the class of `α`.
* `TopComb.homotopyGroup_map_comp_eq_zpow`: the class of `f ∘ α`.
* `TopComb.nullhomotopic_comp_of_forall_zpow_eq_one`: if the elements of `π_n(X, f(N))` are killed
  by `d`, then `f ∘ α` is homotopic to a constant map.
-/

@[expose] public section

open Metric TauCeti Module
open scoped Topology Topology.Homotopy

namespace TopComb

/-- The class of the identity of `Sⁿ` in `π_n(Sⁿ, N)`, where `N` is the north pole. -/
noncomputable def sphereIdentityClass (n : ℕ) :
    π_ n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) :=
  ⟦sphereGenLoop n⟧

variable {n : ℕ}

/-- The class of a self-map `α` of `Sⁿ⁺²` that fixes the north pole is the power of the class of the
identity whose exponent is the degree of `α`. -/
theorem homotopyGroup_map_self_eq_zpow
    (α : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1))
    (hα : α (sphereNorthPole (n + 2)) = sphereNorthPole (n + 2)) :
    HomotopyGroup.map α hα (sphereIdentityClass (n + 2)) = sphereIdentityClass (n + 2) ^ α.sphereDegree := by
  have hX (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) (sphereNorthPole (n + 2))) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _
  refine Additive.ofMul.injective ((HomotopyGroup.hurewiczAddEquiv hX).injective ?_)
  rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom,
    HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom, HomotopyGroup.hurewiczIntHom_map,
    ofMul_zpow, map_zsmul]
  have h := α.singularHomologyMap_eq_sphereDegree_smul (m := n + 1) finrank_euclideanSpace_fin
  exact LinearMap.congr_fun h _

variable {X : Type*} [TopologicalSpace X]

/-- For a self-map `α` of `Sⁿ⁺²` that fixes the north pole `N` and a map `f : Sⁿ⁺² → X`, the class
of `f ∘ α` in `π_{n+2}(X, f(N))` is the power of the class of `f` whose exponent is the degree of
`α`. -/
theorem homotopyGroup_map_comp_eq_zpow (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1, X))
    (α : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1))
    (hα : α (sphereNorthPole (n + 2)) = sphereNorthPole (n + 2)) :
    HomotopyGroup.map (f.comp α) (congrArg f hα) (sphereIdentityClass (n + 2)) =
      HomotopyGroup.map f rfl (sphereIdentityClass (n + 2)) ^ α.sphereDegree := by
  rw [← HomotopyGroup.map_comp_apply f rfl α hα, homotopyGroup_map_self_eq_zpow α hα]
  exact map_zpow (HomotopyGroup.mapHom f rfl) _ _

/-- **Killing the class of a map by precomposition.** Let `f : Sⁿ⁺² → X` be a map and `α` a
self-map of `Sⁿ⁺²` that fixes the north pole `N`. If the elements of `π_{n+2}(X, f(N))` are killed
by the degree of `α`, then `f ∘ α` is homotopic to a constant map. -/
theorem nullhomotopic_comp_of_forall_zpow_eq_one
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1, X))
    (α : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1))
    (hα : α (sphereNorthPole (n + 2)) = sphereNorthPole (n + 2))
    (h : ∀ g : π_ (n + 2) X (f (sphereNorthPole (n + 2))), g ^ α.sphereDegree = 1) :
    (f.comp α).Nullhomotopic := by
  have h₁ := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).1
    ((homotopyGroup_map_comp_eq_zpow f α hα).trans (h _))
  rw [GenLoop.toSphere_map] at h₁
  have h₂ : GenLoop.toSphere (sphereGenLoop (n + 2)) = ContinuousMap.id _ := by
    ext1 s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective (n + 2) s
    simp
  rwa [h₂, ContinuousMap.comp_id] at h₁

end TopComb
