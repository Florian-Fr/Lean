module

public import TopComb.MiddleDimension.ContractibleFilling
public import TopComb.MiddleDimension.SphereRecognition

@[expose] public section

/-!
# Homotopy spheres with a framed filling of index zero

Let `S` be a smooth homotopy sphere of dimension `4n - 1 ≥ 7`. If `S` has a `(2n-1)`-connected
framed filling of index `0`, then `S` is diffeomorphic to the standard sphere. This result of M. A.
Kervaire and J. W. Milnor, *Groups of homotopy spheres: I*, is used in Section VI.9 of Bredon's
*Introduction to Compact Transformation Groups*. The filling is replaced by a contractible one
(`TopComb.MiddleDimension.exists_contractible_filling`), and the h-cobordism theorem applies to the
complement of a ball (`TopComb.MiddleDimension.nonempty_diffeomorph_sphere_of_contractible`).

* `TopComb.MiddleDimension.isHomologySphere_of_homotopyEquiv`: the homology of a homotopy sphere;
* `TopComb.MiddleDimension.exists_contractible_filling_of_homotopyEquiv`: the contractible filling;
* `TopComb.MiddleDimension.nonempty_diffeomorph_sphere`: the diffeomorphism to the sphere.
-/

noncomputable section

open Set Function Topology Manifold Module Metric TopologicalSpace
open TopComb.FramedSurgery TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

/-- **Homotopy spheres are homology spheres.** -/
theorem isHomologySphere_of_homotopyEquiv {S : Type} [TopologicalSpace S] {d : ℕ} (hd : 0 < d)
    (e : ContinuousMap.HomotopyEquiv S (UnitSphere d)) : IsHomologySphere S d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  refine ⟨fun j h1 h2 ↦ ?_, ?_⟩
  · have := subsingleton_homology_unitSphere h1 h2.ne
    exact (bijective_homMap e j).1.subsingleton
  · have h := bijective_homMap e (n + 1)
    obtain ⟨g, hg⟩ := h.2 (sphereGen n)
    refine ⟨g, fun v ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_zsmul_sphereGen (homMap e.toFun (n + 1) v)
    refine ⟨a, h.1 ?_⟩
    rw [ha, map_zsmul, hg]

theorem simplyConnectedSpace_of_homotopyEquiv {S : Type} [TopologicalSpace S] {d : ℕ} (hd : 2 ≤ d)
    (e : ContinuousMap.HomotopyEquiv S (UnitSphere d)) : SimplyConnectedSpace S := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have : SimplyConnectedSpace (UnitSphere (n + 2)) :=
    isNConnected_one_iff_simplyConnectedSpace.1 ((isNConnected_unitSphere n).mono (by omega))
  exact e.simplyConnectedSpace

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} [IsManifold J ∞ S]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Contractible fillings of homotopy spheres.** Let `S` be a smooth homotopy sphere of dimension
`d = 2k - 1`, `k = j + 1 ≥ 4` even. If `S` has a `(k-1)`-connected framed filling of index `0`, it
has a contractible framed filling. -/
theorem exists_contractible_filling_of_homotopyEquiv {d j k : ℕ} {u : AbsHomology S d}
    (P : FramedFilling J u V W) (e : ContinuousMap.HomotopyEquiv S (UnitSphere d)) (hu : u ≠ 0)
    (hj : j + 1 = k) (hk : k + k = d + 1) (h4 : 4 ≤ k) (he : Even k)
    (hP : IsNConnected j P.carrier) (hi : P.index hk = 0) :
    ∃ (V' W' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V')
      (_ : NormedAddCommGroup W') (_ : NormedSpace ℝ W') (Q : FramedFilling J u V' W'),
      ContractibleSpace Q.carrier := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  subst hj
  obtain rfl : d = n + 1 + 1 + (n + 1) := by omega
  have := simplyConnectedSpace_of_homotopyEquiv (by omega) e
  exact exists_contractible_filling (stabilize P)
    (isHomologySphere_of_homotopyEquiv (by omega) e) (by omega) he hP hu hi

/-- **Homotopy spheres with a framed filling of index zero.** Let `S` be a smooth homotopy sphere of
dimension `d = 2k - 1`, `k = j + 1 ≥ 4` even, with a class `u ≠ 0` in `H_d(S; ℤ)`. If `S` has a
`(k-1)`-connected framed filling of index `0`, then `S` is diffeomorphic to the sphere `Sᵈ`. -/
theorem nonempty_diffeomorph_sphere {d j k : ℕ} {u : AbsHomology S d}
    (P : FramedFilling J u V W) (e : ContinuousMap.HomotopyEquiv S (UnitSphere d)) (hu : u ≠ 0)
    (hj : j + 1 = k) (hk : k + k = d + 1) (h4 : 4 ≤ k) (he : Even k)
    (hP : IsNConnected j P.carrier) (hi : P.index hk = 0) :
    Nonempty (S ≃ₘ^∞⟮J, 𝓡 d⟯ UnitSphere d) := by
  obtain ⟨V', W', _, _, _, _, Q, hQ⟩ :=
    exists_contractible_filling_of_homotopyEquiv P e hu hj hk h4 he hP hi
  have := simplyConnectedSpace_of_homotopyEquiv (by omega) e
  have := sigmaCompactSpace_carrier Q
  exact nonempty_diffeomorph_sphere_of_contractible (by omega) Q.collar Q.isSmooth

end TopComb.MiddleDimension
