module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TopComb.CohenMacaulay.Basic
public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.TriangulatedSurfaces.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TopComb.CohenMacaulay.Sphere
import TopComb.ComplexClasses.ConstructibleSpheres
import TopComb.Dimension.Sphere
import TopComb.PolyhedralSpheres.CollapsibleSpheres
import TopComb.PolyhedralSpheres.SurfaceCollapses
import TopComb.TriangulatedSurfaces.Realization

/-!
# Triangulated spheres of dimension two and manifolds of dimension three

Gorenstein* complexes of dimension at most two are combinatorial spheres: they are pairs of points,
cycles, and connected triangulated surfaces of Euler characteristic two. The links of the nonempty
faces of a closed homology manifold are Gorenstein* complexes. So **every triangulation of a closed
topological manifold of dimension at most three is a combinatorial manifold**, and the links of its
nonempty faces are combinatorial spheres. In particular this holds for the triangulations of the
sphere of dimension three, and these are homotopy Cohen–Macaulay.

That a combinatorial manifold homeomorphic to the sphere of dimension three is a combinatorial
sphere is a theorem of E. E. Moise, which is not contained in this file.

## Main results

* `TopComb.IsTriangulatedSurface.isCombinatorialSphere`: connected triangulated surfaces with
  `χ = 2` are combinatorial spheres.
* `TopComb.IsGorensteinStar.isCombinatorialSphere`: Gorenstein* complexes of dimension at most two
  are combinatorial spheres.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.isCombinatorialSphere_link`: the links of the
  nonempty faces in a closed homology manifold of dimension at most three.
* `TopComb.isCombinatorialSphere_link_of_chartedSpace`,
  `TopComb.isCombinatorialManifold_of_chartedSpace`: triangulated topological manifolds.
* `TopComb.isCombinatorialSphere_of_homeomorph_sphere_of_le_two`: triangulated spheres of dimension
  at most two.
* `TopComb.isHomotopyCohenMacaulay_of_homeomorph_sphere_of_le_three`: triangulated spheres of
  dimension at most three.

## References

* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, 1977.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopologicalSpace
  TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Connected triangulated surfaces with Euler characteristic two are combinatorial spheres.** -/
theorem TriangulatedSurfaces.IsTriangulatedSurface.isCombinatorialSphere
    (hK : IsTriangulatedSurface K) (hc : IsConnectedComplex K) (hchi : K.eulerChar = 2) :
    IsCombinatorialSphere K 2 := by
  obtain ⟨v, hv⟩ := hc.1
  obtain ⟨t, ht, -, htc⟩ := hK.isPure.exists_coface hv
  exact isCombinatorialSphere_of_collapsible_deletion
    (fun w hw => (hK.isCycleComplex_link hw).isCombinatorialSphere) ht htc
    (hK.collapsible_deletion hc hchi ht htc)

section Gorenstein

variable {k : Type*} [Field k]

omit [Finite ι] in
/-- A Gorenstein* complex of positive dimension is connected. -/
theorem IsGorensteinStar.isConnectedComplex (h : IsGorensteinStar k K d) (hd : d ≠ 0) :
    IsConnectedComplex K := by
  have h1 := (h.2 ∅ empty_mem_augFaces).1
  rw [link_empty, Finset.card_empty] at h1
  exact isAcyclicBelow_two_iff.1 (h1.mono (by omega))

/-- In a Gorenstein* complex every nonempty face of codimension one is in two facets. -/
theorem IsGorensteinStar.isClosedWeakPseudomanifold (h : IsGorensteinStar k K d) :
    K.IsClosedWeakPseudomanifold d := by
  refine isClosedWeakPseudomanifold_iff_encard.2 ⟨h.isHomologyManifold.isPure, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := isRidge_iff.1 hρ
  exact h.encard_incidentFacets (.inr h1) h2

private theorem isTriangulatedSurface_of_isGorensteinStar (h : IsGorensteinStar k K 2) :
    IsTriangulatedSurface K := by
  refine isTriangulatedSurface_iff.2 ⟨Set.toFinite _, h.isClosedWeakPseudomanifold,
    fun v hv => ?_⟩
  have h1 := (h.2 {v} (.inr hv)).1
  rw [Finset.card_singleton] at h1
  exact isAcyclicBelow_two_iff.1 h1

/-- **Gorenstein\* complexes of dimension at most two are combinatorial spheres.** -/
theorem IsGorensteinStar.isCombinatorialSphere (h : IsGorensteinStar k K d) (hd : d ≤ 2) :
    IsCombinatorialSphere K d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · have h1 := h.encard_incidentFacets empty_mem_augFaces Finset.card_empty
    obtain ⟨x, y, hxy, h2⟩ := Set.encard_eq_two.1 h1
    have h3 (σ : Finset ι) : σ ∈ K ↔ σ = x ∨ σ = y := by
      have h4 : σ ∈ K.incidentFacets 0 ∅ ↔ σ = x ∨ σ = y := by rw [h2]; rfl
      rw [← h4, mem_incidentFacets_iff]
      refine ⟨fun hσ => ⟨hσ, Finset.empty_subset _, le_antisymm (h.1 σ hσ) ?_⟩, fun hσ => hσ.1⟩
      exact Finset.card_pos.2 (K.isRelLowerSet_faces hσ).1
    have h5 (σ : Finset ι) (hσ : σ ∈ K) : ∃ v, σ = {v} :=
      Finset.card_eq_one.1 (le_antisymm (h.1 σ hσ)
        (Finset.card_pos.2 (K.isRelLowerSet_faces hσ).1))
    obtain ⟨v, rfl⟩ := h5 x ((h3 _).2 (.inl rfl))
    obtain ⟨w, rfl⟩ := h5 y ((h3 _).2 (.inr rfl))
    have hvw : v ≠ w := fun h => hxy (h ▸ rfl)
    refine isCombinatorialSphere_zero_iff.2 ⟨v, w, hvw, SetLike.ext fun σ => ?_⟩
    rw [h3, _root_.PreAbstractSimplicialComplex.mem_simplexBoundary]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨by simp, Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hvw ?_⟩⟩
        have h6 : w ∈ ({v} : Finset ι) := by rw [h]; simp
        exact (Finset.mem_singleton.1 h6).symm
      · refine ⟨by simp, Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hvw ?_⟩⟩
        have h6 : v ∈ ({w} : Finset ι) := by rw [h]; simp
        exact Finset.mem_singleton.1 h6
    · rintro ⟨h6, h7⟩
      have h8 := Finset.card_lt_card h7
      rw [Finset.card_pair hvw] at h8
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by have := h6.card_pos; omega : σ.card = 1)
      simpa using h7.subset
  · exact (isCycleComplex_iff.2 ⟨Set.toFinite _, h.isClosedWeakPseudomanifold,
      h.isConnectedComplex one_ne_zero⟩).isCombinatorialSphere
  · have h1 := (isGorensteinStar_iff_eulerChar.1 h).2 ∅ empty_mem_augFaces
    rw [link_empty, Finset.card_empty] at h1
    refine (isTriangulatedSurface_of_isGorensteinStar h).isCombinatorialSphere
      (h.isConnectedComplex two_ne_zero) ?_
    have h2 := h1.2
    norm_num at h2
    linarith

/-- **Links in homology manifolds of dimension at most three.** The link of a nonempty face `σ` with
at most `d` vertices in a closed homology manifold of dimension `d ≤ 3` is a combinatorial sphere of
dimension `d - |σ|`. -/
theorem ManifoldFaceNumbers.IsHomologyManifold.isCombinatorialSphere_link
    (h : ManifoldFaceNumbers.IsHomologyManifold k K d) (hd : d ≤ 3) {σ : Finset ι} (hσ : σ ∈ K)
    (hc : σ.card ≤ d) : IsCombinatorialSphere (link K σ) (d - σ.card) := by
  have h1 := Finset.card_pos.2 (K.isRelLowerSet_faces hσ).1
  exact (h.isGorensteinStar_link hσ (by omega)).isCombinatorialSphere (by omega)

/-- Closed homology manifolds of dimension at most three are combinatorial manifolds. -/
theorem ManifoldFaceNumbers.IsHomologyManifold.isCombinatorialManifold
    (h : ManifoldFaceNumbers.IsHomologyManifold k K d) (hd : d ≤ 3) :
    IsCombinatorialManifold K d := by
  cases d with
  | zero =>
    refine isCombinatorialManifold_zero_iff.2 fun v hv => ?_
    exact (h.isPure.link_eq_bot_iff hv).2 (Finset.card_singleton v)
  | succ n =>
    refine isCombinatorialManifold_succ_iff.2 fun v hv => .inl ?_
    simpa using h.isCombinatorialSphere_link hd hv (by simp)

end Gorenstein

section Manifolds

variable {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- **Links in triangulated manifolds of dimension at most three.** Let `K` be a triangulation of a
closed topological manifold of dimension `d ≤ 3`. The link of a nonempty face `σ` with at most `d`
vertices is a combinatorial sphere of dimension `d - |σ|`. -/
theorem isCombinatorialSphere_link_of_chartedSpace (e : Nerve.Poly K ≃ₜ M) (hd : d ≤ 3)
    {σ : Finset ι} (hσ : σ ∈ K) (hc : σ.card ≤ d) :
    IsCombinatorialSphere (link K σ) (d - σ.card) :=
  (ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ℚ) e).isCombinatorialSphere_link
    hd hσ hc

/-- **Triangulated manifolds of dimension at most three are combinatorial manifolds.** -/
theorem isCombinatorialManifold_of_chartedSpace (e : Nerve.Poly K ≃ₜ M) (hd : d ≤ 3) :
    IsCombinatorialManifold K d :=
  (ManifoldFaceNumbers.isHomologyManifold_of_chartedSpace (k := ℚ) e).isCombinatorialManifold hd

end Manifolds

section Spheres

variable (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

include e

/-- **Triangulated spheres of dimension at most two are combinatorial spheres.** -/
theorem isCombinatorialSphere_of_homeomorph_sphere_of_le_two (hd : d ≤ 2) :
    IsCombinatorialSphere K d :=
  (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ℚ) e).isCombinatorialSphere hd

/-- The link of a nonempty face `σ` with at most `d` vertices in a triangulated sphere of dimension
`d ≤ 3` is a combinatorial sphere of dimension `d - |σ|`. -/
theorem isCombinatorialSphere_link_of_homeomorph_sphere (hd : d ≤ 3) {σ : Finset ι} (hσ : σ ∈ K)
    (hc : σ.card ≤ d) : IsCombinatorialSphere (link K σ) (d - σ.card) :=
  have h := (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ℚ) e).isHomologyManifold
  h.isCombinatorialSphere_link hd hσ hc

/-- Triangulated spheres of dimension at most three are combinatorial manifolds. -/
theorem isCombinatorialManifold_of_homeomorph_sphere (hd : d ≤ 3) : IsCombinatorialManifold K d :=
  have h := (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ℚ) e).isHomologyManifold
  h.isCombinatorialManifold hd

/-- **Triangulated spheres of dimension at most three are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_of_homeomorph_sphere_of_le_three (hd : d ≤ 3) :
    IsHomotopyCohenMacaulay K := by
  refine (isHomotopyCohenMacaulay_iff_of_isCombinatorialManifold
    (isCombinatorialManifold_of_homeomorph_sphere e hd)
    (FaceNumbers.ne_bot_of_homeomorph_sphere e)).2 ?_
  exact (IsConnBelow.homeomorph_iff e _).2 (isConnBelow_sphere_of_finrank (by simp))

end Spheres

end TopComb
