module

public import TopComb.Embedding.HemiIcosahedron
public import TopComb.Polytope.BoundaryPoly
public import TopComb.TriangulatedSurfaces.Examples
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# The torus and the projective plane

* `TopComb.TriangulatedSurfaces.nonempty_torus_homeomorph`: the torus `S¹ × S¹` is the polygon with
  the word `a b a⁻¹ b⁻¹`.
* `TopComb.TriangulatedSurfaces.nonempty_torusSeven_homeomorph_torus`: the polyhedron of
  `TopComb.ManifoldFaceNumbers.torusSeven` is homeomorphic to `S¹ × S¹`.
* `TopComb.TriangulatedSurfaces.nonempty_realProjectiveSpace_homeomorph`: the real projective plane
  is the polygon with the word `a a`.

Both follow from the classification. The torus has Euler characteristic zero, and its fundamental
group is free abelian, so it is not the Klein bottle. For the projective plane the homeomorphism
`TopComb.Embedding.hemiIcosahedronHomeomorph` with a complex on six vertices is used.
-/

@[expose] public section

noncomputable section

open TauCeti TopComb.MonomialIdeals TopComb.ManifoldFaceNumbers TopComb.Embedding Topology

namespace TopComb.TriangulatedSurfaces

/-- The abelianized fundamental group of a nonorientable surface has an element of order two, so the
fundamental group is not a free abelian group. -/
theorem isEmpty_nonorientable_mulEquiv (k : ℕ) (n : ℕ) :
    IsEmpty (SurfaceGroup.Nonorientable (k + 1) 0 ≃* (Fin n → Multiplicative ℤ)) := by
  refine ⟨fun e => ?_⟩
  let f : Multiplicative ((Fin k → ℤ) × ZMod 2) ≃* (Fin n → Multiplicative ℤ) :=
    (SurfaceGroup.Nonorientable.closedAbelianizationEquiv k).symm.trans
      (e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm)
  have h1 : (Multiplicative.ofAdd ((0, 1) : (Fin k → ℤ) × ZMod 2)) ^ 2 = 1 := by
    rw [← ofAdd_nsmul]
    refine congrArg _ (Prod.ext (by simp) ?_)
    change (2 : ℕ) • (1 : ZMod 2) = 0
    decide
  have h2 : f (Multiplicative.ofAdd ((0, 1) : (Fin k → ℤ) × ZMod 2)) = 1 := by
    have h3 := congrArg f h1
    rw [map_pow, map_one] at h3
    funext i
    have h4 : (f (Multiplicative.ofAdd ((0, 1) : (Fin k → ℤ) × ZMod 2)) i).toAdd * 2 = 0 := by
      have := congrArg Multiplicative.toAdd (congrFun h3 i)
      simpa [mul_comm] using this
    exact Multiplicative.toAdd.injective (by simpa using h4)
  have h5 := congrArg (fun x => x.toAdd.2) (f.injective (h2.trans (map_one f).symm))
  exact absurd h5 (by change ¬ (1 : ZMod 2) = 0; decide)

/-- The torus is a closed surface. -/
theorem isManifoldWithBoundaryOfDim_unitAddTorus :
    IsManifoldWithBoundaryOfDim (UnitAddTorus (Fin 2)) 1 ∧
      manifoldBoundary (UnitAddTorus (Fin 2)) 1 = ∅ := by
  let i₁ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.chartedSpace
  have ⟨i₂⟩ : Nonempty (ChartedSpace (Fin 2 → ℝ) (UnitAddTorus (Fin 2))) :=
    ⟨inferInstanceAs (ChartedSpace (ModelPi fun _ : Fin 2 => ℝ) (∀ _ : Fin 2, AddCircle (1 : ℝ)))⟩
  let i₃ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (UnitAddTorus (Fin 2)) :=
    ChartedSpace.comp _ (Fin 2 → ℝ) _
  exact Surface.isManifoldWithBoundaryOfDim_of_planeCharts exists_isOpenEmbedding_complex

/-- **The torus is the polygon with the word `a b a⁻¹ b⁻¹`.** -/
theorem nonempty_torus_homeomorph :
    Nonempty (Circle × Circle ≃ₜ WordSpace (SurfaceType.orientable 1).word) := by
  obtain ⟨t, ⟨e⟩, -⟩ := existsUnique_surfaceType isManifoldWithBoundaryOfDim_unitAddTorus.1
    isManifoldWithBoundaryOfDim_unitAddTorus.2
  have h1 : t.eulerChar = 0 := by
    rw [← SurfaceType.eulerChar_word]
    exact e.symm.eulerChar_eq.trans (eulerChar_torus fun _ : Fin 2 => (1 : ℝ))
  obtain rfl : t = .orientable 1 := by
    cases t with
    | orientable g =>
      simp only [SurfaceType.eulerChar] at h1
      congr 1
      omega
    | nonorientable k =>
      obtain ⟨f⟩ := nonempty_fundamentalGroup_nonorientable k (e fun _ => 0)
      exact ((isEmpty_nonorientable_mulEquiv k 2).false (f.symm.trans
        ((FundamentalGroup.homeomorphMulEquiv e _).symm.trans
          (AddCircle.piFundamentalGroupMulEquivZero fun _ => one_ne_zero)))).elim
  exact ⟨circleProdHomeomorphUnitAddTorus.trans e⟩

/-- **The complex with 7 vertices is a torus.** -/
theorem nonempty_torusSeven_homeomorph_torus :
    Nonempty (Nerve.Poly torusSeven ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := nonempty_torusSeven_homeomorph
  obtain ⟨e'⟩ := nonempty_torus_homeomorph
  exact ⟨e.trans e'.symm⟩

/-- **The real projective plane is the polygon with the word `a a`.** -/
theorem nonempty_realProjectiveSpace_homeomorph :
    Nonempty (RealProjectiveSpace 2 ≃ₜ WordSpace (SurfaceType.nonorientable 0).word) := by
  obtain ⟨e⟩ := nonempty_projectivePlaneSix_homeomorph
  let e' : Nerve.Poly projectivePlaneSix ≃ₜ rp2Six.space :=
    Polytope.polyHomeomorphSpace _ _ fun _ => Iff.rfl
  exact ⟨(e'.trans hemiIcosahedronHomeomorph).symm.trans e⟩

end TopComb.TriangulatedSurfaces
