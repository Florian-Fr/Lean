module

public import TopComb.PLMfd.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Star
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link

@[expose] public section

/-!
# Polyhedral PL manifolds

## Main definitions

* `TopComb.IsPLManifold n M`: `M` is a compact polyhedron in which every point has a neighbourhood
  (within `M`) that is a PL `n`-ball contained in `M`. Manifolds may have boundary.

## Main results

* `TopComb.IsPLManifold.of_plEquiv`: being a PL manifold is invariant under PL homeomorphisms.
* `TopComb.isPLManifold_realizedCoords`: the realization of a combinatorial `n`-manifold on a finite
  vertex type is a PL `n`-manifold. Each point lies in an open vertex star, whose closure is a
  combinatorial ball by TauCeti's `IsCombinatorialManifold.isCombinatorialBall_map_closedStar`.
* `TopComb.Triangulates.isPLManifold`: a polyhedron triangulated by a combinatorial manifold is a
  PL manifold.
* `TopComb.IsPLSphere.isPLManifold`, `TopComb.IsPLBallE.isPLManifold`.
-/

noncomputable section

open Set Topology Geometry TauCeti TopComb PreAbstractSimplicialComplex

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A **PL `n`-manifold** (possibly with boundary) in `E`: a compact polyhedron in which every
point has a neighbourhood that is a PL `n`-ball. -/
def IsPLManifold (n : ℕ) (M : Set E) : Prop :=
  IsCompactPolyhedron M ∧ ∀ x ∈ M, ∃ B ⊆ M, IsPLBallE n B ∧ B ∈ 𝓝[M] x

/-- **PL manifolds are invariant under PL homeomorphisms.** -/
theorem IsPLManifold.of_plEquiv {n : ℕ} {M : Set E} {M' : Set F} (hM : IsPLManifold n M)
    (e : PLEquiv M M') : IsPLManifold n M' := by
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  refine ⟨e.isCompactPolyhedron hM.1, fun x' hx' => ?_⟩
  set x := e.toHomeomorph.symm ⟨x', hx'⟩
  obtain ⟨B, hBM, ⟨eB⟩, hBx⟩ := hM.2 x x.2
  have hBpoly : IsCompactPolyhedron B :=
    eB.isCompactPolyhedron (isCell_unitCube n).isCompactPolyhedron
  have hinj : InjOn f M := fun z hz w hw h => by
    rw [hfe ⟨z, hz⟩, hfe ⟨w, hw⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have himg : Subtype.val '' (e.toHomeomorph '' (Subtype.val ⁻¹' B : Set M)) = f '' B := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, hfe z⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hBM hz⟩, hz, rfl⟩, (hfe ⟨z, hBM hz⟩).symm⟩
  refine ⟨f '' B, ?_, ⟨eB.trans (PLEquiv.ofInjOn' hBpoly (hf.mono hBM) (hinj.mono hBM) rfl)⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hfe ⟨z, hBM hz⟩]
    exact Subtype.coe_prop _
  · have h1 : (Subtype.val ⁻¹' B : Set M) ∈ 𝓝 x := by
      rw [mem_nhds_subtype_iff_nhdsWithin, Subtype.image_preimage_coe, inter_eq_right.2 hBM]
      exact hBx
    have h2 := e.toHomeomorph.isOpenMap.image_mem_nhds h1
    rw [mem_nhds_subtype_iff_nhdsWithin, himg] at h2
    simpa [x] using h2

/-! ### Combinatorial manifolds -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem realizedCoords_mono [DecidableEq ι] {A A' : PreAbstractSimplicialComplex ι}
    (h : A ≤ A') : realizedCoords A ⊆ realizedCoords A' := fun z hz => by
  obtain ⟨h0, h1, hA⟩ := mem_realizedCoords_iff.1 hz
  exact mem_realizedCoords_iff.2 ⟨h0, h1, h hA⟩

/-- **The realization of a combinatorial `n`-manifold is a PL `n`-manifold.** -/
theorem isPLManifold_realizedCoords {A : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hA : A.IsCombinatorialManifold n) : IsPLManifold n (realizedCoords A) := by
  refine ⟨isCompactPolyhedron_realizedCoords A, fun x hx => ?_⟩
  obtain ⟨hx0, hx1, hxA⟩ := mem_realizedCoords_iff.1 hx
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hx1
  have hvA : ({v} : Finset ι) ∈ A :=
    (A.isRelLowerSet_faces hxA).2 (Finset.singleton_subset_iff.2 (by simp [hv]))
      (Finset.singleton_nonempty v)
  refine ⟨realizedCoords (closedStar A {v}), realizedCoords_mono closedStar_le, ?_, ?_⟩
  · exact isPLBall_realizedCoords_of_isCombinatorialBall
      ((isCombinatorialBall_map_iff (partitionEmbedding _).injective).1
        (hA.isCombinatorialBall_map_closedStar hvA))
  · refine mem_nhdsWithin.2 ⟨{z | z v ≠ 0}, isOpen_ne_fun (continuous_apply v) continuous_const,
      hv, fun z ⟨hzv, hz⟩ => ?_⟩
    obtain ⟨hz0, hz1, hzA⟩ := mem_realizedCoords_iff.1 hz
    refine mem_realizedCoords_iff.2 ⟨hz0, hz1, mem_closedStar.2 ⟨hzA, ?_⟩⟩
    rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 (by simpa using hzv))]

end Coordinates

/-- **A polyhedron triangulated by a combinatorial `n`-manifold is a PL `n`-manifold.** -/
theorem Triangulates.isPLManifold [DecidableEq E] {K : SimplicialComplex ℝ E} {M : Set E}
    (hK : Triangulates K M) {n : ℕ}
    (h : K.toPreAbstractSimplicialComplex.IsCombinatorialManifold n) : IsPLManifold n M := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := hK.nonempty_plEquiv
  rw [← map_vertexComplex, isCombinatorialManifold_map_iff Subtype.val_injective] at h
  exact (isPLManifold_realizedCoords h).of_plEquiv e

/-- **PL spheres are PL manifolds.** -/
theorem IsPLSphere.isPLManifold {n : ℕ} {S : Set E} (hS : IsPLSphere n S) :
    IsPLManifold n S := by
  have hV : (Finset.univ : Finset (Fin (n + 2))).card = n + 2 := by simp
  obtain ⟨e₀⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere
    (isCombinatorialSphere_simplexBoundary hV)
  obtain ⟨e⟩ := hS
  exact (isPLManifold_realizedCoords (isCombinatorialManifold_simplexBoundary hV)).of_plEquiv
    (e₀.symm.trans e)

/-- **PL balls are PL manifolds.** -/
theorem IsPLBallE.isPLManifold {n : ℕ} {B : Set E} (hB : IsPLBallE n B) : IsPLManifold n B := by
  have hV : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  obtain ⟨e₀⟩ := isPLBall_realizedCoords_of_isCombinatorialBall (isCombinatorialBall_simplex hV)
  obtain ⟨e⟩ := hB
  exact (isPLManifold_realizedCoords (isCombinatorialManifold_simplex hV)).of_plEquiv
    (e₀.symm.trans e)

end TopComb
