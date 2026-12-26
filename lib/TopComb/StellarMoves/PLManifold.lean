module

public import TopComb.StellarMoves.Alexander
public import TopComb.PLMfd.ManifoldLink

/-!
# Combinatorial manifolds and piecewise linear manifolds

By Alexander's theorem the combinatorial notions of balls, spheres and manifolds, which are defined
by stellar moves, agree with the piecewise linear notions for polyhedra.

* `TopComb.StellarMoves.isCombinatorialBall_iff_of_triangulates`,
  `TopComb.StellarMoves.isCombinatorialSphere_iff_of_triangulates`: a triangulation of a polyhedron
  is a combinatorial ball or sphere if and only if the polyhedron is a piecewise linear ball or
  sphere.
* `TopComb.StellarMoves.isCombinatorialManifold_iff_of_triangulates`: **every triangulation of a
  piecewise linear manifold is a combinatorial manifold**, and conversely.
* `TopComb.StellarMoves.isCombinatorialManifold_iff_isPLManifold`: the same for the standard
  realization of a complex on a finite set of vertices.
* `TopComb.StellarMoves.isCombinatorialManifold_iff_of_plHomeomorphic`,
  `TopComb.StellarMoves.isCombinatorialSphere_iff_of_plHomeomorphic`,
  `TopComb.StellarMoves.isCombinatorialBall_iff_of_plHomeomorphic`: invariance under piecewise
  linear homeomorphisms of finite complexes with arbitrary vertex types.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Section 4.
-/

@[expose] public section

open Geometry PreAbstractSimplicialComplex Topology

namespace TopComb.StellarMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : SimplicialComplex ℝ E} {X : Set E} {n : ℕ}

/-- A triangulation of `X` is a combinatorial ball if and only if `X` is a piecewise linear
ball. -/
theorem isCombinatorialBall_iff_of_triangulates (hT : Triangulates T X) :
    IsCombinatorialBall T.toPreAbstractSimplicialComplex n ↔ IsPLBallE n X := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := hT.nonempty_plEquiv
  rw [← map_vertexComplex, isCombinatorialBall_map_iff Subtype.val_injective,
    isCombinatorialBall_iff_isPLBall]
  exact ⟨fun h => h.of_plEquiv e, fun h => h.of_plEquiv e.symm⟩

/-- A triangulation of `X` is a combinatorial sphere if and only if `X` is a piecewise linear
sphere. -/
theorem isCombinatorialSphere_iff_of_triangulates (hT : Triangulates T X) :
    IsCombinatorialSphere T.toPreAbstractSimplicialComplex n ↔ IsPLSphere n X := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := hT.nonempty_plEquiv
  rw [← map_vertexComplex, isCombinatorialSphere_map_iff Subtype.val_injective,
    isCombinatorialSphere_iff_isPLSphere]
  exact ⟨fun h => h.of_plEquiv e, fun h => h.of_plEquiv e.symm⟩

omit [FiniteDimensional ℝ E] in
/-- The link of a vertex in the two descriptions. -/
theorem toPreAbstractSimplicialComplex_faceLink (v : E) :
    (faceLink T {v}).toPreAbstractSimplicialComplex =
      link T.toPreAbstractSimplicialComplex {v} := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_link]
  exact mem_faceLink_faces

/-- **Triangulations of piecewise linear manifolds are combinatorial manifolds**, and a polyhedron
that is triangulated by a combinatorial manifold is a piecewise linear manifold. -/
theorem isCombinatorialManifold_iff_of_triangulates (hT : Triangulates T X) :
    IsCombinatorialManifold T.toPreAbstractSimplicialComplex n ↔ IsPLManifold n X := by
  refine ⟨hT.isPLManifold, fun h => ?_⟩
  cases n with
  | zero =>
    refine isCombinatorialManifold_zero_iff.2 fun v hv => ?_
    by_contra hne
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ ∈ link T.toPreAbstractSimplicialComplex {v} := by
      by_contra! h'
      exact hne (eq_bot_iff.2 fun ρ hρ => (h' ρ hρ).elim)
    obtain ⟨h1, h2, h3⟩ := mem_link.1 hρ
    obtain ⟨w, hw⟩ := (T.toPreAbstractSimplicialComplex.isRelLowerSet_faces h1).1
    have hwv : w ≠ v := fun h' => Finset.disjoint_singleton_right.1 h2 (h' ▸ hw)
    have hvX : v ∈ X := by
      rw [← hT.2]
      exact SimplicialComplex.mem_space_iff.2 ⟨{v}, hv, by simp⟩
    obtain ⟨B, -, ⟨e⟩, hB⟩ := h.2 v hvX
    -- the ball of dimension zero is a point
    have hsub : B.Subsingleton := by
      intro x hx y hy
      have := e.toHomeomorph.symm.injective (Subsingleton.elim (e.toHomeomorph.symm ⟨x, hx⟩)
        (e.toHomeomorph.symm ⟨y, hy⟩))
      exact congrArg Subtype.val this
    have hvB : v ∈ B := mem_of_mem_nhdsWithin hvX hB
    -- the points of the edge near `v`
    have hlim : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap v w t) (𝓝[>] 0) (𝓝[X] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => AffineMap.lineMap (k := ℝ) v w t :=
          AffineMap.lineMap_continuous
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        rw [← hT.2]
        refine SimplicialComplex.mem_space_iff.2 ⟨ρ ∪ {v}, h3, ?_⟩
        have hvm : v ∈ convexHull ℝ ((ρ ∪ {v} : Finset E) : Set E) :=
          subset_convexHull ℝ _ (by simp)
        have hwm : w ∈ convexHull ℝ ((ρ ∪ {v} : Finset E) : Set E) :=
          subset_convexHull ℝ _ (by simp [hw])
        exact (convex_convexHull ℝ _).lineMap_mem hvm hwm ⟨ht.1.le, ht.2.le⟩
    obtain ⟨t, htB, ht⟩ := ((hlim.eventually hB).and self_mem_nhdsWithin).exists
    have h4 := hsub htB hvB
    rw [AffineMap.lineMap_eq_left_iff] at h4
    exact h4.elim (fun h' => hwv h'.symm) (fun h' => (ne_of_gt ht) h')
  | succ n =>
    refine isCombinatorialManifold_succ_iff.2 fun v hv => ?_
    have hl : Triangulates (faceLink T {v}) (faceLink T {v}).space :=
      ⟨finite_faces_faceLink hT.1 _, rfl⟩
    rw [← toPreAbstractSimplicialComplex_faceLink, isCombinatorialSphere_iff_of_triangulates hl,
      isCombinatorialBall_iff_of_triangulates hl]
    exact h.vertexLink hT hv

/-- **A finite complex is a combinatorial manifold if and only if its standard realization is a
piecewise linear manifold.** -/
theorem isCombinatorialManifold_iff_isPLManifold {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} :
    IsCombinatorialManifold K n ↔ IsPLManifold n (realizedCoords K) := by
  classical
  have hT : Triangulates (unitRealization K) (realizedCoords K) :=
    ⟨finite_faces_map (Set.toFinite _) _, space_unitRealization K⟩
  have hinj : Function.Injective fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ) := fun i j h => by
    by_contra hne
    have := congrFun h i
    simp [hne] at this
  rw [← isCombinatorialManifold_iff_of_triangulates hT, ← isCombinatorialManifold_map_iff hinj]
  rfl

/-! ### Invariance under piecewise linear homeomorphisms -/

section Invariance

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ}

/-- Combinatorial spheres are preserved by piecewise linear homeomorphisms. -/
theorem isCombinatorialSphere_iff_of_plHomeomorphic (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PLHomeomorphic K L) : IsCombinatorialSphere K n ↔ IsCombinatorialSphere L n := by
  have h1 := ((sameStellarType_iff_plHomeomorphic hK hL).2 h).isCombinatorialSphere_iff (n := n)
  rwa [isCombinatorialSphere_map_iff Sum.inl_injective,
    isCombinatorialSphere_map_iff Sum.inr_injective] at h1

/-- Combinatorial balls are preserved by piecewise linear homeomorphisms. -/
theorem isCombinatorialBall_iff_of_plHomeomorphic (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PLHomeomorphic K L) : IsCombinatorialBall K n ↔ IsCombinatorialBall L n := by
  have h1 := ((sameStellarType_iff_plHomeomorphic hK hL).2 h).isCombinatorialBall_iff (n := n)
  rwa [isCombinatorialBall_map_iff Sum.inl_injective,
    isCombinatorialBall_map_iff Sum.inr_injective] at h1

/-- Combinatorial manifolds are preserved by piecewise linear homeomorphisms. -/
theorem isCombinatorialManifold_iff_of_plHomeomorphic (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PLHomeomorphic K L) : IsCombinatorialManifold K n ↔ IsCombinatorialManifold L n := by
  have h1 :=
    ((sameStellarType_iff_plHomeomorphic hK hL).2 h).isCombinatorialManifold_iff (n := n)
  rwa [isCombinatorialManifold_map_iff Sum.inl_injective,
    isCombinatorialManifold_map_iff Sum.inr_injective] at h1

end Invariance

end TopComb.StellarMoves
