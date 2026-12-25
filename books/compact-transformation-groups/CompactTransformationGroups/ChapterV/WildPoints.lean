module

public import TopComb.TransformationGroups.WildPoints.Spheres

/-!
# Theorem V.11.4 with at most one wild point

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.4 (p. 290): if `n` is even and `Σ^k ⊂ S^{k+2}` is an integral cohomology `k`-sphere
with at most one wild point, then `M^{2n+k}(Σ) ≈ S^{2n+k}`.

As in the book, the complement of the point `w` of `M` over the wild point is a contractible
manifold that is simply connected at infinity. The book concludes with a theorem of Siebenmann that
it is homeomorphic to `ℝ^{2n+k}`; the proof here covers the complement by an open cell and a
neighbourhood of infinity with the engulfing theorem of Newman. That `M` is a manifold at `w` is
part of the conclusion.

The space `M^{2n+k}(Σ)` and the set `W = TopComb.wildPoints k A` of wild points are as in
`ChapterV/KnotManifolds.lean`. The case without wild points is also
`theorem_V_11_4_locally_flat` (`ChapterV/HomotopySpheres.lean`), with a proof from the topological
Poincaré theorem.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TauCeti

namespace CompactTransformationGroups

/-- **Theorem V.11.4 with at most one wild point** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.4 (p. 290)). Let `Σ ⊂ S^{k+2}` be a closed oriented `k`-manifold, `k ≥ 1`, let
`n ≥ 2` be even, and let `M = M^{2n+k}(Σ)` be the amenable `O(n)`-space over `D^{k+3}`. Assume that
`Σ` is an integral cohomology `k`-sphere and that the set `W` of wild points has at most one
element, that is, `Σ` is locally flat in `S^{k+2}` at every point with at most one exception. Then
`M` is homeomorphic to `S^{2n+k}`.

The theorem in the book also allows finitely many wild points for `k = 1`; this case is not part of
the statement. -/
theorem theorem_V_11_4_one_wild_point {k : ℕ} (hk : k ≠ 0)
    (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
    (he : Even n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
      (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
    (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : (wildPoints k A).Subsingleton)
    (hAs : Cech.IsIntCohomologySphere A k) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n + k + 1))) 1) :=
  nonempty_homeomorph_knotSpace_sphere_of_subsingleton_wildPoints oB hA oA hn s hs hw hk he hAs

end CompactTransformationGroups
