module

public import TopComb.TransformationGroups.HomotopySpheres.Recognition
public import TopComb.TransformationGroups.KnotManifoldKnot
public import TopComb.TransformationGroups.KnotManifoldTheorem
public import TopComb.TransformationGroups.KnotSpaceConverse
public import TopComb.TransformationGroups.KnotSpaceFundamental

/-!
# Knot manifolds over locally flat homology spheres are spheres

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.11.4
(p. 290), in the case without wild points. Let `A ⊂ S^{k+2}` be a closed oriented `k`-manifold,
`k ≥ 1`, that is locally flat at every point, let `n ≥ 2`, and let `M = M^{2n+k}(A)` be the amenable
`O(n)`-space over `D^{k+3}` with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `S^{k+2} - A`
and `O(n)/O(n - 2)` in the interior.

* `TopComb.compactSpace_and_isLocallyEuclidean_knotSpace`: if `A` is a mod 2 cohomology sphere, then
  `M` is a closed `(2n + k)`-manifold;
* `TopComb.simplyConnectedSpace_knotSpace`: `M` is simply connected;
* `TopComb.nonempty_homeomorph_knotSpace_sphere`: if `n` is even and `A` is an integral cohomology
  `k`-sphere, then `M ≈ S^{2n+k}`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix TauCeti TopComb.Cech Metric

namespace TopComb

variable {k : ℕ}
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
  {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A = ∅)

include oB hA oA hn hs hw

/-- **The knot manifolds are closed manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, Section V.11, p. 287): if `A` has no wild points and is a mod 2 cohomology `k`-sphere,
`k ≥ 1`, then the amenable space `M = M^{2n+k}(A)` is compact and locally Euclidean of dimension
`2n + k`. -/
theorem compactSpace_and_isLocallyEuclidean_knotSpace (hk : k ≠ 0)
    (hAs : IsModCohomologySphere 2 A k) : CompactSpace M ∧ IsLocallyEuclidean (2 * n + k) M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c := closedBallCollar (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  let _ := (nonempty_chartedSpace_interior_closedBallCollar (k + 2 + 1)).some
  have hflat (a : A) : IsLocallyFlatAt k A a.1 :=
    not_not.1 fun h => eq_empty_iff_forall_notMem.1 hw a ⟨a.2, h⟩
  have hAn : Nonempty A := nonempty_of_isModCohomologySphere hAs
  have hS := isModCohomologySphere_knotSpace oB hA oA hn s hs
    (hw ▸ (nonempty_coe_sort.1 hAn).ne_empty.symm) hk hAs
  have hc : CompactSpace M := by
    obtain ⟨S, h, ⟨θ, -⟩, hu⟩ := id hs
    exact θ.toHomeomorph.symm.compactSpace
  have hloc (x : M) : ∃ m, IsLocallyEuclideanAt x m := by
    obtain ⟨S, hS⟩ := (c.isLocallySmooth_iff oB hA oA hn s).2 ⟨hflat, hs⟩ x
    exact hS.exists_isLocallyEuclideanAt (isFiniteDimRealLieGroup_orthogonalGroup n)
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt hloc).2
  exact ⟨hc, isLocallyEuclidean_of_isModCohomologySphere hloc hS⟩

/-- **The knot manifolds are simply connected** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.11.1 (p. 287)): if `A` is nonempty and has no wild points, then the amenable
space `M^{2n+k}(A)` is simply connected. -/
theorem simplyConnectedSpace_knotSpace (hAn : A.Nonempty) : SimplyConnectedSpace M := by
  have h := simplyConnectedSpace_knotSpace_compl_wildPoints oB hA oA hn s hs
    (hw ▸ hAn.ne_empty.symm)
  have hu : {m : M | s.proj m ∉ (closedBallCollar _).bottom '' wildPoints k A} = univ := by
    rw [hw, image_empty]
    exact eq_univ_of_forall fun _ => notMem_empty _
  rw [hu] at h
  exact (Homeomorph.Set.univ M).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **Knot manifolds which are spheres** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.11.4 (p. 290), without wild points): let `A ⊂ S^{k+2}`, `k ≥ 1`, be a closed oriented
`k`-manifold, locally flat at every point, that is an integral cohomology `k`-sphere, and let
`n ≥ 2` be even. Then the amenable space `M^{2n+k}(A)` is homeomorphic to `S^{2n+k}`. -/
theorem nonempty_homeomorph_knotSpace_sphere (hk : k ≠ 0) (he : Even n)
    (hAs : IsIntCohomologySphere A k) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * n + k + 1))) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA₂ := hAs.isModCohomologySphere 2
  have hAn := nonempty_coe_sort.1 (nonempty_of_isModCohomologySphere hA₂)
  obtain ⟨_, hM⟩ :=
    compactSpace_and_isLocallyEuclidean_knotSpace oB hA oA hn s hs hw hk hA₂
  have := simplyConnectedSpace_knotSpace oB hA oA hn s hs hw hAn
  exact nonempty_homeomorph_sphere_of_isIntCohomologySphere (by omega) hM
    (isIntCohomologySphere_knotSpace oB hA oA hn s hs (hw ▸ hAn.ne_empty.symm) hk he hAs)

end TopComb
