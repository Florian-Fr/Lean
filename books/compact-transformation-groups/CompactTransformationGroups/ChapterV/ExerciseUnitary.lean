module

public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.TransformationGroups.UnitaryKnotSpaces.Orientation

/-!
# Exercise V.6: spaces over a contractible manifold with the groups `U(n)` and `Sp(n)`

Exercise V.6 (p. 294) of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972). Let `X` be a compact contractible `m`-manifold with boundary `B`, and let `Σ ⊆ B` be a
locally flat submanifold which is an integral homology sphere, of dimension `m - 4` for the group
`U(n)` and `m - 6` for the group `Sp(n)`. The exercise treats the locally smooth `G`-spaces over `X`
with the isotropy types `G_n` on `Σ`, `G_{n-1}` on `B - Σ` and `G_{n-2}` on `X - B`.

Encodings. The group `G_n` is `TopComb.UnitaryKnot.Un K r`, the group of the matrices `A` over
`K = ℂ` or `K = ℍ` with `A* A = A A* = 1`; its index set `Fin 2 ⊕ Fin r` has `n = r + 2`
elements, so `n ≥ 2`. The subgroups `G_{n-1}` and `G_{n-2}` are the stabilizers
`TopComb.UnitaryKnot.stabOne K r` and `TopComb.UnitaryKnot.stabTwo K r` of the first basis vector
and of the first two basis vectors of `Kⁿ`. The orbit structure on `X` is
`TopComb.UnitaryKnot.knotStructure`, and a `G_n`-space over `X` is a space `M` with an element `s`
of `TopComb.SpaceOver` of this structure. "Locally smooth" is `TopComb.IsLocallySmooth`.

With `k = dim Σ` we have `m = k + 4` for `U(n)` and `m = k + 6` for `Sp(n)`; the case `k = 0`, where
`Σ` consists of two points, is included. "Integral homology sphere" is
`TopComb.Cech.IsIntCohomologySphere`, in terms of Čech cohomology, and "locally flat" is
`TopComb.IsLocallyFlatOfCodim`: near each of its points `(B, Σ)` is the pair
`(ℝᵏ × ℝ^{d+1}, ℝᵏ × 0)`, `d = dim K`. The orientations of `B` and `Σ` are data of the statements,
as in `CompactTransformationGroups/ChapterV/KnotSpaces.lean`; the assertions do not depend on them.

The spaces over `X`. For a map `S = (r, w)` from `X` to the pairs in `ℝ × (ℝ ⊕ K)` with `|w| ≤ r`,
`TopComb.UnitaryKnot.GramSpace` is the set of the `(x, u, v)`, `u, v ∈ Kⁿ`, with
`S(x) = (|u|² + |v|², (|u|² - |v|², 2 u* v))`. It has the given orbit structure if `r = 0` on `Σ`,
`|w| = r > 0` on `B - Σ` and `|w| < r` on `X - B` (`TopComb.UnitaryKnot.IsGramFamily`). The map
`w/r : B - Σ → S^d` classifies the space over `X`, and the space is locally smooth if and only if
this map has degree `±1` on a sphere `S^d` linking `Σ`
(`TopComb.UnitaryKnot.isLocallySmooth_iff`).

The number of classes. There are exactly two classes of these locally smooth spaces for equivalence
over `X`, one for each of the degrees `1` and `-1`. They are exchanged by the reflection
`(t, z) ↦ (-t, z)` of `ℝ ⊕ K` applied to `w`, that is, by the change of the orientation of `B - Σ`
along the linking sphere. In this sense the space is unique. For `U(n)` the two classes are also
exchanged by the complex conjugation of the group (`exercise_V_6_unitary`). The effect of the
homeomorphisms of `(X, Σ)` is given by `TopComb.UnitaryKnot.equivalent_comap_iff`.
-/

@[expose] public section

noncomputable section

open Set Module TopComb TopComb.UnitaryKnot TauCeti

open scoped Quaternion

namespace CompactTransformationGroups

/-- The inclusion `∂X → X` as a continuous map. -/
abbrev boundaryInclusion (X : Type) [TopologicalSpace X] (n : ℕ) : C(manifoldBoundary X n, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- **Exercise V.6 for `U(n)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 294):
let `X` be a compact contractible manifold with boundary `B` of dimension `k + 4`, and let `Σ ⊆ B`
be a closed locally flat submanifold of dimension `k` which is an integral homology sphere. There
are two families `S 0` and `S 1 = ρ ∘ S 0`, `ρ` the reflection `(t, z) ↦ (-t, z)`, such that for
each `n = r + 2`:
* the `U(n)`-spaces `W(S 0)` and `W(S 1)` over `X`, with the isotropy types `U(n)` on `Σ`,
  `U(n - 1)` on `B - Σ` and `U(n - 2)` on `X - B`, are locally smooth;
* each locally smooth `U(n)`-space over `X` with these isotropy types is equivalent over `X` to
  exactly one of them;
* there is a homeomorphism `θ : W(S 0) → W(S 1)` over `X` with `θ(g p) = ḡ θ(p)` for `g ∈ U(n)`. -/
theorem exercise_V_6_unitary {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 3))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) (manifoldBoundary X (k + 3))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 3)) (EuclideanSpace ℝ (Fin (k + 3)))
      (k + 3))
    {A : Set (manifoldBoundary X (k + 3))} (hA : IsClosed A) [Nonempty A]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
    (hAs : Cech.IsIntCohomologySphere A k) (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k 3 A a) :
    ∃ (S : Fin 2 → C(X, gramCone ℂ))
      (h : ∀ i, IsGramFamily (boundaryInclusion X (k + 3)) A (S i)),
      S 1 = (coneIsometry (reflectE ℂ)).comp (S 0) ∧
      ∀ r : ℕ, (∀ i, IsLocallySmooth (Un ℂ r) (GramSpace r (S i))) ∧
        (∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (Un ℂ r) M]
          [ContinuousSMul (Un ℂ r) M]
          (s : SpaceOver (knotStructure ℂ r (boundaryInclusion X (k + 3)) A) M),
          IsLocallySmooth (Un ℂ r) M → ∃! i, s.Equivalent ((h i).spaceOver (r := r))) ∧
        ∃ θ : GramSpace r (S 0) ≃ₜ GramSpace r (S 1),
          (∀ p, (h 1).spaceOver.proj (θ p) = (h 0).spaceOver.proj p) ∧
          ∀ (g : Un ℂ r) p, θ (g • p) = conjUn g • θ p := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  have hd : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hkd : k + finrank ℝ ℂ + 1 = k + 3 := by rw [hd]
  have hne : A.Nonempty := Set.nonempty_coe_sort.1 ‹_›
  rw [boundaryInclusion, ← hc]
  obtain ⟨S, h, h₁, h₂⟩ := exists_two_classes c oB hA oA hAs hkd hne (by rwa [hd])
  refine ⟨S, h, h₁, fun r => ⟨(h₂ r).1, (h₂ r).2, ?_⟩⟩
  have h₃ : ∃ θ : GramSpace r (S 0) ≃ₜ GramSpace r (S 1),
      (∀ p, Pullback.fst _ (θ p) = Pullback.fst _ p) ∧
        ∀ (g : Un ℂ r) p, θ (g • p) = conjUn g • θ p := by
    rw [h₁]
    exact exists_conj_homeomorph oB hA oA hAs hkd (h 0) hne (by rwa [hd])
  exact h₃

/-- **Exercise V.6 for `Sp(n)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 294):
let `X` be a compact contractible manifold with boundary `B` of dimension `k + 6`, and let `Σ ⊆ B`
be a closed locally flat submanifold of dimension `k` which is an integral homology sphere. There
are two families `S 0` and `S 1 = ρ ∘ S 0`, `ρ` the reflection `(t, z) ↦ (-t, z)`, such that for
each `n = r + 2`:
* the `Sp(n)`-spaces `W(S 0)` and `W(S 1)` over `X`, with the isotropy types `Sp(n)` on `Σ`,
  `Sp(n - 1)` on `B - Σ` and `Sp(n - 2)` on `X - B`, are locally smooth;
* each locally smooth `Sp(n)`-space over `X` with these isotropy types is equivalent over `X` to
  exactly one of them. -/
theorem exercise_V_6_symplectic {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X (k + 5))
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 5))) (manifoldBoundary X (k + 5))]
    (oB : HomologicalOrientation (manifoldBoundary X (k + 5)) (EuclideanSpace ℝ (Fin (k + 5)))
      (k + 5))
    {A : Set (manifoldBoundary X (k + 5))} (hA : IsClosed A) [Nonempty A]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
    (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
    (hAs : Cech.IsIntCohomologySphere A k) (hflat : ∀ a ∈ A, IsLocallyFlatOfCodim k 5 A a) :
    ∃ (S : Fin 2 → C(X, gramCone ℍ[ℝ]))
      (h : ∀ i, IsGramFamily (boundaryInclusion X (k + 5)) A (S i)),
      S 1 = (coneIsometry (reflectE ℍ[ℝ])).comp (S 0) ∧
      ∀ r : ℕ, (∀ i, IsLocallySmooth (Un ℍ[ℝ] r) (GramSpace r (S i))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [MulAction (Un ℍ[ℝ] r) M]
          [ContinuousSMul (Un ℍ[ℝ] r) M]
          (s : SpaceOver (knotStructure ℍ[ℝ] r (boundaryInclusion X (k + 5)) A) M),
          IsLocallySmooth (Un ℍ[ℝ] r) M → ∃! i, s.Equivalent ((h i).spaceOver (r := r)) := by
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc, ⟨_⟩⟩ := hX.exists_collar_and_charts
  have hd : finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four
  rw [boundaryInclusion, ← hc]
  exact exists_two_classes c oB hA oA hAs (by rw [hd]) (Set.nonempty_coe_sort.1 ‹_›) (by rwa [hd])

end CompactTransformationGroups
