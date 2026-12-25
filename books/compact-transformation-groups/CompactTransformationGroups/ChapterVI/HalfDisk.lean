module

public import TopComb.TransformationGroups.HalfDiskKnots.Theorems

/-!
# `O(n)`-manifolds with boundary over the half disk: Section VI.7

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Section VI.7, pp. 336–337, on the manifolds `M^{2n+k+1}(W^{k+1})` with boundary.

Encodings. The half disk `D₊^{k+4} = {x ∈ D^{k+4} | x_{k+4} ≥ 0}` is
`TopComb.UpperBall (k + 1 + 2)`. Its spherical part `B = S^{k+3} ∩ D₊^{k+4}` is
`TopComb.UpperBall.cap`, and the disk `D^{k+3}`, the part with `x_{k+4} = 0`, is
`TopComb.UpperBall.flat`, with the inclusion `TopComb.UpperBall.flatIncl : D^{k+3} → D₊^{k+4}`.

*The submanifold* `W^{k+1} ⊆ B`, transverse to `∂B = S^{k+2}`, is given by
`TopComb.IsProperlyFlat k W`: `W` is closed; at a point of `W - ∂B` there is an open embedding of
`ℝ^{k+1} × ℂ` in `B - ∂B` in which `W` is `ℝ^{k+1} × 0`; at a point of `W ∩ ∂B` there is an open
embedding of `(ℝᵏ × [0, ∞)) × ℂ` in `B` in which `W` is `(ℝᵏ × [0, ∞)) × 0` and `∂B` is
`(ℝᵏ × 0) × ℂ`. The orientation of `W` is a homological orientation of the manifold `W - ∂B`. The
boundary `∂W = W ∩ ∂B` is `TopComb.IsProperlyFlat.rim W`, a subset of the sphere `S^{k+2}`.

*The manifold* `M(W)` is an `O(n)`-space `s : TopComb.SpaceOver (TopComb.knotStructure n B W) M`
over the half disk, with orbit types `O(n)/O(n)` on `W`, `O(n)/O(n - 1)` on `B - W` and
`O(n)/O(n - 2)` off `B`. It is an `O(n)`-manifold with boundary the part over `D^{k+3}` in the
topological sense, `TopComb.IsLocallySmoothWithBoundary`: there is a linear slice `≅ ℝᵐ` at each
point which is not over `D^{k+3}`, and a linear slice `≅ ℝᵐ × [0, ∞)`, with the points over
`D^{k+3}` corresponding to `ℝᵐ × 0`, at each point over `D^{k+3}`.

*Acyclicity* is acyclicity for Čech cohomology, `TopComb.Cech.IsModCohomologyDisk 2 _ ∅ 0` mod 2 and
`TopComb.Cech.IsAcyclic` over the integers.

* Existence: `section_VI_7_half_disk`.
* Uniqueness: `section_VI_7_half_disk_unique`, over the half disk, and
  `section_VI_7_half_disk_unique_pairs`, over homeomorphisms of the pairs `(D₊^{k+4}, W)`.
* The boundary: `section_VI_7_half_disk_boundary`, the boundary is a locally smooth `O(n)`-space
  over `D^{k+3}` with the orbit types given by `∂W`; `section_VI_7_half_disk_boundary_equivalent`
  (`k ≥ 1`) and `section_VI_7_half_disk_boundary_points` (`k = 0`), it is `M(∂W)`.
* Acyclicity: `section_VI_7_half_disk_acyclic`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TopComb.UpperBall TopComb.IsProperlyFlat TauCeti

namespace CompactTransformationGroups

variable {k : ℕ} {W : Set (UpperBall (k + 1 + 2))} {n : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']

section Orientable

variable (hW : IsProperlyFlat k W)
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(W \ flat (k + 1 + 2))]
  (o : HomologicalOrientation ↥(W \ flat (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))
  (hn : 2 ≤ n)

include hW o hn

/-- **The manifolds** `M(W)` **over the half disk, existence** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.7 (p. 336)). Let `W^{k+1} ⊂ B = S^{k+3} ∩ D₊^{k+4}` be a
connected orientable submanifold transverse to `∂B = S^{k+2}`, and let `n ≥ 2`. There is a compact
`O(n)`-manifold `M(W)` with boundary whose orbit space is `D₊^{k+4}`, such that `∂M(W)` corresponds
to `D^{k+3}`, the singular orbits to `B` and the fixed points to `W`. -/
theorem section_VI_7_half_disk [ConnectedSpace W] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
      (_ : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M)
      (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M),
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _) :=
  hW.exists_locallySmooth hn o

/-- **The manifolds** `M(W)` **over the half disk, uniqueness** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.7 (p. 336)). In the situation of `section_VI_7_half_disk` any two
`O(n)`-manifolds with boundary corresponding to `(D₊^{k+4}, W)` are equivalent, by an equivariant
homeomorphism over the identity of `D₊^{k+4}`. -/
theorem section_VI_7_half_disk_unique [ConnectedSpace W]
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M')
    (hs' : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M' (s'.proj ⁻¹' flat _)) :
    s.Equivalent s' :=
  hW.equivalent_of_locallySmooth hn o s hs s' hs'

/-- **The manifolds** `M(W)` **and homeomorphisms of the pairs** (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.7 (p. 336)). Let `Φ` be a homeomorphism of `D₊^{k+4}` that
preserves `B` and `D^{k+3}` and carries `W` to `W'`. There is an equivariant homeomorphism
`M(W) ≅ M(W')` over `Φ`. -/
theorem section_VI_7_half_disk_unique_pairs [ConnectedSpace W] {W' : Set (UpperBall (k + 1 + 2))}
    (Φ : UpperBall (k + 1 + 2) ≃ₜ UpperBall (k + 1 + 2)) (hΦW : ∀ x, Φ x ∈ W' ↔ x ∈ W)
    (hΦc : ∀ x, Φ x ∈ cap _ ↔ x ∈ cap _) (hΦf : ∀ x, Φ x ∈ flat _ ↔ x ∈ flat _)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (cap (k + 1 + 2)) W') M')
    (hs' : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M' (s'.proj ⁻¹' flat _)) :
    ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) M M',
      ∀ w, s'.proj (θ w) = Φ (s.proj w) :=
  hW.exists_equivariantHomeomorph hn o Φ hΦW hΦc hΦf s hs s' hs'

/-- **Acyclicity of** `M(W)` (Bredon, *Introduction to Compact Transformation Groups*, Section VI.7
(p. 337)). If `W` is mod 2 acyclic, then so is `M(W)`; if `W` is acyclic over the integers and `n`
is even, then so is `M(W)`. This holds for each `O(n)`-space over the half disk with the orbit types
given by `W`; local smoothness is not a hypothesis. -/
theorem section_VI_7_half_disk_acyclic (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M) :
    (Cech.IsModCohomologyDisk 2 W ∅ 0 → Cech.IsModCohomologyDisk 2 M ∅ 0) ∧
      (Even n → Cech.IsAcyclic W → Cech.IsAcyclic M) :=
  ⟨hW.isModCohomologyDisk hn o s, fun he => hW.isAcyclic hn o he s⟩

end Orientable

/-! ### The boundary -/

/-- **The boundary of** `M(W)` (Bredon, *Introduction to Compact Transformation Groups*, Section
VI.7 (p. 336)). The boundary of an `O(n)`-manifold with boundary corresponding to `(D₊^{k+4}, W)` is
a locally smooth `O(n)`-space over `D^{k+3}` with orbit types `O(n)/O(n)` on `∂W`, `O(n)/O(n - 1)`
on `S^{k+2} - ∂W` and `O(n)/O(n - 2)` on the interior of `D^{k+3}`, and its projection is the
restriction of the projection of `M(W)`. -/
theorem section_VI_7_half_disk_boundary (hW : IsProperlyFlat k W)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _)) :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (s.part (flat _)) ∧
      ∃ t : SpaceOver (knotStructure n (range (flatBallCollar k).bottom)
        ((flatBallCollar k).bottom '' rim W)) (s.part (flat _)),
        ∀ w, flatIncl _ (t.proj w) = s.proj w :=
  ⟨isLocallySmooth_boundary s hs, hW.boundarySpace s, hW.flatIncl_boundarySpace_proj s⟩

/-- **The boundary of** `M(W)` **is** `M(∂W)`, `k ≥ 1` (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.7 (p. 336), with Theorem V.10.2 (p. 285)). If `∂W` is a connected
orientable manifold, then `∂M(W)` is equivalent over `D^{k+3}` to each locally smooth `O(n)`-space
`M(∂W)` over `D^{k+3}` with the orbit types given by `∂W`. -/
theorem section_VI_7_half_disk_boundary_equivalent (hW : IsProperlyFlat k W) (hn : 2 ≤ n)
    (hk : k ≠ 0) [ConnectedSpace (rim W)] [ChartedSpace (EuclideanSpace ℝ (Fin k)) (rim W)]
    (oA : HomologicalOrientation (rim W) (EuclideanSpace ℝ (Fin k)) k)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (range (flatBallCollar k).bottom)
      ((flatBallCollar k).bottom '' rim W)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part (flat _)) M',
      ∀ w, flatIncl _ (s'.proj (θ w)) = s.proj w := by
  obtain ⟨θ, hθ⟩ := hW.boundary_equivalent hn hk oA s hs s' hs'
  exact ⟨θ, fun w => (congrArg _ (hθ w)).trans (hW.flatIncl_boundarySpace_proj s w)⟩

/-- **The boundary of** `M(W)` **is** `M(∂W)`, `k = 0` (Bredon, *Introduction to Compact
Transformation Groups*, Section VI.7 (p. 336), with Theorem V.10.3 (p. 285)). Here `∂W` is a finite
set of points of `S²`, and `∂M(W)` is equivalent, by an equivalence over a homeomorphism `Φ` of
`D³`, to each locally smooth `O(n)`-space `M(∂W)` over `D³` with the orbit types given by `∂W`. -/
theorem section_VI_7_half_disk_boundary_points {W : Set (UpperBall (0 + 1 + 2))}
    (hW : IsProperlyFlat 0 W) (hn : 2 ≤ n) (s : SpaceOver (knotStructure n (cap (0 + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (range (flatBallCollar 0).bottom)
      ((flatBallCollar 0).bottom '' rim W)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    ∃ (Φ : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1 + 2))) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1 + 2))) 1)
      (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part (flat _)) M'),
      ∀ w, flatIncl _ (Φ.symm (s'.proj (θ w))) = s.proj w := by
  obtain ⟨Φ, θ, hθ⟩ := hW.exists_boundary_equivariantHomeomorph hn s hs s' hs'
  refine ⟨Φ, θ, fun w => ?_⟩
  rw [hθ, Φ.symm_apply_apply]
  exact hW.flatIncl_boundarySpace_proj s w

end CompactTransformationGroups
