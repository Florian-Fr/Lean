module

public import TopComb.TransformationGroups.HalfDiskKnots.Acyclic
public import TopComb.TransformationGroups.HalfDiskKnots.BoundaryPart
public import TopComb.TransformationGroups.HalfDiskKnots.BoundaryRestriction
public import TopComb.TransformationGroups.KnotSpaceHalfBallInvariant
public import TopComb.TransformationGroups.KnotSpaceTransitive

/-!
# The manifolds `M(W)` over the half disk

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section VI.7,
pp. 336–337. Let `B` be the spherical part of the half disk `D₊^{k+4}` and `W^{k+1} ⊆ B` a connected
properly flat submanifold such that `W - ∂B` is orientable, and let `n ≥ 2`. Consider the
`O(n)`-spaces over `D₊^{k+4}` with orbit types `O(n)/O(n)` on `W`, `O(n)/O(n - 1)` on `B - W` and
`O(n)/O(n - 2)` off `B`, which are locally smooth manifolds with boundary the part over the flat
part `D^{k+3}`.

* `TopComb.IsProperlyFlat.exists_locallySmooth`: there is such a space `M(W)`;
* `TopComb.IsProperlyFlat.equivalent_of_locallySmooth`: any two are equivalent over `D₊^{k+4}`;
* `TopComb.IsProperlyFlat.exists_equivariantHomeomorph`: homeomorphisms of the pairs `(D₊^{k+4}, W)`
  lift to equivariant homeomorphisms;
* `TopComb.IsProperlyFlat.isLocallySmooth_boundary`: the boundary is a locally smooth `O(n)`-space
  over `D^{k+3}` with fixed point set `∂W`;
* `TopComb.IsProperlyFlat.boundary_equivalent` (`k ≥ 1`, `∂W` connected) and
  `TopComb.IsProperlyFlat.exists_boundary_equivariantHomeomorph` (`k = 0`): the boundary is
  equivalent to each such space;
* `TopComb.IsProperlyFlat.isModCohomologyDisk`, `TopComb.IsProperlyFlat.isAcyclic`: if `W` is mod 2
  acyclic then so is `M(W)`, and if `W` is acyclic and `n` is even then `M(W)` is acyclic.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section VI.7, pp. 336–337.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module Metric TauCeti

namespace TopComb

open AlexanderDuality UpperBall

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

namespace IsProperlyFlat

variable {k : ℕ} {W : Set (UpperBall (k + 1 + 2))} (hW : IsProperlyFlat k W) {n : ℕ} (hn : 2 ≤ n)
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']

include hW

/-- **Local smoothness in terms of the invariants**: a space equivalent to `W(S)` is a locally
smooth manifold with boundary the part over the flat part exactly when all invariants are `±1`. -/
theorem locallySmooth_iff [ConnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) (double W)]
    (oB : HomologicalOrientation (DoubleSphere (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1 + 2)))
      (k + 1 + 2))
    (oA : HomologicalOrientation (double W) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))
    {S : C(UpperBall (k + 1 + 2), gramCone)} (h : IsGramFamily (cap _) W S)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (e : s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n)))) :
    IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _) ↔
      ∀ a, IsUnit (hW.doubleDegree oB oA h a) := by
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  constructor
  · intro hs
    refine hW.isUnit_doubleDegree hn oB oA h fun p hp => ?_
    exact e.symm.exists_isLinearSlice (fun w hw => hs.1 w fun hw' => hp (by
      rwa [mem_preimage, hw] at hw')) (w := p) rfl
  · intro hu
    refine ⟨fun w hw => e.exists_isLinearSlice (fun p hp =>
      hW.exists_isLinearSlice_of_isUnit hn oB oA h hu p fun hp' => hw ?_) rfl, fun w hw => ?_⟩
    · rw [mem_preimage, ← hp]
      exact hp'
    · obtain ⟨θ, hθ⟩ := e
      have hθ' (p) : s.proj (θ.symm p) = Pullback.fst _ p := by
        rw [← hθ, θ.apply_symm_apply]
        rfl
      obtain ⟨F, hF⟩ := hW.exists_isLinearBoundarySlice oB oA hn h hu (θ w) (by
        rw [← hθ', θ.symm_apply_apply]
        exact hw)
      have h₁ := hF.map θ.symm (B' := s.proj ⁻¹' flat _) fun p => by
        rw [mem_preimage, hθ']
        rfl
      rw [θ.symm_apply_apply] at h₁
      exact ⟨_, h₁⟩

section Orientable

variable [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(W \ flat (k + 1 + 2))]
  (o : HomologicalOrientation ↥(W \ flat (k + 1 + 2)) (EuclideanSpace ℝ (Fin (k + 1))) (k + 1))

include o hn

/-- **Existence of** `M(W)` (Bredon, *Introduction to Compact Transformation Groups*, Section VI.7
(p. 336)): there is an `O(n)`-space over the half disk with the orbit types given by `W` which is a
compact locally smooth manifold with boundary the part over the flat part. -/
theorem exists_locallySmooth [ConnectedSpace W] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : MulAction (orthogonalGroup (Fin n) ℝ) M)
      (_ : ContinuousSMul (orthogonalGroup (Fin n) ℝ) M)
      (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M),
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _) := by
  obtain ⟨_, ⟨oA⟩⟩ := hW.exists_orientation_double o
  obtain ⟨oB⟩ := nonempty_orientation_sphere k
  obtain ⟨S, h, hu⟩ := hW.exists_isGramFamily_isUnit oB oA
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  exact ⟨GramSpace hn S, inferInstance, this, inferInstance, inferInstance, inferInstance,
    gramSpaceOver hn S (h.knotStructure_eq (n := n)),
    (hW.locallySmooth_iff hn oB oA h _ ⟨.refl _ _, fun _ => rfl⟩).2 hu⟩

/-- **Uniqueness of** `M(W)` **over the half disk** (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.7 (p. 336)): any two locally smooth `O(n)`-spaces over the half disk with the
orbit types given by `W` are equivalent over the half disk. -/
theorem equivalent_of_locallySmooth [ConnectedSpace W]
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M')
    (hs' : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M' (s'.proj ⁻¹' flat _)) :
    s.Equivalent s' := by
  obtain ⟨_, ⟨oA⟩⟩ := hW.exists_orientation_double o
  obtain ⟨oB⟩ := nonempty_orientation_sphere k
  obtain ⟨S, h, e⟩ := hW.exists_family hn o s
  obtain ⟨S', h', e'⟩ := hW.exists_family hn o s'
  exact (e.trans (hW.gramSpaceOver_equivalent hn oB oA h h'
    ((hW.locallySmooth_iff hn oB oA h s e).1 hs)
    ((hW.locallySmooth_iff hn oB oA h' s' e').1 hs'))).trans e'.symm

/-- **Homeomorphisms of the pairs lift**: let `Φ` be a homeomorphism of the half disk that preserves
the spherical part and the flat part and carries `W` to `W'`. Locally smooth `O(n)`-spaces with the
orbit types given by `W` and `W'` are equivalent over `Φ`. -/
theorem exists_equivariantHomeomorph [ConnectedSpace W] {W' : Set (UpperBall (k + 1 + 2))}
    (Φ : UpperBall (k + 1 + 2) ≃ₜ UpperBall (k + 1 + 2)) (hΦW : ∀ x, Φ x ∈ W' ↔ x ∈ W)
    (hΦc : ∀ x, Φ x ∈ cap _ ↔ x ∈ cap _) (hΦf : ∀ x, Φ x ∈ flat _ ↔ x ∈ flat _)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (cap (k + 1 + 2)) W') M')
    (hs' : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M' (s'.proj ⁻¹' flat _)) :
    ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) M M',
      ∀ w, s'.proj (θ w) = Φ (s.proj w) := by
  let t : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M' := s'.transfer Φ.symm fun x => by
    unfold knotStructure
    rw [← hΦW, ← hΦc, Φ.apply_symm_apply]
  have ht : t.proj ⁻¹' flat _ = s'.proj ⁻¹' flat _ := by
    ext w
    rw [mem_preimage, mem_preimage, ← hΦf]
    change Φ (Φ.symm _) ∈ _ ↔ _
    rw [Φ.apply_symm_apply]
    rfl
  obtain ⟨θ, hθ⟩ := hW.equivalent_of_locallySmooth hn o s hs t (ht ▸ hs')
  exact ⟨θ, fun w => Φ.symm_apply_eq.1 (hθ w)⟩

/-- **Mod 2 acyclicity** (Bredon, *Introduction to Compact Transformation Groups*, Section VI.7
(p. 337)): if `W` is mod 2 acyclic, then so is each `O(n)`-space over the half disk with the orbit
types given by `W`. Local smoothness is not used. -/
theorem isModCohomologyDisk (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hAc : Cech.IsModCohomologyDisk 2 W ∅ 0) : Cech.IsModCohomologyDisk 2 M ∅ 0 := by
  obtain ⟨S, h, θ, -⟩ := hW.exists_family hn o s
  exact (GramSpace.isModCohomologyDisk (hn := hn) isClosed_cap hW.isClosed hW.subset_cap h
    hAc).of_homeomorph θ.toHomeomorph.symm preimage_empty

/-- **Integral acyclicity for even** `n` (Bredon, *Introduction to Compact Transformation Groups*,
Section VI.7 (p. 337)): if `W` is acyclic and `n` is even, then each `O(n)`-space over the half disk
with the orbit types given by `W` is acyclic. Local smoothness is not used. -/
theorem isAcyclic (he : Even n) (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hAc : Cech.IsAcyclic W) : Cech.IsAcyclic M := by
  obtain ⟨S, h, θ, -⟩ := hW.exists_family hn o s
  exact (GramSpace.isAcyclic (hn := hn) isClosed_cap hW.isClosed hW.subset_cap he h
    hAc).of_homeomorph θ.toHomeomorph.symm

end Orientable

/-! ### The boundary -/

/-- **The boundary of an** `O(n)`-**space over the half disk** as an `O(n)`-space over the disk
`D^{k+3}`, with orbit types `O(n)/O(n)` on `∂W`, `O(n)/O(n - 1)` on `S^{k+2} - ∂W` and
`O(n)/O(n - 2)` on the interior of the disk. -/
def boundarySpace (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M) :
    SpaceOver (knotStructure n (range (flatBallCollar k).bottom)
      ((flatBallCollar k).bottom '' rim W)) (s.part (flat _)) :=
  (s.restrict (flat _)).transfer (flatHomeomorph _) fun x => by
    unfold knotStructure
    rw [hW.mem_image_flatBallCollar, mem_range_closedBallCollar, ← flatIncl_mem_cap,
      flatIncl_flatHomeomorph]

omit [T2Space M] in
theorem flatIncl_boundarySpace_proj (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (w : s.part (flat _)) : flatIncl _ ((hW.boundarySpace s).proj w) = s.proj w :=
  flatIncl_flatHomeomorph _

omit hW in
/-- **The boundary of** `M(W)` **is locally smooth.** -/
theorem isLocallySmooth_boundary (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _)) :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (s.part (flat _)) :=
  IsLocallySmoothWithBoundary.isLocallySmooth_boundary (P := s.part (flat _)) hs

omit hW in
/-- The charts of the interior of the disk `D^{k+3}`. -/
@[implicit_reducible]
def chartedSpaceInteriorFlat (k : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin (k + 3)))
    ↥(range (flatBallCollar k).bottom)ᶜ :=
  have : Nonempty ↥(range (flatBallCollar k).bottom)ᶜ :=
    ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, fun h =>
      zero_ne_one (norm_zero.symm.trans (mem_range_closedBallCollar.1 h))⟩⟩
  (isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ (Fin (k + 1 + 2))))
    |>.singletonChartedSpace

attribute [local instance] chartedSpaceInteriorFlat contractibleSpace_closedBall_one

omit hW in
theorem nonempty_orientation_rimSphere (k : ℕ) :
    Nonempty (HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1)
      (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := k + 2) (by omega)
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin

include hn in
/-- **The boundary of** `M(W)` **is** `M(∂W)` (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.7 (p. 336)), `k ≥ 1`: if `∂W` is a connected orientable manifold, then the
boundary of `M(W)` is equivalent over `D^{k+3}` to each locally smooth `O(n)`-space over `D^{k+3}`
with the orbit types given by `∂W`. -/
theorem boundary_equivalent (hk : k ≠ 0) [ConnectedSpace (rim W)]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) (rim W)]
    (oA : HomologicalOrientation (rim W) (EuclideanSpace ℝ (Fin k)) k)
    (s : SpaceOver (knotStructure n (cap (k + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (range (flatBallCollar k).bottom)
      ((flatBallCollar k).bottom '' rim W)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    (hW.boundarySpace s).Equivalent s' := by
  obtain ⟨oB⟩ := nonempty_orientation_rimSphere k
  have h₁ := isLocallySmooth_boundary s hs
  have hf := (((flatBallCollar k).isLocallySmooth_iff oB hW.isClosed_rim oA hn
    (hW.boundarySpace s)).1 h₁).1
  obtain ⟨-, S, h, -, hu⟩ :=
    (flatBallCollar k).exists_locallySmooth_classes oB hW.isClosed_rim oA hn hk hf
  have hc : 2 ^ (Nat.card (ConnectedComponents (rim W)) - 1) = 1 := by
    rw [Nat.card_unique, Nat.sub_self, pow_zero]
  obtain ⟨i, hi, -⟩ := hu _ (hW.boundarySpace s) h₁
  obtain ⟨j, hj, -⟩ := hu _ s' hs'
  obtain rfl : i = j := by
    have := (finCongr hc).injective.subsingleton
    exact Subsingleton.elim _ _
  exact hi.trans hj.symm

end IsProperlyFlat

/-- **The boundary of** `M(W)` **is** `M(∂W)` (Bredon, *Introduction to Compact Transformation
Groups*, Section VI.7 (p. 336)), `k = 0`: here `∂W` is a finite set of points of `S²`, and the
boundary of `M(W)` is equivalent as an `O(n)`-space, over a homeomorphism of `D³`, to each locally
smooth `O(n)`-space over `D³` with the orbit types given by `∂W`. -/
theorem IsProperlyFlat.exists_boundary_equivariantHomeomorph {W : Set (UpperBall (0 + 1 + 2))}
    (hW : IsProperlyFlat 0 W) {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [MulAction (orthogonalGroup (Fin n) ℝ) M']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M']
    (s : SpaceOver (knotStructure n (cap (0 + 1 + 2)) W) M)
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) M (s.proj ⁻¹' flat _))
    (s' : SpaceOver (knotStructure n (range (flatBallCollar 0).bottom)
      ((flatBallCollar 0).bottom '' rim W)) M')
    (hs' : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) M') :
    ∃ (Φ : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1 + 2))) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1 + 2))) 1)
      (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part (flat _)) M'),
      ∀ w, s'.proj (θ w) = Φ ((hW.boundarySpace s).proj w) := by
  obtain ⟨_⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) (rim W)) := by
    refine nonempty_chartedSpace_of_isLocallyEuclidean (Cech.isLocallyEuclidean_iff.2 fun a => ?_)
    obtain ⟨φ, hφ, hφW, hφf, hφa⟩ := hW.boundary _ a.2 (flatIncl_mem_flat _)
    refine ⟨_, isOpenEmbedding_zeroSection (isOpenEmbedding_rimChart hφ hφf)
      (rimChart_mem_rim hφf hφW), 0, Subtype.ext ?_⟩
    refine (flatBallCollar 0).isClosedEmbedding_bottom.injective (isEmbedding_flatIncl.injective ?_)
    exact (flatIncl_rimChart hφf _).trans hφa
  have := discreteTopology_of_chartedSpace_zero (rim W)
  have := isCompact_iff_compactSpace.1 hW.isClosed_rim.isCompact
  have : Finite (rim W) := finite_of_compact_of_discrete
  obtain ⟨oB⟩ := nonempty_orientation_rimSphere 0
  obtain ⟨oA⟩ := nonempty_orientation_points (rim W)
  exact (flatBallCollar 0).exists_equivariantHomeomorph_points hW.isClosed_rim oB oA hn
    (hW.boundarySpace s) (isLocallySmooth_boundary s hs) s' hs'

end TopComb
