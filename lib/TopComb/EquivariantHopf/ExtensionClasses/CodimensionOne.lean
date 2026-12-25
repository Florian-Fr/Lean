module

public import Mathlib.GroupTheory.Nilpotent
public import TopComb.EquivariantHopf.ExtensionClasses.FixedCharts
public import TopComb.EquivariantHopf.ExtensionClasses.ManifoldPairs
public import TopComb.EquivariantHopf.ExtensionClasses.OrbitTypes
public import TopComb.EquivariantRetracts.SmoothManifolds
public import TopComb.EulerCharacteristicBundles.BundleRetracts

/-!
# The condition (5.25) for actions on manifolds

Let a compact Lie group `G` act locally smoothly on `X`, for example smoothly on a closed manifold.
For `H` in `Φ(G, X, Y)` let `X^H` be a closed oriented manifold of dimension `n(H) = m(H) + 1` on
whose orientation `W(H)` acts as on the generator of `H^{n(H)}(Y^H; ℤ)`. The condition (5.25) for
`H` holds if `N(H) ∩ K ≠ H` for the isotropy groups `K = G_z` of those points `z ∈ X^{>H}` at which
`X^K` has codimension one in `X^H`. A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, Remark 5.6, p. 107.

* `TopComb.CodimensionOneCondition`: the condition (5.25') of the remark for one subgroup;
  `TopComb.CodimensionOneCondition.of_isNilpotent`: it holds for nilpotent groups.
* `TopComb.CellExtensionAssumptions.orbitInjective_of_codimensionOne`: the condition (5.25) follows.
* `TopComb.CellExtensionAssumptions.isGHomotopic_iff_of_codimensionOne`: the classification of
  `G`-maps by their classes on the fixed point sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology Module MulAction

namespace TopComb

/-- A closed topological manifold is a Euclidean neighbourhood retract. -/
theorem isENR_of_chartedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [SecondCountableTopology M] : IsENR M := by
  have h (x : M) : IsLocallyEuclideanAt x (finrank ℝ E) := isLocallyEuclideanAt_of_chartedSpace x
  choose φ hφ hxφ using h
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : M ↦ range (φ x))
    fun x ↦ (hφ x).isOpen_range
  have : Countable T := hT.to_subtype
  refine IsENR.of_countable_isOpen_cover (U := fun x : T ↦ range (φ x))
    (fun x ↦ (hφ x).isOpen_range) ?_ (fun x ↦ ?_) (n := finrank ℝ E) fun x ↦ ?_
  · rw [← biUnion_eq_iUnion T fun x _ ↦ range (φ x), hTu]
    exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x, hxφ x⟩
  · refine IsENR.of_homeomorph (X := EuclideanSpace ℝ (Fin (finrank ℝ E))) (.inr ?_)
      (hφ x).isEmbedding.toHomeomorph
    exact ⟨_, id, univ, id, .id, isOpen_univ, subset_univ _, continuousOn_id, fun _ ↦ rfl⟩
  · exact (hφ x).isEmbedding.toHomeomorph.symm.isEmbedding.hasCoveringDimLE
      (hasCoveringDimLE_euclideanSpace _)

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : Type} [MulAction G X]
  [TopologicalSpace X]

/-- **The condition (5.25')** of Remark 5.6, p. 107, for a subgroup `H`: let `z ∈ X^{>H}` have the
isotropy group `K = G_z`. If `X^H` and `X^K` are locally Euclidean at `z` of dimensions `d + 1` and
`d`, then `N(H) ∩ K ≠ H`. -/
def CodimensionOneCondition (X : Type) [MulAction G X] [TopologicalSpace X] (H : Subgroup G) :
    Prop :=
  ∀ z : fixedPoints H X, (z : X) ∈ fixedAbove H X → ∀ d, IsLocallyEuclideanAt z (d + 1) →
    IsLocallyEuclideanAt (⟨z, fun k ↦ k.2⟩ : fixedPoints (stabilizer G (z : X)) X) d →
      Subgroup.normalizer (H : Set G) ⊓ stabilizer G (z : X) ≠ H

omit [TopologicalSpace G] in
/-- The condition (5.25') holds for the actions of nilpotent groups. -/
theorem CodimensionOneCondition.of_isNilpotent [Group.IsNilpotent G] (H : Subgroup G) :
    CodimensionOneCondition X H := by
  intro z hz _ _ _ h
  have hlt : H < stabilizer G (z : X) :=
    lt_of_le_of_ne (le_stabilizer_of_mem_fixedPoints z) (Ne.symm hz.2)
  have h1 := Group.normalizerCondition_of_isNilpotent (G := stabilizer G (z : X))
    (H.subgroupOf (stabilizer G (z : X)))
    (lt_top_iff_ne_top.2 fun h ↦ hlt.not_ge (Subgroup.subgroupOf_eq_top.1 h))
  obtain ⟨g, hg, hgH⟩ := IsConcreteLE.exists_of_lt h1
  refine hgH (Subgroup.mem_subgroupOf.2 (h.le ⟨Subgroup.mem_normalizer_iff.2 fun k ↦ ?_, g.2⟩))
  have hle := le_stabilizer_of_mem_fixedPoints z
  constructor
  · intro hk
    exact Subgroup.mem_subgroupOf.1
      ((Subgroup.mem_normalizer_iff.1 hg ⟨k, hle hk⟩).1 (Subgroup.mem_subgroupOf.2 hk))
  · intro hk
    have hkK : k ∈ stabilizer G (z : X) := by
      have h1 := mul_mem (mul_mem (inv_mem g.2) (hle hk)) g.2
      rwa [show (g : G)⁻¹ * (g * k * (g : G)⁻¹) * g = k by group] at h1
    exact Subgroup.mem_subgroupOf.1
      ((Subgroup.mem_normalizer_iff.1 hg ⟨k, hkK⟩).2 (Subgroup.mem_subgroupOf.2 hk))

/-- The fixed point sets of a compact Hausdorff space with a continuous action are compact. -/
theorem compactSpace_fixedPoints_of_subgroup [ContinuousSMul G X] [T2Space X] [CompactSpace X]
    (H : Subgroup G) : CompactSpace (fixedPoints H X) :=
  isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_subgroup (X := X) H).isCompact

namespace CellExtensionAssumptions

variable [IsTopologicalGroup G] [ContinuousSMul G X] [T2Space X] [CompactSpace G]
  [T2Space G] [FiniteFixedOrbits G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {m : Subgroup G → ℕ}
  (A : CellExtensionAssumptions K Y m) (O : TargetOrientations X Y m)

/-- **Remark 5.6, p. 107, for one subgroup.** Let the compact Lie group `G` act locally smoothly on
`X`. For `H` in `Φ(G, X, Y)` let `X^H` be a closed manifold of dimension `n(H)` with an orientation
on which `W(H)` acts as on the generator `O_H`: for `w ∈ W(H)` the class of the point `w x` in
`H^{n(H)}(X^H; ℤ)` is mapped by `w^*` to `e_H(w)` times the class of `x`. If `H` satisfies the
condition (5.25'), then it satisfies the condition (5.25). -/
theorem orbitInjective_of_codimensionOne (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (H : weylSupport X Y (fun H ↦ m H + 1))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompactSpace (fixedPoints H.1 X)] [SecondCountableTopology (fixedPoints H.1 X)]
    [ChartedSpace E (fixedPoints H.1 X)]
    (OX : HomologicalOrientation (fixedPoints H.1 X) E (m H + 1)) (hn : finrank ℝ E = m H + 1)
    (hε : ∀ (w : NormalizerQuotient H.1) (x : fixedPoints H.1 X),
      integralPullback (translation (fixedPoints H.1 X) w) (m H + 1)
        (pointCohomologyClass OX hn (w • x)) =
          ((orientationSign (G := NormalizerQuotient H.1) (O H) w : ℤˣ) : ℤ) •
            pointCohomologyClass OX hn x)
    (hcod : CodimensionOneCondition X H.1) :
    OrbitInjective K (isClosed_of_mem H) H.2.2 (A.dim_le H H.2.1.1 H.2.2) (O H) := by
  have hHc := isClosed_of_mem H
  have : Finite (NormalizerQuotient H.1) := H.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := Fintype.ofFinite (NormalizerQuotient H.1)
  have := ChartedSpace.locallyPathConnectedSpace E (fixedPoints H.1 X)
  refine (closedOrbitComplex K hHc).absoluteForgetClass_injective_of_transitive
    (univ_subset_closedOrbitComplex K hHc (A.dim_le H H.2.1.1 H.2.2)) (A.cyclicTarget H) (O H)
    (stabilizer_closedOrbitComplex H.1) OX hn (hX.isClosed_fixedAbove hHc)
    (hX.isENR_fixedAbove hHc (isENR_of_chartedSpace E _)) hε fun x hx y hy hxy ↦ ?_
  refine hX.exists_joinedIn_fixedAbove hG hHc (fun z hz d h1 h2 ↦ ?_) hx hy hxy
  by_contra hcon
  push Not at hcon
  refine hcod z hz d h1 h2 (le_antisymm (fun g hg ↦ hcon g hg.1 hg.2) (le_inf ?_ ?_))
  · exact Subgroup.le_normalizer
  · exact le_stabilizer_of_mem_fixedPoints z

attribute [local instance] compactSpace_fixedPoints_of_subgroup

include A in
/-- **Remark 5.6, p. 107, classification.** Let the compact Lie group `G` act locally smoothly on
the compact space `X` with finite orbit type. For all `H` in `Φ(G, X, Y)` let `X^H` be a manifold of
dimension `n(H)` with an orientation on which `W(H)` acts as on the generator `O_H`, and let the
condition (5.25') hold. Two `G`-maps `f₁, f₂ : X → Y` are `G`-homotopic if and only if
`(f₁^H)^* O_H = (f₂^H)^* O_H` for all `H` in `Φ(G, X, Y)`. -/
theorem isGHomotopic_iff_of_codimensionOne (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    [CompactSpace X] [SecondCountableTopology X]
    [∀ H : weylSupport X Y (fun H ↦ m H + 1),
      ChartedSpace (EuclideanSpace ℝ (Fin (m H + 1))) (fixedPoints H.1 X)]
    (OX : ∀ H : weylSupport X Y (fun H ↦ m H + 1),
      HomologicalOrientation (fixedPoints H.1 X) (EuclideanSpace ℝ (Fin (m H + 1))) (m H + 1))
    (hε : ∀ (H : weylSupport X Y (fun H ↦ m H + 1)) (w : NormalizerQuotient H.1)
      (x : fixedPoints H.1 X), integralPullback (translation (fixedPoints H.1 X) w) (m H + 1)
        (pointCohomologyClass (OX H) finrank_euclideanSpace_fin (w • x)) =
          ((orientationSign (G := NormalizerQuotient H.1) (O H) w : ℤˣ) : ℤ) •
            pointCohomologyClass (OX H) finrank_euclideanSpace_fin x)
    (hcod : ∀ H : weylSupport X Y (fun H ↦ m H + 1), CodimensionOneCondition X H.1)
    (f₁ f₂ : GMap G X Y) : IsGHomotopic G f₁.1 f₂.1 ↔
      ∀ H : weylSupport X Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator := by
  refine A.isGHomotopic_iff O hfin (fun H ↦ ?_) f₁ f₂
  exact A.orbitInjective_of_codimensionOne O hG hX H (OX H) finrank_euclideanSpace_fin (hε H)
    (hcod H)

end CellExtensionAssumptions

end TopComb
