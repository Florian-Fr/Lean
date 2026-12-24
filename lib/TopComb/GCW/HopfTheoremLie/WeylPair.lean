module

public import TopComb.GCW.HopfTheoremLie.Gluing
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.IsotropyStrata

/-!
# The pair `(X^H, X^{>H})` for a closed subgroup of a compact Lie group

Let `H` be a closed subgroup of a compact Lie group `G`, or more generally of a compact group with
the property `TopComb.FiniteFixedOrbits`, and `X` a `G`-complex. The fixed set `X^H` is a complex
for the group `WH = NH/H` (T. tom Dieck, *Transformation Groups*, II(1.14)), and for a subcomplex
`A` of `X` the pair `(X^H, A^H)` is a relative `WH`-complex. If `WH` is finite, its topology is
discrete.

* `TopComb.discreteTopology_normalizerQuotient`: `WH` is discrete if it is finite.
* `TopComb.RelGCWComplex.closedWeylPair`: the relative `WH`-complex `(C^H, D^H)` in `X^H`.
* `TopComb.RelGCWComplex.IsSubcomplex.closedWeylRel`: the relative `WH`-complex `(X^H, A^H)`.
* `TopComb.RelGCWComplex.IsSubcomplex.isZero_integralCohomology_of_isClosed`: `H^q(A^H; ℤ) = 0` for
  `q > dim A^H`, if `WH` is finite.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X] (H : Subgroup G)

/-- The action of `WH` on `X^H` is continuous. -/
instance continuousSMul_weylFixedPoints :
    ContinuousSMul (NormalizerQuotient H) (MulAction.fixedPoints H X) :=
  continuousSMul_weyl

variable {H}

/-- If `WH` is finite, for a closed subgroup `H`, then `WH` is discrete. -/
theorem discreteTopology_normalizerQuotient (hH : IsClosed (H : Set G))
    [Finite (NormalizerQuotient H)] : DiscreteTopology (NormalizerQuotient H) := by
  have : IsClosed (H.subgroupOf (Subgroup.normalizer (H : Set G)) :
      Set (Subgroup.normalizer (H : Set G))) := hH.preimage continuous_subtype_val
  have : T1Space (NormalizerQuotient H) :=
    inferInstanceAs (T1Space (_ ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))))
  infer_instance

namespace RelGCWComplex

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X] {C D : Set X}

/-- **tom Dieck II(1.14)**: the relative `WH`-complex `(C^H, D^H)` in the space `X^H`, for a closed
subgroup `H`. -/
def closedWeylPair (K : RelGCWComplex.{0, 0} G C D) (hH : IsClosed (H : Set G)) :
    RelGCWComplex.{0, 0} (NormalizerQuotient H)
      ((↑) ⁻¹' C : Set (MulAction.fixedPoints H X)) ((↑) ⁻¹' D) :=
  have hn (E : Set X) : ((↑) ⁻¹' E : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' (E ∩ MulAction.fixedPoints H X) := by
    ext x
    exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  ((K.fixedPoints H hH fun _ hL ↦ FiniteFixedOrbits.finite _ _ hH hL).toWeyl H inter_subset_right
    (isClosed_fixedPoints_of_subgroup H)).copy (hn C) (hn D)

theorem mem_closedWeylPair_skeletonLT (K : RelGCWComplex.{0, 0} G C D) (hH : IsClosed (H : Set G))
    (n : ℕ) (x : MulAction.fixedPoints H X) :
    x ∈ (K.closedWeylPair hH).skeletonLT n ↔ (x : X) ∈ K.skeletonLT n :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2⟩⟩

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {A : Set X}

namespace IsSubcomplex

variable (hA : K.IsSubcomplex A ∅) (hH : IsClosed (H : Set G))

/-- The relative `WH`-complex `(X^H, A^H)` in `X^H`, for a subcomplex `A` of the `G`-complex `X` and
a closed subgroup `H`. -/
def closedWeylRel : RelGCWComplex.{0, 0} (NormalizerQuotient H)
    (univ : Set (MulAction.fixedPoints H X)) ((↑) ⁻¹' A) :=
  (hA.rel.closedWeylPair hH).copy rfl rfl

theorem mem_closedWeylRel_skeletonLT (n : ℕ) (x : MulAction.fixedPoints H X) :
    x ∈ (hA.closedWeylRel hH).skeletonLT n ↔ (x : X) ∈ A ∪ K.skeletonLT n :=
  (hA.rel).mem_closedWeylPair_skeletonLT hH n x

/-- If `X^H` lies in the union of `A` and a skeleton of `X`, the relative complex `(X^H, A^H)` has
the corresponding dimension. -/
theorem univ_subset_closedWeylRel {n : ℕ}
    (hn : MulAction.fixedPoints H X ⊆ A ∪ K.skeletonLT n) :
    univ ⊆ (hA.closedWeylRel hH).skeletonLT n :=
  fun x _ ↦ (hA.mem_closedWeylRel_skeletonLT hH n x).2 (hn x.2)

include hA hH in
/-- If `WH` is finite, `H^q(A^H; ℤ) = 0` if `A^H` has dimension less than `q`. -/
theorem isZero_integralCohomology_of_isClosed [Finite (NormalizerQuotient H)] {n q : ℕ}
    (hn : A ∩ MulAction.fixedPoints H X ⊆ K.skeletonLT n) (hq : n ≤ q) (hq0 : 0 < q) :
    IsZero (integralCohomology ((↑) ⁻¹' A : Set (MulAction.fixedPoints H X)) q) := by
  have := discreteTopology_normalizerQuotient hH
  let L := (hA.toRelGCWComplex.closedWeylPair hH).copy rfl (preimage_empty (f := Subtype.val)).symm
  refine RelGCWComplex.isZero_integralCohomology L (n := n) (fun x hx ↦ ?_) hq hq0
  exact (hA.toRelGCWComplex.mem_closedWeylPair_skeletonLT hH n x).2 ⟨hx, hn ⟨hx, x.2⟩⟩

end IsSubcomplex

end RelGCWComplex

end TopComb
