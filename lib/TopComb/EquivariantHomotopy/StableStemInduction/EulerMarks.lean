module

public import TopComb.EquivariantHomotopy.StableStem.RetractIndex
public import TopComb.GCW.LefschetzCompact.FixedPointSum

@[expose] public section

/-!
# Compact `G`-ENRs with equal Euler characteristics of fixed point sets

Let `G` be a compact Lie group. The class of a compact `G`-ENR `X` in the group `U'(G)`
(`TopComb.EulerClassGroup G`) is defined by the numbers `χ(X^K/NK)`. It determines the Euler
characteristics `χ(X^H)` of the fixed point sets, and for a finite group `G` it is determined by
them. See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.4), p. 157, and IV §2,
pp. 240–241.

* `EulerClassGroup.fixedEulerHom L`: the homomorphism `U'(G) → ℤ` with `u'(X) ↦ χ(X^L)`;
* `EulerClassGroup.of_eq_of_iff_fixedPoints`: for finite `G`, `u'(X) = u'(Y)` if and only if
  `χ(X^H) = χ(Y^H)` for all subgroups `H`;
* `stemDegree_retractStemEquiv_of`: the element of `ω₀ᴳ` which corresponds to a compact `G`-ENR
  `X` has the degree function `(H) ↦ χ(X^H)`.
-/

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

namespace EulerClassGroup

section Lie

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The homomorphism** `U'(G) → ℤ`, `u'(X) ↦ χ(X^L)`, for a closed subgroup `L` of `G`. It is
defined by `X^L ≅ (G/L × X)^L/NL`. -/
def fixedEulerHom {L : Subgroup G} (hL : IsClosed (L : Set G)) : EulerClassGroup G →+ ℤ :=
  (prodEulerHom (CompactGENR.orbit hG.out L hL) L).toAddMonoidHom

/-- The value of `fixedEulerHom` at the class of `X` is `χ(X^L)`. -/
theorem fixedEulerHom_of {L : Subgroup G} (hL : IsClosed (L : Set G)) (X : CompactGENR G) :
    fixedEulerHom hL (of X) = eulerChar (fixedSubMulAction L X) ∅ := by
  refine (prodEulerHom_of (CompactGENR.orbit hG.out L hL) X hL).trans ?_
  refine (fixedOrbitEulerChar_congr L (Homeomorph.prodComm (G ⧸ L) X) fun _ _ ↦ rfl).trans ?_
  exact fixedOrbitEulerChar_prod_orbit hG.out X.isGENR hL

/-- **The numbers `χ(X^K/NK)` determine the numbers `χ(X^L)`**, for compact `G`-ENRs of a compact
Lie group `G`. -/
theorem eulerChar_fixedPoints_eq_of_of_eq {X Y : CompactGENR G} (h : of X = of Y)
    {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    eulerChar (fixedSubMulAction L X) ∅ = eulerChar (fixedSubMulAction L Y) ∅ := by
  rw [← fixedEulerHom_of hL, ← fixedEulerHom_of hL, h]

end Lie

section Finite

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

variable (G) in
/-- The isomorphism of `U'(G)` with the Burnside ring of finite `G`-sets, for a finite group `G`. -/
def burnsideEquiv : EulerClassGroup G ≃+ BurnsideRing G :=
  (universalEquiv G).trans (UniversalAdditiveGroup.burnsideEquiv G)

/-- The isomorphism of `U'(G)` with the Burnside ring sends the class of an orbit to the class of
the same orbit. -/
theorem burnsideEquiv_orbitClass (o : ClosedOrbitType G) :
    burnsideEquiv G (orbitClass o) = BurnsideRing.orbitClass o.1 := by
  refine (congrArg (UniversalAdditiveGroup.burnsideEquiv G) (universalEquiv_orbitClass o)).trans ?_
  exact UniversalAdditiveGroup.burnsideEquiv_orbitClass o

omit hG in
/-- For a finite group, `χ((G/K)^L)` is the number of fixed points of `L` in `G/K`. -/
theorem eulerChar_fixedPoints_quotient (K L : Subgroup G) :
    eulerChar (fixedSubMulAction L (G ⧸ K)) ∅ = Nat.card (fixedPointsSet L (G ⧸ K)) :=
  (eulerChar_of_finite (fixedSubMulAction L (G ⧸ K))).2

/-- **The marks of the element of the Burnside ring** which corresponds to a compact `G`-ENR `X` are
the numbers `χ(X^L)`. -/
theorem mark_burnsideEquiv_of (L : Subgroup G) (X : CompactGENR G) :
    BurnsideRing.mark L (burnsideEquiv G (of X)) = eulerChar (fixedSubMulAction L X) ∅ := by
  have hL : IsClosed (L : Set G) := isClosed_discrete _
  have h : ((BurnsideRing.mark L).toAddMonoidHom.comp (burnsideEquiv G).toAddMonoidHom
      ).toIntLinearMap = (fixedEulerHom hL).toIntLinearMap := (basis G).ext fun o ↦ by
    rw [basis_apply]
    change BurnsideRing.mark L (burnsideEquiv G (orbitClass o)) = fixedEulerHom hL (orbitClass o)
    rw [burnsideEquiv_orbitClass, BurnsideRing.mark_orbitClass, orbitClass, fixedEulerHom_of]
    exact (eulerChar_fixedPoints_quotient o.1.out L).symm
  exact (DFunLike.congr_fun h (of X)).trans (fixedEulerHom_of hL X)

/-- **The two equivalence relations on compact `G`-ENRs agree for a finite group `G`** (T. tom
Dieck, *Transformation Groups*, pp. 157, 230, 240–241): all `χ(X^K/NK)` and `χ(Y^K/NK)` are equal if
and only if all `χ(X^H)` and `χ(Y^H)` are equal. -/
theorem of_eq_of_iff_fixedPoints {X Y : CompactGENR G} : of X = of Y ↔ ∀ H : Subgroup G,
    eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅ := by
  refine ⟨fun h H ↦ eulerChar_fixedPoints_eq_of_of_eq h (isClosed_discrete _), fun h ↦ ?_⟩
  exact (burnsideEquiv G).injective (BurnsideRing.ext_mark fun H ↦ by
    rw [mark_burnsideEquiv_of, mark_burnsideEquiv_of, h])

/-- **The expansion in the Burnside ring** (T. tom Dieck, *Transformation Groups*, IV.(2.2)): the
class of a compact `G`-ENR `X` is `∑_(H) χ_c(X_(H)/G) [G/H]`. -/
theorem burnsideEquiv_of [Fintype (OrbitType G)] (X : CompactGENR G) :
    burnsideEquiv G (of X) =
      ∑ o : OrbitType G, orbitTypeEulerChar X o • BurnsideRing.orbitClass o := by
  classical
  refine BurnsideRing.ext_mark fun L ↦ ?_
  rw [mark_burnsideEquiv_of, map_sum,
    X.isGENR.eulerChar_fixedPoints_eq_sum hG.out (isClosed_discrete _)]
  have h1 (o : OrbitType G) : BurnsideRing.mark L (orbitTypeEulerChar X o •
      BurnsideRing.orbitClass o) =
        orbitTypeEulerChar X o * eulerChar (fixedSubMulAction L (G ⧸ o.out)) ∅ := by
    rw [map_zsmul, BurnsideRing.mark_orbitClass, eulerChar_fixedPoints_quotient, smul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun o _ ↦ h1 o]
  refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho ↦ ?_
  rw [orbitTypeEulerChar_eq_zero X fun x hx ↦ lt_of_le_of_ne hx fun he ↦
    ho ((Set.Finite.mem_toFinset _).2 ⟨x, he.symm⟩), zero_mul]

end Finite

end EulerClassGroup

section Stem

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The degree function of a compact `G`-ENR** (T. tom Dieck, *Transformation Groups*, p. 157):
for a finite group `G` the element of `ω₀ᴳ` which corresponds to the class of an arbitrary compact
`G`-ENR `X` has the degree `χ(X^H)` at `H`. -/
theorem stemDegree_retractStemEquiv_of (X : CompactGENR G) (H : Subgroup G) :
    stemDegree H (retractStemEquiv G (EulerClassGroup.of X)) =
      eulerChar (fixedSubMulAction H X) ∅ := by
  rw [← EulerClassGroup.mark_burnsideEquiv_of]
  exact stemDegree_burnsideStemEquiv H (EulerClassGroup.burnsideEquiv G (EulerClassGroup.of X))

/-- Two compact `G`-ENRs define the same element of `ω₀ᴳ` if and only if the Euler characteristics
of their fixed point sets agree. -/
theorem retractStemEquiv_of_eq_iff {X Y : CompactGENR G} :
    retractStemEquiv G (EulerClassGroup.of X) = retractStemEquiv G (EulerClassGroup.of Y) ↔
      ∀ H : Subgroup G,
        eulerChar (fixedSubMulAction H X) ∅ = eulerChar (fixedSubMulAction H Y) ∅ :=
  (retractStemEquiv G).injective.eq_iff.trans EulerClassGroup.of_eq_of_iff_fixedPoints

end Stem

end TopComb
