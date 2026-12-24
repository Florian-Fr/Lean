module

public import TopComb.EquivariantHomotopy.StableStem.BurnsideIso
public import TopComb.EulerCharacteristicBundles.RetractRing

@[expose] public section

/-!
# Classes of compact `G`-ENRs and stable self-maps of `S⁰`

T. tom Dieck, *Transformation Groups*, II.(8.4), p. 157. Let `G` be a finite group. The ring of
Euler characteristic classes of compact `G`-ENRs (`EulerClassGroup G`), with the sum given by
disjoint union and the product given by the cartesian product, is isomorphic to the ring `ω₀ᴳ` of
stable self-maps of `S⁰`.

* `retractStemEquiv G`: the isomorphism of rings;
* `stemDegree_retractStemEquiv_ofComplex`: the degree of the image of the class of a finite
  `G`-complex `Y` is `(H) ↦ χ(Y^H)`;
* `retractStemEquiv_orbit`: the class of `G/H` is sent to the index `I(G/H)`.
-/

noncomputable section

open MulAction

namespace TopComb

variable (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Classes of compact `G`-ENRs are stable self-maps of `S⁰`** (T. tom Dieck, *Transformation
Groups*, II.(8.4), p. 157): for a finite group `G` the ring of Euler characteristic classes of
compact `G`-ENRs is isomorphic to `ω₀ᴳ`. -/
def retractStemEquiv : EulerClassGroup G ≃+* StableStem G :=
  ({ EulerClassGroup.universalEquiv G with
      map_mul' := fun x y ↦ by
        rw [← EulerClassGroup.mulHom_eq_mul]
        exact EulerClassGroup.universalEquiv_mulHom x y } :
    EulerClassGroup G ≃+* UniversalAdditiveGroup G).trans
      ((UniversalAdditiveGroup.burnsideRingEquiv G).trans (burnsideStemEquiv G))

variable {G}

/-- The image of the class of a finite `G`-complex `Y` is the image of the element
`∑ (-1)ⁿ [G/K]` of the Burnside ring, the sum over the cells `G/K × Dⁿ` of `Y`. -/
theorem retractStemEquiv_ofComplex (Y : FiniteGComplex G) :
    retractStemEquiv G (EulerClassGroup.ofComplex Y) =
      burnsideStemEquiv G (Y.cellSum BurnsideRing.orbitClass) := by
  refine congrArg (burnsideStemEquiv G) ?_
  refine (congrArg (UniversalAdditiveGroup.burnsideEquiv G)
    (EulerClassGroup.universalEquiv_ofComplex Y)).trans ?_
  rw [UniversalAdditiveGroup.burnsideEquiv_of, FiniteGComplex.cellSum_plus]

/-- **The degree function is the Euler characteristic function** (tom Dieck, p. 157): the degree
at `H` of the element of `ω₀ᴳ` which corresponds to a finite `G`-complex `Y` is `χ(Y^H)`. -/
theorem stemDegree_retractStemEquiv_ofComplex (Y : FiniteGComplex G) (H : Subgroup G)
    [TauCeti.FiniteCWType (fixedSubMulAction H Y.space)] :
    stemDegree H (retractStemEquiv G (EulerClassGroup.ofComplex Y)) =
      TauCeti.eulerChar (fixedSubMulAction H Y.space) := by
  rw [retractStemEquiv_ofComplex, stemDegree_burnsideStemEquiv, FiniteGComplex.eulerChar_fixed]

/-- The class of the orbit `G/H` corresponds to the index `I(G/H)`. -/
theorem retractStemEquiv_orbit (H : Subgroup G) :
    retractStemEquiv G (EulerClassGroup.of (.orbit hG.out H (isClosed_discrete _))) =
      stemIndex G (G ⧸ H) := by
  rw [← burnsideStemEquiv_classOf, EulerClassGroup.of_orbit]
  refine congrArg (burnsideStemEquiv G) ?_
  refine (congrArg (UniversalAdditiveGroup.burnsideEquiv G)
    (EulerClassGroup.universalEquiv_orbitClass _)).trans ?_
  rw [UniversalAdditiveGroup.burnsideEquiv_orbitClass, BurnsideRing.classOf_quotient]
  rfl

end TopComb
