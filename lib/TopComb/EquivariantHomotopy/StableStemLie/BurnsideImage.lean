module

public import TopComb.BurnsideRingLie.Congruences
public import TopComb.EquivariantHomotopy.StableStemLie.DegreeContinuity

/-!
# The degree homomorphism from the stable stem to the Burnside ring of a compact Lie group

Let `G` be a compact Lie group. The Burnside ring `A(G)` consists of the locally constant functions
on the space `ψ(G)` of conjugacy classes of closed subgroups which satisfy a congruence at each
class `(H)` with finite `NH/H` and which take the same value at `(H)` and `(K)` if `K/H` is a torus
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(5.7)). The degrees of a stable
self-map `z ∈ ω₀ᴳ` of `S⁰` have these properties. This gives the homomorphism of rings
`ω₀ᴳ → A(G)` with `φ_H(x) = d_H(z)` for the image `x` of `z` (loc. cit., II.(8.4) and p. 157).

* `TopComb.stemClassFunction`: the ring homomorphism from `ω₀ᴳ` to the locally constant functions.
* `TopComb.stemClassFunction_mem_burnsideSubring`: its values belong to `A(G)`.
* `TopComb.stemToBurnside`, `TopComb.mark_stemToBurnside`: the homomorphism `ω₀ᴳ → A(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

open AdmissibleReps

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The degree homomorphism** `ω₀ᴳ → C(ψ(G); ℤ)`, `z ↦ ((H) ↦ d_H(z))`, to the ring of locally
constant functions on the space of the conjugacy classes of closed subgroups of a compact Lie group
(T. tom Dieck, *Transformation Groups*, p. 156). -/
def stemClassFunction :
    StableStemOver (continuous G) →+* LocallyConstant (SubgroupClassSpace G) ℤ where
  toFun z := ⟨classStemDegree z, isLocallyConstant_classStemDegree hG.out z⟩
  map_one' := LocallyConstant.ext fun c ↦ by
    induction c using SubgroupClassSpace.ind with | h H => exact map_one (stemDegreeOver _ _)
  map_zero' := LocallyConstant.ext fun c ↦ by
    induction c using SubgroupClassSpace.ind with | h H => exact map_zero (stemDegreeOver _ _)
  map_mul' z w := LocallyConstant.ext fun c ↦ by
    induction c using SubgroupClassSpace.ind with | h H => exact map_mul (stemDegreeOver _ _) z w
  map_add' z w := LocallyConstant.ext fun c ↦ by
    induction c using SubgroupClassSpace.ind with | h H => exact map_add (stemDegreeOver _ _) z w

variable {G}

@[simp]
theorem stemClassFunction_mk (z : StableStemOver (continuous G)) (H : SubgroupSpace G) :
    stemClassFunction G z (.mk H) = stemDegreeOver (continuous G) H.toSubgroup z := rfl

variable [T2Space G]

/-- **The degrees satisfy the congruences for the Burnside ring**: for `z ∈ ω₀ᴳ` the function
`(H) ↦ d_H(z)` belongs to `A(G)`. -/
theorem stemClassFunction_mem_burnsideSubring (z : StableStemOver (continuous G)) :
    stemClassFunction G z ∈ burnsideSubring G := by
  rw [mem_burnsideSubring_iff]
  refine ⟨fun H hH ↦ ?_, fun H K h ↦
    stemDegreeOver_eq_of_isTorusExtension hG.out z K.isClosed h⟩
  rw [finsum_lieCongruenceCoeff hG.out H hH]
  have : Finite H.toSubgroup.WeylGroup := hH
  have h := card_dvd_finsum_stemDegreeAny_weylPreimage H.toSubgroup
    (StableStemOver.toStableStem _ z)
  refine h.trans (dvd_of_eq (finsum_congr fun w ↦ ?_))
  exact congrArg (fun L ↦ stemDegreeOver (continuous G) L z) (H.toSubgroup_weylSpan w).symm

variable (G) in
/-- **The homomorphism** `ω₀ᴳ → A(G)` which assigns to a stable self-map `z` of `S⁰` the element
with the marks `d_H(z)` (T. tom Dieck, *Transformation Groups*, II.(8.4)). -/
def stemToBurnside : StableStemOver (continuous G) →+* LieBurnsideRing G :=
  (stemClassFunction G).codRestrict (burnsideSubring G) stemClassFunction_mem_burnsideSubring

/-- The marks of the image of `z ∈ ω₀ᴳ` in `A(G)` are the degrees `d_H(z)`. -/
@[simp]
theorem mark_stemToBurnside (H : SubgroupSpace G) (z : StableStemOver (continuous G)) :
    LieBurnsideRing.mark H (stemToBurnside G z) =
      stemDegreeOver (continuous G) H.toSubgroup z := rfl

end TopComb
