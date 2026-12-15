module

public import TopComb.Smith.GComplex
public import TopComb.Smith.Realization

/-!
# Chapter III, Section 1: Simplicial actions

Bredon, *Introduction to Compact Transformation Groups*, pp. 114–117. A simplicial `G`-complex is
an abstract simplicial complex `K : AbstractSimplicialComplex V` with an action of the group `G`
on `V` by simplicial maps (`AbstractSimplicialComplex.IsSimplicialAction`); the action on the
barycentric subdivision is the induced action on faces (`AbstractSimplicialComplex.faceMulAction`)
and the action on the realization `|K|`, with the weak topology, is
`AbstractSimplicialComplex.realizationMulAction`. Conditions (A) and (B) of p. 115 are
`TopComb.Smith.ConditionA` and `TopComb.Smith.ConditionB` (the latter for a subgroup; (B) for `G`
is the case `⊤`).

* Proposition III.1.1: `proposition_III_1_1`.
* Definition III.1.2 (regular actions): `TopComb.Smith.IsRegularAction`; `isRegularAction_iff`
  unfolds it.
* p. 116: (A) is equivalent to (A′), and (B) implies (A′): `conditionA_iff_conditionA'`,
  `conditionA'_of_conditionB`.
* p. 117: every simplicial action is regular on the second barycentric subdivision
  (`isRegularAction_second_barycentricSubdivision`); the simplices over a simplex of `K/G` form
  one orbit (`exists_smul_eq_of_image_eq`); `|K|/G ≅ |K/G|`
  (`exists_homeomorph_orbitSpace_realization`); `|K^G| = |K|^G` (`range_realization_fixedComplex`).
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb.Smith

namespace CompactTransformationGroups

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- **Proposition III.1.1** (p. 116). If `K` is a simplicial `G`-complex, the induced
action on the barycentric subdivision `K'` satisfies (A). If (A) holds for `G` on `K`, then (B)
holds for `G` on `K'`. -/
theorem proposition_III_1_1 [K.IsSimplicialAction G] :
    letI := faceMulAction K G
    ConditionA K.barycentricSubdivision G ∧
      (ConditionA K G → ConditionB K.barycentricSubdivision (⊤ : Subgroup G)) :=
  ⟨conditionA_barycentricSubdivision, fun hA => conditionB_barycentricSubdivision hA ⊤⟩

/-- **Definition III.1.2** (p. 116). A simplicial action is regular if it satisfies (B)
for the action of every subgroup. -/
theorem isRegularAction_iff :
    IsRegularAction K G ↔ K.IsSimplicialAction G ∧ ∀ H : Subgroup G, ConditionB K H :=
  ⟨fun h => ⟨h.toIsSimplicialAction, h.conditionB⟩,
    fun ⟨h₁, h₂⟩ => { toIsSimplicialAction := h₁, conditionB := h₂ }⟩

/-- **(A) and (A′)** (p. 116). For a simplicial action, (A) is equivalent to (A′): if `v` and
`g v` belong to one simplex, then `g v = v`. -/
theorem conditionA_iff_conditionA' [K.IsSimplicialAction G] :
    ConditionA K G ↔ ConditionA' K G :=
  TopComb.Smith.conditionA_iff_conditionA'

/-- **(B) implies (A′)** (p. 116). -/
theorem conditionA'_of_conditionB (h : ConditionB K (⊤ : Subgroup G)) : ConditionA' K G :=
  fun g _ hs v hv hgv => h.conditionA' ⟨g, Subgroup.mem_top g⟩ hs v hv hgv

/-- **The second barycentric subdivision** (p. 117). Any simplicial action becomes regular upon
passage to the second barycentric subdivision. -/
theorem isRegularAction_second_barycentricSubdivision [K.IsSimplicialAction G] :
    letI := faceMulAction K G
    haveI : K.barycentricSubdivision.IsSimplicialAction G :=
      IsSimplicialAction.barycentricSubdivision
    letI := faceMulAction K.barycentricSubdivision G
    IsRegularAction K.barycentricSubdivision.barycentricSubdivision G :=
  isRegularAction_sd_sd

/-- **Simplices over a simplex of `K/G`** (p. 117). For a regular `G`-complex, the simplices of
`K` over a simplex of `K/G` form an orbit of the action on simplices. -/
theorem exists_smul_eq_of_image_eq [DecidableEq V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
    [IsRegularAction K G] {s t : Finset V} (hs : s ∈ K) (ht : t ∈ K)
    (hst : s.image (orbitQuotMk G) = t.image (orbitQuotMk G)) :
    ∃ g : G, s.image (g • ·) = t :=
  (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq hs ht hst

/-- **`|K|/G ≅ |K/G|`** (p. 117). For a regular `G`-complex, the realization of the orbit map
`v ↦ v*`, `K → K/G`, induces a homeomorphism `|K|/G ≅ |K/G|`. -/
theorem exists_homeomorph_orbitSpace_realization [IsRegularAction K G] :
    letI := realizationMulAction K G
    ∃ h : MulAction.orbitRel.Quotient G K.Realization ≃ₜ (K.quotient G).Realization,
      ∀ x, h (Quotient.mk _ x) = realizationOrbitMap K G x :=
  ⟨realizationQuotientHomeomorph K G, realizationQuotientHomeomorph_mk⟩

/-- **`|K^G| = |K|^G`** (p. 117). For an action satisfying (A), the realization of the
inclusion of the fixed complex `K^G` (the simplices fixed pointwise) is injective, with image the
fixed set of the action on `|K|`. -/
theorem range_realization_fixedComplex [K.IsSimplicialAction G] (hA : ConditionA K G) :
    Function.Injective (fixedRealizationMap K G) ∧
      Set.range (fixedRealizationMap K G) =
        {x | ∀ g : G, (letI := realizationMulAction K G; g • x) = x} :=
  ⟨fixedRealizationMap_injective, range_fixedRealizationMap hA⟩

end CompactTransformationGroups
