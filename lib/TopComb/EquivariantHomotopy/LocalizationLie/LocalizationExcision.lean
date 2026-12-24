module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationExcision
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTriangle

/-!
# The localization theorem as an excision isomorphism, for compact Lie groups

Let `G` be a topological group, `h` a stable equivariant homology theory over a class `𝒜` of complex
representations and `S` a class of representations, closed under direct sums. For a pointed
`G`-complex `X` let `X^S` be the subspace of the points whose isotropy group fixes no non-zero
vector of a representation of `S`, with the base point added. Then the inclusion induces
isomorphisms

`h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`

(`TopComb.StableHomologyTheoryOver.bijective_map_smashHom_localizedSub`). If `G` is a compact Lie
group, `h` additive and `S` consists of continuous representations which belong to `𝒜`, this
corresponds under `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` to the isomorphism `S⁻¹h_*(X^S) ≅ S⁻¹h_*(X)` of
the localization theorem (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p.
195). Neither the dimension of `X` nor the number of its orbit types is restricted, so that this
also gives the localization theorem for additive homology theories and arbitrary `G`-complexes
(`TopComb.StableHomologyTheoryOver.bijective_localizedPieceMap_localizedSub`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (smashHom)

/-- For a pointed `G`-complex `X` of a topological group the subspace `X^S`, with the base point
added, is excisive for the family `𝔉_S`. -/
theorem isFamilyExcisive_localizedSub_of_isTopologicalGroup {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {S : AddSubmonoid (ComplexRepClass G)}
    (X : PointedGSpace.{u} G) [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    IsFamilyExcisive (eulerFamily S) (localizedSub S X) := by
  let K' := (isSubcomplex_localizedSet (S := S) K).rel
  refine K'.isFamilyExcisive_base (fun n j ↦ mem_movableSubgroups_iff_exists_le.1 ?_) _ rfl
  rw [← K'.stabilizer_charMap_center n j]
  refine not_not.1 fun h ↦ (K'.charMap_center_mem n j).2 (K'.base_subset_skeletonLT n (.inl h))

namespace StableHomologyTheoryOver

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A}
  {S : AddSubmonoid (ComplexRepClass G)} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)
  (hC : IsFamilyStable C) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)

omit [CompactSpace G] [DecidableEq A] in
include hE in
/-- **The excision isomorphism `h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`** (T. tom Dieck,
*Transformation Groups*, III.(3.12), p. 195) for a pointed `G`-complex `X`. -/
theorem bijective_map_smashHom_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective ((T.h a).map
      (smashHom hC hcof (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS))) :=
  (T.isConeExact a).bijective_map_smashHom_of_isFamilyExcisive hC hcof hE X _ _ hXS
    (isFamilyExcisive_localizedSub_of_isTopologicalGroup X.obj K)

include hG hSA hSc in
/-- **The localization theorem for additive homology theories in arbitrary dimension**: for a
pointed `G`-complex `X` of a compact Lie group the inclusion induces isomorphisms
`(S⁻¹h_*(X^S))_a ≅ (S⁻¹h_*(X))_a`. -/
theorem bijective_localizedPieceMap_localizedSub (hT : T.IsAdditive)
    (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective (T.localizedPieceMap hC.suspension S
      (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS) a) := by
  have hE := isFamilyPair_familyPair (subset_univ (eulerFamily S))
  have hcof := isGCofibration_familyPair (univ : Set (Subgroup G)) (eulerFamily S)
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  let i := subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS
  have h1 : localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X a ∘
      T.localizedPieceMap hC.suspension S i a = (T.h a).map (smashHom hC hcof i) ∘
        localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he _ a :=
    funext fun z ↦ localizationFamilyEquiv_naturality hG hSA hSc hC hcof hE hT e he i a z
  refine (Function.Bijective.of_comp_iff' (localizationFamilyEquiv hG hSA hSc hC hcof hE hT e he X
    a).bijective
    _).1 ?_
  rw [h1]
  exact (bijective_map_smashHom_localizedSub hC hcof hE X K hXS a).comp (AddEquiv.bijective _)

end StableHomologyTheoryOver

end TopComb
