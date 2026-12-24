module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationTriangle
public import TopComb.EquivariantHomotopy.LocalizationFamilies.NumerableComplexes
public import TopComb.EquivariantHomotopy.StableLocalization.LocalizationTheorem

/-!
# The localization theorem as an excision isomorphism for homology with families

Let `G` be a finite group, `h` a stable equivariant homology theory and `S` a class of complex
representations which is closed under direct sums. For a pointed `G`-complex `X` let `X^S` be the
subspace of the points whose isotropy group fixes no non-zero vector of a representation of `S`,
with the base point added. Then the inclusion induces isomorphisms

`h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`

(`TopComb.StableHomologyTheory.bijective_map_smashHom_localizedSub`), and for additive theories it
corresponds under `(S⁻¹h_*(X))_a ≅ h_a[𝔉_∞, 𝔉_S](X)` to the isomorphism `S⁻¹h_*(X^S) ≅ S⁻¹h_*(X)` of
the localization theorem (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p.
195). The dimension of `X` is not restricted, so that this also gives the localization theorem for
additive homology theories and `G`-complexes of arbitrary dimension
(`TopComb.StableHomologyTheory.bijective_localizedPieceMap_localizedSub`).

For homology theories on pairs, a topological group `G`, a set `𝔉` of subgroups which is closed
under conjugation and passage to closed subgroups and a `G`-complex `X`, the inclusion of `X^𝔉 = {x
| G_x ∉ 𝔉}` induces isomorphisms `h_*[𝔉₁, 𝔉](X^𝔉) ≅ h_*[𝔉₁, 𝔉](X)`
(`TopComb.GHomologyTheory.bijective_relative_isotropyComplement`); compare III.(3.15), Exercise 5,
p. 197.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Stable theories -/

section Stable

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : AddSubmonoid (ComplexRepClass G)}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The groups which fix a non-zero vector of a representation of `S` are the subgroups of the
groups of the family `𝔉_S`. -/
theorem mem_movableSubgroups_iff_exists_le {H : Subgroup G} :
    H ∈ movableSubgroups S ↔ ∃ K ∈ eulerFamily S, H ≤ K := by
  constructor
  · rintro ⟨V, hV, v, hv0, hv⟩
    exact ⟨_, ⟨V, hV, v, hv0, rfl⟩, fun g hg ↦ hv g hg⟩
  · rintro ⟨_, ⟨V, hV, v, hv0, rfl⟩, h⟩
    exact ⟨V, hV, v, hv0, fun g hg ↦ h hg⟩

omit [Finite G] in
/-- For a pointed `G`-complex `X` the subspace `X^S`, with the base point added, is excisive for the
family `𝔉_S`. -/
theorem isFamilyExcisive_localizedSub (X : PointedGSpace.{u} G) [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    IsFamilyExcisive (eulerFamily S) (localizedSub S X) := by
  let K' := (isSubcomplex_localizedSet (S := S) K).rel
  refine K'.isFamilyExcisive_base (fun n j ↦ mem_movableSubgroups_iff_exists_le.1 ?_) _ rfl
  rw [← K'.stabilizer_charMap_center n j]
  refine not_not.1 fun h ↦ (K'.charMap_center_mem n j).2 (K'.base_subset_skeletonLT n (.inl h))

namespace StableHomologyTheory

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C) {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)

include hE in
/-- **The excision isomorphism `h_a[𝔉_∞, 𝔉_S](X^S) ≅ h_a[𝔉_∞, 𝔉_S](X)`** (T. tom Dieck,
*Transformation Groups*, III.(3.12), p. 195) for a pointed `G`-complex `X`. -/
theorem bijective_map_smashHom_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective ((T.h a).map
      (smashHom hC hcof (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS))) :=
  bijective_map_smashHom_of_isFamilyExcisive hC hcof hE X _ _ hXS
    (isFamilyExcisive_localizedSub X.obj K) a

/-- **The localization theorem for additive homology theories in arbitrary dimension**: for a
pointed `G`-complex `X` the inclusion induces isomorphisms `(S⁻¹h_*(X^S))_a ≅ (S⁻¹h_*(X))_a`. -/
theorem bijective_localizedPieceMap_localizedSub [DecidableEq A] (hT : T.IsAdditive)
    (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt})
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    Function.Bijective (T.localizedPieceMap hC.suspension S
      (subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS) a) := by
  have hE := isFamilyPair_familyPair (subset_univ (eulerFamily S))
  have hcof := isGCofibration_familyPair (univ : Set (Subgroup G)) (eulerFamily S)
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  let i := subHom X (localizedSub S X.obj) (pt_mem_localizedSub S X.obj) hXS
  have h1 : localizationFamilyEquiv hC hcof hE hT e he X a ∘
      T.localizedPieceMap hC.suspension S i a = (T.h a).map (smashHom hC hcof i) ∘
        localizationFamilyEquiv hC hcof hE hT e he _ a :=
    funext fun z ↦ localizationFamilyEquiv_naturality hC hcof hE hT e he i a z
  refine (Function.Bijective.of_comp_iff' (localizationFamilyEquiv hC hcof hE hT e he X a).bijective
    _).1 ?_
  rw [h1]
  exact (bijective_map_smashHom_localizedSub hC hcof hE X K hXS a).comp (AddEquiv.bijective _)

end StableHomologyTheory

end Stable

/-! ### Homology theories on pairs -/

section Pairs

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The subspace `X^𝔉` of the points whose isotropy group does not belong to the set `𝔉` of
subgroups, which is closed under conjugation. -/
def isotropyComplement (𝔉 : Set (Subgroup G))
    (hconj : ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉) (X : Type u)
    [MulAction G X] : SubMulAction G X where
  carrier := {x | MulAction.stabilizer G x ∉ 𝔉}
  smul_mem' g x hx h := hx (by
    have h1 := hconj _ h g⁻¹
    rwa [← MulAction.stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul] at h1)

/-- The isotropy groups of the points of a `G`-complex outside the base are closed. -/
theorem RelGCWComplex.isClosed_stabilizer {X : Type u} [TopologicalSpace X] [MulAction G X]
    {C D : Set X} (K : RelGCWComplex G C D) {x : X} (hx : x ∈ C) (hxD : x ∉ D) :
    IsClosed (MulAction.stabilizer G x : Set G) := by
  obtain ⟨n, j, g, y, hy, rfl⟩ : ∃ n j, x ∈ K.openCell n j :=
    (K.mem_iff.1 hx).resolve_left hxD
  have h1 : MulAction.stabilizer G ((K.cells n).charMap j y) = K.isotropy n j := by
    refine le_antisymm (fun k hk ↦ ?_) fun k hk ↦ (K.cells n).smul_charMap j k hk y
    have hk' : k • (K.cells n).charMap j y = (1 : G) • (K.cells n).charMap j y := by
      rw [one_smul]
      exact hk
    obtain ⟨-, -, h3⟩ := (K.cells n).injective hy hy hk'
    simpa using inv_mem h3
  have h2 : (MulAction.stabilizer G (g • (K.cells n).charMap j y) : Set G) =
      (fun k ↦ g⁻¹ * k * g) ⁻¹' (K.isotropy n j : Set G) := by
    ext k
    rw [mem_preimage, SetLike.mem_coe, SetLike.mem_coe, ← h1, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  rw [h2]
  exact ((K.cells n).isClosed_isotropy j).preimage (by fun_prop)

/-- For a `G`-complex `X` and a set `𝔉` of subgroups which is closed under conjugation and passage
to closed subgroups, the pair `(X, X^𝔉)` is a relative `G`-complex, whose cells have isotropy groups
in `𝔉`. -/
theorem exists_relGCWComplex_isotropyComplement {𝔉 : Set (Subgroup G)}
    (hconj : ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉)
    (hsub : ∀ H ∈ 𝔉, ∀ H' ≤ H, IsClosed (H' : Set G) → H' ∈ 𝔉) {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) ∅) :
    ∃ K' : RelGCWComplex G (univ : Set X) (isotropyComplement 𝔉 hconj X : Set X),
      ∀ n j, K'.isotropy n j ∈ 𝔉 := by
  have h := K.isSubcomplex_isotropyIn (𝔉 := {H | ∀ L ∈ 𝔉, ¬ H ≤ L}) (fun H hH g L hL h ↦
      hH _ (hconj _ hL g⁻¹) fun k hk ↦ ⟨g * k * g⁻¹, h ⟨k, hk, rfl⟩, by simp [mul_assoc]⟩)
    (fun H hH H' h L hL h' ↦ hH L hL (h.trans h')) (by
      rw [empty_inter]
      exact isClosed_empty)
  have h1 : univ ∩ RelGCWComplex.isotropyIn {H | ∀ L ∈ 𝔉, ¬ H ≤ L} =
      (isotropyComplement 𝔉 hconj X : Set X) := by
    rw [univ_inter]
    ext x
    exact ⟨fun hx hF ↦ hx _ hF le_rfl, fun hx L hL h ↦
      hx (hsub L hL _ h (K.isClosed_stabilizer (mem_univ x) (notMem_empty x)))⟩
  rw [h1, empty_inter] at h
  let K' := h.rel
  refine ⟨K', fun n j ↦ ?_⟩
  rw [← K'.stabilizer_charMap_center n j]
  exact not_not.1 fun h ↦ (K'.charMap_center_mem n j).2 (K'.base_subset_skeletonLT n h)

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) {𝔉₁ 𝔉 : Set (Subgroup G)} {E : GTopPair G}

/-- **Excision for homology with families and `G`-complexes** (T. tom Dieck, *Transformation
Groups*, III.(3.15), Exercise 5, p. 197). Let `𝔉` be closed under conjugation and passage to
closed subgroups, let `(E₁, E₂)` be a pair of classifying spaces for `𝔉₁` and `𝔉`, and let `X` be a
`G`-complex. Then the inclusion of `X^𝔉 = {x | G_x ∉ 𝔉}` induces isomorphisms `h_q[𝔉₁, 𝔉](X^𝔉) ≅
h_q[𝔉₁, 𝔉](X)`. -/
theorem bijective_relative_isotropyComplement
    (hconj : ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉)
    (hsub : ∀ H ∈ 𝔉, ∀ H' ≤ H, IsClosed (H' : Set G) → H' ∈ 𝔉)
    (hE : IsFamilyPair 𝔉₁ 𝔉 E) {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) ∅) (q : ℤ) :
    Function.Bijective ((h.relative E hE.halo).map q
      (GTopPair.fromSub ⟨X, isotropyComplement 𝔉 hconj X⟩)) := by
  obtain ⟨K', hK'⟩ := exists_relGCWComplex_isotropyComplement hconj hsub K
  exact h.bijective_relative_of_isFamilyExcisive hE ⟨X, isotropyComplement 𝔉 hconj X⟩
    (K'.isFamilyExcisive_base (fun n j ↦ ⟨_, hK' n j, le_rfl⟩) _ rfl) q

end GHomologyTheory

end Pairs

end TopComb
