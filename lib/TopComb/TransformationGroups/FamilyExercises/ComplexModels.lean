module

public import TopComb.TransformationGroups.FamilyExercises.SubgroupContraction
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
public import TopComb.TransformationGroups.LashofComplex

/-!
# `G`-complexes which are classifying spaces of families

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, (6.18), Exercise 7, p. 50.
Let `G` be a compact Lie group, `𝔉` a family of closed subgroups of `G` and `E` a `G`-complex whose
isotropy groups belong to `𝔉`.

* `RelGCWComplex.isFamilyNumerable`: `E` is `𝔉`-numerable;
* `SubgroupContractible.contractibleSpace_fixedPoints`: if the identity of a `G`-space `Y` is
  `H`-homotopic to a constant map, then `Y^H` is contractible;
* `RelGCWComplex.isFamilyClassifying_iff_of_inter`: if `𝔉` contains the intersections of two of its
  members, then `E` is `G`-homotopy equivalent to `E(𝔉)` if and only if `E^H` is contractible for
  all `H ∈ 𝔉`;
* `RelGCWComplex.isFamilyClassifying_iff_of_le`: the same if `𝔉` contains every closed subgroup
  containing a member of `𝔉`.
-/

@[expose] public section

open Set Topology MulAction unitInterval

namespace TopComb

universe u v

/-- If the identity of `Y` is `H`-homotopic to a constant map, the fixed point set `Y^H` is
contractible. -/
theorem SubgroupContractible.contractibleSpace_fixedPoints {G : Type v} [Group G] {H : Subgroup G}
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (h : SubgroupContractible H Y) :
    ContractibleSpace (fixedPoints H Y) := by
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := h
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨y₀, fun a ↦ smul_eq hk hk1 a.2⟩, ⟨⟨⟨fun p ↦ ⟨k (p.1, p.2.1), fun a ↦ ?_⟩, ?_⟩,
    fun y ↦ Subtype.ext (hk0 y), fun y ↦ Subtype.ext (hk1 y)⟩⟩⟩
  · change (a : G) • k (p.1, p.2.1) = _
    rw [← hk _ a a.2]
    exact congrArg (fun y ↦ k (p.1, y)) (p.2.2 a)
  · fun_prop

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {𝔉 : Set (Subgroup G)}

/-- A `G`-complex with isotropy groups in `𝔉` is `𝔉`-numerable, for a compact Lie group `G`. -/
theorem isFamilyNumerable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (K : GCWComplex G (univ : Set X))
    (hX : ∀ x : X, stabilizer G x ∈ 𝔉) : IsFamilyNumerable 𝔉 X := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  exact isFamilyNumerable_of_paracompactSpace hG hX

variable {E : Type v} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- **`G`-complexes as classifying spaces.** Let `𝔉` be a set of closed subgroups of the compact Lie
group `G` which contains the intersections of two of its members, and `E` a `G`-complex with
isotropy groups in `𝔉`. Then `E` is `G`-homotopy equivalent to `E(𝔉)` if and only if `E^H` is
contractible for all `H ∈ 𝔉` (tom Dieck, *Transformation Groups*, (6.18), Exercise 7). -/
theorem isFamilyClassifying_iff_of_inter (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set E)) (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G))
    (hinter : ∀ H ∈ 𝔉, ∀ H' ∈ 𝔉, H ⊓ H' ∈ 𝔉) (hE : ∀ x : E, stabilizer G x ∈ 𝔉) :
    IsFamilyClassifying 𝔉 E ↔ ∀ H ∈ 𝔉, ContractibleSpace (MulAction.fixedPoints H E) := by
  have := hG.isTopologicalGroup
  refine ⟨fun h H hH ↦ (h.subgroupContractible hH).contractibleSpace_fixedPoints, fun h ↦ ?_⟩
  have hfix (H : Subgroup G) (hH : H ∈ 𝔉) : ContractibleSpace (fixedSubMulAction H E) := by
    have := h H hH
    let e : fixedSubMulAction H E ≃ₜ MulAction.fixedPoints H E :=
      { toFun := fun x ↦ ⟨x.1, fun a ↦ x.2 a a.2⟩
        invFun := fun x ↦ ⟨x.1, fun a ha ↦ x.2 ⟨a, ha⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace
  refine (isFamilyClassifying_iff_contractible (K.isFamilyNumerable hG hE)).2 fun H hH ↦ ?_
  have := h H hH
  obtain ⟨x₁⟩ : Nonempty (MulAction.fixedPoints H E) := inferInstance
  exact K.subgroupContractible hG (h𝔉 H hH) (fun a ha ↦ x₁.2 ⟨a, ha⟩)
    fun x ↦ hfix _ (hinter H hH _ (hE x))

/-- **`G`-complexes as classifying spaces: closed families.** Let `𝔉` be a set of closed subgroups
of the compact Lie group `G` which contains every closed subgroup containing a member of `𝔉`, and
`E` a `G`-complex with isotropy groups in `𝔉`. Then `E` is `G`-homotopy equivalent to `E(𝔉)` if and
only if `E^H` is contractible for all `H ∈ 𝔉`. If `𝔉` is not empty, then `G ∈ 𝔉` and both spaces
are `G`-contractible (tom Dieck, *Transformation Groups*, (6.18), Exercise 7). -/
theorem isFamilyClassifying_iff_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set E))
    (hle : ∀ H ∈ 𝔉, ∀ H' : Subgroup G, H ≤ H' → IsClosed (H' : Set G) → H' ∈ 𝔉)
    (hE : ∀ x : E, stabilizer G x ∈ 𝔉) :
    IsFamilyClassifying 𝔉 E ↔ ∀ H ∈ 𝔉, ContractibleSpace (MulAction.fixedPoints H E) := by
  have := hG.isTopologicalGroup
  refine ⟨fun h H hH ↦ (h.subgroupContractible hH).contractibleSpace_fixedPoints, fun h ↦ ?_⟩
  refine (isFamilyClassifying_iff_contractible (K.isFamilyNumerable hG hE)).2 fun H hH ↦ ?_
  have hT : (⊤ : Subgroup G) ∈ 𝔉 := hle H hH ⊤ le_top isClosed_univ
  have := h ⊤ hT
  obtain ⟨x₁⟩ : Nonempty (MulAction.fixedPoints (⊤ : Subgroup G) E) := inferInstance
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := K.subgroupContractible hG (H := ⊤) isClosed_univ
    (fun a ha ↦ x₁.2 ⟨a, ha⟩) fun x ↦ by
      have := h _ (hE x)
      let e : fixedSubMulAction (⊤ ⊓ stabilizer G x) E ≃ₜ
          MulAction.fixedPoints (stabilizer G x) E :=
        { toFun := fun y ↦ ⟨y.1, fun a ↦ y.2 a ⟨Subgroup.mem_top _, a.2⟩⟩
          invFun := fun y ↦ ⟨y.1, fun a ha ↦ y.2 ⟨a, ha.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact e.contractibleSpace
  exact ⟨y₀, k, fun t a _ ↦ hk t a (Subgroup.mem_top a), hk0, hk1⟩

end RelGCWComplex

end TopComb
