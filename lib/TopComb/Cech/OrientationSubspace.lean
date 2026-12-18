module

public import TopComb.Cech.Orientation

@[expose] public section

/-!
# Orientations of open subspaces, disjoint unions and compact spaces

Bredon, *Introduction to Compact Transformation Groups*, Section IV.2 (pp. 175–176): orientations
restrict to open subspaces and are local. Let `X` be a locally compact Hausdorff space.

* `Cech.bijective_cohomologyMap_onePointRestrict_image`: for open sets `U ⊆ V ⊆ X`, the collapse
  `X⁺ → V⁺` gives `Ȟⁱ(V⁺, V⁺ − U; M) ≅ Ȟⁱ(X⁺, X⁺ − U; M)`, compatibly with the extensions.
* `Cech.IsOrientable.subtype`, `Cech.IsOrientable.of_homeomorph`: orientability passes to open
  subspaces and along homeomorphisms.
* `Cech.isOrientable_of_iUnion`: a space covered by disjoint open orientable subspaces is
  orientable; for a locally connected space, `Cech.isOrientable_iff_connectedComponent`:
  `X` is orientable if and only if every connected component is.
* `Cech.bijective_cohomologyMap_coe_onePoint`: for compact `X`, `Ȟⁱ(X⁺, ∞; M) ≅ Ȟⁱ(X; M)` along
  the inclusion `X → X⁺`; so a compact connected `R`-orientable space has `Ȟⁿ(X; R) ≅ R`
  (`Cech.IsOrientable.nonempty_linearEquiv_of_compactSpace`).
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

section Generators

variable {R : Type v} [CommRing R] {N N' : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

/-- **Bijective linear maps send generators to generators**: if `r ↦ r • g` is bijective and
`f` is a bijective linear map, then `r ↦ r • f g` is bijective. -/
theorem bijective_smul_map {g : N} (hg : Function.Bijective fun r : R => r • g)
    (f : N →ₗ[R] N') (hf : Function.Bijective f) : Function.Bijective fun r : R => r • f g := by
  have e : (fun r : R => r • f g) = f ∘ fun r : R => r • g :=
    funext fun r => (map_smul f r g).symm
  rw [e]
  exact hf.comp hg

end Generators

section Collapse

variable {X : Type u} [TopologicalSpace X] {V : Set X}

omit [TopologicalSpace X] in
/-- `V⁺ − U` as the complement of a trace: `(V⁺ − U)ᶜ` is the trace of `U ⊆ X` on `V`. -/
theorem compl_onePointTrace_image_val (U : Set V) :
    (onePointTrace V (Subtype.val '' U))ᶜ = onePointCompl U := by
  rw [onePointTrace, preimage_val_image_val]
  rfl

omit [TopologicalSpace X] in
/-- The collapse `X⁺ → V⁺` maps `X⁺ − U` into `V⁺ − U`. -/
theorem onePointCompl_subset_preimage_onePointRestrict_of_image_eq {U : Set V} {D : Set X}
    (hD : Subtype.val '' U = D) :
    onePointCompl D ⊆ onePointRestrict V ⁻¹' onePointCompl U := by
  subst hD
  rw [← compl_onePointTrace_image_val]
  exact onePointCompl_subset_preimage_compl_onePointTrace V _

variable [T2Space X] [LocallyCompactSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The collapse for an open subspace** (Bredon, p. 175): for an open set `V` of a locally
compact Hausdorff space `X`, an open set `U ⊆ V` and `D = U` regarded in `X`, the map
`Ȟⁱ(V⁺, V⁺ − U; M) → Ȟⁱ(X⁺, X⁺ − D; M)` of the collapse `X⁺ → V⁺` is bijective
(`Cech.bijective_cohomologyMap_onePointRestrict_onePointCompl`). -/
theorem bijective_cohomologyMap_onePointRestrict_image (hV : IsOpen V) {U : Set V}
    (hU : IsOpen U) {D : Set X} (hD : Subtype.val '' U = D)
    (h : onePointCompl D ⊆ onePointRestrict V ⁻¹' onePointCompl U) :
    Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hV)
      (punit_equivariant _) h).hom := by
  subst hD
  have key : ∀ (C : Set (OnePoint V)) (_ : (onePointTrace V (Subtype.val '' U))ᶜ = C)
      (h : onePointCompl (Subtype.val '' U) ⊆ onePointRestrict V ⁻¹' C),
      Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hV)
        (punit_equivariant _) h).hom := by
    intro C hC h
    subst hC
    exact bijective_cohomologyMap_onePointRestrict_onePointCompl M i hV
      (hV.isOpenMap_subtype_val U hU) (image_subset_iff.2 fun x _ => x.2)
  exact key _ (compl_onePointTrace_image_val U) h

omit [LocallyCompactSpace X] in
/-- **The collapse commutes with the extensions**: for open sets `U ⊆ U'` of `V` and their images
`D ⊆ D'` in `X`, the collapse maps `Ȟⁱ(V⁺, V⁺ − U) → Ȟⁱ(X⁺, X⁺ − D)` and the extensions commute. -/
theorem cohomologyMap_onePointRestrict_extendMap_apply (hV : IsOpen V) {U U' : Set V}
    {D D' : Set X} (hUU' : U ⊆ U') (hDD' : D ⊆ D')
    (h : onePointCompl D ⊆ onePointRestrict V ⁻¹' onePointCompl U)
    (h' : onePointCompl D' ⊆ onePointRestrict V ⁻¹' onePointCompl U')
    (y : compactCohomology V U M i) :
    (cohomologyMap .rel M i (continuous_onePointRestrict hV) (punit_equivariant _) h').hom
        ((extendMap M i hUU').hom y) =
      (extendMap M i hDD').hom
        ((cohomologyMap .rel M i (continuous_onePointRestrict hV) (punit_equivariant _) h).hom
          y) := by
  have hAC : onePointCompl D' ⊆ onePointRestrict V ⁻¹' onePointCompl U :=
    (onePointCompl_mono hDD').trans h
  rw [extendMap, extendMap, cohomologyMap_restrictMap_apply M i _ _ _ hAC,
    restrictMap_cohomologyMap_apply M i _ _ _ hAC]

end Collapse

section Subspace

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {n : ℕ}

/-- **Orientations restrict to open subspaces** (Bredon, p. 176): for an open set `V` of a locally
compact Hausdorff, `R`-orientable space `X`, the subspace `V` is `R`-orientable: the generator
of a cell `U ⊆ V` is the preimage of the generator of `U` in `X` under the collapse
`Ȟⁿ(V⁺, V⁺ − U; R) ≅ Ȟⁿ(X⁺, X⁺ − U; R)`. -/
theorem IsOrientable.subtype [T2Space X] [LocallyCompactSpace X] (h : IsOrientable R n X)
    {V : Set X} (hV : IsOpen V) : IsOrientable R n V := by
  obtain ⟨ε, hε⟩ := h
  have hc := fun U : Set V =>
    onePointCompl_subset_preimage_onePointRestrict_of_image_eq (U := U) rfl
  let φ := fun (U : Set V) (hU : IsOpenCell n U) => LinearEquiv.ofBijective _
    (bijective_cohomologyMap_onePointRestrict_image (Smith.fieldCoeff.{v, u} R) n hV hU.isOpen
      rfl (hc U))
  refine ⟨fun U hU => (φ U hU).symm (ε _ (hU.image_val hV)), fun U hU => ?_,
    fun U U' hU hU' h => (φ U' hU').injective ?_⟩
  · exact bijective_smul_map (hε.bijective _ _) _ (φ U hU).symm.bijective
  · rw [LinearEquiv.apply_symm_apply]
    change (cohomologyMap _ _ _ _ _ _).hom ((extendMap _ n h).hom _) = _
    rw [cohomologyMap_onePointRestrict_extendMap_apply _ n hV h (image_mono h) (hc U) (hc U')]
    change (extendMap _ n _).hom ((φ U hU) ((φ U hU).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, hε.extendMap_eq]

omit [TopologicalSpace X] in
/-- The extension `X⁺ ≅ Y⁺` of a homeomorphism maps `X⁺ − U` onto `Y⁺ − e(U)`. -/
theorem preimage_onePointCongr_onePointCompl_image {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (U : Set X) :
    e.onePointCongr ⁻¹' onePointCompl (e '' U) = onePointCompl U := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true (infty_mem_onePointCompl _) (infty_mem_onePointCompl _)
  | coe x =>
    change ((e x : Y) : OnePoint Y) ∈ onePointCompl _ ↔ _
    rw [coe_mem_onePointCompl, coe_mem_onePointCompl, e.injective.mem_set_image]

/-- **Orientability is invariant under homeomorphisms**: if `X ≅ Y` and `Y` is `R`-orientable,
then so is `X`. -/
theorem IsOrientable.of_homeomorph {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsOrientable R n Y) : IsOrientable R n X := by
  obtain ⟨ε, hε⟩ := h
  have hp := preimage_onePointCongr_onePointCompl_image e
  let φ := fun (U : Set X) => (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) n
    e.onePointCongr.continuous (punit_equivariant _) (hp U).ge).hom
  have hφ : ∀ U, Function.Bijective (φ U) := fun U =>
    bijective_cohomologyMap_homeomorph _ n e.onePointCongr (hp U)
  refine ⟨fun U hU => φ U (ε _ (hU.image_homeomorph e)),
    fun U hU => bijective_smul_map (hε.bijective _ _) _ (hφ U), fun U U' hU hU' h => ?_⟩
  have hAC : onePointCompl U' ⊆ e.onePointCongr ⁻¹' onePointCompl (e '' U) :=
    (onePointCompl_mono h).trans (hp U).ge
  simp only [φ]
  rw [extendMap, restrictMap_cohomologyMap_apply _ n _ _ _ hAC,
    ← cohomologyMap_restrictMap_apply _ n _ (onePointCompl_mono (image_mono h)) (hp U').ge hAC]
  exact congrArg _ (hε.extendMap_eq _ _ _ _ (image_mono h))

variable [T2Space X] [LocallyCompactSpace X]

/-- **Disjoint unions of orientable spaces are orientable** (Bredon, p. 176): if a locally
compact Hausdorff space `X` is the union of pairwise disjoint open sets `V i`, each of them
`R`-orientable, then `X` is `R`-orientable: every cell lies in exactly one `V i` (cells are
connected), and its generator is the image of the generator in `V i` under the collapse. -/
theorem isOrientable_of_iUnion {ι : Type*} (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (hcov : ⋃ i, V i = univ)
    (h : ∀ i, IsOrientable R n (V i)) : IsOrientable R n X := by
  choose ε' hε' using h
  -- every cell lies in some `V i`, and in only one
  have hsub : ∀ U, IsOpenCell n U → ∃ i, U ⊆ V i := fun U hU => by
    obtain ⟨x, hx⟩ := hU.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    refine ⟨i, hU.isPreconnected.subset_left_of_subset_union (v := ⋃ (j) (_ : j ≠ i), V j)
      (hV i) (isOpen_iUnion fun j => isOpen_iUnion fun _ => hV j) ?_ (fun y _ => ?_)
      ⟨x, hx, hi⟩⟩
    · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have huniq : ∀ U, IsOpenCell n U → ∀ i j, U ⊆ V i → U ⊆ V j → i = j := fun U hU i j hi hj => by
    by_contra hij
    obtain ⟨x, hx⟩ := hU.nonempty
    exact (hd hij).le_bot ⟨hi hx, hj hx⟩
  have himg : ∀ (i : ι) (U : Set X), U ⊆ V i → Subtype.val '' (Subtype.val ⁻¹' U : Set (V i)) = U :=
    fun i U hU => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hU]
  let δ := fun (i : ι) (U : Set X) (hU : IsOpenCell n U) (hUi : U ⊆ V i) =>
    (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) n (continuous_onePointRestrict (hV i))
      (punit_equivariant _)
      (onePointCompl_subset_preimage_onePointRestrict_of_image_eq (himg i U hUi))).hom
      (ε' i _ (hU.preimage_val hUi))
  have hδ : ∀ i U (hU : IsOpenCell n U) (hUi : U ⊆ V i),
      Function.Bijective fun r : R => r • δ i U hU hUi := fun i U hU hUi =>
    bijective_smul_map ((hε' i).bijective _ _) _
      (bijective_cohomologyMap_onePointRestrict_image _ n (hV i)
        (hU.isOpen.preimage continuous_subtype_val) (himg i U hUi) _)
  let ε := fun (U : Set X) (hU : IsOpenCell n U) =>
    δ (Classical.choose (hsub U hU)) U hU (Classical.choose_spec (hsub U hU))
  have hεδ : ∀ U (hU : IsOpenCell n U) i (hUi : U ⊆ V i), ε U hU = δ i U hU hUi :=
    fun U hU i hUi => by
      have hi := huniq U hU _ i (Classical.choose_spec (hsub U hU)) hUi
      simp only [ε]
      subst hi
      rfl
  refine ⟨ε, fun U hU => hδ _ U hU (Classical.choose_spec (hsub U hU)),
    fun U U' hU hU' h => ?_⟩
  set i := Classical.choose (hsub U' hU')
  have hU'i : U' ⊆ V i := Classical.choose_spec (hsub U' hU')
  rw [hεδ U hU i (h.trans hU'i), hεδ U' hU' i hU'i]
  simp only [δ]
  rw [← cohomologyMap_onePointRestrict_extendMap_apply _ n (hV i) (preimage_mono h) h]
  exact congrArg _ ((hε' i).extendMap_eq _ _ _ _ _)

/-- **Orientability is a property of the components** (Bredon, p. 176): a locally connected,
locally compact Hausdorff space `X` is `R`-orientable if and only if each of its connected
components is. -/
theorem isOrientable_iff_connectedComponent [LocallyConnectedSpace X] :
    IsOrientable R n X ↔ ∀ x : X, IsOrientable R n (connectedComponent x) := by
  refine ⟨fun h x => h.subtype isOpen_connectedComponent, fun h => ?_⟩
  refine isOrientable_of_iUnion (fun c : ConnectedComponents X => (↑) ⁻¹' {c})
    (fun c => ?_) (fun c c' hcc' => ?_) ?_ fun c => ?_
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  · exact (disjoint_singleton.2 hcc').preimage _
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact h x

end Subspace

section Compact

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The one-point compactification of a compact space** (Bredon, p. 176): for a compact
Hausdorff space `X`, the restriction `Ȟⁱ(X⁺, ∞; M) → Ȟⁱ(X; M)` along the inclusion `X → X⁺` is
bijective (`∞` is isolated; closed excision). -/
theorem bijective_cohomologyMap_coe_onePoint :
    Function.Bijective (cohomologyMap .rel M i OnePoint.continuous_coe (punit_equivariant _)
      (empty_subset _ : (∅ : Set X) ⊆ (↑) ⁻¹' ({∞} : Set (OnePoint X)))).hom := by
  have hι : IsClosedEmbedding ((↑) : X → OnePoint X) :=
    ⟨OnePoint.isOpenEmbedding_coe.isEmbedding, (isCompact_range OnePoint.continuous_coe).isClosed⟩
  exact bijective_cohomologyMap_of_isClosedEmbedding M i hι OnePoint.isClosed_infty
    OnePoint.range_coe_union_infty OnePoint.coe_preimage_infty

/-- **The one-point compactification of a compact space** (Bredon, p. 176): for a compact
Hausdorff space `X`, `Ȟⁱ(X⁺, ∞; M) ≅ Ȟⁱ(X; M)`. -/
def compactSpaceEquiv :
    cohomology PUnit.{1} (OnePoint X) {∞} M i ≃ₗ[R] cohomology PUnit.{1} X ∅ M i :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_coe_onePoint M i)

/-- **The top group of a compact orientable space** (Bredon, p. 176): a nonempty compact
connected Hausdorff, second countable, `R`-orientable space `X` that is locally Euclidean of
dimension `n` has `Ȟⁿ(X; R) ≅ R`. -/
theorem IsOrientable.nonempty_linearEquiv_of_compactSpace [SecondCountableTopology X]
    [PreconnectedSpace X] [Nonempty X] {n : ℕ} (h : IsOrientable R n X)
    (hX : IsLocallyEuclidean n X) :
    Nonempty (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{v, u} R) n ≃ₗ[R] R) := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv hX
  exact ⟨(compactSpaceEquiv _ n).symm.trans e⟩

end Compact

end TopComb.Cech
