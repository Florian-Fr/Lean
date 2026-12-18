module

public import TopComb.Cech.OrbitCylinderTaut

/-!
# The orbit space side of the braid of the mapping cylinder of an orbit map

Bredon, *Introduction to Compact Transformation Groups*, Section III.10 (pp. 160–162). The braid
of the triple `(M_π, X' ∪ M_A, F ∪ M_A)` has the connecting map `Ȟⁿ_{M_π}(F ∪ M_A, M_A) →
Ȟⁿ⁺¹(M_π, F ∪ M_A)`; under the replacements of p. 161 it is the connecting map of the triple
`(X*, X^G ∪ A*, A*)` of the orbit space, where `X^G` is regarded as a subspace of `X*`. On the
orbit space side, `Ȟ*(X*, X^G ∪ A*)` is the direct limit of `Ȟ*(X*, N* ∪ A*)` over the closed
neighbourhoods `N*` of `X^G` (`TopComb.Cech.tautIso`), and a family of isomorphisms between the
two direct systems, compatible with the restrictions, passes to the limits.

* `TopComb.Cech.orbitFixedHomeomorph`: for a closed orbit map, `X^G` is homeomorphic to its image
  in `X*`.
* `TopComb.Cech.isIso_cohomologyInMap_orbitMk_fixedPoints`: `π` induces
  `Ȟⁿ_{X*}(π X^G ∪ A*, A*) ≅ Ȟⁿ(X^G, A^G)`, and
  `TopComb.Cech.isIso_cohomologyInMap_proj_orbitCylFixed`: the projection `M_π → X*` induces
  `Ȟⁿ_{X*}(π X^G ∪ A*, A*) ≅ Ȟⁿ_{M_π}(F ∪ M_A, M_A)`.
* `TopComb.Cech.orbitCylFixed_connecting`: the connecting map of `(M_π, F ∪ M_A, M_A)` after the
  projection is the projection after the connecting map of `(X*, π X^G ∪ A*, A*)`.
* `TopComb.Cech.orbitCylTautTransfer`: a natural isomorphism between the direct systems
  `N* ↦ Ȟⁱ(M_π, T ∪ M_π|N*)` and `N* ↦ Ȟʲ(X*, A' ∪ N*)` gives
  `Ȟⁱ(M_π, T) ≅ Ȟʲ(X*, A' ∪ π X^G)`, compatible with the restrictions
  (`TopComb.Cech.restrictMap_comp_orbitCylTautTransfer_hom`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

open TopComb.MappingCylinder

section Fixed

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X]

/-- **The fixed set embeds in the orbit space**: for a closed orbit map, `x ↦ π x` is a closed
embedding of `X^G` into `X*`. -/
theorem isClosedEmbedding_orbitMk_fixedPoints (hπ : IsClosedMap (orbitMk G X)) :
    IsClosedEmbedding fun x : fixedPoints G X => orbitMk G X x :=
  .of_continuous_injective_isClosedMap ((orbitMk G X).continuous.comp continuous_subtype_val)
    (fun _ y h => Subtype.ext (eq_of_orbitMk_eq_of_mem_fixedPoints y.2 h))
    (hπ.comp isClosed_fixedPoints_of_continuousConstSMul.isClosedEmbedding_subtypeVal.isClosedMap)

omit [ContinuousConstSMul G X] [T2Space X] in
theorem range_orbitMk_fixedPoints :
    range (fun x : fixedPoints G X => orbitMk G X x) = orbitMk G X '' fixedPoints G X := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- **`X^G` regarded as a subspace of `X*`** (Bredon, p. 160): for a closed orbit map, `π`
restricts to a homeomorphism of `X^G` onto `π(X^G)`. -/
def orbitFixedHomeomorph (hπ : IsClosedMap (orbitMk G X)) :
    fixedPoints G X ≃ₜ (orbitMk G X '' fixedPoints G X : Set (orbitRel.Quotient G X)) :=
  (isClosedEmbedding_orbitMk_fixedPoints hπ).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_orbitMk_fixedPoints)

theorem coe_orbitFixedHomeomorph (hπ : IsClosedMap (orbitMk G X)) (x : fixedPoints G X) :
    (orbitFixedHomeomorph hπ x : orbitRel.Quotient G X) = orbitMk G X x :=
  rfl

variable [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [ParacompactSpace X] in
/-- **`Ȟⁿ_{X*}(X^G ∪ A*, A*) ≅ Ȟⁿ(X^G, A^G)`**: for a closed orbit map and a closed invariant
`A ⊆ X`, the map `X^G → X*`, `x ↦ π x`, induces an isomorphism from the groups of the triple
`(X*, π X^G ∪ π A, π A)` to those of the pair `(X^G, A ∩ X^G)`. -/
theorem isIso_cohomologyInMap_orbitMk_fixedPoints (hπ : IsClosedMap (orbitMk G X)) {A : Set X}
    (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A) {S B : Set (orbitRel.Quotient G X)}
    (hS : S = orbitMk G X '' fixedPoints G X ∪ orbitMk G X '' A) (hB : B = orbitMk G X '' A)
    (hBS : B ⊆ S) (hc : Continuous fun x : fixedPoints G X => orbitMk G X x)
    (hSi : univ ⊆ (fun x : fixedPoints G X => orbitMk G X x) ⁻¹' S)
    (hBi : Subtype.val ⁻¹' A ⊆ (fun x : fixedPoints G X => orbitMk G X x) ⁻¹' B) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n hc (fun _ _ => rfl) (subset_univ _) hBS
      hSi hBi) := by
  let e := orbitFixedHomeomorph (G := G) (X := X) hπ
  have hpre : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) =
      e ⁻¹' (Subtype.val ⁻¹' (orbitMk G X '' A)) := by
    ext x
    rw [mem_preimage, mem_preimage, mem_preimage, coe_orbitFixedHomeomorph]
    exact ⟨fun hx => ⟨x.1, hx, rfl⟩, fun ⟨a, ha, he⟩ => mem_of_orbitMk_eq hA he.symm ha⟩
  exact isIso_cohomologyInMap_of_piece M n isClosed_orbitMk_fixedPoints
    (isClosed_orbitMk_image hA hAc) hS hB ⟨e, e.continuous⟩ hpre hBS hc hSi hBi
    (isIso_cohomologyMap_homeomorph M n e hpre.le hpre.ge)

/-- **`Ȟⁿ_{X*}(X^G ∪ A*, A*) ≅ Ȟⁿ_{M_π}(F ∪ M_A, M_A)`**: for a closed orbit map and a closed
invariant `A ⊆ X`, the projection `M_π → X*` induces an isomorphism of the groups of the triples
(Bredon, p. 161, "we may replace the pair `(M_π, F)` by `(X*, X^T)`", relative to `A`). -/
theorem isIso_cohomologyInMap_proj_orbitCylFixed (hπ : IsClosedMap (orbitMk G X)) {A : Set X}
    (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A) {S B : Set (OrbitCyl G X)}
    (hS : S = orbitCylFixed G X ∪ orbitCylOver G X A) (hB : B = orbitCylOver G X A)
    (hBS : B ⊆ S) {S' B' : Set (orbitRel.Quotient G X)}
    (hS' : S' = orbitMk G X '' fixedPoints G X ∪ orbitMk G X '' A) (hB' : B' = orbitMk G X '' A)
    (hBS' : B' ⊆ S') (hSp : S ⊆ proj (orbitMk G X) ⁻¹' S')
    (hBp : B ⊆ proj (orbitMk G X) ⁻¹' B') :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n (proj (orbitMk G X)).continuous
      (fun _ _ => rfl) hBS hBS' hSp hBp) := by
  have hc : Continuous fun x : fixedPoints G X => incl (orbitMk G X) x :=
    (incl _).continuous.comp continuous_subtype_val
  have hSi : univ ⊆ (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' S := fun x _ => by
    rw [hS]
    exact Or.inl ((incl_mem_orbitCylOver smul_fixedPoints_subset).2 x.2)
  have hBi : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆
      (fun x : fixedPoints G X => incl (orbitMk G X) x) ⁻¹' B := fun x hx => by
    rw [mem_preimage, hB]
    exact (incl_mem_orbitCylOver hA).2 hx
  have i₁ := isIso_cohomologyInMap_orbitCylFixed M n hA hAc hS hB hBS hc hSi hBi
  have hc' : Continuous fun x : fixedPoints G X => orbitMk G X x :=
    (orbitMk G X).continuous.comp continuous_subtype_val
  have hSi' : univ ⊆ (fun x : fixedPoints G X => orbitMk G X x) ⁻¹' S' := fun x _ => by
    rw [hS']
    exact Or.inl ⟨x.1, x.2, rfl⟩
  have hBi' : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆
      (fun x : fixedPoints G X => orbitMk G X x) ⁻¹' B' := fun x hx => by
    rw [mem_preimage, hB']
    exact ⟨x.1, hx, rfl⟩
  have i₂ := isIso_cohomologyInMap_orbitMk_fixedPoints M n hπ hA hAc hS' hB' hBS' hc' hSi' hBi'
  have hfun : (⇑(proj (orbitMk G X)) ∘ fun x : fixedPoints G X => incl (orbitMk G X) x) =
      fun x : fixedPoints G X => orbitMk G X x := by
    funext x
    exact congrFun proj_comp_incl_orbitMk x.1
  have e := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hc
    (fun _ _ => rfl) (proj (orbitMk G X)).continuous (fun _ _ => rfl)
    ((proj _).continuous.comp hc) (fun _ _ => rfl) hBS'
    (hBA := subset_univ (Subtype.val ⁻¹' A : Set (fixedPoints G X))) (hBA' := hBS) hSi hBi hSp hBp
    (fun x _ => hSp (hSi (mem_univ x))) fun _ hx => hBp (hBi hx)
  have e₂ := cohomologyInMap_congr M n hfun (subset_univ _) hBS' ((proj _).continuous.comp hc) hc'
    (fun x _ => hSp (hSi (mem_univ x))) (fun _ hx => hBp (hBi hx)) hSi' hBi'
  have : IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n (proj (orbitMk G X)).continuous
      (fun _ _ => rfl) hBS hBS' hSp hBp ≫ cohomologyInMap .rel M n hc (fun _ _ => rfl)
        (subset_univ _) hBS hSi hBi) := by
    rw [← e, e₂]
    exact i₂
  exact IsIso.of_isIso_comp_right _ (cohomologyInMap .rel M n hc (fun _ _ => rfl)
    (subset_univ _) hBS hSi hBi)

end Fixed

section Connecting

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The connecting map of `(M_π, F ∪ M_A, M_A)` on the orbit space** (Bredon, p. 161,
Figure III-4): for `S ⊆ proj⁻¹(S')` and `B ⊆ proj⁻¹(B')`, the projection carries the connecting
map `Ȟⁿ_{X*}(S', B') → Ȟⁿ⁺¹(X*, S')` to `Ȟⁿ_{M_π}(S, B) → Ȟⁿ⁺¹(M_π, S)`. With
`S = F ∪ M_A`, `B = M_A`, `S' = π X^G ∪ A*`, `B' = A*` both projections are isomorphisms
(`TopComb.Cech.isIso_cohomologyInMap_proj_orbitCylFixed`, `TopComb.Cech.orbitCylOverIso`). -/
theorem orbitCylFixed_connecting {S B : Set (OrbitCyl G X)} (hBS : B ⊆ S)
    {S' B' : Set (orbitRel.Quotient G X)} (hBS' : B' ⊆ S') (hSp : S ⊆ proj (orbitMk G X) ⁻¹' S')
    (hBp : B ⊆ proj (orbitMk G X) ⁻¹' B') :
    cohomologyInMap (G := PUnit.{1}) .rel M n (proj (orbitMk G X)).continuous (fun _ _ => rfl)
        hBS hBS' hSp hBp ≫ cohomologyInConnecting PUnit.{1} .rel hBS M n =
      cohomologyInConnecting PUnit.{1} .rel hBS' M n ≫
        cohomologyMap (G := PUnit.{1}) (X := OrbitCyl G X) .rel M (n + 1)
          (proj (orbitMk G X)).continuous (fun _ _ => rfl) hSp :=
  cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (X := OrbitCyl G X)
    (Y := orbitRel.Quotient G X) (k := .rel) (M := M) (n := n) (proj _).continuous
    (fun _ _ => rfl) hSp hBp

/-- `F ∪ M_A = M_{X^G ∪ A}` lies over `π X^G ∪ A*`. -/
theorem orbitCylFixed_union_eq {A : Set X} (hA : ∀ g : G, g • A ⊆ A) :
    orbitCylFixed G X ∪ orbitCylOver G X A =
      proj (orbitMk G X) ⁻¹' (orbitMk G X '' fixedPoints G X ∪ orbitMk G X '' A) := by
  rw [preimage_union, ← orbitCylOver_eq_preimage smul_fixedPoints_subset,
    ← orbitCylOver_eq_preimage hA]
  rfl

end Connecting

section Taut

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Passing to the direct limits** (Bredon, proof of Lemma III.10.4: `Ȟ*(X*, X^T) =
lim Ȟ*(X*, N*)` and `Ȟ*(M_π, X') = lim Ȟ*(M_π, N ∪ X')`): a natural isomorphism between the
direct systems `N* ↦ Ȟⁱ(M_π, T ∪ M_π|N*)` and `N* ↦ Ȟʲ(X*, A' ∪ N*)` over the closed
neighbourhoods `N*` of `π X^G` gives `Ȟⁱ(M_π, T) ≅ Ȟʲ(X*, A' ∪ π X^G)`, for a closed orbit map
and `T ⊇ F`. -/
def orbitCylTautTransfer (hπ : IsClosedMap (orbitMk G X)) {T : Set (OrbitCyl G X)}
    (hFT : orbitCylFixed G X ⊆ T) (A' : Set (orbitRel.Quotient G X)) {i j : ℕ}
    (φ : comapTautDiagram M i (orbitCylTautSystem hFT) ≅
      tautDiagram M j (tautSystem_union A' (orbitMk G X '' fixedPoints G X))) :
    cohomology PUnit.{1} (OrbitCyl G X) T M i ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X) (A' ∪ orbitMk G X '' fixedPoints G X) M j :=
  (orbitCylTautIso M i hπ hFT).symm ≪≫ HasColimit.isoOfNatIso φ ≪≫
    tautIso M j A' (orbitMk G X '' fixedPoints G X)

/-- **The limit isomorphism is compatible with the restrictions**: restricting from
`Ȟⁱ(M_π, T ∪ M_π|N*)` to `Ȟⁱ(M_π, T)` and applying `TopComb.Cech.orbitCylTautTransfer` is applying
the isomorphism at `N*` and restricting from `Ȟʲ(X*, A' ∪ N*)` to `Ȟʲ(X*, A' ∪ π X^G)`. -/
theorem restrictMap_comp_orbitCylTautTransfer_hom (hπ : IsClosedMap (orbitMk G X))
    {T : Set (OrbitCyl G X)} (hFT : orbitCylFixed G X ⊆ T) (A' : Set (orbitRel.Quotient G X))
    {i j : ℕ}
    (φ : comapTautDiagram M i (orbitCylTautSystem hFT) ≅
      tautDiagram M j (tautSystem_union A' (orbitMk G X '' fixedPoints G X)))
    (N : ClosedNbhd (orbitMk G X '' fixedPoints G X)) :
    restrictMap M i (subset_union_left :
        T ⊆ T ∪ proj (orbitMk G X) ⁻¹' (OrderDual.ofDual N).1) ≫
        (orbitCylTautTransfer M hπ hFT A' φ).hom =
      φ.hom.app N ≫ restrictMap M j (union_subset_union_right A'
        (subset_of_mem_nhdsSet (OrderDual.ofDual N).2.2)) := by
  rw [← ι_orbitCylTautIso_hom M i hπ hFT N]
  erw [Category.assoc, Iso.hom_inv_id_assoc, HasColimit.ι_isoOfNatIso_hom_assoc]
  exact congrArg (φ.hom.app N ≫ ·)
    ((tautSystem_union A' (orbitMk G X '' fixedPoints G X)).ι_colimitIso_hom M j N)

end Taut

end TopComb.Cech
