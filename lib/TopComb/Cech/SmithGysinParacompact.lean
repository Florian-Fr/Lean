module

public import TopComb.Cech.SmithGysinRational
public import TopComb.Cech.ThomFree

/-!
# Lemma III.10.4 for circle actions on paracompact spaces

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.4 (p. 160) and the
description of the map `μ^*` of the Smith–Gysin sequence by the Euler class (p. 162), for a
continuous action of the circle on a paracompact Hausdorff space `X`. There is no further assumption
on the orbit space `X*`.

* `Cech.semifreeIso`: `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)` for a semifree action and
  arbitrary coefficients, and `Cech.subsingleton_orbitCylAug_union_of_semifree`: the groups of the
  degrees `0` and `1` vanish;
* `Cech.smithGysinEuler_semifreeIso_restrictMap`: `μ^*` is the cup product with the Euler class;
* `Cech.rationalIso`, `Cech.subsingleton_orbitCylAug_of_rational`: the case of isotropy groups in
  `μ_N` outside `X^T` and coefficients in a `ℚ`-algebra.

The proof is that of the book: excision, the Thom isomorphism of the free part over the complement
of a neighbourhood `N*` of `X^T`, and the passage to the limit over `N*`, as in
`TopComb.Cech.SemifreeThom`. The Thom isomorphism is that of `TopComb.Cech.ThomFree`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section Semifree

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

/-- **The isomorphism of Lemma III.10.4 at a closed neighbourhood `N*` of `X^T`** (Bredon, p. 161):
excision, the Thom isomorphism of the free part over `B_N = X* ∖ int N*`, and excision back:
`Ȟⁱ(X*, A* ∪ N*; M) ≅ Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*; M)`. -/
def semifreeNbhdEquiv {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N)
    (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i ≃ₗ[R]
      cohomology PUnit.{1} (OrbitCyl Circle X)
        (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N) M
        (i + 2) :=
  (LinearEquiv.ofBijective _ (bijective_outsideBase M i hN
      (isClosed_orbitMk_image_union hA hAc hN) subset_union_right)).trans
    ((LinearEquiv.ofBijective _ (bijective_thomMap_freeThomClass R (outsidePart_free hfree hFN)
      ((isClosed_orbitMk_image_union hA hAc hN).preimage (outsideBase N).continuous) M i)).trans
    (LinearEquiv.ofBijective _
      (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (i + 2))).symm)

theorem semifreeNbhdEquiv_spec {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (cohomologyMap .rel M (i + 2) (outsideCyl N).continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug hA (hFN.trans interior_subset)).ge).hom
        (semifreeNbhdEquiv M hfree hA hAc hN hFN i x) =
      thomMap (circleCylProj _).continuous
        (freeThomClass R (outsidePart_free hfree hFN)) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (i + 2))) _

end Semifree

section Natural

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  {N N' : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N) (hN' : IsClosed N')
  (hNN : N' ⊆ N) (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N')


/-- **The isomorphisms of Lemma III.10.4 at `N*' ⊆ N*` are compatible with the restrictions**
(Bredon, p. 161): by the naturality of the Thom class of the free part under the inclusion
`π⁻¹(B_N) ⊆ π⁻¹(B_N')`. -/
theorem restrictMap_semifreeNbhdEquiv (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (restrictMap M (i + 2) (union_subset_union_right _ (preimage_mono hNN) :
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N' ⊆ _)).hom
        (semifreeNbhdEquiv M hfree hA hAc hN (interior_subset_of_subset_interior hNN hFN) i x) =
      semifreeNbhdEquiv M hfree hA hAc hN' hFN i
        ((restrictMap M i (union_subset_union_right _ hNN :
          orbitMk Circle X '' A ∪ N' ⊆ _)).hom x) := by
  have hFN₁ := interior_subset_of_subset_interior hNN hFN
  have hFN' := hFN.trans interior_subset
  set y := semifreeNbhdEquiv M hfree hA hAc hN hFN₁ i x with hy
  -- the maps of the free parts over `B_N ⊆ B_N'`
  have hKK : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆
      circleQuotientMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) ⁻¹'
        (outsideBase N' ⁻¹' (orbitMk Circle X '' A ∪ N)) := fun q hq => by
    rw [mem_preimage, mem_preimage, outsideBase_circleQuotientMap_outsideIncl]
    exact hq
  -- `F^*` is injective
  have hinj : Function.Injective (cohomologyMap .rel M (i + 2)
      (cylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN)).continuous
      (punit_equivariant _) (thomSet_subset_preimage_cylMap _ _ hKK)).hom := by
    refine injective_of_bijective_comp ?_
      (bijective_outsideCyl_orbitCylAug M hA hAc hN' hN hNN hFN (i + 2)).2
    have e : ∀ z, _ := cohomologyMap_cylMap_outsideIncl_apply M hNN (n := i + 2)
      (thomSet_subset_preimage_cylMap _ _ hKK)
      (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge
      (preimage_outsideCyl_orbitCylAug (W := N) hA (hFN₁.trans interior_subset)).ge
    rw [show _ ∘ _ = _ from funext e]
    exact bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN₁ (i + 2)
  -- the key identity over `B_N'`, relative to `A* ∪ N`
  have key : (cohomologyMap .rel M (i + 2) (outsideCyl N').continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge).hom y =
      thomMap (circleCylProj _).continuous
        (freeThomClass R (outsidePart_free hfree hFN)) M _ i
        ((cohomologyMap .rel M i (outsideBase N').continuous (punit_equivariant _)
          (subset_rfl : outsideBase N' ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) := by
    apply hinj
    rw [cohomologyMap_cylMap_outsideIncl_apply M hNN _ _
      (preimage_outsideCyl_orbitCylAug hA (hFN₁.trans interior_subset)).ge, hy,
      semifreeNbhdEquiv_spec,
      cohomologyMap_cylMap_freeThomMap _ _ _ (outsidePart_free hfree hFN₁) M hKK,
      cohomologyMap_cohomologyMap_apply M i _ _ (outsideBase N).continuous
        (outsideBase_circleQuotientMap_outsideIncl hNN)]
  apply (bijective_outsideCyl_orbitCylAug M hA hAc hN' hN' subset_rfl hFN (i + 2)).1
  have hS : orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N' ⊆
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N :=
    union_subset_union_right _ (preimage_mono hNN)
  have hL : orbitMk Circle X '' A ∪ N' ⊆ orbitMk Circle X '' A ∪ N :=
    union_subset_union_right _ hNN
  rw [semifreeNbhdEquiv_spec,
    cohomologyMap_restrictMap_apply M (i + 2) (outsideCyl N').continuous hS
    (preimage_outsideCyl_orbitCylAug (W := N') hA hFN').ge
    ((preimage_outsideCyl_orbitCylAug (W := N') hA hFN').ge.trans (preimage_mono hS)),
    ← restrictMap_cohomologyMap_apply M (i + 2) (outsideCyl N').continuous
    (union_subset_union_right _ (preimage_mono (preimage_mono hL)))
    (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge, key,
    cohomologyMap_restrictMap_apply M i (outsideBase N').continuous hL subset_rfl
      (preimage_mono hL),
    ← restrictMap_cohomologyMap_apply M i (outsideBase N').continuous (preimage_mono hL)
      subset_rfl]
  exact thomMap_cohomologyMapOfSubset _ _ M (preimage_mono (union_subset_union_right _ hNN)) i _

end Natural

section Lemma

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

/-- **The isomorphism of the direct systems of Lemma III.10.4** (Bredon, p. 161): over the closed
neighbourhoods `N*` of `X^T` in `X*`, `Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*; M) ≅ Ȟⁱ(X*, A* ∪ N*; M)`,
compatibly with the restrictions. -/
def semifreeNbhdDiagramIso (i : ℕ) :
    comapTautDiagram M (i + 2)
        (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A)))
      ≅ tautDiagram M i (tautSystem_union (orbitMk Circle X '' A)
        (orbitMk Circle X '' fixedPoints Circle X)) :=
  NatIso.ofComponents (fun N => (semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).symm.toModuleIso) fun {N N'} f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := (semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).surjective y
    have hNN : (OrderDual.ofDual N').1 ⊆ (OrderDual.ofDual N).1 := leOfHom f
    change (semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N').2.1
        (subset_interior_closedNbhd N') i).symm
        ((restrictMap M (i + 2) (union_subset_union_right _ (preimage_mono hNN))).hom
          (semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x)) =
      (restrictMap M i (union_subset_union_right _ hNN)).hom
        ((semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N).2.1
          (subset_interior_closedNbhd N) i).symm
          (semifreeNbhdEquiv M hfree hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x))
    rw [LinearEquiv.symm_apply_apply, restrictMap_semifreeNbhdEquiv M hfree hA hAc
      (OrderDual.ofDual N).2.1 (OrderDual.ofDual N').2.1 hNN (subset_interior_closedNbhd N'),
      LinearEquiv.symm_apply_apply]

/-- **Lemma III.10.4, semifree case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 160): for a semifree action of the circle on a paracompact Hausdorff space `X`
and a closed invariant `A ⊆ X`, `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)`
for every coefficient module `M`, with `X^T` regarded as the subspace `π(X^T)` of `X*`. -/
def semifreeIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M
        (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  orbitCylTautTransfer M isClosedMap_orbitMk_circle orbitCylFixed_subset_orbitCylAug_union
    (orbitMk Circle X '' A) (semifreeNbhdDiagramIso M hfree hA hAc i)

/-- **The isomorphism of Lemma III.10.4 is the limit of those at the neighbourhoods `N*`**: the
inverse sends the restriction of `x ∈ Ȟⁱ(X*, A* ∪ N*)` to the restriction of its image in
`Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*)`. -/
theorem semifreeIso_inv_restrictMap {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (semifreeIso M hfree hA hAc i).inv.hom
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (i + 2) (subset_union_left :
        orbitCylAug Circle X ∪ orbitCylOver Circle X A ⊆ _ ∪ proj (orbitMk Circle X) ⁻¹' N)).hom
        (semifreeNbhdEquiv M hfree hA hAc hN hFN i x) := by
  let N' : ClosedNbhd (orbitMk Circle X '' fixedPoints Circle X) :=
    OrderDual.toDual ⟨N, hN, subset_interior_iff_mem_nhdsSet.1 hFN⟩
  have e : (semifreeIso M hfree hA hAc i).hom.hom
      ((restrictMap M (i + 2) (subset_union_left :
        orbitCylAug Circle X ∪ orbitCylOver Circle X A ⊆ _ ∪ proj (orbitMk Circle X) ⁻¹' N)).hom
        (semifreeNbhdEquiv M hfree hA hAc hN hFN i x)) =
      (restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom
        (((semifreeNbhdDiagramIso M hfree hA hAc i).hom.app N').hom
          (semifreeNbhdEquiv M hfree hA hAc hN hFN i x)) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp_orbitCylTautTransfer_hom M isClosedMap_orbitMk_circle
        orbitCylFixed_subset_orbitCylAug_union (orbitMk Circle X '' A)
        (semifreeNbhdDiagramIso M hfree hA hAc i) N')) _
  have e' : ((semifreeNbhdDiagramIso M hfree hA hAc i).hom.app N').hom
      (semifreeNbhdEquiv M hfree hA hAc hN hFN i x) = x :=
    LinearEquiv.symm_apply_apply _ x
  rw [e'] at e
  rw [← e]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((semifreeIso M hfree hA hAc i).hom_inv_id)) _

/-- **`μ^*` is the cup product with the Euler class** (Bredon, p. 162, "the homomorphism `μ^*` is
the cup product with an element, the euler class"): for a closed neighbourhood `N*` of `X^T` and
`x ∈ Ȟⁱ(X*, A* ∪ N*)`, let `y ∈ Ȟⁱ⁺²(X*, A* ∪ N*)` correspond under excision to `e ∪ x`, `e` the
Euler class of the free part `π⁻¹(B_N)` over `B_N = X* ∖ int N*`. Then `μ^*` sends the restriction
of `x` to `Ȟⁱ(X*, A* ∪ X^T)` to the restriction of `y`. The excision map
`Ȟⁱ⁺²(X*, A* ∪ N*) → Ȟⁱ⁺²(B_N, B_N ∩ (A* ∪ N*))` is bijective
(`TopComb.Cech.bijective_outsideBase`), so `y` exists and is unique. -/
theorem smithGysinEuler_semifreeIso_restrictMap {N : Set (orbitRel.Quotient Circle X)}
    (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i)
    (y : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M (i + 2))
    (hy : (cohomologyMap .rel M (i + 2) (outsideBase N).continuous (punit_equivariant _)
        (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y =
      gysinCup (eulerClass (freeThomClass R (outsidePart_free hfree hFN))) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x)) :
    smithGysinEuler M hA (semifreeIso M hfree hA hAc) i
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (i + 2) (union_subset_union_right _ (hFN.trans interior_subset))).hom y := by
  have hFN₁ := hFN.trans interior_subset
  have hT : outsideCyl N ⁻¹' (proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N)) =
      cylOver _ (outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N)) := by
    ext m
    change proj (orbitMk Circle X) (outsideCyl N m) ∈ orbitMk Circle X '' A ∪ N ↔
      outsideBase N (circleCylProj _ m) ∈ orbitMk Circle X '' A ∪ N
    rw [proj_outsideCyl]
  have hSN : proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N := by
    rw [orbitCylAug_union_eq hA hFN₁]
    exact subset_union_right
  have hTS : cylOver _ (outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N)) ⊆ outsideCyl N ⁻¹'
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N) :=
    hT.ge.trans (preimage_mono hSN)
  have key : (cohomologyMap .rel M (i + 2) (proj (orbitMk Circle X)).continuous
      (punit_equivariant _)
      (subset_rfl : proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y =
      (restrictMap M (i + 2) hSN).hom (semifreeNbhdEquiv M hfree hA hAc hN hFN i x) := by
    apply (bijective_outsideCyl M (i + 2) hN
      ((isClosed_orbitMk_image_union hA hAc hN).preimage (proj _).continuous)
      (preimage_mono subset_union_right) hT).1
    rw [cohomologyMap_cohomologyMap_apply M (i + 2) (outsideCyl N).continuous (proj _).continuous
      ((outsideBase N).continuous.comp (circleCylProj _).continuous) (proj_outsideCyl N) hT.ge
      subset_rfl (fun _ h => h),
      ← cohomologyMap_cohomologyMap_apply M (i + 2) (circleCylProj _).continuous
        (outsideBase N).continuous ((outsideBase N).continuous.comp (circleCylProj _).continuous)
        (fun _ => rfl) subset_rfl subset_rfl (fun _ h => h), hy]
    refine (cylPullback_gysinCup M _ i _).trans ?_
    rw [cohomologyMap_restrictMap_apply M (i + 2) (outsideCyl N).continuous hSN hT.ge hTS,
      ← restrictMap_cohomologyMap_apply M (i + 2) (outsideCyl N).continuous subset_union_right
        (preimage_outsideCyl_orbitCylAug hA hFN₁).ge hTS, semifreeNbhdEquiv_spec]
  apply (smithGysinBaseEquiv M hA (i + 2)).injective
  have hBN : orbitCylFixed Circle X ∪ orbitCylOver Circle X A ⊆
      proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) := by
    rw [← orbitCylFixed_union_eq_preimage hA]
    exact preimage_mono (union_subset_union_right _ hFN₁)
  rw [show smithGysinBaseEquiv M hA (i + 2) (smithGysinEuler M hA
      (semifreeIso M hfree hA hAc) i _) = _ from LinearEquiv.apply_symm_apply _ _,
    LinearMap.comp_apply, semifreeIso_inv_restrictMap M hfree hA hAc hN hFN,
    smithGysinBaseEquiv_apply]
  have e₁ := cohomologyMap_restrictMap_apply M (i + 2) (proj (orbitMk Circle X)).continuous
    (union_subset_union_right _ hFN₁) (orbitCylFixed_union_eq_preimage hA).ge hBN y
  have e₂ := restrictMap_cohomologyMap_apply M (i + 2) (proj (orbitMk Circle X)).continuous hBN
    subset_rfl hBN y
  have e₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M (i + 2)
    (orbitCylFixed_union_subset_orbitCylAug_union (A := A)) subset_union_left
    (hBN.trans hSN))) (semifreeNbhdEquiv M hfree hA hAc hN hFN i x)
  have e₄ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M (i + 2)
    hBN hSN (hBN.trans hSN))) (semifreeNbhdEquiv M hfree hA hAc hN hFN i x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₃ e₄
  exact e₃.trans (e₄.symm.trans ((congrArg (restrictMap M (i + 2) hBN).hom key.symm).trans
    (e₂.trans e₁.symm)))

include hfree hA hAc in
/-- **Lemma III.10.4 in degrees `0` and `1`** (Bredon, p. 160): `Ȟᵏ(M_π, X' ∪ M_A; M) = 0` for
`k < 2`, for a semifree action: at every closed neighbourhood `N*` of
`X^T`, `Ȟᵏ(M_π, X' ∪ M_A ∪ M_π|N*)` is the group of the Thom pair over `B_N` in degree `k < 2`,
which vanishes, and `Ȟᵏ(M_π, X' ∪ M_A)` is their direct limit. -/
theorem subsingleton_orbitCylAug_union_of_semifree {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M k) := by
  have hobj : ∀ N, IsZero ((comapTautDiagram M k
      (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A)))).obj N) := by
    intro N
    have hN := (OrderDual.ofDual N).2.1
    have hFN := subset_interior_closedNbhd N
    have hinj := (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN k).1
    have hK : IsClosed (outsideBase (OrderDual.ofDual N).1 ⁻¹'
        (orbitMk Circle X '' A ∪ (OrderDual.ofDual N).1)) :=
      (isClosed_orbitMk_image_union hA hAc hN).preimage (outsideBase _).continuous
    have hsub : Subsingleton (cohomology PUnit.{1} (CircleCyl (outsidePart (OrderDual.ofDual N).1))
        (circleFace _ ∪ cylOver _ (outsideBase (OrderDual.ofDual N).1 ⁻¹'
          (orbitMk Circle X '' A ∪ (OrderDual.ofDual N).1))) M k) := by
      exact subsingleton_cohomology_thomSet R (outsidePart_free hfree hFN) hK M hk
    change IsZero (cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪
      orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' (OrderDual.ofDual N).1) M k)
    have := hinj.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  have hcol : IsZero (colimit (comapTautDiagram M k
      (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A))))) :=
    (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun N => (hobj N).eq_of_src _ _)
  exact ModuleCat.isZero_iff_subsingleton.1
    (hcol.of_iso (orbitCylTautIso M k isClosedMap_orbitMk_circle
      (orbitCylFixed_subset_orbitCylAug_union (A := A))).symm)

end Lemma

section Finitistic

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

theorem semifreeNbhdEquiv_eq {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ) :
    semifreeNbhdEquiv M hfree hA hAc hN hFN i = semifreeEquiv M hfree hB hA hAc hN hFN i := by
  refine LinearEquiv.ext fun x =>
    (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (i + 2)).1 ?_
  rw [semifreeNbhdEquiv_spec, semifreeEquiv_spec, freeThomClass_eq]

/-- For a finitistic orbit space `Cech.semifreeIso` is the isomorphism `Cech.semifreeThomIso`. -/
theorem semifreeIso_eq (i : ℕ) :
    semifreeIso M hfree hA hAc i = semifreeThomIso M hfree hB hA hAc i := by
  refine congrArg (orbitCylTautTransfer M isClosedMap_orbitMk_circle
    orbitCylFixed_subset_orbitCylAug_union (orbitMk Circle X '' A)) ?_
  refine Iso.ext (NatTrans.ext (funext fun N => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)))
  exact congrArg (fun e : _ ≃ₗ[R] _ => e.symm y) (semifreeNbhdEquiv_eq M hfree hB hA hAc _ _ i)

end Finitistic

section Rational

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R] [Algebra ℚ R]
  (M : ModuleCat.{max u v} R) (N : ℕ) [NeZero N]
  (hfin : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N)

/-- **Lemma III.10.4 with rational coefficients** (Bredon, *Introduction to Compact Transformation
Groups*, p. 161): for a continuous action of the circle on a paracompact Hausdorff space `X`
whose isotropy groups other than `T` lie in `μ_N`, and coefficients in a
`ℚ`-algebra, `Ȟⁱ⁺²(M_π, X'; M) ≅ Ȟⁱ(X*, X^T; M)` (written with the empty `A`): the isomorphism of
Theorem III.7.2 to `Ȟⁱ⁺²(M_ρ, X'_ρ)` for the semifree circle space `X/μ_N`, the semifree case
there, and `X_ρ* ≅ X*`. -/
def rationalIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X ∅) M
        (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' ∅ ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  haveI := t2Space_rootsQuot (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot (X := X) (N := N)
  haveI := t2Space_rootsQuot_orbit (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  rootsAugIso M N (i + 2) ≪≫
    semifreeIso M (rootsQuot_semifree hfin)
      smul_empty_subset isClosed_empty i ≪≫
    (cohomologyIsoOfHomeomorph .rel M i rootsQuotOrbitHomeomorph
      preimage_rootsQuotOrbitHomeomorph).symm

include hfin in
/-- **Lemma III.10.4 with rational coefficients in degrees `0` and `1`** (Bredon, p. 161):
`Ȟᵏ(M_π, X'; M) = 0` for `k < 2`. -/
theorem subsingleton_orbitCylAug_of_rational {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X ∅) M k) := by
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have := subsingleton_orbitCylAug_union_of_semifree M (rootsQuot_semifree hfin)
    (A := ∅) smul_empty_subset isClosed_empty hk
  exact (rootsAugIso M N k).toLinearEquiv.injective.subsingleton

end Rational

end TopComb.Cech
