module

public import TopComb.Cech.QuaternionThomFree
public import TopComb.Cech.SemifreeThom

/-!
# Lemma III.10.4 for groups with a Thom class

Let `G` be a compact path connected Lie group for which the cone over `G` has a Thom class of even
degree `d > 0` (`Cech.EvenThom.IsThomGroup`), for instance the unit quaternions with `d = 4`. For a
semifree action of `G` on a paracompact Hausdorff space `X` with finitistic orbit space `X*`,
`Ȟᵈ⁺ⁱ(M_π, X'; M) ≅ Ȟⁱ(X*, X^G; M)` for every coefficient module `M`, with `M_π` the mapping
cylinder of the orbit map and `X' = X ∪ F`, and the groups `Ȟʲ(M_π, X'; M)`, `j < d`, vanish. For
the circle this is Lemma III.10.4 of Bredon, *Introduction to Compact Transformation Groups*
(pp. 160–161), proved in `Cech/SemifreeThom.lean`; the argument is the same, with the Thom class of
`Cech/QuaternionThomFree.lean`. The version for the unit quaternions is the step of Exercise III.12
(p. 169) corresponding to that lemma.

* `Cech.EvenThom.outsidePart W`: the free part `π⁻¹(X* ∖ int W)`, with `Cech.EvenThom.outsideBase W`
  and `Cech.EvenThom.outsideCyl W` the maps of its orbit space and disk bundle into `X*` and `M_π`.
* `Cech.EvenThom.semifreeThomIso`: `Ȟᵈ⁺ⁱ(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^G; M)` for a closed
  invariant `A ⊆ X`.
* `Cech.EvenThom.subsingleton_cohomology_semifree`: `Ȟʲ(M_π, X' ∪ M_A; M) = 0` for `j < d`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech.EvenThom

section Outside

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The free part `π⁻¹(X* ∖ int W)`** over the complement of the interior of `W ⊆ X*`. -/
abbrev outsidePart (W : Set (orbitRel.Quotient G X)) : SubMulAction G X :=
  orbitPreimage (interior W)ᶜ

/-- The map of orbit spaces `π⁻¹(B_W)/G → X*`, `B_W = X* ∖ int W`. -/
def outsideBase (W : Set (orbitRel.Quotient G X)) :
    C(orbitRel.Quotient G (outsidePart W), orbitRel.Quotient G X) :=
  orbitQuotientMap (P' := outsidePart W) continuous_subtype_val fun _ _ => rfl

theorem outsideBase_mk (W : Set (orbitRel.Quotient G X)) (x : outsidePart W) :
    outsideBase W (orbitMk G _ x) = orbitMk G X x.1 :=
  rfl

/-- The map of disk bundles `M_{π_P} → M_π` of the inclusion of `P = π⁻¹(B_W)`. -/
def outsideCyl (W : Set (orbitRel.Quotient G X)) :
    C(OrbitCyl G (outsidePart W), OrbitCyl G X) :=
  orbitCylMap (P' := outsidePart W) continuous_subtype_val fun _ _ => rfl

theorem outsideCyl_mkCyl (W : Set (orbitRel.Quotient G X)) (p : unitInterval × outsidePart W) :
    outsideCyl W (mkCyl (orbitMk G _) p) = mkCyl (orbitMk G X) (p.1, p.2.1) :=
  orbitCylMap_mkCyl _ _ p

theorem proj_outsideCyl (W : Set (orbitRel.Quotient G X)) (m : OrbitCyl G (outsidePart W)) :
    proj (orbitMk G X) (outsideCyl W m) = outsideBase W (proj (orbitMk G _) m) := by
  induction m using ind with
  | cyl q =>
    rw [outsideCyl_mkCyl, proj_mkCyl, proj_mkCyl]
    rfl
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← orbitMk_apply, ← mkCyl_one, outsideCyl_mkCyl, proj_mkCyl, proj_mkCyl]
    rfl

/-- **The face and the parts over subsets pull back** under `M_{π_P} → M_π`. -/
theorem preimage_outsideCyl (W : Set (orbitRel.Quotient G X))
    (E : Set (orbitRel.Quotient G X)) :
    outsideCyl W ⁻¹' (orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' E) =
      orbitCylBottom G _ ∪ proj (orbitMk G _) ⁻¹' (outsideBase W ⁻¹' E) := by
  ext m
  simp only [mem_union, mem_preimage, proj_outsideCyl]
  refine or_congr_left ?_
  induction m using ind with
  | cyl q =>
    obtain ⟨s, x⟩ := q
    rw [outsideCyl_mkCyl, orbitCylBottom, mkCyl_mem_range_incl_iff]
    exact mkCyl_mem_range_incl_iff.symm
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← orbitMk_apply, ← mkCyl_one, outsideCyl_mkCyl, orbitCylBottom,
      mkCyl_mem_range_incl_iff]
    exact (mkCyl_mem_range_incl_iff (f := orbitMk G (outsidePart W))).symm

variable [ParacompactSpace X]

/-- `π⁻¹(B_W)` is closed, hence paracompact. -/
instance (W : Set (orbitRel.Quotient G X)) : ParacompactSpace (outsidePart W) :=
  (isOpen_interior.isClosed_compl.preimage (orbitMk G X).continuous :
    IsClosed (orbitMk G X ⁻¹' (interior W)ᶜ)).isClosedEmbedding_subtypeVal.paracompactSpace

end Outside

section Excision

variable {G : Type} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] in
theorem coe_orbitPreimageQuotientHomeomorph_outside (W : Set (orbitRel.Quotient G X))
    (q : orbitRel.Quotient G (outsidePart W)) :
    ((orbitPreimageQuotientHomeomorph (interior W)ᶜ q).1 : orbitRel.Quotient G X) =
      outsideBase W q := by
  induction q using Quotient.inductionOn with
  | h x => rfl

omit [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] in
theorem coe_orbitCylRestrictHomeomorph_outside (W : Set (orbitRel.Quotient G X))
    (m : OrbitCyl G (outsidePart W)) :
    ((orbitCylRestrictHomeomorph isOpen_interior.isClosed_compl m :
      (proj (orbitMk G X) ⁻¹' (interior W)ᶜ : Set (OrbitCyl G X))) :
        OrbitCyl G X) = outsideCyl W m := by
  induction m using ind with
  | cyl q => exact (coe_orbitCylRestrictHomeomorph_mkCyl _ q).trans (outsideCyl_mkCyl W q).symm
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← orbitMk_apply, ← mkCyl_one]
    exact (coe_orbitCylRestrictHomeomorph_mkCyl _ (1, x)).trans (outsideCyl_mkCyl W (1, x)).symm

omit [T2Space X] [ParacompactSpace X] in
/-- **Excision in the orbit space** (Bredon, p. 161): for closed `W ⊆ L ⊆ X*`, the map of
`π⁻¹(B_W)/G → X*`, `B_W = X* ∖ int W`, induces `Ȟⁿ(X*, L) ≅ Ȟⁿ(π⁻¹(B_W)/G, L ∩ B_W)`. -/
theorem bijective_outsideBase {W L : Set (orbitRel.Quotient G X)} (hW : IsClosed W)
    (hL : IsClosed L) (hWL : W ⊆ L) :
    Function.Bijective (cohomologyMap .rel M n (outsideBase W).continuous (punit_equivariant _)
      (subset_rfl : outsideBase W ⁻¹' L ⊆ _)).hom := by
  have hAB : (orbitPreimageQuotientHomeomorph (interior W)ᶜ) ⁻¹' (Subtype.val ⁻¹' L) =
      outsideBase W ⁻¹' L := by
    ext q
    exact iff_of_eq (congrArg (· ∈ L) (coe_orbitPreimageQuotientHomeomorph_outside W q))
  exact bijective_cohomologyMap_of_comp M n
    (orbitPreimageQuotientHomeomorph (interior W)ᶜ).continuous continuous_subtype_val
    (outsideBase W).continuous (coe_orbitPreimageQuotientHomeomorph_outside W) hAB.ge
    (fun _ h => h) subset_rfl (bijective_cohomologyMap_homeomorph M n _ hAB)
    ⟨injective_cohomologyMap_excision hL isOpen_interior.isClosed_compl hW
      (union_interior_compl_eq_univ W) hWL M n,
      surjective_cohomologyMap_excision hL isOpen_interior.isClosed_compl hW
      (union_interior_compl_eq_univ W) hWL M n⟩

/-- **Excision in the mapping cylinder** (Bredon, p. 161): for closed `W ⊆ X*` and a closed
`S ⊆ M_π` containing `M_π|W`, the map `M_{π_P} → M_π`, `P = π⁻¹(B_W)`, induces
`Ȟⁿ(M_π, S) ≅ Ȟⁿ(M_{π_P}, S ∩ M_{π_P})`. -/
theorem bijective_outsideCyl {W : Set (orbitRel.Quotient G X)} (hW : IsClosed W)
    {S : Set (OrbitCyl G X)} (hS : IsClosed S) (hWS : proj (orbitMk G X) ⁻¹' W ⊆ S)
    {T : Set (OrbitCyl G (outsidePart W))} (hT : outsideCyl W ⁻¹' S = T) :
    Function.Bijective (cohomologyMap .rel M n (outsideCyl W).continuous (punit_equivariant _)
      hT.ge).hom := by
  have hC : IsClosed (proj (orbitMk G X) ⁻¹' (interior W)ᶜ) :=
    isOpen_interior.isClosed_compl.preimage (proj _).continuous
  have hAB : (orbitCylRestrictHomeomorph isOpen_interior.isClosed_compl) ⁻¹'
      (Subtype.val ⁻¹' S) = T := by
    rw [← hT]
    ext m
    exact iff_of_eq (congrArg (· ∈ S) (coe_orbitCylRestrictHomeomorph_outside W m))
  exact bijective_cohomologyMap_of_comp M n
    (orbitCylRestrictHomeomorph (G := G) (X := X) isOpen_interior.isClosed_compl).continuous
    continuous_subtype_val (outsideCyl W).continuous
    (coe_orbitCylRestrictHomeomorph_outside W) hAB.ge (fun _ h => h) hT.ge
    (bijective_cohomologyMap_homeomorph M n _ hAB)
    ⟨injective_cohomologyMap_excision hS hC (hW.preimage (proj _).continuous)
      (by rw [← preimage_union, union_interior_compl_eq_univ, preimage_univ]) hWS M n,
      surjective_cohomologyMap_excision hS hC (hW.preimage (proj _).continuous)
      (by rw [← preimage_union, union_interior_compl_eq_univ, preimage_univ]) hWS M n⟩

end Excision

section Naturality

variable {G : Type} [Group G] {P P' : Type u} [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P'] [MulAction G P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : G) x, f (g • x) = g • f x)

theorem cylOver_subset_preimage_cylMap {K : Set (orbitRel.Quotient G P)}
    {K' : Set (orbitRel.Quotient G P')} (hKK : K' ⊆ orbitQuotientMap hf hfe ⁻¹' K) :
    proj (orbitMk G P') ⁻¹' K' ⊆ orbitCylMap hf hfe ⁻¹' proj (orbitMk G P) ⁻¹' K := fun m hm => by
  show proj (orbitMk G P) (orbitCylMap hf hfe m) ∈ K
  rw [proj_orbitCylMap]
  exact hKK hm

theorem thomSet_subset_preimage_cylMap {K : Set (orbitRel.Quotient G P)}
    {K' : Set (orbitRel.Quotient G P')} (hKK : K' ⊆ orbitQuotientMap hf hfe ⁻¹' K) :
    orbitCylBottom G P' ∪ proj (orbitMk G P') ⁻¹' K' ⊆
      orbitCylMap hf hfe ⁻¹' (orbitCylBottom G P ∪ proj (orbitMk G P) ⁻¹' K) :=
  union_subset (((orbitCylMap_preimage_bottom hf hfe).ge).trans (preimage_mono subset_union_left))
    ((cylOver_subset_preimage_cylMap hf hfe hKK).trans (preimage_mono subset_union_right))

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] [ContinuousSMul G P] [T2Space P] [ParacompactSpace P] [ContinuousSMul G P']
  [T2Space P'] [ParacompactSpace P'] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  {d : ℕ} {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d} (hT : IsThomGroup G V)
  (hfree : ∀ (g : G) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient G P))
  (hfree' : ∀ (g : G) (x : P'), g • x = x → g = 1)
  (hB' : Finitistic (orbitRel.Quotient G P'))

include hfree' hB' in
/-- **Naturality of the Thom isomorphism**: for an equivariant map `f : P' → P` of free
spaces with finitistic orbit spaces and closed `K ⊆ P/G`, `K' ⊆ P'/G` with `f̄(K') ⊆ K`, the map
`F : D' → D` of disk bundles satisfies `F^*(u ∪ p^* a) = u' ∪ p'^*(f̄^* a)`. -/
theorem cohomologyMap_cylMap_thomMap {K : Set (orbitRel.Quotient G P)}
    {K' : Set (orbitRel.Quotient G P')} (hKK : K' ⊆ orbitQuotientMap hf hfe ⁻¹' K) (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient G P) K M i) :
    (cohomologyMap .rel M (d + i) (orbitCylMap hf hfe).continuous (punit_equivariant _)
      (thomSet_subset_preimage_cylMap hf hfe hKK)).hom
        (thomMap (proj (orbitMk G P)).continuous (freeThomClass hT hfree hB) M K i a) =
      thomMap (proj (orbitMk G P')).continuous (freeThomClass hT hfree' hB') M K' i
        ((cohomologyMap .rel M i (orbitQuotientMap hf hfe).continuous (punit_equivariant _)
          hKK).hom a) := by
  rw [thomMap_apply, thomMap_apply, cohomologyMap_cup (orbitCylMap hf hfe).continuous
    (punit_equivariant _) _ _ (subset_rfl : orbitCylBottom G P' ∪ proj (orbitMk G P') ⁻¹' K' ⊆ _)
    ((orbitCylMap_preimage_bottom hf hfe).ge) (cylOver_subset_preimage_cylMap hf hfe hKK),
    cohomologyMap_freeThomClass hT hfree hB hf hfe hfree' hB']
  congr 1
  rw [cohomologyMap_cohomologyMap_apply M i (orbitCylMap hf hfe).continuous
      (proj (orbitMk G P)).continuous
      ((orbitQuotientMap hf hfe).continuous.comp (proj (orbitMk G P')).continuous)
      (proj_orbitCylMap hf hfe) (cylOver_subset_preimage_cylMap hf hfe hKK) subset_rfl
      (fun m hm => hKK hm),
    cohomologyMap_cohomologyMap_apply M i (proj (orbitMk G P')).continuous
      (orbitQuotientMap hf hfe).continuous
      ((orbitQuotientMap hf hfe).continuous.comp (proj (orbitMk G P')).continuous) (fun _ => rfl)
      subset_rfl hKK (fun m hm => hKK hm)]

end Naturality

section Semifree

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  {d : ℕ} {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d}
  (hT : IsThomGroup G V)
  (hfree : ∀ (g : G) (x : X), x ∉ fixedPoints G X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient G X))
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hfree in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] in
/-- **`G` acts freely on `π⁻¹(B_W)`** when `int W` contains `X^G`. -/
theorem outsidePart_free {W : Set (orbitRel.Quotient G X)}
    (hFW : orbitMk G X '' fixedPoints G X ⊆ interior W) (g : G)
    (x : outsidePart W) (hx : g • x = x) : g = 1 :=
  orbitPreimage_smul_eq_self hfree (disjoint_compl_left_iff_subset.2 hFW) g x hx

omit [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hB in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- **The orbit space of `π⁻¹(B_W)` is finitistic**: it is the closed subspace `B_W` of `X*`. -/
theorem finitistic_outsidePart (W : Set (orbitRel.Quotient G X)) :
    Finitistic (orbitRel.Quotient G (outsidePart W)) :=
  (hB.subtype_of_isClosed isOpen_interior.isClosed_compl).of_homeomorph
    (orbitPreimageQuotientHomeomorph _).symm

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hA in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] in
/-- `X' ∪ M_A ∪ M_π|N = X ∪ M_π|(A* ∪ N)` for `N ⊇ π(X^G)`. -/
theorem orbitCylAug_union_eq {N : Set (orbitRel.Quotient G X)}
    (hFN : orbitMk G X '' fixedPoints G X ⊆ N) :
    orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N =
      orbitCylBottom G X ∪ proj (orbitMk G X) ⁻¹' (orbitMk G X '' A ∪ N) := by
  rw [orbitCylAug_eq_bottom_union, orbitCylOver_eq_preimage hA]
  ext m
  simp only [mem_union, mem_preimage]
  have := @hFN (proj (orbitMk G X) m)
  tauto

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hA in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] in
/-- The relative set of the Thom pair over `B_W`. -/
theorem preimage_outsideCyl_orbitCylAug {W N : Set (orbitRel.Quotient G X)}
    (hFN : orbitMk G X '' fixedPoints G X ⊆ N) :
    outsideCyl W ⁻¹' (orbitCylAug G X ∪ orbitCylOver G X A ∪
        proj (orbitMk G X) ⁻¹' N) =
      orbitCylBottom G _ ∪ proj (orbitMk G _) ⁻¹' (outsideBase W ⁻¹' (orbitMk G X '' A ∪ N)) := by
  rw [orbitCylAug_union_eq hA hFN, preimage_outsideCyl]

omit [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] in
include hA hAc in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
theorem isClosed_orbitCylAug_union {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N) :
    IsClosed (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N) :=
  (isClosed_orbitCylAug.union (isClosed_orbitCylOver hA hAc)).union
    (hN.preimage (proj _).continuous)

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hA hAc in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] in
theorem isClosed_orbitMk_image_union {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N) :
    IsClosed (orbitMk G X '' A ∪ N) :=
  (isClosed_orbitMk_image hA hAc).union hN

variable {W N : Set (orbitRel.Quotient G X)} (hW : IsClosed W) (hN : IsClosed N)
  (hWN : W ⊆ N) (hFW : orbitMk G X '' fixedPoints G X ⊆ interior W)

include hA hAc hW hN hWN hFW in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- The map `Ȟⁿ(M_π, X' ∪ M_A ∪ M_π|N) → Ȟⁿ(M_{π_P}, P ∪ M_{π_P}|E)` of the free part
`P = π⁻¹(B_W)` is bijective, `E` the orbits of `P` over `A* ∪ N`. -/
theorem bijective_outsideCyl_orbitCylAug (n : ℕ) :
    Function.Bijective (cohomologyMap .rel M n (outsideCyl W).continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug hA
        ((hFW.trans interior_subset).trans hWN)).ge).hom :=
  bijective_outsideCyl M n hW (isClosed_orbitCylAug_union hA hAc hN)
    (subset_union_of_subset_right (preimage_mono hWN) _)
    (preimage_outsideCyl_orbitCylAug hA ((hFW.trans interior_subset).trans hWN))

/-- **The isomorphism of Lemma III.10.4 at a closed neighbourhood `N*` of `X^G`** (Bredon, p. 161):
excision, the Thom isomorphism of the free part over `B_N = X* ∖ int N*`, and excision back:
`Ȟⁱ(X*, A* ∪ N*; M) ≅ Ȟᵈ⁺ⁱ(M_π, X' ∪ M_A ∪ M_π|N*; M)`. -/
def semifreeEquiv (hN : IsClosed N) (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N)
    (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' A ∪ N) M i ≃ₗ[R]
      cohomology PUnit.{1} (OrbitCyl G X)
        (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N) M
        (d + i) :=
  (LinearEquiv.ofBijective _ (bijective_outsideBase M i hN
      (isClosed_orbitMk_image_union hA hAc hN) subset_union_right)).trans
    ((LinearEquiv.ofBijective _ ((isThom_freeThomClass hT (outsidePart_free hfree hFN)
      (finitistic_outsidePart hB N)
      ((isClosed_orbitMk_image_union hA hAc hN).preimage (outsideBase N).continuous) M).1 i)).trans
    (LinearEquiv.ofBijective _
      (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (d + i))).symm)

theorem semifreeEquiv_spec (hN : IsClosed N)
    (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' A ∪ N) M i) :
    (cohomologyMap .rel M (d + i) (outsideCyl N).continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug hA (hFN.trans interior_subset)).ge).hom
        (semifreeEquiv M hT hfree hB hA hAc hN hFN i x) =
      thomMap (proj (orbitMk G _)).continuous
        (freeThomClass hT (outsidePart_free hfree hFN) (finitistic_outsidePart hB N)) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk G X '' A ∪ N) ⊆ _)).hom x) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (d + i))) _

end Semifree

section Inclusion

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {N N' : Set (orbitRel.Quotient G X)} (hNN : N' ⊆ N)

/-- The inclusion `π⁻¹(B_N) → π⁻¹(B_N')` for `N' ⊆ N`. -/
def outsideIncl (x : outsidePart N) : outsidePart N' :=
  ⟨x.1, fun h => x.2 (interior_mono hNN h)⟩

theorem continuous_outsideIncl : Continuous (outsideIncl hNN) :=
  continuous_subtype_val.subtype_mk _

theorem outsideIncl_smul (g : G) (x : outsidePart N) :
    outsideIncl hNN (g • x) = g • outsideIncl hNN x :=
  rfl

theorem outsideCyl_cylMap_outsideIncl (m : OrbitCyl G (outsidePart N)) :
    outsideCyl N' (orbitCylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) m) =
      outsideCyl N m := by
  induction m using ind with
  | cyl q => rw [orbitCylMap_mkCyl, outsideCyl_mkCyl, outsideCyl_mkCyl]; rfl
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← orbitMk_apply, ← mkCyl_one, orbitCylMap_mkCyl, outsideCyl_mkCyl, outsideCyl_mkCyl]
    rfl

theorem outsideBase_orbitQuotientMap_outsideIncl (q : orbitRel.Quotient G (outsidePart N)) :
    outsideBase N' (orbitQuotientMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) q) =
      outsideBase N q := by
  induction q using Quotient.inductionOn with
  | h x => rfl

end Inclusion

section Natural

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  {d : ℕ} {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d}
  (hT : IsThomGroup G V)
  (hfree : ∀ (g : G) (x : X), x ∉ fixedPoints G X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient G X))
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)
  {N N' : Set (orbitRel.Quotient G X)} (hN : IsClosed N) (hN' : IsClosed N')
  (hNN : N' ⊆ N) (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N')

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient G X)] [ParacompactSpace (orbitRel.Quotient G X)] in
include hNN hFN in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [PathConnectedSpace G] in
theorem interior_subset_of_subset_interior :
    orbitMk G X '' fixedPoints G X ⊆ interior N :=
  hFN.trans (interior_mono hNN)

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
theorem cohomologyMap_cylMap_outsideIncl_apply {n : ℕ} {S : Set (OrbitCyl G X)}
    {T' : Set (OrbitCyl G (outsidePart N'))} {T : Set (OrbitCyl G (outsidePart N))}
    (h₁ : T ⊆ orbitCylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) ⁻¹' T')
    (h₂ : T' ⊆ outsideCyl N' ⁻¹' S) (h₃ : T ⊆ outsideCyl N ⁻¹' S)
    (z : cohomology PUnit.{1} (OrbitCyl G X) S M n) :
    (cohomologyMap .rel M n
      (orbitCylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN)).continuous
      (punit_equivariant _) h₁).hom
        ((cohomologyMap .rel M n (outsideCyl N').continuous (punit_equivariant _) h₂).hom z) =
      (cohomologyMap .rel M n (outsideCyl N).continuous (punit_equivariant _) h₃).hom z :=
  cohomologyMap_cohomologyMap_apply M n _ _ _ (outsideCyl_cylMap_outsideIncl hNN) h₁ h₂ h₃ z

/-- **The isomorphisms of Lemma III.10.4 at `N*' ⊆ N*` are compatible with the restrictions**
(Bredon, p. 161): by the naturality of the Thom class of the free part under the inclusion
`π⁻¹(B_N) ⊆ π⁻¹(B_N')`. -/
theorem restrictMap_semifreeEquiv (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' A ∪ N) M i) :
    (restrictMap M (d + i) (union_subset_union_right _ (preimage_mono hNN) :
      orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N' ⊆ _)).hom
        (semifreeEquiv M hT hfree hB hA hAc hN (interior_subset_of_subset_interior hNN hFN) i x) =
      semifreeEquiv M hT hfree hB hA hAc hN' hFN i
        ((restrictMap M i (union_subset_union_right _ hNN :
          orbitMk G X '' A ∪ N' ⊆ _)).hom x) := by
  have hFN₁ := interior_subset_of_subset_interior hNN hFN
  have hFN' := hFN.trans interior_subset
  set y := semifreeEquiv M hT hfree hB hA hAc hN hFN₁ i x with hy
  -- the maps of the free parts over `B_N ⊆ B_N'`
  have hKK : outsideBase N ⁻¹' (orbitMk G X '' A ∪ N) ⊆
      orbitQuotientMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) ⁻¹'
        (outsideBase N' ⁻¹' (orbitMk G X '' A ∪ N)) := fun q hq => by
    rw [mem_preimage, mem_preimage, outsideBase_orbitQuotientMap_outsideIncl]
    exact hq
  -- `F^*` is injective
  have hinj : Function.Injective (cohomologyMap .rel M (d + i)
      (orbitCylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN)).continuous
      (punit_equivariant _) (thomSet_subset_preimage_cylMap _ _ hKK)).hom := by
    refine injective_of_bijective_comp ?_
      (bijective_outsideCyl_orbitCylAug M hA hAc hN' hN hNN hFN (d + i)).2
    have e : ∀ z, _ := cohomologyMap_cylMap_outsideIncl_apply M hNN (n := d + i)
      (thomSet_subset_preimage_cylMap _ _ hKK)
      (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge
      (preimage_outsideCyl_orbitCylAug (W := N) hA (hFN₁.trans interior_subset)).ge
    rw [show _ ∘ _ = _ from funext e]
    exact bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN₁ (d + i)
  -- the key identity over `B_N'`, relative to `A* ∪ N`
  have key : (cohomologyMap .rel M (d + i) (outsideCyl N').continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge).hom y =
      thomMap (proj (orbitMk G _)).continuous
        (freeThomClass hT (outsidePart_free hfree hFN) (finitistic_outsidePart hB N')) M _ i
        ((cohomologyMap .rel M i (outsideBase N').continuous (punit_equivariant _)
          (subset_rfl : outsideBase N' ⁻¹' (orbitMk G X '' A ∪ N) ⊆ _)).hom x) := by
    apply hinj
    rw [cohomologyMap_cylMap_outsideIncl_apply M hNN _ _
      (preimage_outsideCyl_orbitCylAug hA (hFN₁.trans interior_subset)).ge, hy,
      semifreeEquiv_spec, cohomologyMap_cylMap_thomMap _ _ M hT _ _ (outsidePart_free hfree hFN₁)
        (finitistic_outsidePart hB N) hKK,
      cohomologyMap_cohomologyMap_apply M i _ _ (outsideBase N).continuous
        (outsideBase_orbitQuotientMap_outsideIncl hNN)]
  apply (bijective_outsideCyl_orbitCylAug M hA hAc hN' hN' subset_rfl hFN (d + i)).1
  have hS : orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N' ⊆
      orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' N :=
    union_subset_union_right _ (preimage_mono hNN)
  have hL : orbitMk G X '' A ∪ N' ⊆ orbitMk G X '' A ∪ N :=
    union_subset_union_right _ hNN
  rw [semifreeEquiv_spec, cohomologyMap_restrictMap_apply M (d + i) (outsideCyl N').continuous hS
    (preimage_outsideCyl_orbitCylAug (W := N') hA hFN').ge
    ((preimage_outsideCyl_orbitCylAug (W := N') hA hFN').ge.trans (preimage_mono hS)),
    ← restrictMap_cohomologyMap_apply M (d + i) (outsideCyl N').continuous
    (union_subset_union_right _ (preimage_mono (preimage_mono hL)))
    (preimage_outsideCyl_orbitCylAug (W := N') hA (hFN₁.trans interior_subset)).ge, key,
    cohomologyMap_restrictMap_apply M i (outsideBase N').continuous hL subset_rfl
      (preimage_mono hL),
    ← restrictMap_cohomologyMap_apply M i (outsideBase N').continuous (preimage_mono hL)
      subset_rfl]
  exact thomMap_cohomologyMapOfSubset _ _ M (preimage_mono (union_subset_union_right _ hNN)) i _

end Natural

section Lemma

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  {d : ℕ} {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d}
  (hT : IsThomGroup G V)
  (hfree : ∀ (g : G) (x : X), x ∉ fixedPoints G X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient G X))
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A)

omit [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] [T2Space G] [PathConnectedSpace G] in
/-- The orbit map is closed. -/
theorem isClosedMap_orbitMk : IsClosedMap (orbitMk G X) :=
  isClosedMap_orbitRel_mk

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- The fixed part of the bottom of `M_π` lies in `X' ∪ M_A`. -/
theorem orbitCylFixed_subset_orbitCylAug_union :
    orbitCylFixed G X ⊆ orbitCylAug G X ∪ orbitCylOver G X A :=
  orbitCylFixed_subset_orbitCylAug.trans subset_union_left

omit [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient G X)]
  [ParacompactSpace (orbitRel.Quotient G X)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- A closed neighbourhood of `π(X^G)` contains `π(X^G)` in its interior. -/
theorem subset_interior_closedNbhd (N : ClosedNbhd (orbitMk G X '' fixedPoints G X)) :
    orbitMk G X '' fixedPoints G X ⊆ interior (OrderDual.ofDual N).1 :=
  subset_interior_iff_mem_nhdsSet.2 (OrderDual.ofDual N).2.2

/-- **The isomorphism of the direct systems of Lemma III.10.4** (Bredon, p. 161): over the closed
neighbourhoods `N*` of `X^G` in `X*`, `Ȟᵈ⁺ⁱ(M_π, X' ∪ M_A ∪ M_π|N*; M) ≅ Ȟⁱ(X*, A* ∪ N*; M)`,
compatibly with the restrictions. -/
def semifreeDiagramIso (i : ℕ) :
    comapTautDiagram M (d + i)
        (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A)))
      ≅ tautDiagram M i (tautSystem_union (orbitMk G X '' A)
        (orbitMk G X '' fixedPoints G X)) :=
  NatIso.ofComponents (fun N => (semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).symm.toModuleIso) fun {N N'} f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := (semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).surjective y
    have hNN : (OrderDual.ofDual N').1 ⊆ (OrderDual.ofDual N).1 := leOfHom f
    change (semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N').2.1
        (subset_interior_closedNbhd N') i).symm
        ((restrictMap M (d + i) (union_subset_union_right _ (preimage_mono hNN))).hom
          (semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x)) =
      (restrictMap M i (union_subset_union_right _ hNN)).hom
        ((semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N).2.1
          (subset_interior_closedNbhd N) i).symm
          (semifreeEquiv M hT hfree hB hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x))
    rw [LinearEquiv.symm_apply_apply, restrictMap_semifreeEquiv M hT hfree hB hA hAc
      (OrderDual.ofDual N).2.1 (OrderDual.ofDual N').2.1 hNN (subset_interior_closedNbhd N'),
      LinearEquiv.symm_apply_apply]

/-- **Lemma III.10.4, semifree case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 160): for a semifree action of `G` on a paracompact Hausdorff space `X` with finitistic
orbit space `X*` and a closed invariant `A ⊆ X`, `Ȟᵈ⁺ⁱ(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^G; M)`
for every coefficient module `M`, with `X^G` regarded as the subspace `π(X^G)` of `X*`. -/
def semifreeThomIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl G X) (orbitCylAug G X ∪ orbitCylOver G X A) M
        (d + i) ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X)
        (orbitMk G X '' A ∪ orbitMk G X '' fixedPoints G X) M i :=
  orbitCylTautTransfer M isClosedMap_orbitMk orbitCylFixed_subset_orbitCylAug_union
    (orbitMk G X '' A) (semifreeDiagramIso M hT hfree hB hA hAc i)

/-- **The isomorphism of Lemma III.10.4 is the limit of those at the neighbourhoods `N*`**: the
inverse sends the restriction of `x ∈ Ȟⁱ(X*, A* ∪ N*)` to the restriction of its image in
`Ȟᵈ⁺ⁱ(M_π, X' ∪ M_A ∪ M_π|N*)`. -/
theorem semifreeThomIso_inv_restrictMap {N : Set (orbitRel.Quotient G X)} (hN : IsClosed N)
    (hFN : orbitMk G X '' fixedPoints G X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' A ∪ N) M i) :
    (semifreeThomIso M hT hfree hB hA hAc i).inv.hom
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (d + i) (subset_union_left :
        orbitCylAug G X ∪ orbitCylOver G X A ⊆ _ ∪ proj (orbitMk G X) ⁻¹' N)).hom
        (semifreeEquiv M hT hfree hB hA hAc hN hFN i x) := by
  let N' : ClosedNbhd (orbitMk G X '' fixedPoints G X) :=
    OrderDual.toDual ⟨N, hN, subset_interior_iff_mem_nhdsSet.1 hFN⟩
  have e : (semifreeThomIso M hT hfree hB hA hAc i).hom.hom
      ((restrictMap M (d + i) (subset_union_left :
        orbitCylAug G X ∪ orbitCylOver G X A ⊆ _ ∪ proj (orbitMk G X) ⁻¹' N)).hom
        (semifreeEquiv M hT hfree hB hA hAc hN hFN i x)) =
      (restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom
        (((semifreeDiagramIso M hT hfree hB hA hAc i).hom.app N').hom
          (semifreeEquiv M hT hfree hB hA hAc hN hFN i x)) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp_orbitCylTautTransfer_hom M isClosedMap_orbitMk
        orbitCylFixed_subset_orbitCylAug_union (orbitMk G X '' A)
        (semifreeDiagramIso M hT hfree hB hA hAc i) N')) _
  have e' : ((semifreeDiagramIso M hT hfree hB hA hAc i).hom.app N').hom
      (semifreeEquiv M hT hfree hB hA hAc hN hFN i x) = x :=
    LinearEquiv.symm_apply_apply _ x
  rw [e'] at e
  rw [← e]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((semifreeThomIso M hT hfree hB hA hAc i).hom_inv_id)) _

include hT hfree hB hA hAc in
/-- **The vanishing in low degrees**: `Ȟʲ(M_π, X' ∪ M_A; M) = 0` for `j < d`. By tautness every
class comes from a class relative to `X' ∪ M_A ∪ M_π|N*` for a closed neighbourhood `N*` of `X^G`,
and these groups vanish by excision and the Thom isomorphism of the free part. -/
theorem subsingleton_cohomology_semifree {j : ℕ} (hj : j < d) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M j) := by
  have key : ∀ x : cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A) M j, x = 0 := fun x => by
    let e := orbitCylTautIso M j (isClosedMap_orbitMk (G := G) (X := X))
      (orbitCylFixed_subset_orbitCylAug_union (A := A))
    obtain ⟨z, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨N, y, rfl⟩ := exists_ι_eq_of_isFiltered _ z
    have hN := (OrderDual.ofDual N).2.1
    have hFN := subset_interior_closedNbhd N
    have := ((isThom_freeThomClass hT (outsidePart_free hfree hFN)
      (finitistic_outsidePart hB (OrderDual.ofDual N).1)
      ((isClosed_orbitMk_image_union hA hAc hN).preimage
        (outsideBase (OrderDual.ofDual N).1).continuous)) M).2 j hj
    have := (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN j).1.subsingleton
    have hy : y = 0 := Subsingleton.elim (α := cohomology PUnit.{1} (OrbitCyl G X)
      (orbitCylAug G X ∪ orbitCylOver G X A ∪ proj (orbitMk G X) ⁻¹' (OrderDual.ofDual N).1)
        M j) _ _
    rw [hy, map_zero, map_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

end Lemma

end TopComb.Cech.EvenThom
