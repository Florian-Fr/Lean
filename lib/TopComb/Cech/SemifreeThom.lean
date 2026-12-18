module

public import TopComb.Cech.CircleRootsQuotient
public import TopComb.Cech.ThomIsomorphism
public import TopComb.Cech.OrbitCylinderBase

/-!
# Lemma III.10.4: the mapping cylinder of a semifree circle action

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.4 (pp. 160–161): for a
semifree action of the circle `T` on a paracompact Hausdorff space `X`,
`Ȟⁱ⁺²(M_π, X'; M) ≅ Ȟⁱ(X*, X^T; M)` for every coefficient module, with `M_π` the mapping cylinder
of the orbit map `π : X → X*` and `X' = X ∪ F`. The orbit space `X*` is assumed finitistic, so that
the Thom isomorphism of the free part applies. The proof is the book's: tautness on both sides,
excision of a neighbourhood `N*` of `X^T`, and over `B_N = X* ∖ int N*` the Thom isomorphism of the
free circle space `π⁻¹(B_N)`, whose disk bundle is the part of `M_π` over `B_N`; the Thom
isomorphisms for `N* ⊇ N*'` are compatible by the naturality of the Thom class.

* `TopComb.Cech.outsidePart W`: the free part `π⁻¹(X* ∖ int W)`, with `TopComb.Cech.outsideBase W`
  and `TopComb.Cech.outsideCyl W` the maps of its orbit space and disk bundle into `X*` and `M_π`.
* `TopComb.Cech.bijective_outsideBase`, `TopComb.Cech.bijective_outsideCyl`: these maps induce
  isomorphisms of the excised pairs.
* `TopComb.Cech.cohomologyMap_cylMap_thomMap`: the Thom maps commute with the maps of disk bundles
  of equivariant maps of free circle spaces.
* `TopComb.Cech.semifreeThomIso`: Lemma III.10.4, relative to a closed invariant `A ⊆ X`:
  `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section General

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- A map of pairs that factors through two maps inducing bijections induces a bijection. -/
theorem bijective_cohomologyMap_of_comp {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X} {A' : Set Y} {A'' : Set Z}
    {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hgf : ∀ x, g (f x) = h x) (hAB : A ⊆ f ⁻¹' A') (hBC : A' ⊆ g ⁻¹' A'')
    (hAC : A ⊆ h ⁻¹' A'')
    (h₁ : Function.Bijective (cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom)
    (h₂ : Function.Bijective (cohomologyMap .rel M n hg (punit_equivariant g) hBC).hom) :
    Function.Bijective (cohomologyMap .rel M n hh (punit_equivariant h) hAC).hom := by
  have e : ⇑(cohomologyMap .rel M n hh (punit_equivariant h) hAC).hom =
      ⇑(cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom ∘
        ⇑(cohomologyMap .rel M n hg (punit_equivariant g) hBC).hom :=
    funext fun a => (cohomologyMap_cohomologyMap_apply M n hf hg hh hgf hAB hBC hAC a).symm
  rw [e]
  exact h₁.comp h₂

/-- A homeomorphism of pairs induces a bijection. -/
theorem bijective_cohomologyMap_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e ⁻¹' B = A) :
    Function.Bijective (cohomologyMap .rel M n e.continuous (punit_equivariant e) hAB.ge).hom :=
  ConcreteCategory.bijective_of_isIso (cohomologyIsoOfHomeomorph .rel M n e hAB).hom

/-- If `g ∘ f` is bijective and `f` is surjective, then `g` is injective. -/
theorem injective_of_bijective_comp {α β γ : Type*} {f : α → β} {g : β → γ}
    (hgf : Function.Bijective (g ∘ f)) (hf : Function.Surjective f) : Function.Injective g := by
  intro a b hab
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  exact congrArg f (hgf.1 hab)

/-- **Finitistic spaces are invariant under homeomorphisms.** -/
theorem Finitistic.of_homeomorph {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (hY : Finitistic Y) : Finitistic Z := by
  intro 𝒰
  obtain ⟨𝒱, h𝒱, n, hn⟩ := hY (𝒰.comap e e.continuous (punit_equivariant _))
  refine ⟨𝒱.comap e.symm e.symm.continuous (punit_equivariant _),
    (GCovering.Refines.comap h𝒱).trans ?_, n, GCovering.dimLE_comap hn⟩
  intro W hW
  obtain ⟨⟨V, rfl⟩, -⟩ := GCovering.mem_comap_sets.mp hW
  obtain ⟨⟨U, hU⟩, -⟩ := GCovering.mem_comap_sets.mp V.mem
  refine ⟨U.val, U.mem, fun z hz => ?_⟩
  rw [mem_preimage, ← hU] at hz
  simpa using hz

end General

section Outside

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X]

/-- **The free part `π⁻¹(X* ∖ int W)`** over the complement of the interior of `W ⊆ X*`. -/
abbrev outsidePart (W : Set (orbitRel.Quotient Circle X)) : SubMulAction Circle X :=
  orbitPreimage (interior W)ᶜ

/-- The map of orbit spaces `π⁻¹(B_W)/T → X*`, `B_W = X* ∖ int W`. -/
def outsideBase (W : Set (orbitRel.Quotient Circle X)) :
    C(orbitRel.Quotient Circle (outsidePart W), orbitRel.Quotient Circle X) :=
  circleQuotientMap (P' := outsidePart W) continuous_subtype_val fun _ _ => rfl

theorem outsideBase_mk (W : Set (orbitRel.Quotient Circle X)) (x : outsidePart W) :
    outsideBase W (orbitMk Circle _ x) = orbitMk Circle X x.1 :=
  rfl

/-- The map of disk bundles `M_{π_P} → M_π` of the inclusion of `P = π⁻¹(B_W)`. -/
def outsideCyl (W : Set (orbitRel.Quotient Circle X)) :
    C(CircleCyl (outsidePart W), OrbitCyl Circle X) :=
  cylMap (P' := outsidePart W) continuous_subtype_val fun _ _ => rfl

theorem outsideCyl_mkCyl (W : Set (orbitRel.Quotient Circle X)) (p : unitInterval × outsidePart W) :
    outsideCyl W (mkCyl (circleProj _) p) = mkCyl (orbitMk Circle X) (p.1, p.2.1) :=
  cylMap_mkCyl _ _ p

theorem proj_outsideCyl (W : Set (orbitRel.Quotient Circle X)) (m : CircleCyl (outsidePart W)) :
    proj (orbitMk Circle X) (outsideCyl W m) = outsideBase W (circleCylProj _ m) := by
  induction m using ind with
  | cyl q =>
    rw [outsideCyl_mkCyl, proj_mkCyl, circleCylProj, proj_mkCyl]
    rfl
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← circleProj_apply, ← mkCyl_one, outsideCyl_mkCyl, proj_mkCyl, circleCylProj, proj_mkCyl]
    rfl

/-- **The face and the parts over subsets pull back** under `M_{π_P} → M_π`. -/
theorem preimage_outsideCyl (W : Set (orbitRel.Quotient Circle X))
    (E : Set (orbitRel.Quotient Circle X)) :
    outsideCyl W ⁻¹' (orbitCylBottom Circle X ∪ proj (orbitMk Circle X) ⁻¹' E) =
      circleFace _ ∪ cylOver _ (outsideBase W ⁻¹' E) := by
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
    rw [← circleProj_apply, ← mkCyl_one, outsideCyl_mkCyl, orbitCylBottom,
      mkCyl_mem_range_incl_iff]
    exact (mkCyl_mem_range_incl_iff (f := circleProj (outsidePart W))).symm

variable [ParacompactSpace X]

/-- `π⁻¹(B_W)` is closed, hence paracompact. -/
instance (W : Set (orbitRel.Quotient Circle X)) : ParacompactSpace (outsidePart W) :=
  (isOpen_interior.isClosed_compl.preimage (orbitMk Circle X).continuous :
    IsClosed (orbitMk Circle X ⁻¹' (interior W)ᶜ)).isClosedEmbedding_subtypeVal.paracompactSpace

end Outside

section Excision

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] in
theorem coe_orbitPreimageQuotientHomeomorph_outside (W : Set (orbitRel.Quotient Circle X))
    (q : orbitRel.Quotient Circle (outsidePart W)) :
    ((orbitPreimageQuotientHomeomorph (interior W)ᶜ q).1 : orbitRel.Quotient Circle X) =
      outsideBase W q := by
  induction q using Quotient.inductionOn with
  | h x => rfl

omit [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] in
theorem coe_orbitCylRestrictHomeomorph_outside (W : Set (orbitRel.Quotient Circle X))
    (m : CircleCyl (outsidePart W)) :
    ((orbitCylRestrictHomeomorph isOpen_interior.isClosed_compl m :
      (proj (orbitMk Circle X) ⁻¹' (interior W)ᶜ : Set (OrbitCyl Circle X))) :
        OrbitCyl Circle X) = outsideCyl W m := by
  induction m using ind with
  | cyl q => exact (coe_orbitCylRestrictHomeomorph_mkCyl _ q).trans (outsideCyl_mkCyl W q).symm
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← circleProj_apply, ← mkCyl_one]
    exact (coe_orbitCylRestrictHomeomorph_mkCyl _ (1, x)).trans (outsideCyl_mkCyl W (1, x)).symm

theorem union_interior_compl_eq_univ {Y : Type*} [TopologicalSpace Y] (W : Set Y) :
    (interior W)ᶜ ∪ W = univ :=
  eq_univ_of_forall fun y => (em (y ∈ interior W)).elim (fun h => Or.inr (interior_subset h))
    Or.inl

omit [T2Space X] [ParacompactSpace X] in
/-- **Excision in the orbit space** (Bredon, p. 161): for closed `W ⊆ L ⊆ X*`, the map of
`π⁻¹(B_W)/T → X*`, `B_W = X* ∖ int W`, induces `Ȟⁿ(X*, L) ≅ Ȟⁿ(π⁻¹(B_W)/T, L ∩ B_W)`. -/
theorem bijective_outsideBase {W L : Set (orbitRel.Quotient Circle X)} (hW : IsClosed W)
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
theorem bijective_outsideCyl {W : Set (orbitRel.Quotient Circle X)} (hW : IsClosed W)
    {S : Set (OrbitCyl Circle X)} (hS : IsClosed S) (hWS : proj (orbitMk Circle X) ⁻¹' W ⊆ S)
    {T : Set (CircleCyl (outsidePart W))} (hT : outsideCyl W ⁻¹' S = T) :
    Function.Bijective (cohomologyMap .rel M n (outsideCyl W).continuous (punit_equivariant _)
      hT.ge).hom := by
  have hC : IsClosed (proj (orbitMk Circle X) ⁻¹' (interior W)ᶜ) :=
    isOpen_interior.isClosed_compl.preimage (proj _).continuous
  have hAB : (orbitCylRestrictHomeomorph isOpen_interior.isClosed_compl) ⁻¹'
      (Subtype.val ⁻¹' S) = T := by
    rw [← hT]
    ext m
    exact iff_of_eq (congrArg (· ∈ S) (coe_orbitCylRestrictHomeomorph_outside W m))
  exact bijective_cohomologyMap_of_comp M n
    (orbitCylRestrictHomeomorph (G := Circle) (X := X) isOpen_interior.isClosed_compl).continuous
    continuous_subtype_val (outsideCyl W).continuous
    (coe_orbitCylRestrictHomeomorph_outside W) hAB.ge (fun _ h => h) hT.ge
    (bijective_cohomologyMap_homeomorph M n _ hAB)
    ⟨injective_cohomologyMap_excision hS hC (hW.preimage (proj _).continuous)
      (by rw [← preimage_union, union_interior_compl_eq_univ, preimage_univ]) hWS M n,
      surjective_cohomologyMap_excision hS hC (hW.preimage (proj _).continuous)
      (by rw [← preimage_union, union_interior_compl_eq_univ, preimage_univ]) hWS M n⟩

end Excision

section Naturality

variable {P P' : Type u} [TopologicalSpace P] [MulAction Circle P] [TopologicalSpace P']
  [MulAction Circle P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)

theorem circleCylProj_cylMap (m : CircleCyl P') :
    circleCylProj P (cylMap hf hfe m) = circleQuotientMap hf hfe (circleCylProj P' m) := by
  show proj (circleProj P) (cylMap hf hfe m) =
    circleQuotientMap hf hfe (proj (circleProj P') m)
  induction m using ind with
  | cyl q =>
    rw [cylMap_mkCyl, proj_mkCyl, proj_mkCyl]
    rfl
  | base y => rw [cylMap_mkBase, proj_mkBase, proj_mkBase]

theorem cylOver_subset_preimage_cylMap {K : Set (orbitRel.Quotient Circle P)}
    {K' : Set (orbitRel.Quotient Circle P')} (hKK : K' ⊆ circleQuotientMap hf hfe ⁻¹' K) :
    cylOver P' K' ⊆ cylMap hf hfe ⁻¹' cylOver P K := fun m hm => by
  show circleCylProj P (cylMap hf hfe m) ∈ K
  rw [circleCylProj_cylMap]
  exact hKK hm

theorem thomSet_subset_preimage_cylMap {K : Set (orbitRel.Quotient Circle P)}
    {K' : Set (orbitRel.Quotient Circle P')} (hKK : K' ⊆ circleQuotientMap hf hfe ⁻¹' K) :
    circleFace P' ∪ cylOver P' K' ⊆ cylMap hf hfe ⁻¹' (circleFace P ∪ cylOver P K) :=
  union_subset ((circleFace_subset_preimage_cylMap hf hfe).trans (preimage_mono subset_union_left))
    ((cylOver_subset_preimage_cylMap hf hfe hKK).trans (preimage_mono subset_union_right))

variable [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P] [ContinuousSMul Circle P']
  [T2Space P'] [ParacompactSpace P'] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P))
  (hfree' : ∀ (g : Circle) (x : P'), g • x = x → g = 1)
  (hB' : Finitistic (orbitRel.Quotient Circle P'))

include hfree' hB' in
/-- **Naturality of the Thom isomorphism**: for an equivariant map `f : P' → P` of free circle
spaces with finitistic orbit spaces and closed `K ⊆ P/T`, `K' ⊆ P'/T` with `f̄(K') ⊆ K`, the map
`F : D' → D` of disk bundles satisfies `F^*(u ∪ p^* a) = u' ∪ p'^*(f̄^* a)`. -/
theorem cohomologyMap_cylMap_thomMap {K : Set (orbitRel.Quotient Circle P)}
    {K' : Set (orbitRel.Quotient Circle P')} (hKK : K' ⊆ circleQuotientMap hf hfe ⁻¹' K) (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i) :
    (cohomologyMap .rel M (i + 2) (cylMap hf hfe).continuous (punit_equivariant _)
      (thomSet_subset_preimage_cylMap hf hfe hKK)).hom
        (thomMap (circleCylProj P).continuous (thomClass R hfree hB) M K i a) =
      thomMap (circleCylProj P').continuous (thomClass R hfree' hB') M K' i
        ((cohomologyMap .rel M i (circleQuotientMap hf hfe).continuous (punit_equivariant _)
          hKK).hom a) := by
  rw [thomMap_apply, thomMap_apply, cohomologyMap_cup (cylMap hf hfe).continuous
    (punit_equivariant _) _ _ (subset_rfl : circleFace P' ∪ cylOver P' K' ⊆ _)
    (circleFace_subset_preimage_cylMap hf hfe) (cylOver_subset_preimage_cylMap hf hfe hKK),
    cohomologyMap_thomClass R hf hfe hfree hB hfree' hB']
  congr 1
  rw [cohomologyMap_cohomologyMap_apply M i (cylMap hf hfe).continuous
      (circleCylProj P).continuous
      ((circleQuotientMap hf hfe).continuous.comp (circleCylProj P').continuous)
      (circleCylProj_cylMap hf hfe) (cylOver_subset_preimage_cylMap hf hfe hKK) subset_rfl
      (fun m hm => hKK hm),
    cohomologyMap_cohomologyMap_apply M i (circleCylProj P').continuous
      (circleQuotientMap hf hfe).continuous
      ((circleQuotientMap hf hfe).continuous.comp (circleCylProj P').continuous) (fun _ => rfl)
      subset_rfl hKK (fun m hm => hKK hm)]

end Naturality

section Restrict

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- A map of pairs after a restriction is the map of pairs to the larger set. -/
theorem cohomologyMap_restrictMap_apply {f : X → Y} (hf : Continuous f) {A : Set X}
    {B C : Set Y} (hBC : B ⊆ C) (hAB : A ⊆ f ⁻¹' B) (hAC : A ⊆ f ⁻¹' C)
    (a : cohomology PUnit.{1} Y C M n) :
    (cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom ((restrictMap M n hBC).hom a) =
      (cohomologyMap .rel M n hf (punit_equivariant f) hAC).hom a := by
  rw [restrictMap, ← cohomologyMap_id_eq_restrict M n hBC]
  exact cohomologyMap_cohomologyMap_apply M n hf continuous_id hf (fun _ => rfl) hAB hBC hAC a

/-- A restriction after a map of pairs is the map of pairs from the smaller set. -/
theorem restrictMap_cohomologyMap_apply {f : X → Y} (hf : Continuous f) {A A' : Set X}
    {B : Set Y} (hAA : A' ⊆ A) (hAB : A ⊆ f ⁻¹' B) (hA'B : A' ⊆ f ⁻¹' B)
    (a : cohomology PUnit.{1} Y B M n) :
    (restrictMap M n hAA).hom ((cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom a) =
      (cohomologyMap .rel M n hf (punit_equivariant f) hA'B).hom a := by
  rw [restrictMap, ← cohomologyMap_id_eq_restrict M n hAA]
  exact cohomologyMap_cohomologyMap_apply M n continuous_id hf hf (fun _ => rfl) hAA hAB hA'B a

end Restrict

section Semifree

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hfree in
/-- **The circle acts freely on `π⁻¹(B_W)`** when `int W` contains `X^T`. -/
theorem outsidePart_free {W : Set (orbitRel.Quotient Circle X)}
    (hFW : orbitMk Circle X '' fixedPoints Circle X ⊆ interior W) (g : Circle)
    (x : outsidePart W) (hx : g • x = x) : g = 1 :=
  orbitPreimage_smul_eq_self hfree (disjoint_compl_left_iff_subset.2 hFW) g x hx

omit [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hB in
/-- **The orbit space of `π⁻¹(B_W)` is finitistic**: it is the closed subspace `B_W` of `X*`. -/
theorem finitistic_outsidePart (W : Set (orbitRel.Quotient Circle X)) :
    Finitistic (orbitRel.Quotient Circle (outsidePart W)) :=
  (hB.subtype_of_isClosed isOpen_interior.isClosed_compl).of_homeomorph
    (orbitPreimageQuotientHomeomorph _).symm

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hA in
/-- `X' ∪ M_A ∪ M_π|N = X ∪ M_π|(A* ∪ N)` for `N ⊇ π(X^T)`. -/
theorem orbitCylAug_union_eq {N : Set (orbitRel.Quotient Circle X)}
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ N) :
    orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N =
      orbitCylBottom Circle X ∪ proj (orbitMk Circle X) ⁻¹' (orbitMk Circle X '' A ∪ N) := by
  rw [orbitCylAug_eq_bottom_union, orbitCylOver_eq_preimage hA]
  ext m
  simp only [mem_union, mem_preimage]
  have := @hFN (proj (orbitMk Circle X) m)
  tauto

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hA in
/-- The relative set of the Thom pair over `B_W`. -/
theorem preimage_outsideCyl_orbitCylAug {W N : Set (orbitRel.Quotient Circle X)}
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ N) :
    outsideCyl W ⁻¹' (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪
        proj (orbitMk Circle X) ⁻¹' N) =
      circleFace _ ∪ cylOver _ (outsideBase W ⁻¹' (orbitMk Circle X '' A ∪ N)) := by
  rw [orbitCylAug_union_eq hA hFN, preimage_outsideCyl]

omit [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hA hAc in
theorem isClosed_orbitCylAug_union {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N) :
    IsClosed (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N) :=
  (isClosed_orbitCylAug.union (isClosed_orbitCylOver hA hAc)).union
    (hN.preimage (proj _).continuous)

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hA hAc in
theorem isClosed_orbitMk_image_union {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N) :
    IsClosed (orbitMk Circle X '' A ∪ N) :=
  (isClosed_orbitMk_image hA hAc).union hN

variable {W N : Set (orbitRel.Quotient Circle X)} (hW : IsClosed W) (hN : IsClosed N)
  (hWN : W ⊆ N) (hFW : orbitMk Circle X '' fixedPoints Circle X ⊆ interior W)

include hA hAc hW hN hWN hFW in
/-- The map `Ȟⁿ(M_π, X' ∪ M_A ∪ M_π|N) → Ȟⁿ(M_{π_P}, P ∪ M_{π_P}|E)` of the free part
`P = π⁻¹(B_W)` is bijective, `E` the orbits of `P` over `A* ∪ N`. -/
theorem bijective_outsideCyl_orbitCylAug (n : ℕ) :
    Function.Bijective (cohomologyMap .rel M n (outsideCyl W).continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug hA
        ((hFW.trans interior_subset).trans hWN)).ge).hom :=
  bijective_outsideCyl M n hW (isClosed_orbitCylAug_union hA hAc hN)
    (subset_union_of_subset_right (preimage_mono hWN) _)
    (preimage_outsideCyl_orbitCylAug hA ((hFW.trans interior_subset).trans hWN))

/-- **The isomorphism of Lemma III.10.4 at a closed neighbourhood `N*` of `X^T`** (Bredon, p. 161):
excision, the Thom isomorphism of the free part over `B_N = X* ∖ int N*`, and excision back:
`Ȟⁱ(X*, A* ∪ N*; M) ≅ Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*; M)`. -/
def semifreeEquiv (hN : IsClosed N) (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N)
    (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i ≃ₗ[R]
      cohomology PUnit.{1} (OrbitCyl Circle X)
        (orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N) M
        (i + 2) :=
  (LinearEquiv.ofBijective _ (bijective_outsideBase M i hN
      (isClosed_orbitMk_image_union hA hAc hN) subset_union_right)).trans
    ((LinearEquiv.ofBijective _ (bijective_thomMap_thomClass R (outsidePart_free hfree hFN)
      (finitistic_outsidePart hB N)
      ((isClosed_orbitMk_image_union hA hAc hN).preimage (outsideBase N).continuous) M i)).trans
    (LinearEquiv.ofBijective _
      (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (i + 2))).symm)

theorem semifreeEquiv_spec (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (cohomologyMap .rel M (i + 2) (outsideCyl N).continuous (punit_equivariant _)
      (preimage_outsideCyl_orbitCylAug hA (hFN.trans interior_subset)).ge).hom
        (semifreeEquiv M hfree hB hA hAc hN hFN i x) =
      thomMap (circleCylProj _).continuous
        (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N)) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
    (bijective_outsideCyl_orbitCylAug M hA hAc hN hN subset_rfl hFN (i + 2))) _

end Semifree

section Inclusion

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X]
  {N N' : Set (orbitRel.Quotient Circle X)} (hNN : N' ⊆ N)

/-- The inclusion `π⁻¹(B_N) → π⁻¹(B_N')` for `N' ⊆ N`. -/
def outsideIncl (x : outsidePart N) : outsidePart N' :=
  ⟨x.1, fun h => x.2 (interior_mono hNN h)⟩

theorem continuous_outsideIncl : Continuous (outsideIncl hNN) :=
  continuous_subtype_val.subtype_mk _

theorem outsideIncl_smul (g : Circle) (x : outsidePart N) :
    outsideIncl hNN (g • x) = g • outsideIncl hNN x :=
  rfl

theorem outsideCyl_cylMap_outsideIncl (m : CircleCyl (outsidePart N)) :
    outsideCyl N' (cylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) m) =
      outsideCyl N m := by
  induction m using ind with
  | cyl q => rw [cylMap_mkCyl, outsideCyl_mkCyl, outsideCyl_mkCyl]; rfl
  | base y =>
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    rw [← circleProj_apply, ← mkCyl_one, cylMap_mkCyl, outsideCyl_mkCyl, outsideCyl_mkCyl]
    rfl

theorem outsideBase_circleQuotientMap_outsideIncl (q : orbitRel.Quotient Circle (outsidePart N)) :
    outsideBase N' (circleQuotientMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) q) =
      outsideBase N q := by
  induction q using Quotient.inductionOn with
  | h x => rfl

end Inclusion

section Natural

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  {N N' : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N) (hN' : IsClosed N')
  (hNN : N' ⊆ N) (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N')

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
include hNN hFN in
theorem interior_subset_of_subset_interior :
    orbitMk Circle X '' fixedPoints Circle X ⊆ interior N :=
  hFN.trans (interior_mono hNN)

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
theorem cohomologyMap_cylMap_outsideIncl_apply {n : ℕ} {S : Set (OrbitCyl Circle X)}
    {T' : Set (CircleCyl (outsidePart N'))} {T : Set (CircleCyl (outsidePart N))}
    (h₁ : T ⊆ cylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN) ⁻¹' T')
    (h₂ : T' ⊆ outsideCyl N' ⁻¹' S) (h₃ : T ⊆ outsideCyl N ⁻¹' S)
    (z : cohomology PUnit.{1} (OrbitCyl Circle X) S M n) :
    (cohomologyMap .rel M n
      (cylMap (continuous_outsideIncl hNN) (outsideIncl_smul hNN)).continuous
      (punit_equivariant _) h₁).hom
        ((cohomologyMap .rel M n (outsideCyl N').continuous (punit_equivariant _) h₂).hom z) =
      (cohomologyMap .rel M n (outsideCyl N).continuous (punit_equivariant _) h₃).hom z :=
  cohomologyMap_cohomologyMap_apply M n _ _ _ (outsideCyl_cylMap_outsideIncl hNN) h₁ h₂ h₃ z

/-- **The isomorphisms of Lemma III.10.4 at `N*' ⊆ N*` are compatible with the restrictions**
(Bredon, p. 161): by the naturality of the Thom class of the free part under the inclusion
`π⁻¹(B_N) ⊆ π⁻¹(B_N')`. -/
theorem restrictMap_semifreeEquiv (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (restrictMap M (i + 2) (union_subset_union_right _ (preimage_mono hNN) :
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N' ⊆ _)).hom
        (semifreeEquiv M hfree hB hA hAc hN (interior_subset_of_subset_interior hNN hFN) i x) =
      semifreeEquiv M hfree hB hA hAc hN' hFN i
        ((restrictMap M i (union_subset_union_right _ hNN :
          orbitMk Circle X '' A ∪ N' ⊆ _)).hom x) := by
  have hFN₁ := interior_subset_of_subset_interior hNN hFN
  have hFN' := hFN.trans interior_subset
  set y := semifreeEquiv M hfree hB hA hAc hN hFN₁ i x with hy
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
        (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N')) M _ i
        ((cohomologyMap .rel M i (outsideBase N').continuous (punit_equivariant _)
          (subset_rfl : outsideBase N' ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) := by
    apply hinj
    rw [cohomologyMap_cylMap_outsideIncl_apply M hNN _ _
      (preimage_outsideCyl_orbitCylAug hA (hFN₁.trans interior_subset)).ge, hy,
      semifreeEquiv_spec, cohomologyMap_cylMap_thomMap _ _ M _ _ (outsidePart_free hfree hFN₁)
        (finitistic_outsidePart hB N) hKK,
      cohomologyMap_cohomologyMap_apply M i _ _ (outsideBase N).continuous
        (outsideBase_circleQuotientMap_outsideIncl hNN)]
  apply (bijective_outsideCyl_orbitCylAug M hA hAc hN' hN' subset_rfl hFN (i + 2)).1
  have hS : orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N' ⊆
      orbitCylAug Circle X ∪ orbitCylOver Circle X A ∪ proj (orbitMk Circle X) ⁻¹' N :=
    union_subset_union_right _ (preimage_mono hNN)
  have hL : orbitMk Circle X '' A ∪ N' ⊆ orbitMk Circle X '' A ∪ N :=
    union_subset_union_right _ hNN
  rw [semifreeEquiv_spec, cohomologyMap_restrictMap_apply M (i + 2) (outsideCyl N').continuous hS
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
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

omit [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
/-- The orbit map of the circle is closed. -/
theorem isClosedMap_orbitMk_circle : IsClosedMap (orbitMk Circle X) :=
  isClosedMap_orbitRel_mk

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
/-- The fixed part of the bottom of `M_π` lies in `X' ∪ M_A`. -/
theorem orbitCylFixed_subset_orbitCylAug_union :
    orbitCylFixed Circle X ⊆ orbitCylAug Circle X ∪ orbitCylOver Circle X A :=
  orbitCylFixed_subset_orbitCylAug.trans subset_union_left

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
/-- A closed neighbourhood of `π(X^T)` contains `π(X^T)` in its interior. -/
theorem subset_interior_closedNbhd (N : ClosedNbhd (orbitMk Circle X '' fixedPoints Circle X)) :
    orbitMk Circle X '' fixedPoints Circle X ⊆ interior (OrderDual.ofDual N).1 :=
  subset_interior_iff_mem_nhdsSet.2 (OrderDual.ofDual N).2.2

/-- **The isomorphism of the direct systems of Lemma III.10.4** (Bredon, p. 161): over the closed
neighbourhoods `N*` of `X^T` in `X*`, `Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*; M) ≅ Ȟⁱ(X*, A* ∪ N*; M)`,
compatibly with the restrictions. -/
def semifreeDiagramIso (i : ℕ) :
    comapTautDiagram M (i + 2)
        (orbitCylTautSystem (orbitCylFixed_subset_orbitCylAug_union (A := A)))
      ≅ tautDiagram M i (tautSystem_union (orbitMk Circle X '' A)
        (orbitMk Circle X '' fixedPoints Circle X)) :=
  NatIso.ofComponents (fun N => (semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).symm.toModuleIso) fun {N N'} f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := (semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N).2.1
      (subset_interior_closedNbhd N) i).surjective y
    have hNN : (OrderDual.ofDual N').1 ⊆ (OrderDual.ofDual N).1 := leOfHom f
    change (semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N').2.1
        (subset_interior_closedNbhd N') i).symm
        ((restrictMap M (i + 2) (union_subset_union_right _ (preimage_mono hNN))).hom
          (semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x)) =
      (restrictMap M i (union_subset_union_right _ hNN)).hom
        ((semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N).2.1
          (subset_interior_closedNbhd N) i).symm
          (semifreeEquiv M hfree hB hA hAc (OrderDual.ofDual N).2.1
            (subset_interior_closedNbhd N) i x))
    rw [LinearEquiv.symm_apply_apply, restrictMap_semifreeEquiv M hfree hB hA hAc
      (OrderDual.ofDual N).2.1 (OrderDual.ofDual N').2.1 hNN (subset_interior_closedNbhd N'),
      LinearEquiv.symm_apply_apply]

/-- **Lemma III.10.4, semifree case** (Bredon, *Introduction to Compact Transformation Groups*,
p. 160): for a semifree action of the circle on a paracompact Hausdorff space `X` with finitistic
orbit space `X*` and a closed invariant `A ⊆ X`, `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)`
for every coefficient module `M`, with `X^T` regarded as the subspace `π(X^T)` of `X*`. -/
def semifreeThomIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M
        (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  orbitCylTautTransfer M isClosedMap_orbitMk_circle orbitCylFixed_subset_orbitCylAug_union
    (orbitMk Circle X '' A) (semifreeDiagramIso M hfree hB hA hAc i)

/-- **The isomorphism of Lemma III.10.4 is the limit of those at the neighbourhoods `N*`**: the
inverse sends the restriction of `x ∈ Ȟⁱ(X*, A* ∪ N*)` to the restriction of its image in
`Ȟⁱ⁺²(M_π, X' ∪ M_A ∪ M_π|N*)`. -/
theorem semifreeThomIso_inv_restrictMap {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i) :
    (semifreeThomIso M hfree hB hA hAc i).inv.hom
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (i + 2) (subset_union_left :
        orbitCylAug Circle X ∪ orbitCylOver Circle X A ⊆ _ ∪ proj (orbitMk Circle X) ⁻¹' N)).hom
        (semifreeEquiv M hfree hB hA hAc hN hFN i x) := by
  let N' : ClosedNbhd (orbitMk Circle X '' fixedPoints Circle X) :=
    OrderDual.toDual ⟨N, hN, subset_interior_iff_mem_nhdsSet.1 hFN⟩
  have e : (semifreeThomIso M hfree hB hA hAc i).hom.hom
      ((restrictMap M (i + 2) (subset_union_left :
        orbitCylAug Circle X ∪ orbitCylOver Circle X A ⊆ _ ∪ proj (orbitMk Circle X) ⁻¹' N)).hom
        (semifreeEquiv M hfree hB hA hAc hN hFN i x)) =
      (restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom
        (((semifreeDiagramIso M hfree hB hA hAc i).hom.app N').hom
          (semifreeEquiv M hfree hB hA hAc hN hFN i x)) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (restrictMap_comp_orbitCylTautTransfer_hom M isClosedMap_orbitMk_circle
        orbitCylFixed_subset_orbitCylAug_union (orbitMk Circle X '' A)
        (semifreeDiagramIso M hfree hB hA hAc i) N')) _
  have e' : ((semifreeDiagramIso M hfree hB hA hAc i).hom.app N').hom
      (semifreeEquiv M hfree hB hA hAc hN hFN i x) = x :=
    LinearEquiv.symm_apply_apply _ x
  rw [e'] at e
  rw [← e]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((semifreeThomIso M hfree hB hA hAc i).hom_inv_id)) _

end Lemma

end TopComb.Cech
