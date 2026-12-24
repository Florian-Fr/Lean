module

public import TopComb.Cech.ManifoldSingularLadder
public import TopComb.Cech.Excision
public import Mathlib.Topology.EMetricSpace.Paracompact
public import TauCeti.AlgebraicTopology.Cohomology.Excision

@[expose] public section

/-!
# Čech and singular cohomology: unions of two open sets

Let `Y` be a metrizable space, the union of two open sets `A` and `B`, such that the comparison
map `Ȟⁿ(W; M) → Hⁿ(W; M)` from Čech to singular cohomology is an isomorphism for every open set
`W` contained in `A` or in `B`. Then it is an isomorphism for `Y`
(`Cech.isIso_cechToSingular_of_union`).

The proof compares the exact sequences of the pairs `(Y, N)` and `(A, A ∩ N)`, for the open
neighbourhoods `N ⊆ B` of a closed neighbourhood of `Y ∖ A`, in Čech and in singular cohomology
(`Cech.pairLadder`). The Čech groups `Ȟⁿ_Y(N)` are not the groups of `N`, but agree with them up
to restriction to smaller neighbourhoods, so the five lemma is applied to the families indexed by
the neighbourhoods `N` (`Cech.GermLadder`):

* on `A`, the five lemma gives the comparison maps `Ȟⁿ(A, A ∩ N) → Hⁿ(A, A ∩ N)`;
* excision identifies them with the comparison maps `Ȟⁿ(Y, N) → Hⁿ(Y, N)`: in Čech cohomology
  through the closed excision `Ȟⁿ(Y, N̄) ≅ Ȟⁿ(Y ∖ P, (Y ∖ P) ∩ N̄)` for an open `P ⊇ Y ∖ A`
  with closure in `N` (`Cech.isIso_cohomologyMap_restrict_open`), in singular cohomology by
  excision of `Y ∖ A`;
* on `Y`, the five lemma then gives the comparison map `Ȟⁿ(Y) → Hⁿ(Y)`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set

namespace TopComb.Cech

/-- **The colimit of an isomorphism of diagrams** is an isomorphism. -/
theorem isIso_colimMap {J C : Type*} [Category J] [Category C] {F G : J ⥤ C} [HasColimit F]
    [HasColimit G] (α : F ⟶ G) [IsIso α] : IsIso (colimMap α) :=
  ⟨⟨colimMap (inv α), by ext; simp, by ext; simp⟩⟩

section Closure

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **Sets with the same faces in all nerves have the same relative Čech groups**: if every face
of a nerve meeting `T` meets `S ⊆ T`, the restriction `Ȟⁿ(X, T) → Ȟⁿ(X, S)` is an
isomorphism. -/
theorem isIso_restrictMap_of_le {S T : Set X} (h : S ⊆ T)
    (hle : ∀ 𝒰 : Covering X, 𝒰.subnerve .rel T ≤ 𝒰.subnerve .rel S) :
    IsIso (restrictMap M n h) := by
  have : ∀ 𝒰, IsIso ((cohomologyDiagramMapOfSubset PUnit.{1} .rel h M n).app 𝒰) := fun 𝒰 =>
    ⟨⟨Smith.cohomologyMap (Smith.tripleProjection R (hle 𝒰)) M n,
      cohomologyMap_relChainComplexMap_comp _ _ _ _
        (PreAbstractSimplicialComplex.SimplicialMap.id _) (fun _ h => by simpa using h)
        (fun _ => by simp only [PreAbstractSimplicialComplex.SimplicialMap.id_apply]) M n
          |>.trans (cohomologyMap_relChainComplexMap_id _ _
          PreAbstractSimplicialComplex.SimplicialMap.id_apply M n),
      cohomologyMap_relChainComplexMap_comp _ _ _ _
        (PreAbstractSimplicialComplex.SimplicialMap.id _) (fun _ h => by simpa using h)
        (fun _ => by simp only [PreAbstractSimplicialComplex.SimplicialMap.id_apply]) M n
          |>.trans (cohomologyMap_relChainComplexMap_id _ _
          PreAbstractSimplicialComplex.SimplicialMap.id_apply M n)⟩⟩
  have := NatIso.isIso_of_isIso_app (cohomologyDiagramMapOfSubset PUnit.{1} .rel h M n)
  exact isIso_colimMap _

/-- **The relative Čech groups of a set and of its closure agree**: the restriction
`Ȟⁿ(X, N̄) → Ȟⁿ(X, N)` is an isomorphism, since an open set meets `N̄` only if it meets `N`. -/
theorem isIso_restrictMap_closure (N : Set X) :
    IsIso (restrictMap M n (subset_closure : N ⊆ closure N)) := by
  refine isIso_restrictMap_of_le M n _ fun 𝒰 s hs => ?_
  obtain ⟨hne, x, hx, hxN⟩ := hs
  have ho : IsOpen (⋂ V ∈ s, V.val) := isOpen_biInter_finset fun V _ => 𝒰.isOpen _ V.mem
  obtain ⟨y, hy, hyN⟩ := mem_closure_iff.1 hxN _ ho hx
  exact ⟨hne, y, hy, hyN⟩

end Closure

/-- Metrizable spaces are paracompact. -/
theorem paracompactSpace_of_metrizableSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] : ParacompactSpace X := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

/-- **Two out of three, on the left of a commutative square**: if `f ≫ g = f' ≫ g'` with `g`,
`f'` and `g'` isomorphisms, then `f` is an isomorphism. -/
theorem isIso_of_comp_eq_right {C : Type*} [Category C] {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ W} {g' : W ⟶ Z} (h : f ≫ g = f' ≫ g') [IsIso g] [IsIso f'] [IsIso g'] :
    IsIso f := by
  have : IsIso (f ≫ g) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right f g

/-- **Two out of three, on the right of a commutative square**: if `f ≫ g = f' ≫ g'` with `f`,
`g` and `f'` isomorphisms, then `g'` is an isomorphism. -/
theorem isIso_of_comp_eq_left {C : Type*} [Category C] {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ W} {g' : W ⟶ Z} (h : f ≫ g = f' ≫ g') [IsIso f] [IsIso g] [IsIso f'] :
    IsIso g' := by
  have : IsIso (f' ≫ g') := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_left f' g'

section Excision

variable {Y : TopCat.{0}} [ParacompactSpace Y] [T2Space Y] {A P N : Set Y} (hA : IsOpen A)
  (hP : IsOpen P) (hAP : Aᶜ ⊆ P) (hPN : closure P ⊆ N) {R : Type} [CommRing R]
  (M : ModuleCat.{0} R) (n : ℕ)

include hA hP hAP hPN in
/-- **Excision for an open set in Čech cohomology**: if `A` is open, and `N` contains the closure
of an open set `P ⊇ Y ∖ A`, then the restriction `Ȟⁿ(Y, N) → Ȟⁿ(A, A ∩ N)` is an isomorphism.
Both groups are the groups of the closures of `N` (`Cech.isIso_restrictMap_closure`), and closed
excision (`Cech.isIso_cohomologyMap_excision`) takes both to `Ȟⁿ(Y ∖ P, (Y ∖ P) ∩ N̄)`. -/
theorem isIso_cohomologyMap_restrict_open [ParacompactSpace A] :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M n (continuous_subtype_val : Continuous
      (Subtype.val : A → Y)) (fun _ _ => rfl) (subset_rfl : Subtype.val ⁻¹' N ⊆ _)) := by
  have hFA : Pᶜ ⊆ A := fun y hy => by_contra fun h => hy (hAP h)
  have hr : closure (Subtype.val ⁻¹' N : Set A) ⊆ Subtype.val ⁻¹' closure N :=
    continuous_subtype_val.closure_preimage_subset N
  -- the two restrictions to the closures
  have hCLY := isIso_restrictMap_closure (X := Y) M n N
  have hCLA := isIso_restrictMap_closure (X := A) M n (Subtype.val ⁻¹' N)
  have hsq := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := n) (f := (Subtype.val : A → Y)) continuous_subtype_val (fun _ _ => rfl)
    (hBA := (subset_closure : (Subtype.val ⁻¹' N : Set A) ⊆ closure (Subtype.val ⁻¹' N)))
    (hBA' := (subset_closure : N ⊆ closure N)) hr subset_rfl
  -- closed excision in `Y` and in `A`
  have hcov : Pᶜ ∪ closure P = univ :=
    eq_univ_of_forall fun y => (em (y ∈ P)).elim (fun h => Or.inr (subset_closure h)) Or.inl
  have hexY := isIso_cohomologyMap_excision (X := Y) isClosed_closure hP.isClosed_compl
    isClosed_closure hcov (hPN.trans subset_closure) M n
  have hexA := isIso_cohomologyMap_excision (X := A) (A := closure (Subtype.val ⁻¹' N))
    (C₁ := Subtype.val ⁻¹' Pᶜ) (C₂ := Subtype.val ⁻¹' closure P) isClosed_closure
    (hP.isClosed_compl.preimage continuous_subtype_val)
    (isClosed_closure.preimage continuous_subtype_val)
    (by rw [← preimage_union, hcov, preimage_univ])
    (fun x hx => subset_closure (hPN hx)) M n
  -- the homeomorphism between the two closed pieces
  let h : (Subtype.val ⁻¹' Pᶜ : Set A) → (Pᶜ : Set Y) := fun x => ⟨x.1.1, x.2⟩
  let h' : (Pᶜ : Set Y) → (Subtype.val ⁻¹' Pᶜ : Set A) := fun y => ⟨⟨y.1, hFA y.2⟩, y.2⟩
  have hc : Continuous h := by fun_prop
  have hc' : Continuous h' := by fun_prop
  have hhN : Subtype.val ⁻¹' closure (Subtype.val ⁻¹' N : Set A) ⊆
      h ⁻¹' (Subtype.val ⁻¹' closure N) := fun x hx => hr hx
  have hhN' : Subtype.val ⁻¹' closure N ⊆
      h' ⁻¹' (Subtype.val ⁻¹' closure (Subtype.val ⁻¹' N : Set A)) := by
    intro y hy
    change (⟨y.1, hFA y.2⟩ : A) ∈ closure (Subtype.val ⁻¹' N)
    rw [closure_subtype, Subtype.image_preimage_coe]
    exact hA.inter_closure ⟨hFA y.2, hy⟩
  have hiso : IsIso (cohomologyMap (G := PUnit.{1}) .rel M n hc (fun _ _ => rfl) hhN) := by
    refine ⟨⟨cohomologyMap (G := PUnit.{1}) .rel M n hc' (fun _ _ => rfl) hhN', ?_, ?_⟩⟩
    · rw [← cohomologyMap_comp (G := PUnit.{1}) hc' (fun _ _ => rfl) hc (fun _ _ => rfl)
        (hc.comp hc') (fun _ _ => rfl) hhN' hhN (fun _ h => h)]
      exact cohomologyMap_id _ _ _
    · rw [← cohomologyMap_comp (G := PUnit.{1}) hc (fun _ _ => rfl) hc' (fun _ _ => rfl)
        (hc'.comp hc) (fun _ _ => rfl) hhN hhN' (fun _ h => h)]
      exact cohomologyMap_id _ _ _
  have hkey := (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    continuous_subtype_val (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl)
    (continuous_subtype_val.comp continuous_subtype_val) (fun _ _ => rfl)
    (fun _ h => h) hr (fun x hx => hr hx)).symm.trans
    (cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hc (fun _ _ => rfl)
      continuous_subtype_val (fun _ _ => rfl) (continuous_subtype_val.comp hc) (fun _ _ => rfl)
      hhN (fun _ h => h) (fun x hx => hr hx))
  have hrIso := isIso_of_comp_eq_right hkey
  exact isIso_of_comp_eq_left hsq

end Excision

section Union

variable {Y : TopCat.{0}} (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- The subsets `A ∩ N` of `Y` and `A ∩ N` of `A` are homeomorphic. -/
def preimageValHomeomorph (A N : Set Y) :
    (Subtype.val ⁻¹' N : Set (TopCat.of A)) ≃ₜ (A ∩ N : Set Y) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The singular restriction `Hⁿ(Y, N) → Hⁿ(A, A ∩ N)` commutes with the restrictions to smaller
sets `N' ⊆ N`. -/
theorem singularPairMap_comp_ofSubsetMap (A : Set Y) {N' N : Set Y} (h : N' ⊆ N) (q : ℕ) :
    Smith.cohomologyMap (singularPairMap R h) M q ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (TopPair.ofSubsetMap (subsetInclusion A)
            (subset_rfl : (Subtype.val ⁻¹' N' : Set (TopCat.of A)) ⊆ _)) q =
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (TopPair.ofSubsetMap (subsetInclusion A)
            (subset_rfl : (Subtype.val ⁻¹' N : Set (TopCat.of A)) ⊆ _)) q ≫
        Smith.cohomologyMap (singularPairMap R
          (preimage_mono h : (Subtype.val ⁻¹' N' : Set (TopCat.of A)) ⊆ _)) M q := by
  refine (TopPair.singularCohomologyMap_comp _ _ q).symm.trans
    ((congrArg (TopPair.singularCohomologyMap · q) (TopPair.hom_ext_of_fst _ ?_)).trans
      (TopPair.singularCohomologyMap_comp _ _ q))
  ext x
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
  rfl

variable [MetrizableSpace Y] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)

include hA hB hAB in
/-- **Čech and singular cohomology agree on a union of two open sets**: if `Y` is metrizable, the
union of open sets `A` and `B`, and the comparison maps `Ȟ^q(W; M) → H^q(W; M)` are isomorphisms
for all open sets `W` contained in `A` or in `B`, then `Ȟ^q(Y; M) → H^q(Y; M)` is an
isomorphism. -/
theorem isIso_cechToSingular_of_union
    (hgA : ∀ W : Set Y, IsOpen W → W ⊆ A → ∀ q, IsIso (cechToSingular (TopCat.of W) R M q))
    (hgB : ∀ W : Set Y, IsOpen W → W ⊆ B → ∀ q, IsIso (cechToSingular (TopCat.of W) R M q))
    (q : ℕ) : IsIso (cechToSingular Y R M q) := by
  have := paracompactSpace_of_metrizableSpace Y
  have := paracompactSpace_of_metrizableSpace A
  have hAcB : Aᶜ ⊆ B := fun y hy => (eq_univ_iff_forall.1 hAB y).resolve_left hy
  obtain ⟨P, hP, hAP, hPB⟩ := normal_exists_closure_subset hA.isClosed_compl hB hAcB
  -- the open neighbourhoods `N ⊆ B` of `closure P`
  let I := {N : Set Y // IsOpen N ∧ closure P ⊆ N ∧ N ⊆ B}
  have : Nonempty I := ⟨⟨B, hB, hPB, subset_rfl⟩⟩
  have hs : Monotone (fun N : I => N.1) := fun _ _ h => h
  have hsA : Monotone (fun N : I => (Subtype.val ⁻¹' N.1 : Set (TopCat.of A))) :=
    fun _ _ h => preimage_mono h
  have hcl : ∀ i : I, ∃ j : I, ∃ _ : j ≤ i, closure j.1 ⊆ i.1 := fun i => by
    obtain ⟨u, hu, hPu, hui⟩ := normal_exists_closure_subset isClosed_closure i.2.1 i.2.2.1
    exact ⟨⟨u, hu, hPu, subset_closure.trans (hui.trans i.2.2.2)⟩, subset_closure.trans hui, hui⟩
  -- the five lemma on `A`
  have hAabs : ∀ q, GermLadder.Bij ((pairLadder hsA R M).cAbs q) := fun q =>
    bij_cAbs_of_isIso hsA R M (hgA A hA subset_rfl q)
  have hAinn : ∀ q, GermLadder.Bij ((pairLadder hsA R M).cInn q) := by
    refine bij_cInn hsA R M (fun i => ?_) (fun i q => ?_)
    · obtain ⟨j, hj, hcj⟩ := hcl i
      exact ⟨j, hj, (continuous_subtype_val.closure_preimage_subset _).trans (preimage_mono hcj)⟩
    · have := hgA (A ∩ i.1) (hA.inter i.2.1) inter_subset_left q
      exact isIso_cechToSingular_of_homeomorph (Y := TopCat.of (A ∩ i.1 : Set Y)) R M q
        (preimageValHomeomorph A i.1)
  have hArel := (pairLadder hsA R M).bij_cRel hAabs hAinn
  -- excision from `Y` to `A`
  have hYrel : ∀ q, GermLadder.Bij ((pairLadder hs R M).cRel q) := by
    intro q
    let e : GermHom ((pairLadder hs R M).rel q) ((pairLadder hsA R M).rel q) :=
      { app i := (cohomologyMap (G := PUnit.{1}) .rel M q (subsetInclusion A).hom.continuous
          (fun _ _ => rfl) (subset_rfl : (Subtype.val ⁻¹' i.1 : Set (TopCat.of A)) ⊆ _)).hom
          |>.toAddMonoidHom
        naturality h x := (GermHom.naturality_of_comp
          (cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
            (n := q) (subsetInclusion A).hom.continuous (fun _ _ => rfl)
            (hBA := (preimage_mono h : (Subtype.val ⁻¹' _ : Set (TopCat.of A)) ⊆ _))
            (hBA' := h) subset_rfl subset_rfl) x) }
    let e' : GermHom ((pairLadder hs R M).rel' q) ((pairLadder hsA R M).rel' q) :=
      { app i := (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (TopPair.ofSubsetMap (subsetInclusion A)
            (subset_rfl : (Subtype.val ⁻¹' i.1 : Set (TopCat.of A)) ⊆ _)) q).hom.toAddMonoidHom
        naturality h x := (GermHom.naturality_of_comp
          (singularPairMap_comp_ofSubsetMap R M A h q) x).symm }
    have hsq : ∀ i x, ((pairLadder hsA R M).cRel q).app i (e.app i x) =
        e'.app i (((pairLadder hs R M).cRel q).app i x) := fun i x =>
      GermHom.naturality_of_comp (cohomologyMap_comp_cechToSingularRel (subsetInclusion A)
        (subset_rfl : (Subtype.val ⁻¹' i.1 : Set (TopCat.of A)) ⊆ _) R M q) x
    have he : ∀ i, Function.Bijective (e.app i) := fun i =>
      (ConcreteCategory.isIso_iff_bijective _).1
        (isIso_cohomologyMap_restrict_open hA hP hAP i.2.2.1 M q)
    have he' : ∀ i, Function.Injective (e'.app i) := fun i => by
      have hcov : interior A ∪ interior i.1 = univ := by
        rw [hA.interior_eq, i.2.1.interior_eq]
        exact eq_univ_of_forall fun y => (em (y ∈ A)).elim Or.inl
          fun h => Or.inr (i.2.2.1 (subset_closure (hAP h)))
      have hiso := TopPair.isIso_singularCohomologyMap_excisionMap (R := ModuleCat.of R R)
        (k := R) (M := M) (A := A) (B := i.1) (h := hcov) (n := q)
      have heq : TopPair.excisionMap A i.1 = TopPair.ofSubsetMap (subsetInclusion A)
          (subset_rfl : (Subtype.val ⁻¹' i.1 : Set (TopCat.of A)) ⊆ _) :=
        TopPair.hom_ext_of_fst _ (by
          ext x; erw [TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply]; rfl)
      rw [heq] at hiso
      exact ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
    exact ⟨GermHom.eventuallyInjective_of_square hsq (fun i => (he i).1) (hArel q).1,
      GermHom.eventuallySurjective_of_square hsq (fun i => (he i).2) he' (hArel q).2⟩
  -- the five lemma on `Y`
  have hYinn : ∀ q, GermLadder.Bij ((pairLadder hs R M).cInn q) :=
    bij_cInn hs R M hcl fun i q => hgB i.1 i.2.1 i.2.2.2 q
  exact isIso_cechToSingular_of_bij hs R M ((pairLadder hs R M).bij_cAbs hYrel hYinn q)

end Union

end TopComb.Cech
