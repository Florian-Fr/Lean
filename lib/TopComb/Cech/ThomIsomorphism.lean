module

public import TopComb.Cech.ThomClass
public import TopComb.TransformationGroups.TwistedProduct

/-!
# The Thom isomorphism of a free circle action

Let the circle group `T` act freely on a paracompact Hausdorff space `P` with finitistic orbit
space `B`, let `π_D : D → B` be the `2`-disk bundle of the action (the mapping cylinder of the
orbit map, `Cech.CircleCyl`) and `u ∈ Ȟ²(D, P; R)` its Thom class (`Cech.thomClass`).

* `Cech.IsThomClass.isThom`, `Cech.bijective_thomMap_thomClass`: for every closed `K ⊆ B` and
  every `R`-module `M` the **Thom map**
  `Ȟⁱ(B, K; M) → Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`, is bijective, and
  `Ȟ⁰(D, P ∪ D|K; M) = Ȟ¹(D, P ∪ D|K; M) = 0`;
* `Cech.eulerClass`: the **Euler class** `e ∈ Ȟ²(B; R)`, the restriction of `u` to the zero
  section `B ⊆ D`;
* `Cech.cohomologyMap_thomClass`, `Cech.cohomologyMap_eulerClass_thomClass`: naturality of `u`
  and `e` for equivariant maps `P' → P`, in particular for invariant subspaces
  (`Cech.cohomologyMap_thomClass_subMulAction`, `Cech.cohomologyMap_eulerClass_subMulAction`).

This is the Thom isomorphism of Bredon, *Introduction to Compact Transformation Groups*, p. 161,
for the disk bundle of a free circle action.

**Proof.** Take a finite closed covering `F₀, …, F_d` of `B` with sections
(`Cech.exists_closed_cover_sections`). The Thom property holds for `K = B`, where both sides
vanish, and passes from `F ∪ K` to `K` for every member `F` of the covering
(`Cech.IsThomClass.isThom_of_union`): the Thom property of the pair `(F ∪ K, K)` follows by
excision from that of the product bundle `F × D²` relative to `(F ∩ K) × D²`
(`Cech.isThom_diskThomClass`, `Cech.IsThomIn.of_isThom`), and the five lemma along the sequences
of the triples gives the Thom property of `K` (`Cech.IsThom.of_isThomIn_left`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u v

section Univ

variable {E Z : Type u} [TopologicalSpace E] [TopologicalSpace Z] {p : E → Z}
  (hp : Continuous p) {S : Set E} {R : Type v} [CommRing R]
  (u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) 2)

/-- The Thom property of the whole base. -/
theorem isThom_univ : IsThom hp u univ := by
  intro M
  have h : S ∪ p ⁻¹' univ = univ := by rw [preimage_univ, union_univ]
  refine ⟨fun i => ?_, subsingleton_cohomology_of_eq_univ h .rel M 0,
    subsingleton_cohomology_of_eq_univ h .rel M 1⟩
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (X := Z) rfl .rel M i
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) h .rel M (i + 2)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Univ

section Thom

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] {R : Type v} [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)

include hfree in
/-- **The Thom property passes from `F ∪ K` to `K`** for closed sets `F, K ⊆ B`, `F` with a
section. -/
theorem IsThomClass.isThom_of_union
    {u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) {K F : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K)
    (hF : IsClosed F) (hsec : HasCircleSection F)
    (h : IsThom (circleCylProj P).continuous u (F ∪ K)) :
    IsThom (circleCylProj P).continuous u K := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨s, hsc, hs⟩ := hsec
  refine IsThom.of_isThomIn_left (circleCylProj P).continuous isClosed_circleFace u
    (hF.union hK) hK subset_union_right h ?_
  exact IsThomIn.of_isThom (circleCylProj P).continuous isClosed_circleFace u (hF.union hK) hK
    subset_union_right (isThom_diskThomClass R F (hK.preimage continuous_subtype_val))
    hF.isClosedEmbedding_subtypeVal (isClosedEmbedding_diskChart hs hfree hF hsc)
    (fun x => by rw [proj_diskChart, hs]) (by rw [Subtype.range_coe]; exact subset_union_left)
    (by rw [Subtype.range_coe]) rfl (by rw [range_diskChart hs, Subtype.range_coe])
    diskChart_preimage_range_incl (hu F s hsc)

variable (hB : Finitistic (orbitRel.Quotient Circle P))

include hfree hB in
/-- **The Thom isomorphism**: for a Thom class `u` and every closed `K ⊆ B` the maps
`Ȟⁱ(B, K; M) → Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`, are bijective and
`Ȟ⁰(D, P ∪ D|K; M) = Ȟ¹(D, P ∪ D|K; M) = 0`. -/
theorem IsThomClass.isThom
    {u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K) :
    IsThom (circleCylProj P).continuous u K := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := exists_closed_cover_sections hfree hB
  have key : ∀ t : Finset (Fin N), ∀ K : Set (orbitRel.Quotient Circle P), IsClosed K →
      IsThom (circleCylProj P).continuous u (K ∪ ⋃ k ∈ t, F k) →
        IsThom (circleCylProj P).continuous u K := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro K _ h
      simpa using h
    | insert a t _ ih =>
      intro K hK h
      rw [Finset.set_biUnion_insert, ← union_assoc] at h
      have h' := ih _ (hK.union (hF a)) h
      rw [union_comm] at h'
      exact hu.isThom_of_union hfree hK (hF a) (hsec a) h'
  refine key Finset.univ K hK ?_
  rw [show K ∪ ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simp [hcov]]
  exact isThom_univ _ u

variable (R)

include hfree hB in
/-- **The Thom isomorphism of a free circle action** (Bredon, *Introduction to Compact
Transformation Groups*, p. 161): `Ȟⁱ(B, K; M) → Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`, is
bijective for every closed `K ⊆ B`. -/
theorem bijective_thomMap_thomClass {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K)
    (M : ModuleCat.{max u v} R) (i : ℕ) :
    Function.Bijective
      (thomMap (circleCylProj P).continuous (thomClass R hfree hB) M K i) :=
  ((isThomClass_thomClass R hfree hB).isThom hfree hB hK M).1 i

include hfree hB in
/-- `Ȟ⁰(D, P ∪ D|K; M) = 0` for closed `K ⊆ B`. -/
theorem subsingleton_cohomology_cylOver_zero {K : Set (orbitRel.Quotient Circle P)}
    (hK : IsClosed K) (M : ModuleCat.{max u v} R) :
    Subsingleton (cohomology PUnit.{1} (CircleCyl P) (circleFace P ∪ cylOver P K) M 0) :=
  ((isThomClass_thomClass R hfree hB).isThom hfree hB hK M).2.1

include hfree hB in
/-- `Ȟ¹(D, P ∪ D|K; M) = 0` for closed `K ⊆ B`. -/
theorem subsingleton_cohomology_cylOver_one {K : Set (orbitRel.Quotient Circle P)}
    (hK : IsClosed K) (M : ModuleCat.{max u v} R) :
    Subsingleton (cohomology PUnit.{1} (CircleCyl P) (circleFace P ∪ cylOver P K) M 1) :=
  ((isThomClass_thomClass R hfree hB).isThom hfree hB hK M).2.2

end Thom

section Euler

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] {R : Type v} [CommRing R]

/-- **The Euler class** `e = s^* u ∈ Ȟ²(B; R)` of a class `u ∈ Ȟ²(D, P; R)`, `s : B → D` the
zero section. -/
def eulerClass (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R)
    2) : cohomology PUnit.{1} (orbitRel.Quotient Circle P) ∅ (Smith.fieldCoeff.{v, u} R) 2 :=
  (cohomologyMap .rel _ 2 (mkBase (circleProj P)).continuous (punit_equivariant _)
    (empty_subset _)).hom u

variable {P' : Type u} [TopologicalSpace P'] [MulAction Circle P'] {f : P' → P}
  (hf : Continuous f) (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)

theorem cylMap_mkBase (b : orbitRel.Quotient Circle P') :
    cylMap hf hfe (mkBase (circleProj P') b) = mkBase (circleProj P) (circleQuotientMap hf hfe b) :=
  by rw [cylMap, lift_mkBase]; rfl

/-- **Naturality of the Euler class**: `f̄^* e(u) = e(F^* u)` for the maps `f̄ : B' → B` and
`F : D' → D` of an equivariant map `f : P' → P`. -/
theorem cohomologyMap_eulerClass (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P)
    (Smith.fieldCoeff.{v, u} R) 2) :
    (cohomologyMap .rel _ 2 (circleQuotientMap hf hfe).continuous (punit_equivariant _)
      (empty_subset _)).hom (eulerClass u) =
      eulerClass ((cohomologyMap .rel _ 2 (cylMap hf hfe).continuous (punit_equivariant _)
        (circleFace_subset_preimage_cylMap hf hfe)).hom u) := by
  rw [eulerClass, eulerClass, cohomologyMap_cohomologyMap_apply _ 2
      (circleQuotientMap hf hfe).continuous (mkBase (circleProj P)).continuous
      ((cylMap hf hfe).continuous.comp (mkBase (circleProj P')).continuous)
      (fun b => (cylMap_mkBase hf hfe b).symm) (empty_subset _) (empty_subset _)
      (empty_subset _),
    cohomologyMap_cohomologyMap_apply _ 2 (mkBase (circleProj P')).continuous
      (cylMap hf hfe).continuous
      ((cylMap hf hfe).continuous.comp (mkBase (circleProj P')).continuous) (fun _ => rfl)
      (empty_subset _) (circleFace_subset_preimage_cylMap hf hfe) (empty_subset _)]

variable [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P))
  [ContinuousSMul Circle P'] [T2Space P'] [ParacompactSpace P']
  (hfree' : ∀ (g : Circle) (x : P'), g • x = x → g = 1)
  (hB' : Finitistic (orbitRel.Quotient Circle P'))

variable (R)

include hfree' hB' in
/-- **Naturality of the Thom class**: `F^* u = u'` for the map `F : D' → D` of an equivariant
map `f : P' → P` of free circle actions with finitistic orbit spaces. -/
theorem cohomologyMap_thomClass :
    (cohomologyMap .rel _ 2 (cylMap hf hfe).continuous (punit_equivariant _)
      (circleFace_subset_preimage_cylMap hf hfe)).hom (thomClass R hfree hB) =
      thomClass R hfree' hB' :=
  ((isThomClass_thomClass R hfree hB).cohomologyMap hf hfe).unique hfree' hB'
    (isThomClass_thomClass R hfree' hB')

include hfree' hB' in
/-- **Naturality of the Euler class**: `f̄^* e = e'` for the map `f̄ : B' → B` of orbit spaces of
an equivariant map `f : P' → P` of free circle actions with finitistic orbit spaces. -/
theorem cohomologyMap_eulerClass_thomClass :
    (cohomologyMap .rel _ 2 (circleQuotientMap hf hfe).continuous (punit_equivariant _)
      (empty_subset _)).hom (eulerClass (thomClass R hfree hB)) =
      eulerClass (thomClass R hfree' hB') := by
  rw [cohomologyMap_eulerClass, cohomologyMap_thomClass R hf hfe hfree hB hfree' hB']

end Euler

section Subspace

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] (R : Type v) [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P)) (P' : SubMulAction Circle P)
  [ParacompactSpace P'] (hB' : Finitistic (orbitRel.Quotient Circle P'))

/-- **The Thom class restricts to the Thom class of an invariant subspace** `P' ⊆ P` (for
instance a closed one) with finitistic orbit space. -/
theorem cohomologyMap_thomClass_subMulAction :
    (cohomologyMap .rel _ 2 (cylMap continuous_subtype_val (fun _ _ => rfl)).continuous
      (punit_equivariant _)
      (circleFace_subset_preimage_cylMap (P' := P') continuous_subtype_val
        (fun _ _ => rfl))).hom (thomClass R hfree hB) =
      thomClass (P := P') R (fun g x h => hfree g x (congrArg Subtype.val h)) hB' :=
  cohomologyMap_thomClass R continuous_subtype_val (fun _ _ => rfl) hfree hB _ hB'

/-- **The Euler class restricts to the Euler class of an invariant subspace** `P' ⊆ P` (for
instance a closed one) with finitistic orbit space. -/
theorem cohomologyMap_eulerClass_subMulAction :
    (cohomologyMap .rel _ 2
      (circleQuotientMap (P' := P') continuous_subtype_val (fun _ _ => rfl)).continuous
      (punit_equivariant _) (empty_subset _)).hom (eulerClass (thomClass R hfree hB)) =
      eulerClass (thomClass (P := P') R (fun g x h => hfree g x (congrArg Subtype.val h)) hB') :=
  cohomologyMap_eulerClass_thomClass R continuous_subtype_val (fun _ _ => rfl) hfree hB _ hB'

end Subspace

end TopComb.Cech
