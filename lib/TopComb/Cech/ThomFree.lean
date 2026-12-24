module

public import TopComb.Cech.FreeCircleJoin
public import TopComb.Cech.SemifreeThom

/-!
# The Thom isomorphism of a free circle action on a paracompact space

Let the circle act freely on a paracompact Hausdorff space `P` with orbit space `B`, and let
`π_D : D → B` be the `2`-disk bundle of the action (`Cech.CircleCyl`). There is no further
assumption on `B`.

* `Cech.exists_isThomClass_of_free`, `Cech.IsThomClass.unique_of_free`: there is exactly one Thom
  class `Cech.freeThomClass R hfree ∈ Ȟ²(D, P; R)`;
* `Cech.IsThomClass.isThom_of_free`: for every closed `K ⊆ B` and every `R`-module `M` the Thom map
  `Ȟⁱ(B, K; M) → Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`, is bijective, and
  `Ȟ⁰(D, P ∪ D|K; M) = Ȟ¹(D, P ∪ D|K; M) = 0`;
* `Cech.cohomologyMap_freeThomClass`, `Cech.cohomologyMap_cylMap_freeThomMap`: naturality for
  equivariant maps.

For a finitistic orbit space these are the statements of `TopComb.Cech.ThomIsomorphism`
(`Cech.freeThomClass_eq`).

**Proof.** If `B` is the union of finitely many closed sets with sections, then the arguments of
`TopComb.Cech.ThomClass` and `TopComb.Cech.ThomIsomorphism` apply. This holds for the free circle
space `E_N × P`, `E_N` the join of `N + 1` circles. Let `D'` be its disk bundle. The maps
`(E_N × P)/T → B` and `D' → D` induce isomorphisms in the degrees `< N`
(`Cech.bijective_joinProj_quotient`, `Cech.bijective_joinProj_cyl`), and they are compatible with
the Thom maps. The class `u` that corresponds to the Thom class of `D'` is a Thom class, since every
map `σ : C → P` lifts to the map `c ↦ (e, σ(c))` to `E_N × P`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u v

section FiniteSections

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] (R : Type v) [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1) (hs : HasFiniteSections P)

include hfree hs

/-- **Existence of the Thom class** if the orbit space is the union of finitely many closed sets
with sections. -/
theorem HasFiniteSections.exists_isThomClass :
    ∃ u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2,
      IsThomClass u := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := hs
  have h := exists_isThomClassOver_biUnion (R := R) hfree hF hsec Finset.univ
  rw [show ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simpa using hcov] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, rfl⟩ := (bijective_globalMap _ 2).2 x
  exact ⟨u, (isThomClass_iff u).2 hx⟩

variable {R}

/-- **Uniqueness of the Thom class** if the orbit space is the union of finitely many closed sets
with sections. -/
theorem HasFiniteSections.isThomClass_unique
    {u u' : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) (hu' : IsThomClass u') : u = u' := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := hs
  have h := fun x y => IsThomClassOver.eq_biUnion (R := R) hfree hF hsec Finset.univ (x := x)
    (y := y)
  rw [show ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simpa using hcov] at h
  exact (bijective_globalMap _ 2).1 (h _ _ ((isThomClass_iff u).1 hu) ((isThomClass_iff u').1 hu'))

/-- **The Thom isomorphism** if the orbit space is the union of finitely many closed sets with
sections. -/
theorem HasFiniteSections.isThom
    {u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K) :
    IsThom (circleCylProj P).continuous u K := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := hs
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

end FiniteSections

section Naturality

variable {P P' : Type u} [TopologicalSpace P] [MulAction Circle P] [TopologicalSpace P']
  [MulAction Circle P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Naturality of the Thom maps** of a class `u ∈ Ȟ²(D, P; R)`: for an equivariant map
`f : P' → P` and `K ⊆ P/T`, `K' ⊆ P'/T` with `f̄(K') ⊆ K`, the map `F : D' → D` of disk bundles
satisfies `F^*(u ∪ p^* a) = F^* u ∪ p'^*(f̄^* a)`. -/
theorem cohomologyMap_cylMap_thomMap_of_class
    (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2)
    {K : Set (orbitRel.Quotient Circle P)} {K' : Set (orbitRel.Quotient Circle P')}
    (hKK : K' ⊆ circleQuotientMap hf hfe ⁻¹' K) (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i) :
    (cohomologyMap .rel M (i + 2) (cylMap hf hfe).continuous (punit_equivariant _)
      (thomSet_subset_preimage_cylMap hf hfe hKK)).hom
        (thomMap (circleCylProj P).continuous u M K i a) =
      thomMap (circleCylProj P').continuous
        ((cohomologyMap .rel _ 2 (cylMap hf hfe).continuous (punit_equivariant _)
          (circleFace_subset_preimage_cylMap hf hfe)).hom u) M K' i
        ((cohomologyMap .rel M i (circleQuotientMap hf hfe).continuous (punit_equivariant _)
          hKK).hom a) := by
  rw [thomMap_apply, thomMap_apply, cohomologyMap_cup (cylMap hf hfe).continuous
    (punit_equivariant _) _ _ (subset_rfl : circleFace P' ∪ cylOver P' K' ⊆ _)
    (circleFace_subset_preimage_cylMap hf hfe) (cylOver_subset_preimage_cylMap hf hfe hKK)]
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

section Free

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] (R : Type v) [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)

include hfree in
/-- **Existence of the Thom class** of a free circle action on a paracompact Hausdorff space. -/
theorem exists_isThomClass_of_free :
    ∃ u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2,
      IsThomClass u := by
  obtain ⟨u', hu'⟩ := (hasFiniteSections_circleJoin_prod P 3).exists_isThomClass R
    (circleJoin_prod_free P 3)
  obtain ⟨u, rfl⟩ := (bijective_joinProj_cyl hfree (Smith.fieldCoeff.{v, u} R)
    (by norm_num : 2 < 3) isClosed_circleFace (joinCyl_preimage_circleFace 3)).2 u'
  refine ⟨u, fun C _ _ _ σ hσ => ?_⟩
  obtain ⟨e⟩ : Nonempty (CircleJoin.{u} 3) := inferInstance
  have hσ' : Continuous fun c => (e, σ c) := by fun_prop
  refine Eq.trans ?_ (hu' C (fun c => (e, σ c)) hσ')
  exact (cohomologyMap_cohomologyMap_apply _ 2 (continuous_diskChart hσ') (joinCyl 3).continuous
    (continuous_diskChart hσ) (fun p => congrFun (cylMap_diskChart continuous_snd
      (fun _ _ => rfl) fun c => (e, σ c)) p) diskChart_preimage_range_incl.ge
    (joinCyl_preimage_circleFace 3).ge diskChart_preimage_range_incl.ge u).symm

variable {R}

include hfree in
/-- **Uniqueness of the Thom class** of a free circle action on a paracompact Hausdorff space. -/
theorem IsThomClass.unique_of_free
    {u u' : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) (hu' : IsThomClass u') : u = u' :=
  (bijective_joinProj_cyl hfree (Smith.fieldCoeff.{v, u} R) (by norm_num : 2 < 3)
    isClosed_circleFace (joinCyl_preimage_circleFace 3)).1
      ((hasFiniteSections_circleJoin_prod P 3).isThomClass_unique (circleJoin_prod_free P 3)
        (hu.cohomologyMap continuous_snd fun _ _ => rfl)
        (hu'.cohomologyMap continuous_snd fun _ _ => rfl))

include hfree in
/-- **The Thom isomorphism of a free circle action** (Bredon, *Introduction to Compact
Transformation Groups*, p. 161) on a paracompact Hausdorff space: for a Thom class `u` and every
closed `K ⊆ B` the maps `Ȟⁱ(B, K; M) → Ȟⁱ⁺²(D, P ∪ D|K; M)`, `a ↦ u ∪ π_D^* a`, are bijective and
`Ȟ⁰(D, P ∪ D|K; M) = Ȟ¹(D, P ∪ D|K; M) = 0`. -/
theorem IsThomClass.isThom_of_free
    {u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K) :
    IsThom (circleCylProj P).continuous u K := by
  intro M
  have hS : IsClosed (circleFace P ∪ cylOver P K) := isClosed_circleFace.union (isClosed_cylOver hK)
  have hT : ∀ N, IsThom (circleCylProj (CircleJoin.{u} N × P)).continuous
      ((Cech.cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) 2 (joinCyl N).continuous
        (punit_equivariant _) (joinCyl_preimage_circleFace N).ge).hom u)
      (joinQuotient N ⁻¹' K) := fun N =>
    (hasFiniteSections_circleJoin_prod P N).isThom (circleJoin_prod_free P N)
      (hu.cohomologyMap continuous_snd fun _ _ => rfl) (hK.preimage (joinQuotient N).continuous)
  have hsub : ∀ {k N : ℕ} (_ : k < N), Subsingleton (cohomology PUnit.{1}
      (CircleCyl (CircleJoin.{u} N × P)) (circleFace _ ∪ cylOver _ (joinQuotient N ⁻¹' K)) M k) →
      Subsingleton (cohomology PUnit.{1} (CircleCyl P) (circleFace P ∪ cylOver P K) M k) :=
    fun hk h => (bijective_joinProj_cyl hfree M hk hS (joinCyl_preimage_thomSet _ K)).1.subsingleton
  refine ⟨fun i => ?_, hsub zero_lt_one (hT 1 M).2.1, hsub one_lt_two (hT 2 M).2.2⟩
  have h₁ := bijective_joinProj_quotient hfree M (by omega : i < i + 3) hK
  have h₂ := bijective_joinProj_cyl hfree M (by omega : i + 2 < i + 3) hS
    (joinCyl_preimage_thomSet _ K)
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp (((hT (i + 3) M).1 i).comp h₁)
  exact (cohomologyMap_cylMap_thomMap_of_class.{u, v} continuous_snd (fun _ _ => rfl) M u
    subset_rfl i a).symm

variable (R)

/-- **The Thom class** `u ∈ Ȟ²(D, P; R)` of a free circle action on a paracompact Hausdorff space
(Bredon, *Introduction to Compact Transformation Groups*, p. 161). -/
def freeThomClass : cohomology PUnit.{1} (CircleCyl P) (circleFace P)
    (Smith.fieldCoeff.{v, u} R) 2 :=
  (exists_isThomClass_of_free R hfree).choose

theorem isThomClass_freeThomClass : IsThomClass (freeThomClass R hfree) :=
  (exists_isThomClass_of_free R hfree).choose_spec

/-- For a finitistic orbit space `Cech.freeThomClass` is the class `Cech.thomClass`. -/
theorem freeThomClass_eq (hB : Finitistic (orbitRel.Quotient Circle P)) :
    freeThomClass R hfree = thomClass R hfree hB :=
  (isThomClass_freeThomClass R hfree).unique_of_free hfree (isThomClass_thomClass R hfree hB)

/-- **The Thom isomorphism for the class** `Cech.freeThomClass`. -/
theorem bijective_thomMap_freeThomClass {K : Set (orbitRel.Quotient Circle P)} (hK : IsClosed K)
    (M : ModuleCat.{max u v} R) (i : ℕ) :
    Function.Bijective (thomMap (circleCylProj P).continuous (freeThomClass R hfree) M K i) :=
  ((isThomClass_freeThomClass R hfree).isThom_of_free hfree hK M).1 i

include hfree in
/-- **The groups of the Thom pair in the degrees** `0` and `1` vanish:
`Ȟᵏ(D, P ∪ D|K; M) = 0` for closed `K ⊆ B` and `k < 2`. -/
theorem subsingleton_cohomology_thomSet {K : Set (orbitRel.Quotient Circle P)}
    (hK : IsClosed K) (M : ModuleCat.{max u v} R) {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (CircleCyl P) (circleFace P ∪ cylOver P K) M k) := by
  have h := (isThomClass_freeThomClass R hfree).isThom_of_free hfree hK M
  rcases k with _ | _ | k
  · exact h.2.1
  · exact h.2.2
  · omega

variable {P' : Type u} [TopologicalSpace P'] [MulAction Circle P'] [ContinuousSMul Circle P']
  [T2Space P'] [ParacompactSpace P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)
  (hfree' : ∀ (g : Circle) (x : P'), g • x = x → g = 1)

/-- **Naturality of the Thom class**: `F^* u = u'` for the map `F : D' → D` of an equivariant map
`f : P' → P` of free circle spaces. -/
theorem cohomologyMap_freeThomClass :
    (cohomologyMap .rel _ 2 (cylMap hf hfe).continuous (punit_equivariant _)
      (circleFace_subset_preimage_cylMap hf hfe)).hom (freeThomClass R hfree) =
      freeThomClass R hfree' :=
  ((isThomClass_freeThomClass R hfree).cohomologyMap hf hfe).unique_of_free hfree'
    (isThomClass_freeThomClass R hfree')

variable {R} (M : ModuleCat.{max u v} R)

/-- **Naturality of the Thom isomorphism**: for an equivariant map `f : P' → P` of free circle
spaces and `K ⊆ P/T`, `K' ⊆ P'/T` with `f̄(K') ⊆ K`, the map `F : D' → D` of disk bundles satisfies
`F^*(u ∪ p^* a) = u' ∪ p'^*(f̄^* a)`. -/
theorem cohomologyMap_cylMap_freeThomMap {K : Set (orbitRel.Quotient Circle P)}
    {K' : Set (orbitRel.Quotient Circle P')} (hKK : K' ⊆ circleQuotientMap hf hfe ⁻¹' K) (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle P) K M i) :
    (cohomologyMap .rel M (i + 2) (cylMap hf hfe).continuous (punit_equivariant _)
      (thomSet_subset_preimage_cylMap hf hfe hKK)).hom
        (thomMap (circleCylProj P).continuous (freeThomClass R hfree) M K i a) =
      thomMap (circleCylProj P').continuous (freeThomClass R hfree') M K' i
        ((cohomologyMap .rel M i (circleQuotientMap hf hfe).continuous (punit_equivariant _)
          hKK).hom a) := by
  rw [cohomologyMap_cylMap_thomMap_of_class, cohomologyMap_freeThomClass R hfree hf hfe hfree']

end Free

end TopComb.Cech
