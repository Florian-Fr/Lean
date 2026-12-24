module

public import TopComb.Cohomology.PeriodicExtensions.CyclicPeriodicity
public import TopComb.Cohomology.PeriodicExtensions.GradedLocalization

/-!
# Localization for the Borel cohomology of pairs with coefficients in a module

Let `G` be a topological group, `X` a `G`-space, `F ⊆ X` a closed invariant subset, `e ∈ H²(X_G; K)`
a class whose restriction to `(X ∖ F)_G` is nilpotent, and `M` a module over the commutative ring
`K`. If `F` is taut in `X` for the Borel cohomology with coefficients in `M`, then the restriction
`H_G^*(X; M) → H_G^*(F; M)` is an isomorphism after inverting `e`. For an invariant subset `A` of
`X` such that `F ∩ A` is taut in `A` the same holds for
`H_G^*(X, A; M) → H_G^*(F, F ∩ A; M)`. See T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.(3.6), III.(3.8) and III.(4.2).

* `TopComb.PeriodicExtensions.borelInclusion`: the inclusion `F_G → X_G`;
* `TopComb.PeriodicExtensions.IsBorelTautSubset`: tautness;
* `TopComb.PeriodicExtensions.absoluteLocalIso`: the localization theorem for a space;
* `TopComb.PeriodicExtensions.pairLocalIso`: the localization theorem for a pair.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel forget delta)
open TopComb.RelativeDouble (pair relCup pairMap)

namespace TopComb.PeriodicExtensions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-! ### Inclusions of Borel constructions -/

section Inclusion

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The map of Borel constructions of an equivariant map. -/
def borelOf {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) : C(BorelQuotient G X, BorelQuotient G Y) :=
  MilnorJoin.onOrbits ((ContinuousMap.id (MilnorJoin G)).prodMap f) fun g z ↦
    Prod.ext rfl (hf g z.2)

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The inclusion `F_G → X_G`. -/
def borelInclusion (F : SubMulAction G X) : C(BorelQuotient G F, BorelQuotient G X) :=
  borelOf (ContinuousMap.subtypeVal (F : Set X)) fun _ _ ↦ rfl

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The inclusion `F_G → V_G` for invariant subsets `F ⊆ V`. -/
def borelInclusionOfLE {F V : SubMulAction G X} (h : F ≤ V) :
    C(BorelQuotient G F, BorelQuotient G V) :=
  borelOf (⟨fun a ↦ ⟨a, h a.2⟩, by fun_prop⟩ : C(F, V)) fun _ _ ↦ rfl

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The inclusions compose. -/
theorem borelInclusion_comp {F V : SubMulAction G X} (h : F ≤ V) :
    (borelInclusion V).comp (borelInclusionOfLE h) = borelInclusion F :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The image of `F_G` is the part of `X_G` over `F`. -/
theorem range_borelInclusion (F : SubMulAction G X) : range (borelInclusion F) = borelPart F := by
  ext z
  induction z using Quotient.inductionOn with | _ z
  constructor
  · rintro ⟨w, hw⟩
    induction w using Quotient.inductionOn with | _ w
    rw [← hw]
    exact mk_mem_borelPart.2 w.2.2
  · exact fun hz ↦ ⟨Quotient.mk _ (z.1, ⟨z.2, mk_mem_borelPart.1 hz⟩), rfl⟩

/-- The inclusion `F_G → X_G` is an embedding. -/
theorem isEmbedding_borelInclusion (F : SubMulAction G X) : IsEmbedding (borelInclusion F) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
    isOpenQuotientMap_quotientMk
  have hq' : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × F))) :=
    isOpenQuotientMap_quotientMk
  let j : MilnorJoin G × F → MilnorJoin G × X := Prod.map id Subtype.val
  have hj : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (borelInclusion F).continuous) fun U hU ↦ ?_⟩,
    fun a b hab ↦ ?_⟩
  · obtain ⟨O, hO, hOU⟩ := hj.isOpen_iff.1 (hU.preimage hq'.continuous)
    refine isOpen_induced_iff.2 ⟨_, hq.isOpenMap O hO, ?_⟩
    ext z
    induction z using Quotient.inductionOn with | _ y
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨g, hg⟩ := Quotient.exact he
      have hg' : g • j y = x := hg
      have h₀ : j (g • y) = x := hg'
      have h₁ : g • y ∈ j ⁻¹' O := by
        rw [mem_preimage, h₀]
        exact hx
      rw [hOU] at h₁
      have h₂ : Quotient.mk (orbitRel G (MilnorJoin G × F)) (g • y) = Quotient.mk _ y :=
        Quotient.sound ⟨g, rfl⟩
      exact h₂ ▸ h₁
    · intro hy
      exact ⟨j y, (hOU ▸ hy : y ∈ j ⁻¹' O), rfl⟩
  · induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    obtain ⟨g, hg⟩ := Quotient.exact hab
    exact Quotient.sound ⟨g, hj.injective hg⟩

/-- The inclusion of an open invariant subset is an open embedding. -/
theorem isOpenEmbedding_borelInclusion (V : SubMulAction G X) (hV : IsOpen (V : Set X)) :
    IsOpenEmbedding (borelInclusion V) := by
  refine ⟨isEmbedding_borelInclusion V, ?_⟩
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
    isOpenQuotientMap_quotientMk
  rw [range_borelInclusion]
  refine hq.isQuotientMap.isOpen_preimage.1 ?_
  have h : Quotient.mk (orbitRel G (MilnorJoin G × X)) ⁻¹' borelPart V =
      Prod.snd ⁻¹' (V : Set X) := Set.ext fun _ ↦ mk_mem_borelPart
  exact h ▸ hV.preimage continuous_snd

/-- The homeomorphism of `F_G` with the part of `X_G` over `F`. -/
def borelPartHomeomorph (F : SubMulAction G X) : BorelQuotient G F ≃ₜ borelPart F :=
  (isEmbedding_borelInclusion F).toHomeomorph.trans (.setCongr (range_borelInclusion F))

end Inclusion

/-! ### The localization theorem for a space -/

section Absolute

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- **Tautness** of an invariant subset `F` for the Borel cohomology with coefficients in `M`
(T. tom Dieck, *Transformation Groups*, III.(3.5)): the map from the colimit of the groups
`Hⁿ(V_G; M)`, `V` an open invariant neighbourhood of `F`, to `Hⁿ(F_G; M)` is bijective. -/
def IsBorelTautSubset (F : SubMulAction G X) : Prop :=
  (∀ n (y : H M (TopCat.of (BorelQuotient G F)) n), ∃ (V : SubMulAction G X) (hFV : F ≤ V),
    IsOpen (V : Set X) ∧ ∃ x, pull M (TopCat.ofHom (borelInclusionOfLE hFV)) n x = y) ∧
  ∀ (V : SubMulAction G X) (hFV : F ≤ V), IsOpen (V : Set X) →
    ∀ n (x : H M (TopCat.of (BorelQuotient G V)) n),
      pull M (TopCat.ofHom (borelInclusionOfLE hFV)) n x = 0 →
      ∃ (V' : SubMulAction G X) (_ : F ≤ V') (hV : V' ≤ V), IsOpen (V' : Set X) ∧
        pull M (TopCat.ofHom (borelInclusionOfLE hV)) n x = 0

/-- The product with a class of degree two on the cohomology of a space. -/
abbrev absCup (Z : TopCat.{0}) (e : CohomologyGroup K Z 2) (n : ℕ) :
    H M Z n →ₗ[K] H M Z (n + 2) :=
  Z.singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 n (n + 2) (add_comm 2 n) e

/-- The product is natural. -/
theorem pull_absCup {Z Z' : TopCat.{0}} (f : Z ⟶ Z') (e : CohomologyGroup K Z' 2) (n : ℕ)
    (x : H M Z' n) :
    pull M f (n + 2) (absCup M Z' e n x) = absCup M Z (cohomologyMap f 2 e) n (pull M f n x) :=
  (TopCat.singularCup_naturality f K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom _ _ _
    (add_comm 2 n) e x).symm

/-- The power `eʳ` of a class of degree two. -/
abbrev classPower (Z : TopCat.{0}) (e : CohomologyGroup K Z 2) (r : ℕ) :
    CohomologyGroup K Z (2 * r) :=
  Volovikov.cupProd Z 2 r fun _ ↦ e

/-- Pullback of a class along a composite. -/
theorem classMap_classMap {Z Z' Z'' : TopCat.{0}} (f : Z ⟶ Z') (g : Z' ⟶ Z'')
    (e : CohomologyGroup K Z'' 2) :
    cohomologyMap f 2 (cohomologyMap g 2 e) = cohomologyMap (f ≫ g) 2 e := by
  rw [← cohomologyMap_comp]

/-- The powers are natural. -/
theorem cohomologyMap_classPower {Z Z' : TopCat.{0}} (f : Z ⟶ Z') (e : CohomologyGroup K Z' 2)
    (r : ℕ) : cohomologyMap f (2 * r) (classPower Z' e r) = classPower Z (cohomologyMap f 2 e) r :=
  Volovikov.singularCohomologyMap_cupProd f 2 r _

/-- The iterated product with `e` is the product with the power of `e`. -/
theorem shiftIter_absCup (Z : TopCat.{0}) (e : CohomologyGroup K Z 2) (n r : ℕ) (x : H M Z n) :
    shiftIter (absCup M Z e) n r x =
      Z.singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom (2 * r) n (n + 2 * r)
        (add_comm _ _) (classPower Z e r) x := by
  induction r with
  | zero =>
    exact (TopCat.singularCup_singularCohomologyZeroOne_left (X := Z) (k := K) (M := M)
      (zero_add n) x).symm
  | succ r ih =>
    refine (congrArg (absCup M Z e (n + 2 * r)) ih).trans ?_
    exact (Z.singularCup_assoc K (by monoidal) (by monoidal) (show 2 + 2 * r = 2 * (r + 1) by ring)
      (add_comm _ _) (add_comm _ _) (add_comm 2 (n + 2 * r)) e (classPower Z e r) x).symm

variable {M} {F : SubMulAction G X} {e : CohomologyGroup K (TopCat.of (BorelQuotient G X)) 2}

/-- **The localization theorem** for a space (T. tom Dieck, *Transformation Groups*, III.(3.6)): if
`F` is closed and taut and a power of `e` vanishes on the Borel construction of `X ∖ F`, then the
restriction `H_G^*(X; M) → H_G^*(F; M)` is an isomorphism after inverting `e`. -/
theorem absoluteLocalIso (hF : IsClosed (F : Set X)) (htaut : IsBorelTautSubset M F) {r : ℕ}
    (hr : classPower _ (cohomologyMap (TopCat.ofHom (borelInclusion (subMulActionCompl F))) 2 e) r
      = 0) :
    EndLocalIso (shiftEnd (absCup M (TopCat.of (BorelQuotient G X)) e))
      (shiftEnd (absCup M (TopCat.of (BorelQuotient G F))
        (cohomologyMap (TopCat.ofHom (borelInclusion F)) 2 e)))
      (degreeMap fun n ↦ pull M (TopCat.ofHom (borelInclusion F)) n) := by
  let W : Set (BorelQuotient G X) := range (borelInclusion (subMulActionCompl F))
  have hW := isOpenEmbedding_borelInclusion (subMulActionCompl F) hF.isOpen_compl
  have hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal W)) (2 * r)
      (classPower _ e r) = 0 :=
    singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K) hW _
      ((cohomologyMap_classPower _ e r).trans hr)
  have hcov (V : SubMulAction G X) (hFV : F ≤ V) : range (borelInclusion V) ∪ W = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    induction z using Quotient.inductionOn with | _ z
    by_cases hz : z.2 ∈ F
    · exact Or.inl ⟨Quotient.mk _ (z.1, ⟨z.2, hFV hz⟩), rfl⟩
    · exact Or.inr ⟨Quotient.mk _ (z.1, ⟨z.2, hz⟩), rfl⟩
  have hpull {U V : SubMulAction G X} (h : U ≤ V) (n : ℕ)
      (x : H M (TopCat.of (BorelQuotient G X)) n) :
      pull M (TopCat.ofHom (borelInclusionOfLE h)) n
        (pull M (TopCat.ofHom (borelInclusion V)) n x) =
          pull M (TopCat.ofHom (borelInclusion U)) n x := by
    rw [RelativeDouble.pull_pull, ← TopCat.ofHom_comp, borelInclusion_comp]
  refine endLocalIso_degreeMap r (fun n x hx ↦ ?_) fun n y ↦ ?_
  · obtain ⟨V, hFV, hV, hVo, h⟩ := htaut.2 ⊤ le_top isOpen_univ n
      (pull M (TopCat.ofHom (borelInclusion ⊤)) n x) ((hpull _ n x).trans hx)
    rw [hpull] at h
    rw [shiftIter_absCup]
    exact singularCup_eq_zero_of_union M hW.isOpen_range
      (isOpenEmbedding_borelInclusion V hVo).isOpen_range
      ((union_comm _ _).trans (hcov V hFV)) _ _ x hc
      (singularCohomologyMap_subtypeVal_range_eq_zero M
        (isOpenEmbedding_borelInclusion V hVo) x h)
  · obtain ⟨V, hFV, hVo, z, rfl⟩ := htaut.1 n y
    obtain ⟨x, hx⟩ := exists_singularCohomologyMap_eq_singularCup M
      (isOpenEmbedding_borelInclusion V hVo) hW.isOpen_range (hcov V hFV)
      (add_comm (2 * r) n) (classPower _ e r) hc z
    refine ⟨x, ?_⟩
    have hx' : pull M (TopCat.ofHom (borelInclusion V)) (n + 2 * r) x =
        shiftIter (absCup M _ (cohomologyMap (TopCat.ofHom (borelInclusion V)) 2 e)) n r z := by
      rw [shiftIter_absCup, ← cohomologyMap_classPower]
      exact hx
    rw [← hpull hFV, hx', map_shiftIter
      (f := fun n ↦ pull M (TopCat.ofHom (borelInclusionOfLE hFV)) n)
      (T' := absCup M _ (cohomologyMap (TopCat.ofHom (borelInclusion F)) 2 e)) fun k w ↦ ?_]
    refine (pull_absCup M _ _ k w).trans ?_
    rw [← cohomologyMap_comp, ← TopCat.ofHom_comp, borelInclusion_comp]

end Absolute

/-! ### The localization theorem for a pair -/

section Pair

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The endomorphism of the total cohomology of a pair given by a class of degree two. -/
abbrev relTotalCup {Z : Type} [TopologicalSpace Z] (B : Set Z)
    (e : CohomologyGroup K (TopCat.of Z) 2) : Module.End K (∀ n, R M (pair B) n) :=
  shiftEnd fun n ↦ relCup M B e n (n + 2) (add_comm 2 n)

/-- The endomorphism of the total cohomology of a space given by a class of degree two. -/
abbrev absTotalCup (Z : TopCat.{0}) (e : CohomologyGroup K Z 2) : Module.End K (∀ n, H M Z n) :=
  shiftEnd (absCup M Z e)

section Sequence

variable {Z : Type} [TopologicalSpace Z] (B : Set Z) (e : CohomologyGroup K (TopCat.of Z) 2)

/-- The class on the subspace of a pair. -/
abbrev subClass : CohomologyGroup K (pair B).snd 2 := cohomologyMap (pair B).map 2 e

/-- The connecting maps `Hⁿ(B; M) → Hⁿ⁺¹(Z, B; M)` of a pair in all degrees. -/
abbrev connecting : (∀ n, H M (pair B).snd n) →ₗ[K] ∀ n, R M (pair B) n :=
  degreeOneMap (W := fun n ↦ R M (pair B) n) (delta M (pair B))

/-- Exactness of the sequence of a pair at the relative cohomology. -/
theorem exact_delta_forget : Function.Exact (connecting M B)
    (degreeMap (forget M (pair B))) := by
  intro x
  constructor
  · intro hx
    have h (n : ℕ) : ∃ y, delta M (pair B) n y = x (n + 1) :=
      PairLocalization.lift_delta (congrFun hx (n + 1))
    choose y hy using h
    exact ⟨y, funext fun n ↦ match n with
      | 0 => (PairLocalization.forget_zero_inj (congrFun hx 0)).symm
      | n + 1 => hy n⟩
  · rintro ⟨y, rfl⟩
    exact funext fun n ↦ match n with
      | 0 => map_zero (forget M (pair B) 0)
      | n + 1 => ConcreteCategory.congr_hom
        (((pair B).shortExact_singularCochainComplexShortComplex (ModuleCat.of K K) K M).δ_comp
          n (n + 1) rfl) (y n)

/-- Exactness of the sequence of a pair at the cohomology of the space. -/
theorem exact_forget_restrict : Function.Exact (degreeMap (forget M (pair B)))
    (degreeMap (pull M (pair B).map)) := by
  intro x
  constructor
  · intro hx
    have h (n : ℕ) : ∃ y, forget M (pair B) n y = x n :=
      PairLocalization.lift_forget (congrFun hx n)
    choose y hy using h
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun n ↦ PairLocalization.restrict_forget (y n)

/-- Exactness of the sequence of a pair at the cohomology of the subspace. -/
theorem exact_restrict_delta : Function.Exact (degreeMap (pull M (pair B).map))
    (connecting M B) := by
  intro x
  constructor
  · intro hx
    have h (n : ℕ) : ∃ y, pull M (pair B).map n y = x n :=
      PairLocalization.lift_restrict (congrFun hx (n + 1))
    choose y hy using h
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun n ↦ match n with
      | 0 => rfl
      | n + 1 => PairLocalization.delta_restrict (y n)

/-- The map to the cohomology of the space commutes with the products. -/
theorem forget_relTotalCup (x : ∀ n, R M (pair B) n) :
    degreeMap (forget M (pair B)) (relTotalCup M B e x) =
      absTotalCup M (TopCat.of Z) e (degreeMap (forget M (pair B)) x) :=
  funext fun n ↦ match n with
    | 0 => map_zero (forget M (pair B) 0)
    | 1 => map_zero (forget M (pair B) 1)
    | n + 2 => TopPair.singularCohomologyπ_singularCup K (pair B) (λ_ (ModuleCat.of K K)).inv
      (λ_ M).hom _ _ _ (add_comm 2 n) e (x n)

/-- Pullback commutes with the products. -/
theorem pull_absTotalCup {Z Z' : TopCat.{0}} (f : Z ⟶ Z') (e : CohomologyGroup K Z' 2)
    (x : ∀ n, H M Z' n) : degreeMap (pull M f) (absTotalCup M Z' e x) =
      absTotalCup M Z (cohomologyMap f 2 e) (degreeMap (pull M f) x) :=
  funext fun n ↦ match n with
    | 0 => map_zero (pull M f 0)
    | 1 => map_zero (pull M f 1)
    | n + 2 => pull_absCup M f e n (x n)

/-- The connecting map commutes with the products. -/
theorem delta_absTotalCup (x : ∀ n, H M (pair B).snd n) :
    connecting M B (absTotalCup M _ (subClass B e) x) =
      relTotalCup M B e (connecting M B x) :=
  funext fun n ↦ match n with
    | 0 => rfl
    | 1 => map_zero (delta M (pair B) 0)
    | 2 => (map_zero (delta M (pair B) 1)).trans
      (map_zero (relCup M B e 0 2 (add_comm 2 0))).symm
    | n + 3 => by
      have h := TopPair.singularCohomologyδ_singularCup K (pair B) (λ_ (ModuleCat.of K K)).inv
        (λ_ M).hom (add_comm 2 n) rfl rfl (add_comm 2 (n + 1)) e (x n)
      rw [neg_one_sq, one_smul] at h
      exact h

/-- Restriction to another pair commutes with the products. -/
theorem rel_relTotalCup {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z', Z))
    (hf : MapsTo f B' B) (x : ∀ n, R M (pair B) n) :
    degreeMap (fun n ↦ rel M (pairMap f hf) n) (relTotalCup M B e x) =
      relTotalCup M B' (cohomologyMap (TopCat.ofHom f) 2 e)
        (degreeMap (fun n ↦ rel M (pairMap f hf) n) x) :=
  funext fun n ↦ match n with
    | 0 => map_zero (rel M (pairMap f hf) 0)
    | 1 => map_zero (rel M (pairMap f hf) 1)
    | n + 2 => rel_relCup M f hf e n (n + 2) (add_comm 2 n) (x n)

/-- The connecting maps are natural. -/
theorem connecting_natural {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z', Z))
    (hf : MapsTo f B' B) (x : ∀ n, H M (pair B).snd n) :
    connecting M B' (degreeMap (pull M (TopPair.Hom.snd (pairMap f hf))) x) =
      degreeMap (fun n ↦ rel M (pairMap f hf) n) (connecting M B x) :=
  funext fun n ↦ match n with
    | 0 => (map_zero (rel M (pairMap f hf) 0)).symm
    | n + 1 => (PairLocalization.rel_delta (pairMap f hf) (x n)).symm

/-- The maps to the cohomology of the space are natural. -/
theorem forget_natural {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z', Z))
    (hf : MapsTo f B' B) (x : ∀ n, R M (pair B) n) :
    degreeMap (forget M (pair B')) (degreeMap (fun n ↦ rel M (pairMap f hf) n) x) =
      degreeMap (pull M (TopCat.ofHom f)) (degreeMap (forget M (pair B)) x) :=
  funext fun n ↦ by
    have he : TopPair.Hom.fst (pairMap f hf) = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _
    have h := PairLocalization.pull_forget (pairMap f hf) (x n)
    rw [he] at h
    exact h.symm

/-- The restrictions to the subspaces are natural. -/
theorem restrict_natural {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z', Z))
    (hf : MapsTo f B' B) (x : ∀ n, H M (TopCat.of Z) n) :
    degreeMap (pull M (pair B').map) (degreeMap (pull M (TopCat.ofHom f)) x) =
      degreeMap (pull M (TopPair.Hom.snd (pairMap f hf)))
        (degreeMap (pull M (pair B).map) x) :=
  funext fun n ↦ by
    have he : TopPair.Hom.fst (pairMap f hf) = TopCat.ofHom f := TopPair.ofSubsetMap_fst _ _
    have h := PairLocalization.pull_restrict (pairMap f hf) (x n)
    rw [he] at h
    exact h.symm

/-- **The five lemma** for isomorphisms after inverting a class of degree two. -/
theorem relLocalIso {Z' : Type} [TopologicalSpace Z'] {B' : Set Z'} (f : C(Z', Z))
    (hf : MapsTo f B' B)
    (h₁ : EndLocalIso (absTotalCup M (TopCat.of Z) e)
      (absTotalCup M (TopCat.of Z') (cohomologyMap (TopCat.ofHom f) 2 e))
      (degreeMap (pull M (TopCat.ofHom f))))
    (h₂ : EndLocalIso (absTotalCup M _ (subClass B e))
      (absTotalCup M _ (subClass B' (cohomologyMap (TopCat.ofHom f) 2 e)))
      (degreeMap (pull M (TopPair.Hom.snd (pairMap f hf)))))
    (h₃ : cohomologyMap (TopPair.Hom.snd (pairMap f hf)) 2 (subClass B e) =
      subClass B' (cohomologyMap (TopCat.ofHom f) 2 e)) :
    EndLocalIso (relTotalCup M B e)
      (relTotalCup M B' (cohomologyMap (TopCat.ofHom f) 2 e))
      (degreeMap fun n ↦ rel M (pairMap f hf) n) := by
  have ha (x : ∀ n, H M (pair B).snd n) := pull_absTotalCup M
    (TopPair.Hom.snd (pairMap f hf)) (subClass B e) x
  rw [h₃] at ha
  exact EndLocalIso.of_exact (exact_forget_restrict M B)
    (exact_restrict_delta M B) (exact_delta_forget M B)
    (exact_forget_restrict M B') (exact_restrict_delta M B') (exact_delta_forget M B')
    (forget_relTotalCup M B e) (pull_absTotalCup M _ e) (delta_absTotalCup M B e)
    (forget_relTotalCup M B' _) (pull_absTotalCup M _ _) (delta_absTotalCup M B' _)
    (rel_relTotalCup M B e f hf) (pull_absTotalCup M (TopCat.ofHom f) e) ha
    (forget_natural M B f hf) (restrict_natural M B f hf) (connecting_natural M B f hf) h₁ h₂

end Sequence

omit [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace G] in
/-- The part `F ∩ A` of an invariant subset `A` as an invariant subset of `F`. -/
def restrictPart (F A : SubMulAction G X) : SubMulAction G F where
  carrier := {x | x.1 ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The inclusion `F_G → X_G` carries the part over `F ∩ A` into the part over `A`. -/
theorem mapsTo_borelInclusion (F A : SubMulAction G X) :
    MapsTo (borelInclusion F) (borelPart (restrictPart F A)) (borelPart A) := by
  intro z hz
  induction z using Quotient.inductionOn with | _ z
  exact mk_mem_borelPart.2 (mk_mem_borelPart.1 hz : z.2 ∈ restrictPart F A)

/-- The restriction `H_G^n(X, A; M) → H_G^n(F, F ∩ A; M)`. -/
abbrev pairRestrict (F A : SubMulAction G X) (n : ℕ) :
    R M (pair (borelPart A)) n →ₗ[K] R M (pair (borelPart (restrictPart F A))) n :=
  rel M (pairMap (borelInclusion F) (mapsTo_borelInclusion F A)) n

omit [IsTopologicalGroup G] in
/-- The Borel constructions of `F ∩ A` as a subset of `A` and as a subset of `F`. -/
def borelSwap (F A : SubMulAction G X) :
    BorelQuotient G (restrictPart A F) ≃ₜ BorelQuotient G (restrictPart F A) where
  toFun := borelOf (⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩ :
    C(restrictPart A F, restrictPart F A)) fun _ _ ↦ rfl
  invFun := borelOf (⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩ :
    C(restrictPart F A, restrictPart A F)) fun _ _ ↦ rfl
  left_inv z := Quotient.inductionOn z fun _ ↦ rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- Pullback along a homeomorphism is bijective. -/
theorem bijective_pull_homeomorph {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    (h : Z ≃ₜ Z') (n : ℕ) :
    Function.Bijective (pull M (TopCat.ofHom (h : C(Z, Z'))) n) := by
  have := h.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of K K) K M n
  exact ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
    (k := K) (M := M) (TopCat.ofHom h.toHomotopyEquiv.toFun) n)

/-- An isomorphism after inverting a class can be transported along homeomorphisms. -/
theorem absLocalIso_of_homeomorph {Z₀ W₀ Z W : Type} [TopologicalSpace Z₀] [TopologicalSpace W₀]
    [TopologicalSpace Z] [TopologicalSpace W] (α : Z₀ ≃ₜ Z) (β : W₀ ≃ₜ W)
    (f : TopCat.of W ⟶ TopCat.of Z) (g : TopCat.of W₀ ⟶ TopCat.of Z₀)
    (h : TopCat.ofHom (β : C(W₀, W)) ≫ f = g ≫ TopCat.ofHom (α : C(Z₀, Z)))
    (e : CohomologyGroup K (TopCat.of Z) 2) (e₀ : CohomologyGroup K (TopCat.of Z₀) 2)
    (he : cohomologyMap (TopCat.ofHom (α : C(Z₀, Z))) 2 e = e₀)
    (hg : EndLocalIso (absTotalCup M (TopCat.of Z₀) e₀)
      (absTotalCup M (TopCat.of W₀) (cohomologyMap g 2 e₀)) (degreeMap (pull M g))) :
    EndLocalIso (absTotalCup M (TopCat.of Z) e)
      (absTotalCup M (TopCat.of W) (cohomologyMap f 2 e)) (degreeMap (pull M f)) := by
  have hβ : cohomologyMap (TopCat.ofHom (β : C(W₀, W))) 2 (cohomologyMap f 2 e) =
      cohomologyMap g 2 e₀ := by
    rw [classMap_classMap, h, ← classMap_classMap, he]
  refine endLocalIso_of_square (bijective_degreeMap (bijective_pull_homeomorph M α))
    (bijective_degreeMap (bijective_pull_homeomorph M β)) (S₀ := absTotalCup M _ e₀)
    (S₀' := absTotalCup M _ (cohomologyMap g 2 e₀)) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ funext fun n ↦ ?_) hg
  · rw [pull_absTotalCup, he]
  · rw [pull_absTotalCup, hβ]
  · change pull M _ n (pull M _ n (x n)) = pull M _ n (pull M _ n (x n))
    rw [RelativeDouble.pull_pull, RelativeDouble.pull_pull, h]

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The map of the subspaces of the pairs `(F_G, (F ∩ A)_G) → (X_G, A_G)`. -/
abbrev subInclusion (F A : SubMulAction G X) :
    TopCat.of (borelPart (restrictPart F A)) ⟶ TopCat.of (borelPart A) :=
  TopPair.Hom.snd (pairMap (borelInclusion F) (mapsTo_borelInclusion F A))

/-- The map of the subspaces corresponds to the inclusion `(F ∩ A)_G → A_G`. -/
theorem subInclusion_square (F A : SubMulAction G X) :
    TopCat.ofHom (((borelSwap F A).trans (borelPartHomeomorph (restrictPart F A)) :
        BorelQuotient G (restrictPart A F) ≃ₜ borelPart (restrictPart F A)) : C(_, _)) ≫
      subInclusion F A = TopCat.ofHom (borelInclusion (restrictPart A F)) ≫
        TopCat.ofHom (borelPartHomeomorph A : C(BorelQuotient G A, borelPart A)) := by
  refine TopCat.ext fun z ↦ Quotient.inductionOn z fun w ↦ Subtype.ext ?_
  exact TopPair.ofSubsetMap_snd_apply _ _ _

variable {M} {F A : SubMulAction G X} {e : CohomologyGroup K (TopCat.of (BorelQuotient G X)) 2}

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- The classes on the subspaces correspond. -/
theorem subInclusion_class : cohomologyMap (subInclusion F A) 2 (subClass (borelPart A) e) =
    subClass (borelPart (restrictPart F A))
      (cohomologyMap (TopCat.ofHom (borelInclusion F)) 2 e) := by
  let u := pairMap (borelInclusion F) (mapsTo_borelInclusion F A)
  have hu : TopPair.Hom.fst u = TopCat.ofHom (borelInclusion F) := TopPair.ofSubsetMap_fst _ _
  refine (classMap_classMap (TopPair.Hom.snd u) (pair (borelPart A)).map e).trans ?_
  refine Eq.trans ?_ (classMap_classMap (pair (borelPart (restrictPart F A))).map
    (TopCat.ofHom (borelInclusion F)) e).symm
  rw [← hu]
  exact congrArg (fun f ↦ cohomologyMap f 2 e) (TopPair.Hom.w u)

omit [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- If a power of a class vanishes on the Borel construction of `X ∖ F`, then also on the Borel
construction of `A ∖ F`. -/
theorem classPower_compl_restrictPart {r : ℕ}
    (hr : classPower _ (cohomologyMap (TopCat.ofHom (borelInclusion (subMulActionCompl F))) 2 e) r
      = 0) :
    classPower _ (cohomologyMap (TopCat.ofHom
      (borelInclusion (subMulActionCompl (restrictPart A F)))) 2
        (cohomologyMap (TopCat.ofHom (borelInclusion A)) 2 e)) r = 0 := by
  let c : C(BorelQuotient G (subMulActionCompl (restrictPart A F)),
      BorelQuotient G (subMulActionCompl F)) :=
    borelOf ⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩ fun _ _ ↦ rfl
  have hc : TopCat.ofHom (borelInclusion (subMulActionCompl (restrictPart A F))) ≫
      TopCat.ofHom (borelInclusion A) =
        TopCat.ofHom c ≫ TopCat.ofHom (borelInclusion (subMulActionCompl F)) :=
    TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  rw [classMap_classMap, hc, ← classMap_classMap, ← cohomologyMap_classPower, hr, map_zero]

/-- The classes on `A_G` as a subspace of `X_G` and as a Borel construction. -/
theorem borelPartHomeomorph_class :
    cohomologyMap (TopCat.ofHom (borelPartHomeomorph A : C(BorelQuotient G A, borelPart A))) 2
      (subClass (borelPart A) e) = cohomologyMap (TopCat.ofHom (borelInclusion A)) 2 e :=
  classMap_classMap (TopCat.ofHom (borelPartHomeomorph A : C(BorelQuotient G A, borelPart A)))
    (pair (borelPart A)).map e

/-- The localization theorem for the subspaces of the pairs. -/
theorem subspaceLocalIso (hF : IsClosed (F : Set X))
    (htaut' : IsBorelTautSubset M (restrictPart A F)) {r : ℕ}
    (hr : classPower _ (cohomologyMap (TopCat.ofHom (borelInclusion (subMulActionCompl F))) 2 e) r
      = 0) :
    EndLocalIso (absTotalCup M (TopCat.of (borelPart A)) (subClass (borelPart A) e))
      (absTotalCup M (TopCat.of (borelPart (restrictPart F A)))
        (cohomologyMap (subInclusion F A) 2 (subClass (borelPart A) e)))
      (degreeMap (pull M (subInclusion F A))) :=
  absLocalIso_of_homeomorph M (borelPartHomeomorph A)
    ((borelSwap F A).trans (borelPartHomeomorph (restrictPart F A))) (subInclusion F A)
    (TopCat.ofHom (borelInclusion (restrictPart A F))) (subInclusion_square F A)
    (subClass (borelPart A) e) (cohomologyMap (TopCat.ofHom (borelInclusion A)) 2 e)
    borelPartHomeomorph_class
    (absoluteLocalIso (r := r) (hF.preimage continuous_subtype_val) htaut'
      (classPower_compl_restrictPart hr))

/-- **The localization theorem for a pair** (T. tom Dieck, *Transformation Groups*, III.(3.8)) with
coefficients in a module `M`: let `F` be closed and taut in `X`, let `F ∩ A` be taut in `A`, and
let a power of `e` vanish on the Borel construction of `X ∖ F`. Then the restriction
`H_G^*(X, A; M) → H_G^*(F, F ∩ A; M)` is an isomorphism after inverting `e`. -/
theorem pairLocalIso (hF : IsClosed (F : Set X)) (htaut : IsBorelTautSubset M F)
    (htaut' : IsBorelTautSubset M (restrictPart A F)) {r : ℕ}
    (hr : classPower _ (cohomologyMap (TopCat.ofHom (borelInclusion (subMulActionCompl F))) 2 e) r
      = 0) :
    EndLocalIso (relTotalCup M (borelPart A) e)
      (relTotalCup M (borelPart (restrictPart F A))
        (cohomologyMap (TopCat.ofHom (borelInclusion F)) 2 e))
      (degreeMap fun n ↦ pairRestrict M F A n) := by
  have h₁ := absoluteLocalIso hF htaut hr
  have h₂ := subspaceLocalIso (A := A) hF htaut' hr
  rw [subInclusion_class] at h₂
  exact relLocalIso M (borelPart A) e (borelInclusion F) (mapsTo_borelInclusion F A) h₁ h₂
    subInclusion_class

end Pair

end TopComb.PeriodicExtensions
