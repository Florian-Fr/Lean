module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Line
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Isomorphism
public import TauCeti.Topology.VectorBundle.Thom.Bijective
import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.Algebra.Ring.NegOnePow

@[expose] public section

/-!
# The Thom isomorphism for real line bundles

TauCeti proves the Thom isomorphism in cohomology for real vector bundles of rank `r ≥ 2`
(`TauCeti.IsThomClass.bijective_thomMap`); its product case passes through the connected sphere
`S^{r−1}`. This file treats rank one, with the same argument, starting from TauCeti's computation
of the cohomology of the Thom pair `(B × F, B × (F ∖ {0}))` of a product line bundle
(`TauCeti.prodThomPairSingularCohomologyLineEquiv`, `c ↦ δ (σ ⌣ π^* c)`, where `σ` is the class of
the positive side of the zero section).

* `ThomLine.pullbackCup_prodThomPair_singularCohomologyδ`: for a product line bundle, the Thom map
  `a ↦ π^* a ⌣ δ σ` is `(-1)ᵖ` times that equivalence (`δ` is linear over the cohomology of
  `B × F` up to sign, and the cup product is graded commutative).
* `ThomLine.bijective_pullbackCup_prodThomPair`: **the Thom isomorphism for a product line
  bundle**: for a class `u ∈ H¹(B × F, B × (F ∖ {0}); K)` restricting on every fibre pair to a
  generator, `a ↦ π^* a ⌣ u` is bijective in every degree. A general `u` is `π^* c ⌣ δ σ` with `c`
  a unit of `H⁰(B; K)`.
* `ThomLine.bijective_pullbackCupRestrict_of_subset_baseSet`: the Thom isomorphism over a subset of
  the base set of a linear trivialization of a real vector bundle of rank one.
* `ThomLine.bijective_thomMap_of_biUnion_eq_univ`, `ThomLine.bijective_thomMap`: **the Thom
  isomorphism for real line bundles** over a base covered by finitely many trivializing open sets,
  and over a compact base: for a Thom class `u ∈ H¹(E, E₀; K)`, `a ↦ π^* a ⌣ u` is bijective from
  `Hᵖ(B; M)` onto `Hᵖ⁺¹(E, E₀; M)`. With `K = ZMod 2` every real line bundle has a unique Thom class
  (`TauCeti.existsUnique_isThomClass_of_subsingleton_units`).

The induction over the trivializing sets is TauCeti's Mayer–Vietoris step
`TopCat.bijective_pullbackCupRestrict_union`; the relative cohomology of the Thom pair vanishes in
degree `0` (`TauCeti.isZero_singularCohomology_prodThomPair`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10, Theorem 10.4 and its proof.
* A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.10 and its proof.
-/

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set Module TauCeti

universe w

namespace TopComb.ThomLine

/-! ### The product case -/

section Product

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
  {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Thom map of `δ σ` for a product line bundle.** For a continuous linear equivalence
`e : F ≃L[ℝ] ℝ¹` and the class `σ` of the positive side of `B × (F ∖ {0})`
(`TauCeti.prodThomPairPuncturedLineClass`), the Thom map `a ↦ π^* a ⌣ δ σ` sends `a ∈ Hᵖ(B; M)` to
`(-1)ᵖ δ (σ ⌣ π^* a)`, the image of `a` under `TauCeti.prodThomPairSingularCohomologyLineEquiv` up
to that sign. -/
theorem pullbackCup_prodThomPair_singularCohomologyδ (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
    {p m : ℕ} (h : p + 1 = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (prodThomPair B F).pullbackCup M (prodThomPairProj B F) 1 p m h
        (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
          0 1) (prodThomPairPuncturedLineClass K B e)) a =
      ((-1 : ℤ) ^ p) • prodThomPairSingularCohomologyLineEquiv M B e p m h a := by
  -- The connecting morphism moves the cup product with `π^*a` past `δ`, up to `(-1)ᵖ`.
  have hδ := TopPair.singularCohomologyδ_singularCup K (prodThomPair B F)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (p := p) (q := 0) (n := p)
    (q' := 1) (m := m) (by lia) rfl (by lia) h
    (TopCat.singularCohomologyMap (prodThomPairProj B F) p a) (prodThomPairPuncturedLineClass K B e)
  -- Graded commutativity exchanges `π^*a` and `σ`, with the sign `(-1)^(p 0) = 1`.
  have hcomm := TopCat.singularCup_gradedComm (prodThomPair B F).snd K
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (μ := (ρ_ M).hom) (μ' := (λ_ M).hom) (braiding_leftUnitor M) (p := p) (q := 0)
    (n := p) (by lia)
    (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) p a)
    (prodThomPairPuncturedLineClass K B e)
  rw [← map_comp_prodThomPairProj, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    at hcomm
  rw [prodThomPairSingularCohomologyLineEquiv_apply, ← map_comp_prodThomPairProj,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hcomm, map_zsmul, hδ,
    smul_smul, TopPair.pullbackCup_apply]
  rw [smul_smul, mul_assoc, ← pow_add, show p * 0 + p = p by ring, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

/-- The Thom map of `δ σ` is bijective in every degree. -/
theorem bijective_pullbackCup_prodThomPair_singularCohomologyδ
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) {p m : ℕ} (h : p + 1 = m) :
    Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) 1 p m h
      (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
        0 1) (prodThomPairPuncturedLineClass K B e))) := by
  have hcomp : ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) 1 p m h
      (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
        0 1) (prodThomPairPuncturedLineClass K B e))) =
      (((-1 : ℤ) ^ p) • ·) ∘ prodThomPairSingularCohomologyLineEquiv M B e p m h :=
    funext (pullbackCup_prodThomPair_singularCohomologyδ M e h)
  rw [hcomp]
  exact Function.Involutive.bijective (neg_one_pow_smul_neg_one_pow_smul _) |>.comp
    (LinearEquiv.bijective _)

omit [NormedSpace ℝ F] in
/-- On the fibre over `b`, the class `π^*c ⌣ v` restricts to the value of `c` at `b` times the
restriction of `v`. -/
theorem singularCohomologyMap_prodThomPairFiberMap_pullbackCup {r : ℕ} (b : B)
    (v : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (c : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) :
    TopPair.singularCohomologyMap (prodThomPairFiberMap F b) r
        ((prodThomPair B F).pullbackCup (ModuleCat.of K K) (prodThomPairProj B F) r 0 r
          (zero_add r) v c) =
      singularCohomologyZeroEval b c •
        TopPair.singularCohomologyMap (prodThomPairFiberMap F b) r v := by
  have hg : TopPair.Hom.fst (prodThomPairFiberMap F b) ≫ prodThomPairProj B F =
      TopCat.const (X := (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).fst)
        (Y := TopCat.of B) b ≫ 𝟙 _ :=
    TopCat.ext fun x ↦
      (congrArg (prodThomPairProj B F) (prodThomPairFiberMap_fst_apply F b x)).trans
        (prodThomPairProj_apply F (b, x))
  rw [← TopPair.pullbackCup_naturality (prodThomPairFiberMap F b) _ (prodThomPairProj B F) (𝟙 _)
      hg, TopCat.singularCohomologyMap_id,
    ConcreteCategory.id_apply, TopPair.pullbackCup_apply,
    singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, map_smul,
    LinearMap.smul_apply, TopCat.singularCohomologyZeroOne_def,
    TopPair.singularCup_constSingularCocycle_left K _ (η := 𝟙 _) (by monoidal) (by monoidal)]

/-- In rank one the product bundle has a class whose Thom map is bijective in every degree and for
every module of coefficients: the class `δ σ`. -/
private theorem exists_forall_bijective_pullbackCup_prodThomPair (hF : finrank ℝ F = 1) :
    ∃ v : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
        (finrank ℝ F),
      ∀ (M : ModuleCat.{w} K) (p m : ℕ) (h : p + finrank ℝ F = m),
        Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h v) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by lia)
  obtain ⟨e⟩ : Nonempty (F ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hF])⟩
  generalize finrank ℝ F = r at hF ⊢
  subst hF
  exact ⟨_, fun M p m h ↦ bijective_pullbackCup_prodThomPair_singularCohomologyδ M e h⟩

/-- **The Thom isomorphism for a product line bundle.** Let `F` be a real normed space of
dimension `1`, and let `u ∈ H¹(B × F, B × (F ∖ {0}); K)` restrict on the fibre pair `(F, F ∖ {0})`
over every point of `B` to a generator of `H¹(F, F ∖ {0}; K) ≅ K`. Then for every `K`-module `M`
and every degree `p`, `Hᵖ(B; M) ⟶ Hᵖ⁺¹(B × F, B × (F ∖ {0}); M)`, `a ↦ π^*a ⌣ u`, is bijective. -/
theorem bijective_pullbackCup_prodThomPair (hF : finrank ℝ F = 1)
    (u : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F))
    (hu : ∀ b, Submodule.span K
      {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F) u} = ⊤)
    {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h u) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by lia)
  obtain ⟨v, hv⟩ := exists_forall_bijective_pullbackCup_prodThomPair (B := B) (K := K) hF
  -- `u = π^*c ⌣ v` for a degree-zero class `c`, since the Thom map of `v` is onto in degree `0`.
  obtain ⟨c, rfl⟩ := (hv (ModuleCat.of K K) 0 _ (zero_add _)).2 u
  -- The values of `c` are units: on the fibre over `b`, `u` is `c(b)` times the restriction of
  -- `v`, and generates the local cohomology `H¹(F, F ∖ {0}; K) ≅ K`.
  have hc (b : B) : IsUnit (singularCohomologyZeroEval b c) := by
    have hb := congrArg (Submodule.map (singularCohomologyComplSingletonFinrankEquivSelf
      (ModuleCat.of K K) (OpenPartialHomeomorph.refl F) (Set.mem_univ 0)).toLinearMap) (hu b)
    rw [Submodule.map_span, Set.image_singleton,
      singularCohomologyMap_prodThomPairFiberMap_pullbackCup, LinearEquiv.coe_toLinearMap,
      map_smul, Submodule.map_top, LinearEquiv.range] at hb
    exact isUnit_of_mul_isUnit_left (Ideal.span_singleton_eq_top.1 hb)
  obtain ⟨c', hcc', hc'c⟩ := exists_singularCup_eq_one c hc
  -- So the Thom map of `u` is that of `v` after the bijective cup product with `c`.
  have hcomp : ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h
      ((prodThomPair B F).pullbackCup (ModuleCat.of K K) (prodThomPairProj B F) _ 0 _
        (zero_add _) v c)) =
      ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h v) ∘ fun a ↦
        (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p 0 p rfl a c :=
    funext (TopPair.pullbackCup_pullbackCup _ _ (add_zero p) (zero_add _) h h v c)
  rw [hcomp]
  exact (hv M p m h).comp (bijective_singularCup_left_of_singularCup_eq_one hcc' hc'c M p)

end Product

/-! ### Line bundles -/

section Bundle

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- Over a subset `W` of the base set of a linear trivialization `e`, a Thom class restricted to
`(E|_W, E₀|_W)` and read on `W × F` through `e` restricts on every fibre to a generator. -/
private theorem span_singularCohomologyMap_prodThomPairFiberMap_thomPairOverIso_inv
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F)}
    (hu : IsThomClass F E u) (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B}
    (hW : W ⊆ e.baseSet) (b : W) :
    Submodule.span K {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F) <|
      TopPair.singularCohomologyMap (e.thomPairOverIso ℝ hW).inv (finrank ℝ F) <|
        TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
          (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) W) (finrank ℝ F) u} =
      ⊤ := by
  set ψ := (e.continuousLinearEquivAt ℝ b.1 (hW b.2)).complZeroPairIso
  have hψ : Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) ψ.inv (finrank ℝ F)).hom := fun y ↦
    ⟨TopPair.singularCohomologyMap ψ.hom _ y, by
      rw [← TopPair.singularCohomologyMap_comp_apply, ψ.inv_hom_id,
        TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]⟩
  have hb := congrArg (Submodule.map (TopPair.singularCohomologyMap ψ.inv _).hom)
    ((isThomClass_iff.1 hu).2 b.1)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 hψ] at hb
  rw [← TopPair.singularCohomologyMap_comp_apply,
    e.prodThomPairFiberMap_comp_thomPairOverIso_inv ℝ hW, TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply (fiberThomPairOverMap F E b.2),
    fiberThomPairOverMap_comp_restrictPreimagePairMap]
  exact hb

/-- **The Thom isomorphism over a trivializing set, rank one.** For a real vector bundle of rank
one, a Thom class `u` and `W` contained in the base set of a linear trivialization, the Thom map of
the restriction of `u` to `(E|_W, E₀|_W)` is bijective in every degree. -/
theorem bijective_pullbackCupRestrict_of_subset_baseSet (hF : finrank ℝ F = 1)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F)}
    (hu : IsThomClass F E u) (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet) {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective (TopCat.pullbackCupRestrict (thomPairProj F E) (zeroSectionCompl F E) M W
      _ p m h u) := by
  set φ := e.thomPairOverIso ℝ hW
  set g : (thomPairOver F E W).fst ⟶ TopCat.of W := TopCat.ofHom
    ((⟨π F E, FiberBundle.continuous_proj F E⟩ : C(TotalSpace F E, B)).restrictPreimage W)
  have hg : TopPair.Hom.fst φ.hom ≫ prodThomPairProj W F = g ≫ 𝟙 _ :=
    TopCat.ext fun v ↦ (prodThomPairProj_apply F _).trans
      (congrArg Prod.fst (e.thomPairOverIso_hom_fst_apply ℝ hW v))
  set uW := TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
    (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) W) _ u
  have hφ : TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ uW) =
      uW := by
    rw [← TopPair.singularCohomologyMap_comp_apply, φ.hom_inv_id,
      TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]
  have key := (TopPair.bijective_pullbackCup_iff_of_isIso φ.hom (𝟙 _) hg h
    (TopPair.singularCohomologyMap φ.inv _ uW)).2
    (bijective_pullbackCup_prodThomPair M hF _
      (span_singularCohomologyMap_prodThomPairFiberMap_thomPairOverIso_inv hu e hW) h)
  rw [hφ] at key
  suffices ∀ π' : TopCat.of (TotalSpace F E) ⟶ TopCat.of B, π' = thomPairProj F E →
      Function.Bijective (TopCat.pullbackCupRestrict π' (zeroSectionCompl F E) M W _ p m h u) from
    this _ rfl
  intro π' hπ'
  rw [TopCat.pullbackCupRestrict_apply]
  rw [thomPairProj_def] at hπ'
  subst hπ'
  exact key

variable (F E) in
/-- The bundle projection as a morphism of `TopCat`. -/
private abbrev proj : TopCat.of (TotalSpace F E) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] in
/-- Over the empty set the Thom map is bijective, between zero modules. -/
private theorem bijective_pullbackCupRestrict_empty {n p m : ℕ} (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    Function.Bijective (TopCat.pullbackCupRestrict (proj F E) (zeroSectionCompl F E) M ∅
      n p m h u) := by
  have h₁ := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_isEmpty (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.of (∅ : Set B)) p)
  have h₂ := ModuleCat.subsingleton_of_isZero
    (TopPair.isZero_singularCohomology_of_isZero_singularHomology (k := K) (thomPairOver F E ∅)
      (ModuleCat.of K K) M m fun j _ ↦ isZero_singularHomology_thomPairOver_empty _ j)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- The Thom isomorphism in rank one over a finite union of trivializing open sets, by induction on
the number of sets with the Mayer–Vietoris step `TopCat.bijective_pullbackCupRestrict_union`. -/
private theorem bijective_pullbackCupRestrict_biUnion (hF : finrank ℝ F = 1)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) {ι : Type*} (s : Finset ι) {W : ι → Set B}
    (hWo : ∀ i ∈ s, IsOpen (W i))
    (hWe : ∀ i ∈ s, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (p : ℕ) :
    Function.Bijective (TopCat.pullbackCupRestrict (proj F E) (zeroSectionCompl F E) M
      (⋃ i ∈ s, W i) (finrank ℝ F) p (p + finrank ℝ F) rfl u) := by
  classical
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by lia)
  induction s using Finset.induction_on generalizing W p with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), W i) = ∅ by simp]
    exact bijective_pullbackCupRestrict_empty M rfl u
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨e, _, he⟩ := hWe a (Finset.mem_insert_self a s)
    have hUV : W a ∩ ⋃ i ∈ s, W i ⊆ e.baseSet := inter_subset_left.trans he
    refine TopCat.bijective_pullbackCupRestrict_union _ _ M (hWo a (Finset.mem_insert_self a s))
      (isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hWo i (Finset.mem_insert_of_mem hi)) u
      (fun q _ ↦ by
        have := bijective_pullbackCupRestrict_of_subset_baseSet M hF hu e he (p := q) rfl
        rwa [thomPairProj_def] at this)
      (fun q _ ↦ ih (fun i hi ↦ hWo i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hWe i (Finset.mem_insert_of_mem hi)) q)
      (fun q _ ↦ by
        have := bijective_pullbackCupRestrict_of_subset_baseSet M hF hu e hUV (p := q) rfl
        rwa [thomPairProj_def] at this)
      (fun j hj ↦ ?_) rfl
    -- The pair over `W a ∩ ⋃ i ∈ s, W i` is `thomPairOver`, whose cohomology vanishes in
    -- degree `0`, below the rank.
    exact (isZero_singularCohomology_prodThomPair (ModuleCat.of K K) M _ F (by omega)).of_iso
      ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K M j).mapIso
        (e.thomPairOverIso ℝ hUV).op).symm

/-- **The Thom isomorphism for real line bundles** over a base covered by finitely many open sets,
each in the base set of a linear trivialization: for a Thom class `u ∈ H¹(E, E₀; K)`, the Thom map
`a ↦ π^* a ⌣ u` is bijective from `Hᵖ(B; M)` onto `Hᵖ⁺¹(E, E₀; M)`, for every degree `p` and every
`K`-module `M`. -/
theorem bijective_thomMap_of_biUnion_eq_univ (hF : finrank ℝ F = 1)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) {ι : Type*} (s : Finset ι) {W : ι → Set B}
    (hWo : ∀ i ∈ s, IsOpen (W i))
    (hWe : ∀ i ∈ s, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (hW : ⋃ i ∈ s, W i = univ) {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective (thomMap F E M (finrank ℝ F) p m h u) := by
  have key := bijective_pullbackCupRestrict_biUnion M hF hu s hWo hWe p
  rw [hW] at key
  subst h
  rw [thomMap_def, thomPairProj_def]
  exact (TopCat.bijective_pullbackCupRestrict_univ_iff (proj F E) _ M rfl u).1 key

/-- **The Thom isomorphism for real line bundles over a compact base.** For a real vector bundle
`E → B` of rank one over a compact base and a Thom class `u ∈ H¹(E, E₀; K)`, the Thom map
`a ↦ π^* a ⌣ u` is bijective from `Hᵖ(B; M)` onto `Hᵖ⁺¹(E, E₀; M)`, for every degree `p` and
every `K`-module `M`. -/
theorem bijective_thomMap [CompactSpace B] [VectorBundle ℝ F E] (hF : finrank ℝ F = 1)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective (thomMap F E M (finrank ℝ F) p m h u) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B ↦ (trivializationAt F E b).baseSet) (fun b ↦ (trivializationAt F E b).open_baseSet)
    fun b _ ↦ mem_iUnion.2 ⟨b, FiberBundle.mem_baseSet_trivializationAt' b⟩
  exact bijective_thomMap_of_biUnion_eq_univ M hF hu t
    (fun b _ ↦ (trivializationAt F E b).open_baseSet)
    (fun b _ ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩) (univ_subset_iff.1 ht) h

end Bundle

end TopComb.ThomLine
