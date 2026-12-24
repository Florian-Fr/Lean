module

public import TopComb.CechBorel.FixedPointModules.CentralCover
public import TopComb.CechBorel.FixedPointModules.PairLocalization
public import TopComb.BorelPairDimensions.FixedPairs

/-!
# Borel pairs of induced spaces

Let `κ : H → G` be an injective homomorphism of groups, `X` an `H`-space, `Y` a `G`-space and
`j : X → Y` an open embedding with `j(h x) = κ(h) j(x)`, such that `Y` is the union of the
translates `g j(X)` and `g j(X)` meets `j(X)` only for `g ∈ κ(H)`; so `Y` is the induced space
`G ×_H X`. For invariant subspaces `A` of `X` and `B` of `Y` with `A = j⁻¹(B)` the map of Borel
pairs `(EH ×_H X, EH ×_H A) → (EG ×_G Y, EG ×_G B)` induces an isomorphism in cohomology
(`TopComb.FixedPointModules.InducedSpace.bijective_rel`), and this isomorphism is compatible with
the products with classes of `BG` and their restrictions to `BH`
(`TopComb.FixedPointModules.InducedSpace.rel_baseCup`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology

namespace TopComb.FixedPointModules

/-- The product of a class of `BG` with a class of a Borel pair. -/
abbrev baseCup {K G X : Type} [Field K] [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (A : SubMulAction G X) {p q n : ℕ} (h : p + q = n)
    (b : CohomologyGroup K (TopCat.of (classifyingSpace G)) p)
    (x : PairCohomology.Group K (borelPair A) q) : PairCohomology.Group K (borelPair A) n :=
  PairCohomology.cup (P := borelPair A) h (cohomologyMap (TopCat.ofHom (borelBaseProj G X)) p b) x

/-- If a map of pairs induces a bijection of the total cohomology, it does so in each degree. -/
theorem bijective_rel_of_bijective_map {K : Type} [Field K] {P Q : TopPair.{0}} (f : Q ⟶ P)
    (h : Function.Bijective (PairCohomology.map (K := K) f)) (n : ℕ) :
    Function.Bijective (PairLocalization.rel (ModuleCat.of K K) f n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · refine DirectSum.of_injective (β := PairCohomology.Group K P) n ?_
    refine (h.1 ((PairCohomology.map_of f n x).trans ?_)).trans (map_zero _).symm
    exact (congrArg (PairCohomology.of n) hx).trans ((map_zero _).trans (map_zero _).symm)
  · obtain ⟨x, hx⟩ := h.2 (PairCohomology.of n y)
    refine ⟨x n, ?_⟩
    refine DirectSum.of_injective (β := PairCohomology.Group K Q) n ?_
    refine (PairCohomology.map_of f n (x n)).symm.trans ?_
    refine (CyclicPairs.pairCohomology_map_apply f x n).trans (congrArg (PairCohomology.of n) ?_)
    exact (congrArg (fun z : PairCohomology.Total K Q ↦ z n) hx).trans
      (DirectSum.of_eq_same (β := PairCohomology.Group K Q) n y)

/-- **An induced space**: an injective homomorphism `κ : H → G` and an open embedding `j` of an
`H`-space `X` in a `G`-space `Y` with `j(h x) = κ(h) j(x)`, such that the translates of `j(X)` cover
`Y` and `g j(X)` meets `j(X)` only for `g ∈ κ(H)`. -/
structure InducedSpace (H G X Y : Type) [Group H] [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction H X] [MulAction G Y] where
  /-- The homomorphism `κ` of groups. -/
  hom : H →* G
  injective : Function.Injective hom
  /-- The embedding `j` of spaces. -/
  map : C(X, Y)
  isOpenEmbedding : IsOpenEmbedding map
  map_smul : ∀ (h : H) (x : X), map (h • x) = hom h • map x
  exists_smul : ∀ y : Y, ∃ (g : G) (x : X), g • map x = y
  mem_range : ∀ (g : G) (x x' : X), g • map x = map x' → g ∈ hom.range

namespace InducedSpace

variable {H G X Y : Type} [Group H] [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction H X] [MulAction G Y] (I : InducedSpace H G X Y)

/-- The product `EG × X` with the diagonal action of `H`. -/
def Total (_I : InducedSpace H G X Y) : Type := universalGSpace G × X

instance : TopologicalSpace I.Total := inferInstanceAs (TopologicalSpace (universalGSpace G × X))

instance : MulAction H I.Total where
  smul h z := (I.hom h • z.1, h • z.2)
  one_smul z := Prod.ext ((congrArg (· • z.1) (map_one I.hom)).trans (one_smul G z.1))
    (one_smul H z.2)
  mul_smul h h' z := Prod.ext ((congrArg (· • z.1) (map_mul I.hom h h')).trans
    (mul_smul (I.hom h) (I.hom h') z.1)) (mul_smul h h' z.2)

/-- The map `EG × X → EG ×_G Y`, `(e, x) ↦ [e, j(x)]`. -/
def totalProj : C(I.Total, borelSpace G Y) where
  toFun z := borelMk G z.1 (I.map z.2)
  continuous_toFun := (continuous_quotient_mk' (X := universalGSpace G × Y)).comp
    (continuous_id.prodMap I.map.continuous)

variable [ContinuousConstSMul H X] [ContinuousConstSMul G Y]

instance : ContinuousConstSMul H I.Total :=
  ⟨fun h ↦ (continuous_const_smul (T := universalGSpace G) (I.hom h)).prodMap
    (continuous_const_smul h)⟩

/-- **The map** `EG × X → EG ×_G Y` **is a principal covering** with group `H`. -/
theorem isQuotientCoveringMap_totalProj : IsQuotientCoveringMap I.totalProj H := by
  have ho : IsOpenMap I.totalProj :=
    (isOpenQuotientMap_borelMk (G := G) (Y := Y)).isOpenMap.comp
      (IsOpenMap.id.prodMap I.isOpenEmbedding.isOpenMap)
  have hs : Function.Surjective I.totalProj := fun z ↦ by
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨g, x, rfl⟩ := I.exists_smul y
    refine ⟨(g⁻¹ • e, x), ?_⟩
    refine (borelMk_smul_diag g (g⁻¹ • e) (I.map x)).symm.trans ?_
    rw [smul_inv_smul]
  refine { ho.isQuotientMap I.totalProj.continuous hs,
    (inferInstance : ContinuousConstSMul H I.Total) with
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · rintro ⟨e, x⟩ ⟨e', x'⟩
    constructor
    · intro h
      obtain ⟨g, hg, hg'⟩ := borelMk_eq_borelMk_iff.1 h
      obtain ⟨h, rfl⟩ := I.mem_range g x' x hg'
      exact ⟨h, Prod.ext hg (I.isOpenEmbedding.injective ((I.map_smul h x').trans hg'))⟩
    · rintro ⟨h, hh⟩
      have h₁ : I.hom h • e' = e := congrArg Prod.fst hh
      have h₂ : h • x' = x := congrArg Prod.snd hh
      change borelMk G e (I.map x) = borelMk G e' (I.map x')
      rw [← h₁, ← h₂, I.map_smul]
      exact borelMk_smul_diag _ _ _
  · rintro ⟨e, x⟩
    obtain ⟨U, hU, hd⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).disjoint e
    refine ⟨U ×ˢ univ, prod_mem_nhds hU Filter.univ_mem, fun h hh ↦ I.injective ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hh
    exact (hd (I.hom h) ⟨I.hom h • z.1, ⟨z.1, hz.1, rfl⟩, hz'.1⟩).trans (map_one I.hom).symm

/-- The map of Borel constructions `EH ×_H X → EG ×_G Y`, `[e, x] ↦ [κ(e), j(x)]`. -/
def borel : C(borelSpace H X, borelSpace G Y) := borelChangeOfGroup I.hom I.map I.map_smul

omit [ContinuousConstSMul H X] [ContinuousConstSMul G Y] in
/-- The map of Borel constructions on the class of a point. -/
theorem borel_mk (e : universalGSpace H) (x : X) :
    I.borel (borelMk H e x) = borelMk G (I.hom.universalGSpaceMap e) (I.map x) := rfl

/-- **The cohomology of an induced space**: the map `EH ×_H X → EG ×_G Y` induces isomorphisms. -/
theorem bijective_borel (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom I.borel) n) := by
  let f : EquivariantMap H (universalGSpace H × X) I.Total :=
    { toContinuousMap := ContinuousMap.prodMap I.hom.universalGSpaceMap (ContinuousMap.id X)
      map_smul' := fun h z ↦ Prod.ext (I.hom.universalGSpaceMap_smul h z.1) rfl }
  exact PeriodicExtensions.bijective_cohomology_quotients (isQuotientCoveringMap_borelMk H X)
    I.isQuotientCoveringMap_totalProj f (ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (PeriodicExtensions.isWeakHomotopyEquivalence_snd (universalGSpace G) X)
      (PeriodicExtensions.isWeakHomotopyEquivalence_snd (universalGSpace H) X))
    I.borel (fun z ↦ I.borel_mk z.1 z.2) K n

/-! ### Pairs -/

variable (A : SubMulAction H X) (B : SubMulAction G Y) (hAB : ∀ x, I.map x ∈ B ↔ x ∈ A)

/-- The invariant subspace `B` is induced from the invariant subspace `A`. -/
def restrict : InducedSpace H G A B where
  hom := I.hom
  injective := I.injective
  map := ⟨fun x ↦ ⟨I.map x.1, (hAB x.1).2 x.2⟩, by fun_prop⟩
  isOpenEmbedding := by
    have h : (Subtype.val : B → Y) ∘ (fun x : A ↦ ⟨I.map x.1, (hAB x.1).2 x.2⟩) =
        I.map ∘ Subtype.val := rfl
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (h ▸ I.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have hr : range (fun x : A ↦ (⟨I.map x.1, (hAB x.1).2 x.2⟩ : B)) =
        Subtype.val ⁻¹' range I.map := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, rfl⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨x, (hAB x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩
    exact hr ▸ I.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  map_smul h x := Subtype.ext (I.map_smul h x.1)
  exists_smul y := by
    obtain ⟨g, x, hx⟩ := I.exists_smul y.1
    have hm : I.map x ∈ B := by
      have h := B.smul_mem g⁻¹ y.2
      rwa [← hx, inv_smul_smul] at h
    exact ⟨g, ⟨x, (hAB x).1 hm⟩, Subtype.ext hx⟩
  mem_range g x x' h := I.mem_range g x.1 x'.1 (congrArg Subtype.val h)

variable {A B}

/-- The map of Borel pairs `(EH ×_H X, EH ×_H A) → (EG ×_G Y, EG ×_G B)`. -/
def pairMap : borelPair A ⟶ borelPair B :=
  TopPair.ofHom (X := borelPair A) (Y := borelPair B) (TopCat.ofHom I.borel)
    (TopCat.ofHom (I.restrict A B hAB).borel) (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      refine (congrArg (borelMap (Volovikov.subMulActionIncl B))
        ((I.restrict A B hAB).borel_mk e x)).trans ?_
      refine (borelMap_mk (Volovikov.subMulActionIncl B) _ _).trans ?_
      exact ((congrArg I.borel (borelMap_mk (Volovikov.subMulActionIncl A) e x)).trans
        (I.borel_mk e x.1)).symm)

/-- **The relative cohomology of an induced pair**: the map of Borel pairs induces
isomorphisms. -/
theorem bijective_rel (K : Type) [Field K] (n : ℕ) : Function.Bijective
    (PairLocalization.rel (ModuleCat.of K K) (I.pairMap hAB) n) := by
  have h₁ (n : ℕ) : Function.Bijective
      (cohomologyMap (K := K) (TopPair.Hom.fst (I.pairMap hAB)) n) := I.bijective_borel K n
  have h₂ (n : ℕ) : Function.Bijective
      (cohomologyMap (K := K) (TopPair.Hom.snd (I.pairMap hAB)) n) :=
    (I.restrict A B hAB).bijective_borel K n
  exact bijective_rel_of_bijective_map _ (bijective_pairMap_of_bijective _ h₁ h₂) n

/-- **The isomorphism is compatible with the products** with classes of `BG` and their restrictions
to `BH`. -/
theorem rel_baseCup {K : Type} [Field K] {p q n : ℕ} (h : p + q = n)
    (b : CohomologyGroup K (TopCat.of (classifyingSpace G)) p)
    (x : PairCohomology.Group K (borelPair B) q) :
    PairLocalization.rel (ModuleCat.of K K) (I.pairMap hAB) n (baseCup B h b x) =
      baseCup A h (cohomologyMap (TopCat.ofHom I.hom.classifyingSpaceMap) p b)
        (PairLocalization.rel (ModuleCat.of K K) (I.pairMap hAB) q x) := by
  have h₁ : TopPair.Hom.fst (I.pairMap hAB) ≫ TopCat.ofHom (borelBaseProj G Y) =
      TopCat.ofHom (borelBaseProj H X) ≫ TopCat.ofHom I.hom.classifyingSpaceMap := by
    refine TopCat.ext fun z ↦ ?_
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    refine (borelBaseProj_mk (I.hom.universalGSpaceMap e) (I.map x)).trans ?_
    exact ((congrArg I.hom.classifyingSpaceMap (borelBaseProj_mk e x)).trans
      (I.hom.classifyingSpaceMap_proj e)).symm
  have h₂ : cohomologyMap (TopPair.Hom.fst (I.pairMap hAB)) p
      (cohomologyMap (TopCat.ofHom (borelBaseProj G Y)) p b) =
        cohomologyMap (TopCat.ofHom (borelBaseProj H X)) p
          (cohomologyMap (TopCat.ofHom I.hom.classifyingSpaceMap) p b) :=
    (cohomologyMap_comp (TopPair.Hom.fst (I.pairMap hAB)) (TopCat.ofHom (borelBaseProj G Y)) p
      b).symm.trans ((congrArg (fun f ↦ cohomologyMap f p b) h₁).trans
        (cohomologyMap_comp (TopCat.ofHom (borelBaseProj H X))
          (TopCat.ofHom I.hom.classifyingSpaceMap) p b))
  refine (TopPair.singularCup_naturality K (I.pairMap hAB) _ _ _ _ _ h _ x).symm.trans ?_
  exact congrArg (fun c ↦ PairCohomology.cup (P := borelPair A) h c
    (PairLocalization.rel (ModuleCat.of K K) (I.pairMap hAB) q x)) h₂

end InducedSpace

end TopComb.FixedPointModules
