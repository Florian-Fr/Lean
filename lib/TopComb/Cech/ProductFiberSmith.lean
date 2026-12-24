module

public import TopComb.Cech.ProductFiberPairs
public import TopComb.Cech.ProductFiberOrbits
public import TopComb.Cech.Floyd
public import TopComb.Cech.SmithOrbit
public import Mathlib.Algebra.FiveLemma

@[expose] public section

/-!
# Products with a free `ℤ_p`-space

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.8 (p. 168). Let `G` be
cyclic of prime order `p`, `E` a connected compact free `G`-space with `Ȟⁱ(E) = 0` for
`0 < i < N`, and `X` a compact Hausdorff `G`-space. The equivariant projection
`(X × E, X^G × E) → (X, X^G)` induces the map `(X ×_G E, X^G × B) → (X*, X^G)` of orbit spaces,
`B = E/G` (here `X^G × B` is the image of `X^G × E` in `X ×_G E`), and

* `Ȟⁱ(X*, X^G) → Ȟⁱ(X ×_G E, X^G × B)` is an isomorphism for `i < N` and a monomorphism for
  `i = N`, with coefficients `ℤ_p` (`Cech.orbitMap_fst_fixedPoints_cohomology`) or `ℤ`
  (`Cech.orbitMap_fst_fixedPoints_intCohomology`);
* if `Ȟⁱ(X; ℤ_p) = 0` for `i > n`, the restriction `Ȟⁱ(X ×_G E; ℤ_p) → Ȟⁱ(X^G × B; ℤ_p)` is an
  isomorphism for `n < i < N - 1` and an epimorphism for `i = n` when `n < N - 1`
  (`Cech.bijective_cohomologyRestriction_fixedPoints_prod`).

**Proof.** The projection `X × E → X` induces isomorphisms for `i < N` and monomorphisms in all
degrees, also for the closed subspace `X^G` (`Cech.isIso_cohomologyMap_fst`); the five lemma for
the sequences of the pairs `(X, X^G)` and `(X × E, X^G × E)` gives the same for the pairs
(`Cech.bijective_cohomologyMap_fst_pair`). For `P = 1` the map of fixed sets is this map of pairs,
and for `P = G` both fixed pairs have vanishing cohomology, since `E^G = ∅`; Exercise III.7
(`Cech.orbitMap_cohomology_pair_of_pSubgroups`) gives the first claim. For the second,
`Ȟⁱ(X*, X^G; ℤ_p) ≅ Ȟⁱ_σ(X; ℤ_p) = 0` for `i > n` (the isomorphism (7.6) and the downward
induction of Theorem III.7.9), so `Ȟⁱ(X ×_G E, X^G × B; ℤ_p) = 0` for `n < i < N`, and the exact
sequence of the closed pair `(X ×_G E, X^G × B)` concludes.
-/

noncomputable section

open Set CategoryTheory MulAction Topology TauCeti
open scoped Pointwise

universe u v w

namespace TopComb.Cech

section RelativeProduct

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  [Nonempty Y] [PreconnectedSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X] [CompactSpace Y]
  [T2Space Y] [Nonempty Y] [PreconnectedSpace Y] in
/-- The projection `X × Y → X` as a map of pairs `(X × Y, S × Y) → (X, S)`. -/
theorem prod_univ_subset_preimage_fst (S : Set X) :
    S ×ˢ (univ : Set Y) ⊆ Prod.fst ⁻¹' S :=
  fun _ hz => hz.1

/-- **The projection on the groups `Ȟʲ_X(S)` of a closed subspace**: for a closed set `S ⊆ X`,
`pr₁^* : Ȟʲ_X(S; M) → Ȟʲ_{X × Y}(S × Y; M)` is bijective for `j < n` if `Y` is connected and
`Ȟⁱ(Y; M) = 0` for `0 < i < n`. -/
theorem bijective_cohomologyInMap_fst {S : Set X} (hS : IsClosed S) {n : ℕ}
    (hY : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) {j : ℕ}
    (hj : j < n) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M j
      (continuous_fst (X := X) (Y := Y)) (punit_equivariant _) (empty_subset (S ×ˢ univ))
      (empty_subset S) (prod_univ_subset_preimage_fst S) (empty_subset _)).hom := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  have hg := hS.isClosedEmbedding_subtypeVal
  have hg' : IsClosedEmbedding (Prod.map (Subtype.val : S → X) (id : Y → Y)) :=
    hg.prodMap IsClosedEmbedding.id
  have hrange : range (Prod.map (Subtype.val : S → X) (id : Y → Y)) = S ×ˢ univ := by
    rw [range_prodMap, Subtype.range_coe, range_id]
  have hφ₁ := bijective_cohomologyInMap_of_isClosedEmbedding M j hg Subtype.range_coe
    (empty_subset S) (B' := ∅) preimage_empty
  have hφ₂ := bijective_cohomologyInMap_of_isClosedEmbedding M j hg' hrange
    (empty_subset (S ×ˢ univ)) (B' := ∅) preimage_empty
  -- the projection `S × Y → S`
  have hb : Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M j
      (continuous_fst (X := S) (Y := Y)) (punit_equivariant _) (subset_univ ∅) (subset_univ ∅)
      (fun _ _ => trivial) (empty_subset _)).hom := by
    have h₁ := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := j)
      (continuous_fst (X := S) (Y := Y)) (punit_equivariant _) (hBA := subset_univ ∅)
      (hBA' := subset_univ ∅) (fun _ _ => trivial) (empty_subset _)
    have hu := (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cohomologyMap_fst (X := S) M hY hj)
    have hc := (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cohomologyToIn_univ PUnit.{1} .rel M j (∅ : Set (S × Y)))
    have ha := (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cohomologyToIn_univ PUnit.{1} .rel M j (∅ : Set S))
    have h := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) h₁
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h
    have hiff := injective_surjective_iff_of_comp Function.bijective_id ha hc
      (h.trans (Function.id_comp _).symm)
    exact ⟨hiff.1.1 hu.1, hiff.2.1 hu.2⟩
  -- the square of the inclusions of `S` and `S × Y`
  have e₁ := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := j)
    (f := Prod.map (Subtype.val : S → X) (id : Y → Y)) (g := (Prod.fst : X × Y → X))
    hg'.continuous (punit_equivariant _) continuous_fst (punit_equivariant _)
    (continuous_subtype_val.comp continuous_fst) (punit_equivariant _)
    (hBA := subset_univ ∅) (hBA' := empty_subset (S ×ˢ univ)) (empty_subset S)
    (fun z _ => ⟨z.1.2, trivial⟩) (empty_subset _) (prod_univ_subset_preimage_fst S)
    (empty_subset _) (fun z _ => z.1.2) (empty_subset _)
  have e₂ := cohomologyInMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := j)
    (f := (Prod.fst : S × Y → S)) (g := (Subtype.val : S → X))
    continuous_fst (punit_equivariant _) continuous_subtype_val (punit_equivariant _)
    (continuous_subtype_val.comp continuous_fst) (punit_equivariant _)
    (hBA := subset_univ ∅) (hBA' := subset_univ ∅) (empty_subset S)
    (fun _ _ => trivial) (empty_subset _) (fun z _ => z.2) (empty_subset _)
    (fun z _ => z.1.2) (empty_subset _)
  have h := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) (e₁.symm.trans e₂)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h
  have hiff := injective_surjective_iff_of_comp Function.bijective_id hφ₁ hφ₂
    (h.trans (by rw [Function.id_comp]))
  exact ⟨hiff.1.2 hb.1, hiff.2.2 hb.2⟩

/-- **The projection of pairs `(X × Y, S × Y) → (X, S)`**: for a closed set `S ⊆ X`, if `Y` is
connected and `Ȟⁱ(Y; M) = 0` for `0 < i < n`, then `pr₁^* : Ȟⁱ(X, S; M) → Ȟⁱ(X × Y, S × Y; M)` is
bijective for `i < n` and injective for `i = n`. -/
theorem bijective_cohomologyMap_fst_pair {S : Set X} (hS : IsClosed S) {n : ℕ}
    (hY : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ M i)) :
    (∀ i < n, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i
      (continuous_fst (X := X) (Y := Y)) (fun _ _ => rfl)
      (prod_univ_subset_preimage_fst S)).hom) ∧
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M n
      (continuous_fst (X := X) (Y := Y)) (fun _ _ => rfl)
      (prod_univ_subset_preimage_fst S)).hom := by
  have habs : ∀ i < n, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i
      (continuous_fst (X := X) (Y := Y)) (fun _ _ => rfl)
      (empty_subset (Prod.fst ⁻¹' (∅ : Set X)))).hom := fun i hi =>
    (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyMap_fst M hY hi)
  have hinj : ∀ i, Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M i
      (continuous_fst (X := X) (Y := Y)) (fun _ _ => rfl)
      (empty_subset (Prod.fst ⁻¹' (∅ : Set X)))).hom := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact fun i => injective_cohomologyMap_of_leftInverse.{u, v} M (f := fun x => (x, y₀))
      (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl) i
  have hin := fun i (hi : i < n) => bijective_cohomologyInMap_fst M hS hY hi
  have c₁ := fun i => congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn (k := .rel)
    (M := M) (n := i) (continuous_fst (X := X) (Y := Y)) (punit_equivariant _)
    (hBA := empty_subset (S ×ˢ (univ : Set Y))) (hBA' := empty_subset S)
    (prod_univ_subset_preimage_fst S) (empty_subset _))
  have c₂ := fun i => congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (k := .rel) (M := M) (n := i)
    (continuous_fst (X := X) (Y := Y)) (punit_equivariant _)
    (hBA := empty_subset (S ×ˢ (univ : Set Y))) (hBA' := empty_subset S)
    (prod_univ_subset_preimage_fst S) (empty_subset _))
  have c₃ := fun i => congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyMapOfSubset (k := .rel) (M := M) (n := i)
    (continuous_fst (X := X) (Y := Y)) (punit_equivariant _)
    (hBA := empty_subset (S ×ˢ (univ : Set Y))) (hBA' := empty_subset S)
    (prod_univ_subset_preimage_fst S) (empty_subset _))
  simp only [ModuleCat.hom_comp] at c₁ c₂ c₃
  have ex₁ := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel (empty_subset S) M i
  have ex₂ := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M i
  have ex₃ := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (empty_subset S) M i
  have ey₁ := fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel
    (empty_subset (S ×ˢ (univ : Set Y))) M i
  have ey₂ := fun i => exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel
    (empty_subset (S ×ˢ (univ : Set Y))) M i
  have ey₃ := fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
    (empty_subset (S ×ˢ (univ : Set Y))) M i
  have inj₀ := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel (empty_subset S) M
  have inj₀' := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel
    (empty_subset (S ×ˢ (univ : Set Y))) M
  have hbij : ∀ i < n, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i
      (continuous_fst (X := X) (Y := Y)) (fun _ _ => rfl)
      (prod_univ_subset_preimage_fst S)).hom := by
    intro i hi
    cases i with
    | zero =>
      exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _ (c₃ 0)
        (c₁ 0) (ex₃ 0) (ey₃ 0) (habs 0 hi) (hin 0 hi).1 inj₀ inj₀'
    | succ i =>
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        _ _ _ _ _ _ _ _ _ _ _ _ _ (c₁ i) (c₂ i) (c₃ (i + 1)) (c₁ (i + 1)) (ex₁ i) (ex₂ i)
        (ex₃ (i + 1)) (ey₁ i) (ey₂ i) (ey₃ (i + 1)) (habs i (by omega)).2 (hin i (by omega))
        (habs (i + 1) hi) (hin (i + 1) hi).1
  refine ⟨hbij, ?_⟩
  cases n with
  | zero =>
    intro a b hab
    refine inj₀ (hinj 0 ?_)
    have h := congrArg (fun φ => φ a) (c₃ 0)
    have h' := congrArg (fun φ => φ b) (c₃ 0)
    simp only [LinearMap.comp_apply] at h h'
    rw [← h, ← h', hab]
  | succ m =>
    exact LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _
      (c₁ m) (c₂ m) (c₃ (m + 1)) (ex₁ m) (ex₂ m) (ey₁ m) (habs m (by omega)).2
      (hin m (by omega)).1 (hinj (m + 1))

end RelativeProduct

section FixedBot

variable {G : Type w} [Group G] {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
  [MulAction G Z] [MulAction G W] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **Maps of pairs and the fixed sets of the trivial subgroup**: `(f^{1})^*` on
`Ȟⁱ(W^{1}, B^{1}) → Ȟⁱ(Z^{1}, A^{1})` is injective (surjective) if and only if
`f^* : Ȟⁱ(W, B) → Ȟⁱ(Z, A)` is. -/
theorem fixedPointsMap_bot_iff (f : C(Z, W)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {A : Set Z} {B : Set W} (hAB : A ⊆ f ⁻¹' B) (i : ℕ) :
    (Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        hAB).hom ↔
      Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap ⊥ f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap ⊥ f hf hAB)).hom) ∧
    (Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        hAB).hom ↔
      Function.Surjective (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap ⊥ f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap ⊥ f hf hAB)).hom) := by
  have e₁ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
    (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' B) (C := B)
    (fixedPointsMap ⊥ f hf).continuous (fun _ _ => rfl)
    (continuous_subtype_val (p := (· ∈ fixedPoints (⊥ : Subgroup G) W))) (fun _ _ => rfl)
    (f.continuous.comp continuous_subtype_val) (fun _ _ => rfl)
    (preimage_val_subset_fixedPointsMap ⊥ f hf hAB) (fun _ h => h) (fun _ hx => hAB hx)
  have e₂ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (M := M) (n := i)
    (A := Subtype.val ⁻¹' A) (B := A) (C := B)
    (continuous_subtype_val (p := (· ∈ fixedPoints (⊥ : Subgroup G) Z))) (fun _ _ => rfl)
    f.continuous (fun _ _ => rfl) (f.continuous.comp continuous_subtype_val) (fun _ _ => rfl)
    (fun _ h => h) hAB (fun _ hx => hAB hx)
  have h := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) (e₁.symm.trans e₂)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at h
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 (cohomologyIsoOfHomeomorph .rel M i
    (fixedPointsBotHomeomorph G W) (A := Subtype.val ⁻¹' B) rfl).isIso_hom
  have hc := (ConcreteCategory.isIso_iff_bijective _).1 (cohomologyIsoOfHomeomorph .rel M i
    (fixedPointsBotHomeomorph G Z) (A := Subtype.val ⁻¹' A) rfl).isIso_hom
  exact injective_surjective_iff_of_comp Function.bijective_id hb hc h.symm

end FixedBot

section PairsSucc

variable {G : Type w} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
  {A : Set X} {B : Set Y}

open MappingCylinder in
/-- **Exercise III.7, integral clause, with the mod `p` hypothesis one degree lower**: if for
every prime `p` and `p`-subgroup `P` the map `(f^P)^*` of pairs is bijective mod `p` for `i < n`
and injective for `i = n`, and `f^* : Ȟⁱ(Y, B; ℤ) → Ȟⁱ(X, A; ℤ)` is bijective for `i < n + 1`
and injective for `i = n + 1`, then so is `(f/G)^* : Ȟⁱ(Y/G, B/G; ℤ) → Ȟⁱ(X/G, A/G; ℤ)`. -/
theorem orbitMap_cohomology_pair_int_of_pSubgroups_succ (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (hA : IsClosed A) (hB : IsClosed B)
    (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B) (hAB : A ⊆ f ⁻¹' B) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P f hf hAB))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (preimage_val_subset_fixedPointsMap P f hf hAB)))
    (hZ : (∀ i < n + 1, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i f.continuous
        (fun _ _ => rfl) hAB)) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} (n + 1) f.continuous
        (fun _ _ => rfl) hAB)) :
    (∀ i < n + 1, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} (n + 1)
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap f hf hAB)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun p (hp : p.Prime) P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_pair_iff φ P
      (Smith.fieldCoeff.{0, u} (ZMod p)) hA hB hAB n).2 (h p hp P hP)
  have hint :=
    (subsingleton_cohomology_mappingCylinder_pair_iff intCoeff.{u} φ.toContinuousMap hA hB hAB
      (n + 1)).2 hZ
  exact (subsingleton_cohomology_orbits_mappingCylinder_pair_iff φ intCoeff.{u} hA hB hAi hBi
    hAB (n + 1)).1
    (subsingleton_quotient_cohomology_int_of_pSubgroups_succ (G := G)
      (X := MappingCylinder φ.toContinuousMap)
      (isClosed_range_incl.union (isClosed_pairCyl hA hB hAB))
      (smul_range_incl_union_pairCyl_subset φ hAi hBi) hfix hint)

end PairsSucc

section Exercise8

variable {G : Type w} [Group G] {X E : Type u} [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace E] [CompactSpace E]
  [T2Space E] [MulAction G E] [ContinuousConstSMul G E] [ConnectedSpace E]

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [ContinuousConstSMul G X]
  [TopologicalSpace E] [CompactSpace E] [T2Space E] [ContinuousConstSMul G E]
  [ConnectedSpace E] in
/-- The pair `(X × E, X^G × E)` is invariant. -/
theorem smul_fixedPoints_prod_subset (g : G) :
    g • (fixedPoints G X ×ˢ (univ : Set E)) ⊆ fixedPoints G X ×ˢ (univ : Set E) := by
  rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
  refine ⟨fun h => ?_, trivial⟩
  change h • g • z.1 = g • z.1
  rw [hz g, hz h]

omit [CompactSpace E] [T2Space E] [ConnectedSpace E] [CompactSpace X] [MulAction G E]
  [ContinuousConstSMul G E] in
theorem isClosed_fixedPoints_prod :
    IsClosed (fixedPoints G X ×ˢ (univ : Set E)) :=
  (isClosed_fixedPoints_of_continuousConstSMul (M := G)).prod isClosed_univ

omit [ContinuousConstSMul G E] in
/-- **The fixed sets of the pairs of Exercise III.8**: for `G` of prime order acting freely on
`E`, and `P` a subgroup of `G`, the map `(f^P)^*` of the projection
`f : (X × E, X^G × E) → (X, X^G)` is bijective in degrees `i < N` and injective in degree `N`,
if `E` is connected and `Ȟⁱ(E; M) = 0` for `0 < i < N`. -/
theorem fixedPointsMap_fst_fixedPoints {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) (hE : ∀ (g : G) (e : E), g • e = e → g = 1)
    (P : Subgroup G) {N : ℕ}
    (hEc : ∀ i, 0 < i → i < N → Subsingleton (cohomology PUnit.{1} E ∅ M i)) :
    (∀ i < N, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i
      (fixedPointsMap P (ContinuousMap.fst : C(X × E, X)) fun _ _ => rfl).continuous
      (fun _ _ => rfl) (preimage_val_subset_fixedPointsMap P (ContinuousMap.fst : C(X × E, X))
        (fun _ _ => rfl) (prod_univ_subset_preimage_fst (fixedPoints G X)))).hom) ∧
    Function.Injective (cohomologyMap (G := PUnit.{1}) .rel M N
      (fixedPointsMap P (ContinuousMap.fst : C(X × E, X)) fun _ _ => rfl).continuous
      (fun _ _ => rfl) (preimage_val_subset_fixedPointsMap P (ContinuousMap.fst : C(X × E, X))
        (fun _ _ => rfl) (prod_univ_subset_preimage_fst (fixedPoints G X)))).hom := by
  rcases eq_or_ne P ⊥ with rfl | hP
  · have hrel := bijective_cohomologyMap_fst_pair M
      (isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := X)) hEc
    have hiff := fun i => fixedPointsMap_bot_iff M (ContinuousMap.fst : C(X × E, X))
      (fun (_ : G) _ => rfl) (prod_univ_subset_preimage_fst (fixedPoints G X)) i
    exact ⟨fun i hi => ⟨(hiff i).1.1 (hrel.1 i hi).1, (hiff i).2.1 (hrel.1 i hi).2⟩,
      (hiff N).1.1 hrel.2⟩
  · have : Fact (Nat.card G).Prime := ⟨hG ▸ hp⟩
    have hPt : P = ⊤ := P.eq_bot_or_eq_top_of_prime_card.resolve_left hP
    have := isEmpty_fixedPoints_of_free (X := X × E) (free_prod_of_free_right hE) hP
    have hsub : ∀ i, Subsingleton (cohomology PUnit.{1} ↥(fixedPoints P X)
        (Subtype.val ⁻¹' fixedPoints G X) M i) := fun i => by
      refine subsingleton_cohomology_of_eq_univ (eq_univ_of_forall fun x g => ?_) .rel M i
      exact x.2 ⟨g, hPt ▸ Subgroup.mem_top g⟩
    have hbij : ∀ i, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P (ContinuousMap.fst : C(X × E, X)) fun _ _ => rfl).continuous
        (fun _ _ => rfl) (preimage_val_subset_fixedPointsMap P (ContinuousMap.fst : C(X × E, X))
          (fun _ _ => rfl) (prod_univ_subset_preimage_fst (fixedPoints G X)))).hom := fun i => by
      have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
        (X := fixedPoints P (X × E)) (Subtype.val ⁻¹' (fixedPoints G X ×ˢ univ)) .rel M i
      have := hsub i
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    exact ⟨fun i _ => hbij i, (hbij N).1⟩

/-- **Exercise III.8, first part, mod `p`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise III.8, p. 168): let `G` be cyclic of prime order `p` acting freely on a
connected compact Hausdorff space `E` with `Ȟⁱ(E; M) = 0` for `0 < i < N`, and on a compact
Hausdorff space `X`. Then the map `(X ×_G E, X^G × B) → (X*, X^G)` of orbit spaces induced by the
projection `(X × E, X^G × E) → (X, X^G)` induces isomorphisms
`Ȟⁱ(X*, X^G; M) → Ȟⁱ(X ×_G E, X^G × B; M)` for `i < N` and a monomorphism for `i = N`, for every
`ℤ_p`-module `M`; here `X^G × B` is the image of `X^G × E` in `X ×_G E`. -/
theorem orbitMap_fst_fixedPoints_cohomology {p : ℕ} [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))
    (hG : Nat.card G = p) (hE : ∀ (g : G) (e : E), g • e = e → g = 1) {N : ℕ}
    (hEc : ∀ i, 0 < i → i < N → Subsingleton (cohomology PUnit.{1} E ∅ M i)) :
    (∀ i < N, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X)) (fun _ _ => rfl)
        (prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel M N
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X)) (fun _ _ => rfl)
        (prod_univ_subset_preimage_fst (fixedPoints G X)))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  refine orbitMap_cohomology_pair_of_pSubgroups p M (ContinuousMap.fst : C(X × E, X))
    (fun _ _ => rfl) isClosed_fixedPoints_prod
    (isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := X)) smul_fixedPoints_prod_subset
    smul_fixedPoints_subset (prod_univ_subset_preimage_fst (fixedPoints G X)) N fun P _ => ?_
  have h := fixedPointsMap_fst_fixedPoints (X := X) M (Fact.out : p.Prime) hG hE P hEc
  exact ⟨fun i hi => (ConcreteCategory.isIso_iff_bijective _).2 (h.1 i hi),
    ConcreteCategory.mono_of_injective _ h.2⟩

/-- **Exercise III.8, first part, integral coefficients** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.8, p. 168): under the hypotheses of
`TopComb.Cech.orbitMap_fst_fixedPoints_cohomology` with `Ȟⁱ(E; ℤ) = 0` for `0 < i < N`, the map
`Ȟⁱ(X*, X^G; ℤ) → Ȟⁱ(X ×_G E, X^G × B; ℤ)` is an isomorphism for `i < N` and a monomorphism for
`i = N`. -/
theorem orbitMap_fst_fixedPoints_intCohomology {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p)
    (hE : ∀ (g : G) (e : E), g • e = e → g = 1) {N : ℕ}
    (hEc : ∀ i, 0 < i → i < N → Subsingleton (cohomology PUnit.{1} E ∅ intCoeff.{u} i)) :
    (∀ i < N, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X)) (fun _ _ => rfl)
        (prod_univ_subset_preimage_fst (fixedPoints G X))))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} N
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × E, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (image_mk_subset_preimage_orbitMap (ContinuousMap.fst : C(X × E, X)) (fun _ _ => rfl)
        (prod_univ_subset_preimage_fst (fixedPoints G X)))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hp.ne_zero)
  have hS := isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := X)
  have hrel := bijective_cohomologyMap_fst_pair intCoeff.{u} (Y := E) hS hEc
  have hZ : (∀ i < N, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (ContinuousMap.fst : C(X × E, X)).continuous (fun _ _ => rfl)
      (prod_univ_subset_preimage_fst (fixedPoints G X)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} N
        (ContinuousMap.fst : C(X × E, X)).continuous (fun _ _ => rfl)
        (prod_univ_subset_preimage_fst (fixedPoints G X))) :=
    ⟨fun i hi => (ConcreteCategory.isIso_iff_bijective _).2 (hrel.1 i hi),
      ConcreteCategory.mono_of_injective _ hrel.2⟩
  cases N with
  | zero =>
    refine orbitMap_cohomology_pair_int_of_pSubgroups (ContinuousMap.fst : C(X × E, X))
      (fun _ _ => rfl) isClosed_fixedPoints_prod hS smul_fixedPoints_prod_subset
      smul_fixedPoints_subset (prod_univ_subset_preimage_fst (fixedPoints G X)) 0
      (fun q hq P _ => ?_) hZ
    have h := fixedPointsMap_fst_fixedPoints (X := X)
      (Smith.fieldCoeff.{0, u} (ZMod q)) hp hG hE P (N := 0) fun i h₀ h₁ => absurd h₁ (by omega)
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ConcreteCategory.mono_of_injective _ h.2⟩
  | succ m =>
    refine orbitMap_cohomology_pair_int_of_pSubgroups_succ (ContinuousMap.fst : C(X × E, X))
      (fun _ _ => rfl) isClosed_fixedPoints_prod hS smul_fixedPoints_prod_subset
      smul_fixedPoints_subset (prod_univ_subset_preimage_fst (fixedPoints G X)) m
      (fun q hq P _ => ?_) hZ
    have : Fact q.Prime := ⟨hq⟩
    have h := fixedPointsMap_fst_fixedPoints (X := X)
      (Smith.fieldCoeff.{0, u} (ZMod q)) hp hG hE P (subsingleton_modCohomology_of_int_lt q hEc)
    exact ⟨fun i hi => (ConcreteCategory.isIso_iff_bijective _).2 (h.1 i hi),
      ConcreteCategory.mono_of_injective _ h.2⟩

/-- **Exercise III.8, second part** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise III.8, p. 168): under the hypotheses of
`TopComb.Cech.orbitMap_fst_fixedPoints_cohomology` with coefficients `ℤ_p`, if
`Ȟⁱ(X; ℤ_p) = 0` for `i > n`, then the restriction `Ȟⁱ(X ×_G E; ℤ_p) → Ȟⁱ(X^G × B; ℤ_p)` is an
isomorphism for `n < i < N - 1` and an epimorphism for `i = n` when `n < N - 1`; here
`X^G × B` is the image of `X^G × E` in `X ×_G E`. (A compact space is finitistic.) -/
theorem bijective_cohomologyRestriction_fixedPoints_prod {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) (hE : ∀ (g : G) (e : E), g • e = e → g = 1) {N n : ℕ}
    (hEc : ∀ i, 0 < i → i < N →
      Subsingleton (cohomology PUnit.{1} E ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i))
    (hX : ∀ i, n < i →
      Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    (∀ i, n < i → i < N - 1 → Function.Bijective (cohomologyRestriction
      (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (univ : Set E)))
      (Smith.fieldCoeff.{0, u} (ZMod p)) i).hom) ∧
    (n < N - 1 → Function.Surjective (cohomologyRestriction
      (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (univ : Set E)))
      (Smith.fieldCoeff.{0, u} (ZMod p)) n).hom) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Fact.out : p.Prime).ne_zero)
  have := t2Space_orbitRel_quotient_of_finite (G := G) (X := X × E)
  have := t2Space_orbitRel_quotient_of_finite (G := G) (X := X)
  have := paracompactSpace_orbitRel_quotient_of_finite (G := G) (X := X)
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card hG).exists_generator
  set M := Smith.fieldCoeff.{0, u} (ZMod p)
  have hT := isClosed_image_mk_of_smul_subset (G := G) isClosed_fixedPoints_prod
    (smul_fixedPoints_prod_subset (X := X) (E := E))
  -- `Ȟʲ(X*, X^G; ℤ_p) = 0` for `j > n`: the isomorphism (7.6) and the downward induction
  have hA : ∀ g : G, g • (∅ : Set X) ⊆ ∅ := fun g => (smul_set_empty (a := g)).subset
  have hp := (Fact.out : p.Prime).two_le
  have hquot : ∀ j, n < j → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' fixedPoints G X) M j) := fun j hj => by
    have hS := subsingleton_smithCohomology_of_finitistic hA .rel M hG hg
      (finitistic_of_compactSpace (X := X)) (N := n + 1) (fun m hm => hX m (by omega))
      (i := p - 1) (by omega) le_rfl (n := j) hj
    have := (smithSigmaOrbitCohomologyIso hA M hG hg j).symm.toLinearEquiv.toEquiv.subsingleton
    rwa [empty_union] at this
  -- hence `Ȟʲ(X ×_G E, X^G × B; ℤ_p) = 0` for `n < j < N`
  have hpair := orbitMap_fst_fixedPoints_cohomology (X := X) M hG hE hEc
  have hrel : ∀ j, n < j → j < N → Subsingleton (cohomology PUnit.{1}
      (orbitRel.Quotient G (X × E)) (Quotient.mk _ '' (fixedPoints G X ×ˢ (univ : Set E))) M j) :=
    fun j hj hjN => by
      have := hquot j hj
      have hb := (ConcreteCategory.isIso_iff_bijective _).1 (hpair.1 j hjN)
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := hb.2 x
      obtain ⟨b, rfl⟩ := hb.2 y
      rw [Subsingleton.elim a b]
  -- the exact sequence of the closed pair `(X ×_G E, X^G × B)`
  have hinj : ∀ i, n < i → i < N → Function.Injective (cohomologyRestriction
      (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (univ : Set E))) M i).hom :=
    fun i hi hiN => by
      have := hrel i hi hiN
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := ((exact_closedPair₁ _ M i hT) y).1 hy
      rw [Subsingleton.elim x 0, map_zero]
  have hsurj : ∀ i, n < i + 1 → i + 1 < N → Function.Surjective (cohomologyRestriction
      (Quotient.mk (orbitRel G (X × E)) '' (fixedPoints G X ×ˢ (univ : Set E))) M i).hom :=
    fun i hi hiN y => by
      have := hrel (i + 1) hi hiN
      exact ((exact_closedPair₂ _ M i hT) y).1 (Subsingleton.elim _ _)
  exact ⟨fun i hi hiN => ⟨hinj i hi (by omega), hsurj i (by omega) (by omega)⟩,
    fun hn => hsurj n (by omega) (by omega)⟩

end Exercise8

end TopComb.Cech
