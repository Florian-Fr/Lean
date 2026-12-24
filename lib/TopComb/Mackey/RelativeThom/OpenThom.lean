module

public import TopComb.Mackey.RelativeThom.CupRestriction
public import TopComb.Mackey.RelativeThom.OpenDouble

/-!
# Relative Thom maps over open subsets

Let `q : E → B` be a map, `E₀ ⊆ E` and `A ⊆ B` open subsets, and `t ∈ Hʳ(E, E₀; K)`. The relative
cup product gives a homomorphism

`Hᵖ(B, A; M) → Hᵖ⁺ʳ(E, q⁻¹A ∪ E₀; M)`, `a ↦ q^*a ⌣ t`

(`TopPair.relativeThom`). It is natural, and compatible with the absolute homomorphism
`Hᵖ(B; M) → Hᵖ⁺ʳ(E, E₀; M)`. If the absolute homomorphisms for `q` and for the map of doubles of `E`
along `q⁻¹A` and of `B` along `A` are isomorphisms, then so is the relative one
(`TopPair.bijective_relativeThom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology Set TopPair unitInterval TauCeti

universe w

namespace TopPair

variable {K : Type w} [CommRing K] {M : ModuleCat.{w} K} {E B : TopCat.{w}} (q : E ⟶ B)
  {A : Set B} {E₀ : Set E} {r : ℕ}

section Definition

variable (M) in
/-- The homomorphism `Hᵖ(B, A; M) → Hᵐ(E, q⁻¹A ∪ E₀; M)`, `a ↦ q^*a ⌣ t`, for open sets `A ⊆ B`,
`E₀ ⊆ E` and `t ∈ Hʳ(E, E₀; K)`, `p + r = m`. -/
def relativeThom (hA : IsOpen A) (hE : IsOpen E₀)
    (t : (ofSubset E₀).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) (p m : ℕ)
    (h : p + r = m) : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
      (ofSubset (q ⁻¹' A ∪ E₀)).singularCohomology (ModuleCat.of K K) K M m :=
  (TopCat.singularRelativeCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (q ⁻¹' A) E₀
    ((hA.preimage q.hom.continuous).preimage continuous_subtype_val)
    (hE.preimage continuous_subtype_val) p r m h).flip t ∘ₗ
      (TopPair.singularCohomologyMap (ofSubsetMap q (mapsTo_preimage q A)) p).hom

variable (hA : IsOpen A) (hE : IsOpen E₀)
  (t : (ofSubset E₀).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) {p m : ℕ}
  (h : p + r = m)

theorem relativeThom_apply (a : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p) :
    relativeThom M q hA hE t p m h a =
      TopCat.singularRelativeCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (q ⁻¹' A) E₀
        ((hA.preimage q.hom.continuous).preimage continuous_subtype_val)
        (hE.preimage continuous_subtype_val) p r m h
          (TopPair.singularCohomologyMap (ofSubsetMap q (mapsTo_preimage q A)) p a) t :=
  rfl

/-- **Naturality of the relative Thom maps.** -/
theorem relativeThom_naturality {E' B' : TopCat.{w}} (q' : E' ⟶ B') {A' : Set B'} {E₀' : Set E'}
    (hA' : IsOpen A') (hE' : IsOpen E₀') (φ : E' ⟶ E) (f : B' ⟶ B) (hf : φ ≫ q = q' ≫ f)
    (hφE : MapsTo φ E₀' E₀) (hfA : MapsTo f A' A)
    (hφ : MapsTo φ (q' ⁻¹' A' ∪ E₀') (q ⁻¹' A ∪ E₀))
    (a : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p) :
    relativeThom M q' hA' hE' (TopPair.singularCohomologyMap (ofSubsetMap φ hφE) r t) p m h
        (TopPair.singularCohomologyMap (ofSubsetMap f hfA) p a) =
      TopPair.singularCohomologyMap (ofSubsetMap φ hφ) m (relativeThom M q hA hE t p m h a) := by
  have hφA : MapsTo φ (q' ⁻¹' A') (q ⁻¹' A) := fun x hx => by
    have h1 : q (φ x) = f (q' x) := ConcreteCategory.congr_hom hf x
    rw [mem_preimage, h1]
    exact hfA hx
  have h2 : TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (ofSubsetMap q' (mapsTo_preimage q' A')) p
        (TopPair.singularCohomologyMap (ofSubsetMap f hfA) p a) =
      TopPair.singularCohomologyMap (ofSubsetMap φ hφA) p
        (TopPair.singularCohomologyMap (ofSubsetMap q (mapsTo_preimage q A)) p a) := by
    rw [← singularCohomologyMap_comp_apply, ← singularCohomologyMap_comp_apply,
      ofSubsetMap_comp_ofSubsetMap_eq (mapsTo_preimage q' A') hfA hφA (mapsTo_preimage q A)
        hf.symm]
  refine (relativeThom_apply q' hA' hE' _ h _).trans ?_
  refine Eq.trans ?_ (congrArg _ (relativeThom_apply q hA hE t h a).symm)
  refine Eq.trans ?_ (TopCat.singularRelativeCup_naturality K _ _
    ((hA'.preimage q'.hom.continuous).preimage continuous_subtype_val)
    (hE'.preimage continuous_subtype_val)
    ((hA.preimage q.hom.continuous).preimage continuous_subtype_val)
    (hE.preimage continuous_subtype_val) φ hφA hφE p r m h _ t)
  exact congrArg (fun x => TopCat.singularRelativeCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
    (q' ⁻¹' A') E₀' ((hA'.preimage q'.hom.continuous).preimage continuous_subtype_val)
    (hE'.preimage continuous_subtype_val) p r m h x _) h2

/-- **The relative and the absolute Thom map.** -/
theorem tripleRestrict_relativeThom
    (a : (ofSubset A).singularCohomology (ModuleCat.of K K) K M p) :
    tripleRestrict M (subset_union_right : E₀ ⊆ q ⁻¹' A ∪ E₀) m
        (relativeThom M q hA hE t p m h a) =
      (ofSubset E₀).pullbackCup M q r p m h t
        ((ofSubset A).singularCohomologyπ (ModuleCat.of K K) K M p a) := by
  refine (TopCat.restrict_singularRelativeCup K _ _ _ _ _ _ _ p r m h _ t).trans ?_
  refine Eq.trans ?_ (pullbackCup_apply _ _ h t _).symm
  exact congrArg (fun x => (ofSubset E₀).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
    p r m h x t) (singularCohomologyπ_singularCohomologyMap_ofSubsetMap ..)

end Definition

section Absolute

variable {Y : TopCat.{w}}

variable (M) in
/-- If `H*(D, S) → H*(D)` has `S = ∅`, it is an isomorphism. -/
theorem bijective_π_of_isEmpty {S : Set Y} (hS : S = ∅) (n : ℕ) : Function.Bijective
    ((ofSubset S).singularCohomologyπ (ModuleCat.of K K) K M n) := by
  subst hS
  have : IsEmpty (ofSubset (∅ : Set Y)).snd := inferInstanceAs (IsEmpty (∅ : Set Y))
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

theorem π_tripleRestrict {S T : Set Y} (h : S ⊆ T) (n : ℕ)
    (x : (ofSubset T).singularCohomology (ModuleCat.of K K) K M n) :
    (ofSubset S).singularCohomologyπ (ModuleCat.of K K) K M n (tripleRestrict M h n x) =
      (ofSubset T).singularCohomologyπ (ModuleCat.of K K) K M n x := by
  refine (singularCohomologyπ_singularCohomologyMap_ofSubsetMap ..).trans ?_
  rw [TopCat.singularCohomologyMap_id]
  rfl

end Absolute

section Bijective

open TopComb.OpenDouble

variable {Y Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z] {U : Set Y}

variable (M) in
theorem bijective_top_empty (hU : IsOpen U) (h : MapsTo (top U) (U : Set (TopCat.of Y)) (lower U))
    (n : ℕ) : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (ofSubsetMap (top U) h) n) := by
  have key (T : Set (TopCat.of Y)) (T' : Set (TopCat.of (Space U))) (hT : T = U ∪ ∅)
      (hT' : T' = lower U ∪ over U ∅) (h : MapsTo (top U) T T') : Function.Bijective
        (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (ofSubsetMap (top U) h) n) := by
    subst hT hT'
    exact bijective_top M hU isOpen_empty n
  exact key U (lower U) (union_empty U).symm (union_empty _).symm h

variable (M) in
/-- The kernel of `Hⁿ(D) → Hⁿ(Y)`, the restriction of the cohomology of the double to the lower
copy, is `Hⁿ(D, L)`. -/
theorem injective_exact_empty (hU : IsOpen U) (n : ℕ) : Function.Injective
      ((ofSubset (lower U)).singularCohomologyπ (ModuleCat.of K K) K M n) ∧
    ∀ d, TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) (bottom U) n d = 0 →
      ∃ a, (ofSubset (lower U)).singularCohomologyπ (ModuleCat.of K K) K M n a = d := by
  have key (T' : Set (TopCat.of (Space U))) (hT' : T' = lower U ∪ over U ∅) : Function.Injective
        ((ofSubset T').singularCohomologyπ (ModuleCat.of K K) K M n) ∧
      ∀ d, TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) (bottom U) n d =
        0 → ∃ a, (ofSubset T').singularCohomologyπ (ModuleCat.of K K) K M n a = d := by
    subst hT'
    have h0 : over U (∅ : Set Y) = ∅ := rfl
    have h1 := bijective_π_of_isEmpty M h0 n
    have h2 := bijective_π_of_isEmpty M (Y := TopCat.of Y) (S := ∅) rfl n
    have hs : over U (∅ : Set Y) ⊆ lower U ∪ over U ∅ := subset_union_right
    constructor
    · have h3 := h1.1.comp (injective_restrict M hU isOpen_empty n)
      intro x y hxy
      refine h3 ?_
      exact (π_tripleRestrict hs n x).trans (hxy.trans (π_tripleRestrict hs n y).symm)
    · intro d hd
      obtain ⟨d, rfl⟩ := h1.2 d
      obtain ⟨a, ha⟩ := (exact_restrict_bottom M hU isOpen_empty n d).1 (h2.1 (by
        refine Eq.trans ?_ (map_zero _).symm
        refine Eq.trans ?_ hd
        exact singularCohomologyπ_singularCohomologyMap_ofSubsetMap ..))
      exact ⟨a, (π_tripleRestrict hs n a).symm.trans (congrArg _ ha)⟩
  exact key (lower U) (union_empty _).symm

/-- The map of doubles of a map `q : Z → Y`. -/
def doubleMap (q : C(Z, Y)) (U : Set Y) : TopCat.of (Space (q ⁻¹' U)) ⟶ TopCat.of (Space U) :=
  TopCat.ofHom ⟨fun p => ⟨(q p.1.1, p.1.2), p.2⟩, by
    have h := continuous_val (q ⁻¹' U)
    exact ((q.continuous.comp h.fst).prodMk h.snd).subtype_mk _⟩

variable (q : C(Z, Y)) {Z₀ : Set Z} (hU : IsOpen U) (hZ : IsOpen Z₀)
  (t : (ofSubset (X := TopCat.of Z) Z₀).singularCohomology (ModuleCat.of K K) K
    (ModuleCat.of K K) r) {p m : ℕ} (h : p + r = m)

/-- The pull-back of a class of `Hʳ(Z, Z₀)` to the double of `Z`. -/
def doubleClass (W : Set Z) : (ofSubset (over W Z₀)).singularCohomology (ModuleCat.of K K) K
    (ModuleCat.of K K) r :=
  TopPair.singularCohomologyMap (ofSubsetMap (B := over W Z₀) (B' := (Z₀ : Set (TopCat.of Z)))
    (fold W) fun _ hx => hx) r t

/-- **The relative Thom isomorphism over open pairs.** If `a ↦ q^*a ⌣ t` is an isomorphism for the
map `q : Z → Y` and for the map of doubles, then the relative homomorphism
`Hᵖ(Y, U; M) → Hᵐ(Z, q⁻¹U ∪ Z₀; M)` is an isomorphism. -/
theorem bijective_relativeThom
    (h1 : Function.Injective ((ofSubset (X := TopCat.of Z) Z₀).pullbackCup M (TopCat.ofHom q)
      r p m h t))
    (h2 : Function.Bijective ((ofSubset (over (q ⁻¹' U) Z₀)).pullbackCup M (doubleMap q U)
      r p m h (doubleClass t (q ⁻¹' U)))) :
    Function.Bijective (relativeThom M (E := TopCat.of Z) (B := TopCat.of Y) (TopCat.ofHom q)
      (A := U) hU hZ t p m h) := by
  let W : Set Z := q ⁻¹' U
  have hW : IsOpen W := hU.preimage q.continuous
  let Q := doubleMap q U
  let tD := doubleClass t W
  let R := relativeThom M Q (isOpen_lower hU) (isOpen_over (U := W) hZ) tD p m h
  have hs : over W Z₀ ⊆ lower W ∪ over W Z₀ := subset_union_right
  have hres (a) : tripleRestrict M hs m (R a) = (ofSubset (over W Z₀)).pullbackCup M Q r p m h tD
      ((ofSubset (lower U)).singularCohomologyπ (ModuleCat.of K K) K M p a) :=
    tripleRestrict_relativeThom Q (isOpen_lower hU) (isOpen_over (U := W) hZ) tD h a
  obtain ⟨hπ, hker⟩ := injective_exact_empty M hU p
  -- the class on the double restricts to the given class on the lower copy
  have ht : TopPair.singularCohomologyMap (ofSubsetMap (bottom W) (mapsTo_bottom (S := Z₀))) r tD =
      t := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    have h3 : ofSubsetMap (bottom W) (mapsTo_bottom (S := Z₀)) ≫
        ofSubsetMap (B := over W Z₀) (B' := (Z₀ : Set (TopCat.of Z))) (fold W) (fun _ hp => hp) =
          𝟙 _ :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun y => (ofSubsetMap_fst_apply (fold W) _ _).trans
        (congrArg (fold W) (ofSubsetMap_fst_apply (bottom W) _ y)))
    refine (congrArg (fun f => TopPair.singularCohomologyMap f r t) h3).trans ?_
    exact ConcreteCategory.congr_hom (singularCohomologyMap_id _ r) t
  have hR : Function.Bijective R := by
    constructor
    · intro x y hxy
      refine hπ (h2.1 ?_)
      exact (hres x).symm.trans ((congrArg _ hxy).trans (hres y))
    · intro y
      obtain ⟨d, hd⟩ := h2.2 (tripleRestrict M hs m y)
      obtain ⟨a, rfl⟩ := hker d (h1 (by
        refine Eq.trans ?_ (map_zero _).symm
        refine Eq.trans ?_ ((exact_restrict_bottom M hW hZ m _).2 ⟨y, rfl⟩)
        refine Eq.trans ?_ (congrArg _ hd)
        refine Eq.trans ?_ (pullbackCup_naturality (ofSubsetMap (bottom W)
          (mapsTo_bottom (S := Z₀))) (TopCat.ofHom q) Q (bottom U)
            (TopCat.ext fun y => congrArg Q (ofSubsetMap_fst_apply (bottom W) _ y)) h tD d)
        exact congrArg (fun u => (ofSubset (X := TopCat.of Z) Z₀).pullbackCup M (TopCat.ofHom q)
          r p m h u (TopCat.singularCohomologyMap (bottom U) p d)) ht.symm))
      exact ⟨a, injective_restrict M hW hZ m ((hres a).trans hd)⟩
  -- the upper copies
  have ht' : TopPair.singularCohomologyMap (ofSubsetMap (top W) (B := (Z₀ : Set (TopCat.of Z)))
      (B' := over W Z₀) fun _ hx => hx) r tD = t := by
    refine (singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    have h3 : ofSubsetMap (top W) (B := (Z₀ : Set (TopCat.of Z))) (B' := over W Z₀)
        (fun _ hx => hx) ≫ ofSubsetMap (B := over W Z₀) (B' := (Z₀ : Set (TopCat.of Z)))
          (fold W) (fun _ hp => hp) = 𝟙 _ :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun y => (ofSubsetMap_fst_apply (fold W) _ _).trans
        (congrArg (fold W) (ofSubsetMap_fst_apply (top W) _ y)))
    refine (congrArg (fun f => TopPair.singularCohomologyMap f r t) h3).trans ?_
    exact ConcreteCategory.congr_hom (singularCohomologyMap_id _ r) t
  have hU' : MapsTo (top U) (U : Set (TopCat.of Y)) (lower U) := fun _ hy => .inr hy
  have h4 := bijective_top_empty M hU hU' p
  have h5 := bijective_top M hW hZ m
  have h6 (a) : relativeThom M (E := TopCat.of Z) (B := TopCat.of Y) (TopCat.ofHom q) (A := U)
      hU hZ t p m h (TopPair.singularCohomologyMap (ofSubsetMap (top U) hU') p a) =
        TopPair.singularCohomologyMap (ofSubsetMap (top W) (mapsTo_top (S := Z₀))) m (R a) := by
    refine Eq.trans ?_ (relativeThom_naturality Q (isOpen_lower hU) (isOpen_over (U := W) hZ) tD h
      (E' := TopCat.of Z) (B' := TopCat.of Y) (TopCat.ofHom q) hU hZ (top W) (top U) rfl
      (fun _ hx => hx) hU' (mapsTo_top (S := Z₀)) a)
    exact congrArg (fun u => relativeThom M (E := TopCat.of Z) (B := TopCat.of Y) (TopCat.ofHom q)
      (A := U) hU hZ u p m h (TopPair.singularCohomologyMap (ofSubsetMap (top U) hU') p a)) ht'.symm
  refine (Function.Bijective.of_comp_iff _ h4).1 ?_
  rw [show _ ∘ _ = _ from funext h6]
  exact h5.comp hR

end Bijective

end TopPair
