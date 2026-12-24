module

public import TopComb.BorelGeneralGroups.ExcisiveConnecting
public import TopComb.BorelGeneralGroups.Excision

/-!
# The boundary operator and the products in Borel cohomology

Let `(X; A, B)` be an excisive triad of invariant subsets of a `G`-space `X`, with `D` in place of
`A ∪ B`. The restriction `Hⁿ_G(D, B) → Hⁿ_G(A, A ∩ B)` is an isomorphism, and the composite

`Hᵖ_G(A) × H^q_G(X, B) → Hⁿ_G(A, A ∩ B) ≅ Hⁿ_G(D, B) → Hⁿ_G(D) → Hⁿ⁺¹_G(X, D)`,

`p + q = n`, of the product, the excision isomorphism, the restriction and the boundary operator
sends `(a, b)` to `δ a ⌣ b` (T. tom Dieck, *Transformation Groups*, III.(1.5): the products are
compatible with the boundary operator).

* `TopComb.JoinBorel.isIso_restriction_triad`: the excision isomorphism;
* `TopComb.JoinBorel.delta_forget_eq_relativeCup`: the formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]
  {A B D : SubMulAction G X}

/-- The homeomorphism of the subspace `D_G` of `X_G` with the Borel construction of `D`. -/
def rangeToSpace (D : SubMulAction G X) : of (subspaceRange D) ⟶ of (Space G D) :=
  ofHom ⟨_, (isEmbedding_incl D).toHomeomorph.symm.continuous⟩

/-- The homeomorphism `D_G → D_G` is inverse to the inclusion of `D_G`. -/
theorem incl_rangeToSpace (D : SubMulAction G X) (z : subspaceRange D) :
    incl D (rangeToSpace D z) = z.1 :=
  congrArg Subtype.val ((isEmbedding_incl D).toHomeomorph.apply_symm_apply z)

/-- The pair `(D_G, D_G ∩ B_G)` of subspaces of `X_G` is the Borel pair of `(D, D ∩ B)`. -/
def rangeToTrace (D B : SubMulAction G X) :
    firstPair (X := of (Space G X)) (subspaceRange D) (subspaceRange B) ⟶ pair (traceIn D B) :=
  TopPair.ofSubsetMap (rangeToSpace D) (fun z hz ↦ (preimage_incl_subspaceRange D B).subset
    ((congrArg (· ∈ subspaceRange B) (incl_rangeToSpace D z)).mpr hz)) ≫
      (rangeIso (traceIn D B)).inv

/-- The ambient component of `TopComb.JoinBorel.rangeToTrace`. -/
theorem rangeToTrace_fst (D B : SubMulAction G X) :
    TopPair.Hom.fst (rangeToTrace D B) = rangeToSpace D :=
  (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst (rangeToSpace D) _)
    (TopPair.isoOfSubsetRange_inv_fst (pair (traceIn D B)))).trans (Category.comp_id _)

/-- The map `TopComb.JoinBorel.rangeToTrace` is an isomorphism of pairs. -/
theorem isIso_rangeToTrace (D B : SubMulAction G X) : IsIso (rangeToTrace D B) := by
  let e := (isEmbedding_incl D).toHomeomorph
  let i : of (Space G D) ⟶ of (subspaceRange D) := ofHom ⟨e, e.continuous⟩
  have hi : MapsTo i (subspaceRange (traceIn D B))
      ((↑) ⁻¹' subspaceRange B : Set (subspaceRange D)) :=
    fun z hz ↦ (preimage_incl_subspaceRange D B).symm.subset hz
  have h₁ : rangeToSpace D ≫ i = 𝟙 _ := TopCat.ext fun z ↦ e.apply_symm_apply z
  have h₂ : i ≫ rangeToSpace D = 𝟙 _ := TopCat.ext fun z ↦ e.symm_apply_apply z
  have : IsIso (TopPair.ofSubsetMap (rangeToSpace D) (fun z hz ↦
      (preimage_incl_subspaceRange D B).subset ((congrArg (· ∈ subspaceRange B)
        (incl_rangeToSpace D z)).mpr hz) : MapsTo (rangeToSpace D)
          ((↑) ⁻¹' subspaceRange B : Set (subspaceRange D)) (subspaceRange (traceIn D B)))) :=
    ⟨TopPair.ofSubsetMap i hi, TopPair.hom_ext_of_fst _
        ((congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _) (TopPair.ofSubsetMap_fst _ _)).trans h₁),
      TopPair.hom_ext_of_fst _
        ((congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _) (TopPair.ofSubsetMap_fst _ _)).trans h₂)⟩
  exact IsIso.comp_isIso

/-- The component of the isomorphism of the pair of the range on the subspace. -/
theorem rangeIso_inv_snd (D : SubMulAction G X) :
    TopPair.Hom.snd (rangeIso D).inv = rangeToSpace D := by
  refine TopCat.ext fun z ↦ (isEmbedding_incl D).injective ?_
  refine Eq.trans ?_ (incl_rangeToSpace D z).symm
  refine (TopPair.Hom.w_apply (rangeIso D).inv z).trans ?_
  exact ConcreteCategory.congr_hom (TopPair.isoOfSubsetRange_inv_fst (pair D)) z.1

/-- The restriction to a smaller subset, `(A, A ∩ B) → (D, D ∩ B)` for `A ⊆ D`. -/
def triadMap (B : SubMulAction G X) (hA : A ≤ D) : pair (traceIn A B) ⟶ pair (traceIn D B) :=
  inducedPair (traceIn A B) (traceIn D B) (subMulActionInclOfLE hA) fun _ hx ↦ hx

/-- The inclusion of `(A_G, A_G ∩ B_G)` into `(D_G, D_G ∩ B_G)` corresponds to
`TopComb.JoinBorel.triadMap`. -/
theorem rangeToTrace_triadMap (B : SubMulAction G X) (hA : A ≤ D) :
    rangeToTrace A B ≫ triadMap B hA =
      firstPairInclusion (X := of (Space G X)) (subspaceRange_mono hA) ≫ rangeToTrace D B := by
  refine TopPair.hom_ext_of_fst _ ?_
  refine (congrArg₂ (· ≫ ·) (rangeToTrace_fst A B) (inducedPair_fst _ _ _ _)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _) (rangeToTrace_fst D B)).symm)
  refine TopCat.ext fun z ↦ (isEmbedding_incl D).injective ?_
  refine Eq.trans ?_ (incl_rangeToSpace D _).symm
  refine Eq.trans ?_ (incl_rangeToSpace A z)
  change incl D (induced _ (rangeToSpace A z)) = incl A (rangeToSpace A z)
  generalize rangeToSpace A z = y
  induction y using Quotient.inductionOn with | _ y
  rfl

/-- The inclusion of `(A_G, A_G ∩ B_G)` into `(X_G, B_G)` corresponds to the map of Borel pairs. -/
theorem rangeToTrace_excisionMap (A B : SubMulAction G X) :
    rangeToTrace A B ≫ excisionMap B A =
      firstPairIncl (X := of (Space G X)) (subspaceRange A) (subspaceRange B) ≫
        (rangeIso B).inv := by
  refine TopPair.hom_ext_of_fst _ ?_
  refine (congrArg₂ (· ≫ ·) (rangeToTrace_fst A B) (inducedPair_fst _ _ _ _)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
      (TopPair.isoOfSubsetRange_inv_fst (pair B))).symm)
  exact TopCat.ext fun z ↦ incl_rangeToSpace A z

/-- An isomorphism of pairs induces isomorphisms in cohomology. -/
theorem isIso_cohomology_of_isIso {P Q : TopPair.{0}} (f : P ⟶ Q) [IsIso f] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      f n) :=
  ⟨TopPair.singularCohomologyMap (inv f) n, by
    rw [← TopPair.singularCohomologyMap_comp, IsIso.inv_hom_id, TopPair.singularCohomologyMap_id],
    by rw [← TopPair.singularCohomologyMap_comp, IsIso.hom_inv_id,
      TopPair.singularCohomologyMap_id]⟩

/-- **The excision isomorphism of an excisive triad**: for `A`, `B ⊆ D` such that the chains of
`A_G` and `B_G` have the homology of `(X_G, D_G)`, the restriction `Hⁿ_G(D, B) → Hⁿ_G(A, A ∩ B)` is
an isomorphism. -/
theorem isIso_restriction_triad (h : IsExcisive k A B D) (hA : A ≤ D) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (triadMap B hA) n) := by
  have h₁ := isIso_firstPairInclusion k (ModuleCat.of k k) h (subspaceRange_mono hA) n
  have := isIso_rangeToTrace A B
  have := isIso_rangeToTrace D B
  have h₂ := congrArg (fun f ↦ TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f n) (rangeToTrace_triadMap B hA)
  simp only [TopPair.singularCohomologyMap_comp] at h₂
  have i₁ := isIso_cohomology_of_isIso (k := k) (rangeToTrace A B) n
  have i₂ := isIso_cohomology_of_isIso (k := k) (rangeToTrace D B) n
  have h₃ := @IsIso.comp_isIso _ _ _ _ _ _ _ i₂ h₁
  rw [← h₂] at h₃
  exact IsIso.of_isIso_comp_right _ (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (rangeToTrace A B) n)

/-- **The boundary operator and the products** (T. tom Dieck, *Transformation Groups*, III.(1.5)):
let `(X; A, B)` be an excisive triad with `D` in place of `A ∪ B`, let `a ∈ Hᵖ_G(A)` and
`b ∈ H^q_G(X, B)`. If `c ∈ Hⁿ_G(D, B)`, `p + q = n`, restricts to `a ⌣ b|(A, A ∩ B)` in
`Hⁿ_G(A, A ∩ B)`, then the boundary `Hⁿ_G(D) → Hⁿ⁺¹_G(X, D)` of the image of `c` is `δ a ⌣ b`. -/
theorem delta_forget_eq_relativeCup (h : IsExcisive k A B D) (hA : A ≤ D) {p q n : ℕ}
    (hn : p + q = n) (h' : p + 1 + q = n + 1) (a : CohomologyGroup k (of (Space G A)) p)
    (b : PairCohomology.Group k (pair B) q) (c : PairCohomology.Group k (pair (traceIn D B)) n)
    (hc : PairLocalization.rel (ModuleCat.of k k) (triadMap B hA) n c =
      PairCohomology.cup (P := pair (traceIn A B)) hn a
        (PairLocalization.rel (ModuleCat.of k k) (excisionMap B A) q b)) :
    PairLocalization.delta (ModuleCat.of k k) (pair D) n
        (PairLocalization.forget (ModuleCat.of k k) (pair (traceIn D B)) n c) =
      relativeCup h h' (PairLocalization.delta (ModuleCat.of k k) (pair A) p a) b := by
  let Q := firstPair (X := of (Space G X)) (subspaceRange D) (subspaceRange B)
  let QA := firstPair (X := of (Space G X)) (subspaceRange A) (subspaceRange B)
  let c' : PairCohomology.Group k Q n := TopPair.singularCohomologyMap (rangeToTrace D B) n c
  let a' : CohomologyGroup k (of (subspaceRange A)) p :=
    TopCat.singularCohomologyMap (rangeToSpace A) p a
  -- The hypothesis for the subspaces of `X_G`.
  have h₁ : TopPair.singularCohomologyMap (firstPairInclusion (X := of (Space G X))
      (V := subspaceRange B) (subspaceRange_mono hA)) n c' =
      QA.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n hn a'
        (TopPair.singularCohomologyMap (firstPairIncl (X := of (Space G X)) (subspaceRange A)
          (subspaceRange B)) q (toRange B q b)) := by
    have e₁ : TopPair.singularCohomologyMap (firstPairInclusion (X := of (Space G X))
        (V := subspaceRange B) (subspaceRange_mono hA)) n c' =
        TopPair.singularCohomologyMap (rangeToTrace A B) n
          (PairLocalization.rel (ModuleCat.of k k) (triadMap B hA) n c) :=
      (TopPair.singularCohomologyMap_comp_apply _ _ n c).symm.trans ((congrArg (fun f ↦
        TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f n
          c) (rangeToTrace_triadMap B hA).symm).trans
            (TopPair.singularCohomologyMap_comp_apply _ _ n c))
    have e₂ : TopPair.singularCohomologyMap (rangeToTrace A B) q
        (PairLocalization.rel (ModuleCat.of k k) (excisionMap B A) q b) =
        TopPair.singularCohomologyMap (firstPairIncl (X := of (Space G X)) (subspaceRange A)
          (subspaceRange B)) q (toRange B q b) :=
      (TopPair.singularCohomologyMap_comp_apply _ _ q b).symm.trans ((congrArg (fun f ↦
        TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f q
          b) (rangeToTrace_excisionMap A B)).trans
            (TopPair.singularCohomologyMap_comp_apply _ _ q b))
    have e₃ := TopPair.singularCup_naturality k (rangeToTrace A B) (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n hn a
        (PairLocalization.rel (ModuleCat.of k k) (excisionMap B A) q b)
    rw [rangeToTrace_fst] at e₃
    refine e₁.trans ((congrArg _ hc).trans (e₃.symm.trans ?_))
    exact congrArg (QA.singularCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
      (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n hn a') e₂
  have h₂ := delta_eq_excisiveCup k (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom
    h (subspaceRange_mono hA) hn h' a' (toRange B q b) c' h₁
  -- Naturality of the boundary operators for the isomorphisms of pairs.
  have h₃ (E : SubMulAction G X) (m : ℕ) (x : CohomologyGroup k (of (Space G E)) m) :
      toRange E (m + 1) (PairLocalization.delta (ModuleCat.of k k) (pair E) m x) =
        PairLocalization.delta (ModuleCat.of k k) (TopPair.ofSubset (subspaceRange E)) m
          (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
            (rangeToSpace E) m x) := by
    rw [← rangeIso_inv_snd]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (rangeIso E).inv m (m + 1) rfl) x
  have h₄ : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (rangeToSpace D) n (PairLocalization.forget (ModuleCat.of k k) (pair (traceIn D B)) n c) =
        PairLocalization.forget (ModuleCat.of k k) Q n c' := by
    rw [← rangeToTrace_fst D B]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (rangeToTrace D B) n) c
  rw [relativeCup_apply, h₃]
  refine (fromRange_toRange D _).symm.trans (congrArg (fromRange D (n + 1)) ?_)
  exact (h₃ D n _).trans ((congrArg (PairLocalization.delta (ModuleCat.of k k)
    (TopPair.ofSubset (subspaceRange D)) n) h₄).trans h₂)

end TopComb.JoinBorel
