module

public import TopComb.BorelGeneralGroups.AssociatedBundles
public import TopComb.BorelGeneralGroups.BoundaryProducts
public import TopComb.BorelGeneralGroups.BundleCharts
public import TopComb.BorelGeneralGroups.CofibrationTriads
public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.BorelGeneralGroups.Excision
public import TopComb.BorelGeneralGroups.FibreExtensions
public import TopComb.BorelGeneralGroups.FreeActions
public import TopComb.BorelGeneralGroups.Maps
public import TopComb.BorelGeneralGroups.RelativeProducts
public import TopComb.BorelGeneralGroups.Restriction
public import TopComb.BorelGeneralGroups.SubgroupModels
public import TopComb.BorelGeneralGroups.ThomIsomorphism
public import TopComb.BorelGeneralGroups.TrivialActions
public import TopComb.TransformationGroups.ExercisesIIBundles

/-!
# Chapter III, Section 1: equivariant bundle cohomology for topological groups

T. tom Dieck, *Transformation Groups*, III.(1.1)–(1.15), pp. 177–181, for a topological group `G`,
pairs `(X, A)` of a `G`-space `X` and an invariant subset `A`, and singular cohomology with
coefficients in a commutative ring `k`. For discrete groups see also `TomDieck.ChapterIII.Section1`,
and for (1.16)–(1.18) `TomDieck.ChapterIII.Section1GeneralGroups`.

`EG` is Milnor's countable join `MilnorJoin G`, `BG = EG/G` is `MilnorJoin.Base G`,
`X_G = EG ×_G X` is `JoinBorel.Space G X`, and `(X_G, A_G)` is `JoinBorel.pair A`. A `G`-space `P`
is a *numerable principal space* (`MilnorJoin.IsNumerablePrincipal G P`) if there is a `G`-map
`P → EG`, that is, if `P → P/G` is a numerable `G`-principal bundle.

* `display_III_1_1_topological`, `display_III_1_1_topological_equivalence`: (1.1);
* `display_III_1_2_topological`, `display_III_1_2_topological_discrete`: (1.2);
* `display_III_1_3_topological`, `display_III_1_3_topological_homotopy`,
  `display_III_1_3_topological_equivalence`: (1.3);
* `display_III_1_4_topological`, `display_III_1_4_topological_excision`: (1.4);
* `display_III_1_5_topological` and the declarations with this prefix: (1.5);
* `display_III_1_6_topological`, `display_III_1_6_topological_model`,
  `display_III_1_7_topological`, `display_III_1_7_topological_products`,
  `display_III_1_8_topological`: (1.6)–(1.8);
* `display_III_1_9_topological` and the declarations with this prefix: (1.9);
* `display_III_1_10_topological`: (1.10);
* `display_III_1_11_topological` and the declarations with this prefix: (1.11);
* `unnumbered_III_1_p180_kunneth_topological` and the declarations with this prefix: the Künneth
  formula of p. 180;
* `unnumbered_III_1_p180_fibre_topological`, `definition_III_1_12_topological`,
  `display_III_1_13_topological`, `proposition_III_1_14_topological`,
  `proposition_III_1_14_topological_total`, `display_III_1_15_topological`: (1.12)–(1.15).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TopComb Module AlgebraicTopology
open scoped TensorProduct DirectSum

namespace TomDieck

section Definitions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y Z : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  (A : SubMulAction G X) (B : SubMulAction G Y) (D : SubMulAction G Z)

/-! ### (1.1)–(1.3) -/

variable (G X) in
/-- **Display (1.1)** (p. 177) for a topological group `G`: the map `p_X : X_G = EG ×_G X → BG`,
`[e, x] ↦ [e]`, is a locally trivial bundle with fibre `X`. There are trivializations over open
sets `U₀, U₁, …` that cover `BG`, and they identify `p_X⁻¹(Uᵢ) ∩ A_G` with `Uᵢ × A` for every
invariant subset `A`. -/
theorem display_III_1_1_topological :
    (∀ (e : MilnorJoin G) (x : X), JoinBorel.proj G X (Quotient.mk _ (e, x)) = Quotient.mk _ e) ∧
      ∃ t : ℕ → Bundle.Trivialization X (JoinBorel.proj G X), (∀ b, ∃ i, b ∈ (t i).baseSet) ∧
        ∀ (A : SubMulAction G X) (i : ℕ) (z : JoinBorel.Space G X),
          JoinBorel.proj G X z ∈ (t i).baseSet →
            ((t i z).2 ∈ A ↔ z ∈ Set.range (JoinBorel.incl A)) :=
  ⟨fun _ _ ↦ rfl, JoinBorel.columnTrivialization G X, JoinBorel.exists_mem_baseSet,
    fun A _ _ hz ↦ JoinBorel.columnTrivialization_mem_iff A hz⟩

/-- **The text after (1.1)** (p. 177): a `G`-map `f : X → Y` induces a map `f_G : X_G → Y_G` over
`BG`, and if `f` is a homotopy equivalence of the underlying spaces, then `f_G` is a fibre homotopy
equivalence over `BG`. -/
theorem display_III_1_1_topological_equivalence (f : EquivariantMap G X Y) :
    (JoinBorel.proj G Y).comp (JoinBorel.induced f) = JoinBorel.proj G X ∧
      ((∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.toContinuousMap) →
        ∃ v : FiberHomotopyEquiv (JoinBorel.proj G X) (JoinBorel.proj G Y),
          v.toFun = JoinBorel.induced f) :=
  ⟨JoinBorel.proj_comp_induced f, JoinBorel.exists_fiberHomotopyEquiv f⟩

variable (k : Type) [CommRing k]

/-- **Display (1.2)** (p. 177): `Hⁿ_G(X, A; k) = Hⁿ(X_G, A_G; k)`, the singular cohomology of the
pair `(EG ×_G X, EG ×_G A)`. -/
abbrev equivariantCohomology_III_1_topological (n : ℕ) : Type :=
  PairCohomology.Group k (JoinBorel.pair A) n

/-- **Display (1.2)** (p. 177) for `A = ∅`: `Hⁿ_G(X, ∅; k) = Hⁿ(X_G; k)`. -/
theorem display_III_1_2_topological (hA : (A : Set X) = ∅) (n : ℕ) :
    Function.Bijective (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) n) := by
  have : IsEmpty (JoinBorel.pair A).snd :=
    ⟨fun z ↦ Quotient.inductionOn z fun p ↦ hA.subset p.2.2⟩
  exact (forgetEquiv k (JoinBorel.pair A) n).bijective

/-- **Display (1.2) for discrete groups**: the definition with Milnor's topology on `EG` agrees with
the definition with the weak topology that is used in `TomDieck.ChapterIII.Section1`. There are
maps `c : (X_G, A_G) → (X_G, A_G)` and `b : BG → BG` from the second to the first model, compatible
with the projections, which induce isomorphisms in cohomology; `c` is natural for `G`-maps of pairs
and `c^*(x y) = b^*(x) c^*(y)` for `x ∈ H*(BG; k)`, `y ∈ H*_G(X, A; k)`. -/
theorem display_III_1_2_topological_discrete [DiscreteTopology G] :
    TopPair.Hom.fst (JoinBorel.discreteComparison A) ≫ JoinBorel.projHom G X =
        TopCat.ofHom (borelBaseProj G X) ≫ TopCat.ofHom (JoinBorel.comparisonBase G) ∧
      (∀ (M : ModuleCat.{0} k) (n : ℕ), IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k)
        (k := k) (M := M) (JoinBorel.discreteComparison A) n)) ∧
      (∀ (M : ModuleCat.{0} k) (n : ℕ), IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
        (k := k) (M := M) (TopCat.ofHom (JoinBorel.comparisonBase G)) n)) ∧
      (∀ (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B),
        JoinBorel.weakInducedPair f hf ≫ JoinBorel.discreteComparison B =
          JoinBorel.discreteComparison A ≫ JoinBorel.inducedPair A B f hf) ∧
      ∀ (p q n : ℕ) (h : p + q = n) (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
        (y : PairCohomology.Group k (JoinBorel.pair A) q),
        PairLocalization.rel (ModuleCat.of k k) (JoinBorel.discreteComparison A) n
            (JoinBorel.baseAct A h x y) =
          (borelPair A).pullbackCup (ModuleCat.of k k) (TopCat.ofHom (borelBaseProj G X)) q p n h
            (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.discreteComparison A) q y)
            (cohomologyMap (TopCat.ofHom (JoinBorel.comparisonBase G)) p x) :=
  ⟨JoinBorel.discreteComparison_proj A,
    fun M n ↦ JoinBorel.isIso_discreteComparison A (ModuleCat.of k k) k M n,
    fun M n ↦ JoinBorel.isIso_comparisonBase (ModuleCat.of k k) k M n,
    fun f hf ↦ JoinBorel.discreteComparison_naturality A B f hf,
    fun _ _ _ h x y ↦ JoinBorel.discreteComparison_baseAct A h x y⟩

end Definitions

section Functor

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y Z : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  (A : SubMulAction G X) (B : SubMulAction G Y) (D : SubMulAction G Z)
  {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (M : C)

/-- **Display (1.3)** (p. 178), functoriality: the maps of pairs `(X_G, A_G) → (Y_G, B_G)` of
`G`-maps `f : (X, A) → (Y, B)` lie over `BG` and are compatible with identities and composites. So
`H*_G` is a contravariant functor on pairs of `G`-spaces. -/
theorem display_III_1_3_topological :
    JoinBorel.inducedPair A A (EquivariantMap.id G X) (fun _ h ↦ h) = 𝟙 (JoinBorel.pair A) ∧
      (∀ (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) (g : EquivariantMap G Y Z)
        (hg : ∀ y ∈ B, g y ∈ D),
        JoinBorel.inducedPair A B f hf ≫ JoinBorel.inducedPair B D g hg =
          JoinBorel.inducedPair A D (g.comp f) fun x hx ↦ hg _ (hf x hx)) ∧
      ∀ (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B),
        TopPair.Hom.fst (JoinBorel.inducedPair A B f hf) ≫ JoinBorel.projHom G Y =
          JoinBorel.projHom G X :=
  ⟨JoinBorel.inducedPair_id A, fun f hf g hg ↦ JoinBorel.inducedPair_comp A B D f hf g hg,
    fun f hf ↦ JoinBorel.inducedPair_projHom A B f hf⟩

/-- **Display (1.3)** (p. 178), homotopy invariance: a `G`-homotopy `H` between `f, g : X → Y`
induces a homotopy between `f_G` and `g_G` over `BG`; if `f`, `g` and `H` are maps of pairs
`(X, A) → (Y, B)`, then `f^* = g^* : Hⁿ_G(Y, B) → Hⁿ_G(X, A)`. -/
theorem display_III_1_3_topological_homotopy {f g : EquivariantMap G X Y}
    (H : f.toContinuousMap.Homotopy g.toContinuousMap)
    (hH : ∀ t (a : G) x, H (t, a • x) = a • H (t, x)) :
    (∃ F : (JoinBorel.induced f).Homotopy (JoinBorel.induced g),
      ∀ t z, JoinBorel.proj G Y (F (t, z)) = JoinBorel.proj G X z) ∧
    ∀ (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ x ∈ A, g x ∈ B) (_ : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) (n : ℕ),
      TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (JoinBorel.inducedPair A B f hf) n =
        TopPair.singularCohomologyMap (JoinBorel.inducedPair A B g hg) n := by
  refine ⟨?_, fun hf hg hHA n ↦ JoinBorel.singularCohomologyMap_changePair_eq R k M
    (ContinuousMonoidHom.id G) f.map_smul' g.map_smul' hf hg H hH hHA n⟩
  obtain ⟨F, -, hF⟩ := JoinBorel.exists_homotopy_change (ContinuousMonoidHom.id G)
    f.map_smul' g.map_smul' H hH
  refine ⟨F.cast (JoinBorel.change_id f).symm (JoinBorel.change_id g).symm, fun t z ↦ ?_⟩
  refine (hF t z).trans ?_
  induction z using Quotient.inductionOn with | _ z
  exact congrArg (Quotient.mk _) (MilnorJoin.mapHom_id z.1)

/-- **Homotopy equivalences** (p. 178): if a `G`-map `f : (X, A) → (Y, B)` is a homotopy equivalence
`X → Y` and restricts to a homotopy equivalence `A → B` of the underlying spaces, then
`f^* : Hⁿ_G(Y, B) → Hⁿ_G(X, A)` is an isomorphism. -/
theorem display_III_1_3_topological_equivalence (f : EquivariantMap G X Y)
    (hA : ∀ x ∈ A, f x ∈ B)
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.toContinuousMap)
    (hfA : ∃ e : ContinuousMap.HomotopyEquiv A B, ∀ x : A, (e x : Y) = f x) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (JoinBorel.inducedPair A B f hA) n) :=
  JoinBorel.isIso_inducedPair A B R k M f hA hf hfA n

/-! ### (1.4): the exact sequence of a pair and excision -/

/-- **Display (1.4)** (p. 178): `A_G → X_G` is an embedding, closed if `A` is closed in `X`, and the
sequence `⋯ → Hⁿ_G(X, A) → Hⁿ_G(X) → Hⁿ_G(A) → Hⁿ⁺¹_G(X, A) → ⋯` is exact. -/
theorem display_III_1_4_topological (n : ℕ) :
    Topology.IsEmbedding (JoinBorel.incl A) ∧
      (IsClosed (A : Set X) → IsClosed (Set.range (JoinBorel.incl A))) ∧
      (ShortComplex.mk _ _
        ((JoinBorel.pair A).singularCohomologyπ_comp_singularCohomologyMap R k M n)).Exact ∧
      (ShortComplex.mk _ _ ((JoinBorel.pair A).singularCohomologyMap_comp_singularCohomologyδ
        R k M n (n + 1) rfl)).Exact ∧
      (ShortComplex.mk ((JoinBorel.pair A).singularCohomologyδ R k M n (n + 1) rfl)
        ((JoinBorel.pair A).singularCohomologyπ R k M (n + 1))
        (((JoinBorel.pair A).shortExact_singularCochainComplexShortComplex R k M).δ_comp n (n + 1)
          (by simp))).Exact :=
  ⟨JoinBorel.isEmbedding_incl A, JoinBorel.isClosed_subspaceRange,
    (JoinBorel.pair A).singularCohomology_exact_space R k M n,
    (JoinBorel.pair A).singularCohomology_exact_subspace R k M n (n + 1) rfl,
    (JoinBorel.pair A).singularCohomology_exact_relative R k M n (n + 1) rfl⟩

/-- **Excision** (p. 178): let `V` and `U` be invariant subsets of `X`. If the interiors of `V` and
of `U` cover `X`, then the inclusion induces an isomorphism `Hⁿ_G(X, V) ≅ Hⁿ_G(U, U ∩ V)`. In
particular `Hⁿ_G(X, V) ≅ Hⁿ_G(X ∖ F, V ∖ F)` for `V` open, `F` closed in `X` and `F ⊆ V`. -/
theorem display_III_1_4_topological_excision (V : SubMulAction G X) (n : ℕ) :
    (∀ U : SubMulAction G X, interior (V : Set X) ∪ interior (U : Set X) = Set.univ →
      IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
        (JoinBorel.excisionMap V U) n)) ∧
      ∀ F : SubMulAction G X, IsOpen (V : Set X) → IsClosed (F : Set X) → F ≤ V →
        IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
          (JoinBorel.excisionMap V (subMulActionCompl F)) n) :=
  ⟨fun _ h ↦ JoinBorel.isIso_excisionMap R k M h n,
    fun _ hV hF h ↦ JoinBorel.isIso_excisionMap_compl R k M hV hF h n⟩

end Functor

/-! ### (1.5): products -/

section Products

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A B C D E F : SubMulAction G X}
  {k : Type} [CommRing k]

/-- **Display (1.5)** (p. 178), the product
`Hᵖ_G(X, A; k) ⊗ H^q_G(X, B; k) → Hⁿ_G(X, A ∪ B; k)`, `p + q = n`, `D = A ∪ B`. It is defined if
the chains of `A_G` and `B_G` compute the homology of `(A ∪ B)_G` (`JoinBorel.IsExcisive k A B D`);
see `display_III_1_5_topological_triads` for sufficient conditions. It is mapped to the cup product
in `H*_G(X)`; the image in `H*_G(X, B)` is the product of the image of the first factor in `H*_G(X)`
with the second factor; and for `A ⊆ B` it is this product. -/
theorem display_III_1_5_topological (h : JoinBorel.IsExcisive k A B D) (hB : B ≤ D) {p q n : ℕ}
    (hn : p + q = n) (a : PairCohomology.Group k (JoinBorel.pair A) p)
    (b : PairCohomology.Group k (JoinBorel.pair B) q) :
    PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair D) n
        (JoinBorel.relativeCup h hn a b) =
      cohomologyCup (X := TopCat.of (JoinBorel.Space G X)) hn
        (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) p a)
        (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair B) q b) ∧
    JoinBorel.relOfLE hB n (JoinBorel.relativeCup h hn a b) =
      PairCohomology.cup (P := JoinBorel.pair B) hn
        (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) p a) b ∧
    ∀ hAB : A ≤ B, JoinBorel.relativeCup (JoinBorel.isExcisive_of_le hAB) hn a b =
      PairCohomology.cup (P := JoinBorel.pair B) hn
        (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) p a) b :=
  ⟨JoinBorel.forget_relativeCup h hn a b, JoinBorel.rel_relativeCup h hB hn a b,
    fun hAB ↦ JoinBorel.relativeCup_of_le hAB hn a b⟩

variable (k) in
/-- **The triads of (1.5)** (p. 178): the product is defined for `D = A ∪ B` if `A` and `B` are open
in `A ∪ B`, if `A` and `B` are closed in `A ∪ B` and `A ∩ B ⊆ A` is a `G`-cofibration, and if `A`
and `B` are subcomplexes of a `G`-complex `X`. -/
theorem display_III_1_5_topological_triads (hD : (D : Set X) = (A : Set X) ∪ B) :
    (IsOpen (Subtype.val ⁻¹' (A : Set X) : Set D) → IsOpen (Subtype.val ⁻¹' (B : Set X) : Set D) →
      JoinBorel.IsExcisive k A B D) ∧
    (IsClosed (Subtype.val ⁻¹' (A : Set X) : Set D) →
      IsClosed (Subtype.val ⁻¹' (B : Set X) : Set D) →
      IsGCofibration G (Subtype.val ⁻¹' (B : Set X) : Set A) → JoinBorel.IsExcisive k A B D) ∧
    ∀ K : GCWComplex G (Set.univ : Set X), K.IsSubcomplex (A : Set X) ∅ →
      K.IsSubcomplex (B : Set X) ∅ → JoinBorel.IsExcisive k A B D := by
  refine ⟨JoinBorel.isExcisive_of_isOpen hD, JoinBorel.isExcisive_of_isGCofibration hD,
    fun K hA hB ↦ ?_⟩
  obtain rfl : D = A ⊔ B := SetLike.coe_injective hD
  exact JoinBorel.isExcisive_of_isSubcomplex K hA hB

/-- **Display (1.5)** (p. 178), naturality: let `φ : K → G` be a continuous homomorphism and
`f : Y → X` a map with `f (a y) = φ(a) f(y)` which maps `A'`, `B'`, `D'` to `A`, `B`, `D`. Then
`f^*(a b) = f^*(a) f^*(b)`. For `φ = id` this is naturality for `G`-maps. -/
theorem display_III_1_5_topological_natural {K Y : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    {A' B' D' : SubMulAction K Y} (h : JoinBorel.IsExcisive k A B D)
    (h' : JoinBorel.IsExcisive k A' B' D') (φ : K →ₜ* G) (f : C(Y, X))
    (hf : ∀ (a : K) y, f (a • y) = φ a • f y) (hA : ∀ y ∈ A', f y ∈ A) (hB : ∀ y ∈ B', f y ∈ B)
    (hD : ∀ y ∈ D', f y ∈ D) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (JoinBorel.pair A) p)
    (b : PairCohomology.Group k (JoinBorel.pair B) q) :
    PairLocalization.rel (ModuleCat.of k k) (JoinBorel.changePair D' D φ f hf hD) n
        (JoinBorel.relativeCup h hn a b) =
      JoinBorel.relativeCup h' hn
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.changePair A' A φ f hf hA) p a)
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.changePair B' B φ f hf hB) q b) :=
  (JoinBorel.relativeCup_change h h' φ f hf hA hB hD hn a b).symm

/-- **Display (1.5)** (p. 178), associativity: `(a b) c = a (b c)` in `Hⁿ_G(X, A ∪ B ∪ C; k)`, if
the products are defined and the chains of `A_G`, `B_G` and `C_G` compute the homology of
`(A ∪ B ∪ C)_G` (`JoinBorel.IsExcisiveTriple k A B C D`). The last condition holds if `A`, `B`, `C`
are open in the union and if they are subcomplexes of a `G`-complex `X`. -/
theorem display_III_1_5_topological_assoc :
    (∀ (h₁₂ : JoinBorel.IsExcisive k A B E) (h₁ : JoinBorel.IsExcisive k E C D)
      (h₂₃ : JoinBorel.IsExcisive k B C F) (h₂ : JoinBorel.IsExcisive k A F D)
      (_ : JoinBorel.IsExcisiveTriple k A B C D) {p q r m m' n : ℕ} (hpq : p + q = m)
      (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
      (a : PairCohomology.Group k (JoinBorel.pair A) p)
      (b : PairCohomology.Group k (JoinBorel.pair B) q)
      (c : PairCohomology.Group k (JoinBorel.pair C) r),
      JoinBorel.relativeCup h₁ hmr (JoinBorel.relativeCup h₁₂ hpq a b) c =
        JoinBorel.relativeCup h₂ hpm a (JoinBorel.relativeCup h₂₃ hqr b c)) ∧
    ((D : Set X) = (A : Set X) ∪ B ∪ C → IsOpen (Subtype.val ⁻¹' (A : Set X) : Set D) →
      IsOpen (Subtype.val ⁻¹' (B : Set X) : Set D) →
      IsOpen (Subtype.val ⁻¹' (C : Set X) : Set D) → JoinBorel.IsExcisiveTriple k A B C D) ∧
    ∀ K : GCWComplex G (Set.univ : Set X), K.IsSubcomplex (A : Set X) ∅ →
      K.IsSubcomplex (B : Set X) ∅ → K.IsSubcomplex (C : Set X) ∅ →
        JoinBorel.IsExcisiveTriple k A B C (A ⊔ B ⊔ C) :=
  ⟨fun h₁₂ h₁ h₂₃ h₂ h₃ _ _ _ _ _ _ hpq hmr hqr hpm a b c ↦
    JoinBorel.relativeCup_assoc h₁₂ h₁ h₂₃ h₂ h₃ hpq hmr hqr hpm a b c,
    JoinBorel.isExcisiveTriple_of_isOpen, fun K ↦ JoinBorel.isExcisiveTriple_of_isSubcomplex K⟩

/-- **Display (1.5)** (p. 178), graded commutativity: `b a = (-1)^{pq} a b` for
`a ∈ Hᵖ_G(X, A; k)` and `b ∈ H^q_G(X, B; k)`. -/
theorem display_III_1_5_topological_comm (h : JoinBorel.IsExcisive k A B D) {p q n : ℕ}
    (hn : p + q = n) (hn' : q + p = n) (a : PairCohomology.Group k (JoinBorel.pair A) p)
    (b : PairCohomology.Group k (JoinBorel.pair B) q) :
    JoinBorel.relativeCup h.symm hn' b a =
      ((-1 : ℤ) ^ (p * q)) • JoinBorel.relativeCup h hn a b :=
  JoinBorel.relativeCup_comm h h.symm hn hn' a b

variable (A) in
/-- **The graded algebra `H*_G(X, A; k)`** (p. 178): for `A = B` the product (1.5) is defined for
every invariant subset `A`, it is associative and graded commutative, and if `A` is empty the class
`1 ∈ H⁰_G(X)` gives a unit. -/
theorem display_III_1_5_topological_algebra :
    (∀ {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
      (a : PairCohomology.Group k (JoinBorel.pair A) p)
      (b : PairCohomology.Group k (JoinBorel.pair A) q)
      (c : PairCohomology.Group k (JoinBorel.pair A) r),
      JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hmr
          (JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hpq a b) c =
        JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hpm a
          (JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hqr b c)) ∧
    (∀ {p q n : ℕ} (hn : p + q = n) (hn' : q + p = n)
      (a : PairCohomology.Group k (JoinBorel.pair A) p)
      (b : PairCohomology.Group k (JoinBorel.pair A) q),
      JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hn' b a =
        ((-1 : ℤ) ^ (p * q)) • JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) hn a b) ∧
    ((A : Set X) = ∅ → ∃ e : PairCohomology.Group k (JoinBorel.pair A) 0,
      PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) 0 e = cohomologyOne ∧
      ∀ {q : ℕ} (a : PairCohomology.Group k (JoinBorel.pair A) q),
        JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) (zero_add q) e a = a ∧
          JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) (add_zero q) a e = a) := by
  refine ⟨fun hpq hmr hqr hpm a b c ↦ JoinBorel.relativeCup_assoc _ _ _ _
    (JoinBorel.isExcisiveTriple_self k A) hpq hmr hqr hpm a b c, fun hn hn' a b ↦
      JoinBorel.relativeCup_comm _ _ hn hn' a b, fun hA ↦ ?_⟩
  obtain ⟨e, he⟩ := (display_III_1_2_topological A k hA 0).2 cohomologyOne
  have h₁ {q : ℕ} (a : PairCohomology.Group k (JoinBorel.pair A) q) :
      JoinBorel.relativeCup (JoinBorel.isExcisive_of_le le_rfl) (zero_add q) e a = a := by
    refine (JoinBorel.relativeCup_of_le le_rfl (zero_add q) e a).trans ?_
    exact (congrArg (fun x ↦ PairCohomology.cup (P := JoinBorel.pair A) (zero_add q) x a)
      he).trans (PairCohomology.cup_one _ a)
  refine ⟨e, he, fun {q} a ↦ ⟨h₁ a, ?_⟩⟩
  rw [JoinBorel.relativeCup_comm (JoinBorel.isExcisive_of_le le_rfl)
    (JoinBorel.isExcisive_of_le le_rfl) (zero_add q) (add_zero q) e a, h₁, zero_mul, pow_zero,
    one_smul]

/-- **The module structure over `H*(BG)`** (p. 178): `x y = p_X^*(x) y`, for `x ∈ H*(BG; k)` and
`y ∈ H*_G(X, A; k)`, makes `H*_G(X, A; k)` a graded module over `H*(BG; k)`, and the products (1.5)
are bilinear over `H*(BG; k)`: `(x a) b = x (a b) = (-1)^{|x| |a|} a (x b)`. -/
theorem display_III_1_5_topological_module (h : JoinBorel.IsExcisive k A B D) :
    (∀ {p q n : ℕ} (hn : p + q = n) (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
      (y : PairCohomology.Group k (JoinBorel.pair A) q), JoinBorel.baseAct A hn x y =
        PairCohomology.cup (P := JoinBorel.pair A) hn
          (cohomologyMap (JoinBorel.projHom G X) p x) y) ∧
    (∀ {q : ℕ} (y : PairCohomology.Group k (JoinBorel.pair A) q),
      JoinBorel.baseAct A (zero_add q) cohomologyOne y = y) ∧
    ∀ {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
      (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p),
      (∀ (x' : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) q)
        (y : PairCohomology.Group k (JoinBorel.pair A) r),
        JoinBorel.baseAct A hmr (cohomologyCup hpq x x') y =
          JoinBorel.baseAct A hpm x (JoinBorel.baseAct A hqr x' y)) ∧
      ∀ (a : PairCohomology.Group k (JoinBorel.pair A) q)
        (b : PairCohomology.Group k (JoinBorel.pair B) r),
        JoinBorel.relativeCup h hmr (JoinBorel.baseAct A hpq x a) b =
          JoinBorel.baseAct D hpm x (JoinBorel.relativeCup h hqr a b) ∧
        ∀ {l : ℕ} (hpr : p + r = l) (hql : q + l = n),
          JoinBorel.relativeCup h hql a (JoinBorel.baseAct B hpr x b) =
            ((-1 : ℤ) ^ (p * q)) • JoinBorel.baseAct D hpm x (JoinBorel.relativeCup h hqr a b) :=
  ⟨fun hn x y ↦ JoinBorel.baseAct_apply hn x y, fun y ↦ JoinBorel.baseAct_one _ y,
    fun hpq hmr hqr hpm x ↦
    ⟨fun x' y ↦ JoinBorel.baseAct_cup hpq hmr hqr hpm x x' y, fun a b ↦
      ⟨JoinBorel.relativeCup_cup_left h hpq hmr hqr hpm _ a b, fun hpr hql ↦
        JoinBorel.relativeCup_cup_right h hpr hql hqr hpm _ a b⟩⟩⟩

variable (A) in
/-- **Compatibility with the exact sequence** (p. 178): the maps of the exact sequence (1.4) are
linear over `H*(BG; k)`; for the connecting homomorphism `δ(x b) = (-1)ᵖ x δ(b)`, `x ∈ Hᵖ(BG; k)`.
More generally `δ(a|_A b) = (-1)ᵖ a δ(b)` for `a ∈ Hᵖ_G(X; k)` and `b ∈ H^q_G(A; k)`. -/
theorem display_III_1_5_topological_exact {p q n : ℕ} (h : p + q = n) :
    (∀ (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
      (y : PairCohomology.Group k (JoinBorel.pair A) q),
      PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) n (JoinBorel.baseAct A h x y) =
        cohomologyCup h (cohomologyMap (JoinBorel.projHom G X) p x)
          (PairLocalization.forget (ModuleCat.of k k) (JoinBorel.pair A) q y)) ∧
    (∀ (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
      (y : CohomologyGroup k (TopCat.of (JoinBorel.Space G X)) q),
      cohomologyMap (TopCat.ofHom (JoinBorel.incl A)) n
          (cohomologyCup h (cohomologyMap (JoinBorel.projHom G X) p x) y) =
        cohomologyCup h (cohomologyMap (JoinBorel.projHom G A) p x)
          (cohomologyMap (TopCat.ofHom (JoinBorel.incl A)) q y)) ∧
    ∀ (h' : p + (q + 1) = n + 1) (b : CohomologyGroup k (TopCat.of (JoinBorel.Space G A)) q),
      (∀ x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p,
        PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair A) n
            (cohomologyCup h (cohomologyMap (JoinBorel.projHom G A) p x) b) =
          (-1 : ℤ) ^ p • JoinBorel.baseAct A h' x
            (PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair A) q b)) ∧
      ∀ a : CohomologyGroup k (TopCat.of (JoinBorel.Space G X)) p,
        PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair A) n
            (cohomologyCup h (cohomologyMap (TopCat.ofHom (JoinBorel.incl A)) p a) b) =
          (-1 : ℤ) ^ p • PairCohomology.cup (P := JoinBorel.pair A) h' a
            (PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair A) q b) :=
  ⟨JoinBorel.forget_baseAct A h, JoinBorel.restrict_baseAct A h,
    fun h' b ↦ ⟨fun x ↦ JoinBorel.delta_baseAct A h h' x b, fun a ↦ JoinBorel.delta_cup A h h' a b⟩⟩

/-- **The products (1.5) and the boundary operator** (p. 178): let `(X; A, B)` be an excisive triad
with `D` in place of `A ∪ B`, let `a ∈ Hᵖ_G(A)` and `b ∈ H^q_G(X, B)`, `p + q = n`. The product of
`a` with the restriction of `b` lies in `Hⁿ_G(A, A ∩ B)`. By excision there is exactly one class
`c ∈ Hⁿ_G(D, B)` which restricts to it, and the boundary `Hⁿ_G(D) → Hⁿ⁺¹_G(X, D)` of the image of
`c` is `δ a ⌣ b`. -/
theorem display_III_1_5_topological_boundary {A B D : SubMulAction G X}
    (h : JoinBorel.IsExcisive k A B D) (hA : A ≤ D) {p q n : ℕ} (hn : p + q = n)
    (h' : p + 1 + q = n + 1) (a : CohomologyGroup k (TopCat.of (JoinBorel.Space G A)) p)
    (b : PairCohomology.Group k (JoinBorel.pair B) q) :
    ∃! c : PairCohomology.Group k (JoinBorel.pair (JoinBorel.traceIn D B)) n,
      PairLocalization.rel (ModuleCat.of k k) (JoinBorel.triadMap B hA) n c =
          PairCohomology.cup (P := JoinBorel.pair (JoinBorel.traceIn A B)) hn a
            (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.excisionMap B A) q b) ∧
        PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair D) n
            (PairLocalization.forget (ModuleCat.of k k)
              (JoinBorel.pair (JoinBorel.traceIn D B)) n c) =
          JoinBorel.relativeCup h h'
            (PairLocalization.delta (ModuleCat.of k k) (JoinBorel.pair A) p a) b := by
  have := JoinBorel.isIso_restriction_triad h hA n
  have hb := (ConcreteCategory.isIso_iff_bijective (TopPair.singularCohomologyMap
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (JoinBorel.triadMap B hA) n)).1 this
  obtain ⟨c, hc⟩ := hb.2 (PairCohomology.cup (P := JoinBorel.pair (JoinBorel.traceIn A B)) hn a
    (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.excisionMap B A) q b))
  exact ⟨c, ⟨hc, JoinBorel.delta_forget_eq_relativeCup h hA hn h' a b c hc⟩,
    fun c' hc' ↦ hb.1 (hc'.1.trans hc.symm)⟩

end Products

/-! ### (1.6)–(1.8): restriction -/

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X)

/-- **Display (1.6)** (p. 179): for a subgroup `K` of `G` the restriction
`res^G_K : H*_G(X, A) → H*_K(X, A)` is induced by the map `EK ×_K X → EG ×_G X`,
`[e, x] ↦ [Ei(e), x]`, which lies over `Bi : BK → BG`, `i : K → G` the inclusion. It carries `A_K`
to `A_G`, and it is the composite of `EK ×_K X → EG ×_K X`, `[e, x] ↦ [Ei(e), x]`, with the
projection `EG ×_K X → EG ×_G X`. -/
theorem display_III_1_6_topological (K : Subgroup G) :
    TopPair.Hom.fst (JoinBorel.restrictionPair K A) ≫ JoinBorel.projHom G X =
      JoinBorel.projHom K X ≫
        TopCat.ofHom (classifyingMap (AbelianBundle.subgroupInclusion K)) ∧
    ∀ (e : MilnorJoin K) (x : X),
      TopPair.Hom.fst (JoinBorel.restrictionPair K A) (Quotient.mk _ (e, x)) =
        Quotient.mk _ (MilnorJoin.mapHom (AbelianBundle.subgroupInclusion K) e, x) ∧
      JoinBorel.toSubgroupSpace (Quotient.mk _ (e, x)) =
        (Quotient.mk _ (MilnorJoin.mapHom (AbelianBundle.subgroupInclusion K) e, x) :
          JoinBorel.SubgroupSpace K X) :=
  ⟨JoinBorel.changePair_projHom _ _ _ _ _ _, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **`EG` as a model of `EK`** (p. 179): if `G → G/K` is a numerable `K`-principal bundle, then
`Ei : EK → EG` is a `K`-homotopy equivalence, and `EK ×_K X → EG ×_K X` is a homotopy equivalence
for every `K`-space `X`. The hypothesis holds for the closed subgroups `K` of a compact Lie group
`G`. -/
theorem display_III_1_6_topological_model (K : Subgroup G) :
    (MilnorJoin.IsNumerablePrincipal K G →
      (∃ ψ : EquivariantMap K (MilnorJoin G) (MilnorJoin K),
        EquivariantHomotopic (ψ.comp (JoinBorel.subgroupJoinMap K)) (EquivariantMap.id K _) ∧
        EquivariantHomotopic ((JoinBorel.subgroupJoinMap K).comp ψ) (EquivariantMap.id K _)) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y],
        ∃ e : ContinuousMap.HomotopyEquiv (JoinBorel.Space K Y) (JoinBorel.SubgroupSpace K Y),
          e.toFun = JoinBorel.toSubgroupSpace) ∧
    (CompactSpace G → TopologicalGroup.IsFiniteDimRealLieGroup G → IsClosed (K : Set G) →
      MilnorJoin.IsNumerablePrincipal K G) :=
  ⟨fun hK ↦ ⟨JoinBorel.exists_inverse_subgroupJoinMap hK,
    fun _ ↦ JoinBorel.exists_homotopyEquiv_subgroupModel hK⟩,
    fun _ hG hK ↦ JoinBorel.isNumerablePrincipal_subgroup_of_isClosed hG hK⟩

variable {k : Type} [CommRing k]

/-- **Display (1.7)** (p. 179): `res^G_K(x y) = res^G_K(x) res^G_K(y)` for `x ∈ H*(BG; k)` and
`y ∈ H*_G(X, A; k)`, where `res^G_K = (Bi)^*` on `H*(BG; k)`. -/
theorem display_III_1_7_topological (K : Subgroup G) {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
    (y : PairCohomology.Group k (JoinBorel.pair A) q) :
    PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K A) n
        (JoinBorel.baseAct A h x y) =
      JoinBorel.baseAct (JoinBorel.restrictSub K A) h
        (cohomologyMap (TopCat.ofHom (classifyingMap (AbelianBundle.subgroupInclusion K))) p x)
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K A) q y) :=
  JoinBorel.changePair_baseAct _ _ _ _ _ h x y

/-- **Display (1.7)** (p. 179) for the products (1.5): the restriction to a subgroup is
multiplicative, `res^G_K(a b) = res^G_K(a) res^G_K(b)` for `a ∈ H*_G(X, A; k)` and
`b ∈ H*_G(X, B; k)`. -/
theorem display_III_1_7_topological_products (K : Subgroup G) {A B D : SubMulAction G X}
    (h : JoinBorel.IsExcisive k A B D)
    (h' : JoinBorel.IsExcisive k (JoinBorel.restrictSub K A) (JoinBorel.restrictSub K B)
      (JoinBorel.restrictSub K D)) {p q n : ℕ} (hn : p + q = n)
    (a : PairCohomology.Group k (JoinBorel.pair A) p)
    (b : PairCohomology.Group k (JoinBorel.pair B) q) :
    PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K D) n
        (JoinBorel.relativeCup h hn a b) =
      JoinBorel.relativeCup h' hn
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K A) p a)
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K B) q b) :=
  (JoinBorel.relativeCup_change h h' _ _ _ _ _ _ hn a b).symm

/-- **Display (1.8)** (p. 179): `res^G_L = res^K_L ∘ res^G_K` for subgroups `L ⊆ K` of `G`. -/
theorem display_III_1_8_topological {L K : Subgroup G} (h : L ≤ K) {n : ℕ}
    (y : PairCohomology.Group k (JoinBorel.pair A) n) :
    PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair L A) n y =
      PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPairOfLE h A) n
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.restrictionPair K A) n y) := by
  have h₁ := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (JoinBorel.restrictionPairOfLE h A)
    (JoinBorel.restrictionPair K A) n) y
  rw [JoinBorel.restrictionPair_trans h A] at h₁
  exact h₁

end Restriction

/-! ### (1.9): induction -/

section Induction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)

/-- **Display (1.9)** (p. 179), the homeomorphism
`EG ×_K X ≅ EG ×_G (G ×_K X)`, `[e, x] ↦ [e, [1, x]]`, for every subgroup `K` of a topological group
`G` and every `K`-space `X`. -/
theorem display_III_1_9_topological_homeomorph (X : Type) [TopologicalSpace X] [MulAction K X]
    [ContinuousSMul K X] :
    ∃ e : JoinBorel.SubgroupSpace K X ≃ₜ JoinBorel.Space G (TwistedProduct K X),
      ∀ z : MilnorJoin G × X, e (Quotient.mk _ z) = Quotient.mk _ (z.1, TwistedProduct.mk 1 z.2) :=
  JoinBorel.isInducedSpace_twistedProduct.exists_homeomorph

variable {K} in
/-- **Display (1.9)** (p. 179): let `K` be a subgroup of `G` such that `G → G/K` is a numerable
`K`-principal bundle, for instance a closed subgroup of a compact Lie group, let `X` be a `K`-space
and `A ⊆ X` an invariant subset. The map
`EK ×_K X → EG ×_G (G ×_K X)`, `[e, x] ↦ [Ei(e), [1, x]]`, induces isomorphisms
`r^G_K : Hⁿ_G(G ×_K X, G ×_K A; M) ≅ Hⁿ_K(X, A; M)`, for arbitrary coefficients. Here `G ×_K A` is
the subset of the points `[g, a]`, `a ∈ A`. -/
theorem display_III_1_9_topological (hK : MilnorJoin.IsNumerablePrincipal K G) {X : Type}
    [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] (A : SubMulAction K X)
    {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    (∀ (g : G) (x : X), TwistedProduct.mk g x ∈ JoinBorel.inducedSub
      (⟨fun x ↦ TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩ : C(X, TwistedProduct K X))
        A ↔ x ∈ A) ∧
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      ((JoinBorel.isInducedSpace_twistedProduct (K := K) (X := X)).inductionPair A) n) := by
  refine ⟨fun g x ↦ ?_, JoinBorel.isInducedSpace_twistedProduct.isIso_inductionPair R k M hK A n⟩
  rw [TwistedProduct.mk_eq_smul_mk_one g x]
  exact JoinBorel.isInducedSpace_twistedProduct.mem_inducedSub_iff A g x

variable {K} in
/-- **Display (1.9)** (p. 179), the module structures: `r^G_K(x y) = res^G_K(x) r^G_K(y)` for
`x ∈ H*(BG; k)` and `y ∈ H*_G(G ×_K X, G ×_K A; k)`. -/
theorem display_III_1_9_topological_module {X : Type} [TopologicalSpace X] [MulAction K X]
    [ContinuousSMul K X] (A : SubMulAction K X) {k : Type} [CommRing k] {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
    (y : PairCohomology.Group k (JoinBorel.pair (JoinBorel.inducedSub
      (⟨fun x ↦ TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩ : C(X, TwistedProduct K X))
        A)) q) :
    PairLocalization.rel (ModuleCat.of k k)
        ((JoinBorel.isInducedSpace_twistedProduct (K := K) (X := X)).inductionPair A) n
        (JoinBorel.baseAct _ h x y) =
      JoinBorel.baseAct A h
        (cohomologyMap (TopCat.ofHom (classifyingMap (AbelianBundle.subgroupInclusion K))) p x)
        (PairLocalization.rel (ModuleCat.of k k)
          ((JoinBorel.isInducedSpace_twistedProduct (K := K) (X := X)).inductionPair A) q y) :=
  JoinBorel.changePair_baseAct _ _ _ _ _ h x y

/-- The `G`-map `G ×_K X → X`, `[g, x] ↦ g x`, for a `G`-space `X`: the composite of the
homeomorphism `G ×_K X ≅ G/K × X`, `[g, x] ↦ (gK, g x)`, with the projection. -/
def twistedProjection_III_1_9 (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : EquivariantMap G (TwistedProduct K X) X where
  toFun z := (twistedProdHomeomorph K X z).2
  continuous_toFun := by fun_prop
  map_smul' g z := congrArg Prod.snd (twistedProdHomeomorph_smul K X g z)

/-- The map `G ×_K X → X` sends `[g, x]` to `g x`. -/
theorem twistedProjection_III_1_9_mk (X : Type) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (g : G) (x : X) :
    twistedProjection_III_1_9 K X (TwistedProduct.mk g x) = g • x :=
  congrArg Prod.snd (twistedProdHomeomorph_mk K X g x)

/-- **Display (1.9)** (p. 179), restriction and induction: let `X` be a `G`-space and `A` an
invariant subset. The composite
`H*_G(X, A) → H*_G(G/K × X, G/K × A) ≅ H*_G(G ×_K X, G ×_K A) → H*_K(X, A)` of the map induced by
the projection, of the map induced by `[g, x] ↦ (gK, g x)` and of `r^G_K` is `res^G_K`. The first
two maps are combined in the map of pairs of `[g, x] ↦ g x`; the second statement is the same for
`G/K × X` in place of `G ×_K X`. -/
theorem display_III_1_9_topological_restriction {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (A : SubMulAction G X) :
    (∃ hA : ∀ z ∈ JoinBorel.inducedSub (⟨fun x ↦ TwistedProduct.mk 1 x,
        TwistedProduct.continuous_mk_one⟩ : C(X, TwistedProduct K X)) (JoinBorel.restrictSub K A),
        twistedProjection_III_1_9 K X z ∈ A,
      (JoinBorel.isInducedSpace_twistedProduct (K := K) (X := X)).inductionPair
          (JoinBorel.restrictSub K A) ≫
        JoinBorel.inducedPair _ A (twistedProjection_III_1_9 K X) hA =
          JoinBorel.restrictionPair K A) ∧
    ∃ hA : ∀ z ∈ JoinBorel.inducedSub (⟨fun x ↦ (((1 : G) : G ⧸ K), x), by fun_prop⟩ :
        C(X, (G ⧸ K) × X)) (JoinBorel.restrictSub K A), z.2 ∈ A,
      (JoinBorel.isInducedSpace_prod K).inductionPair (JoinBorel.restrictSub K A) ≫
        JoinBorel.inducedPair _ A ⟨ContinuousMap.snd, fun _ _ ↦ rfl⟩ hA =
          JoinBorel.restrictionPair K A := by
  refine ⟨⟨?_, JoinBorel.inductionPair_comp_inducedPair _ _ (fun x ↦
    (twistedProjection_III_1_9_mk K X 1 x).trans (one_smul G x)) A _⟩,
    ⟨?_, JoinBorel.inductionPair_comp_inducedPair _ _ (fun _ ↦ rfl) A _⟩⟩
  · rintro _ ⟨g, a, ha, rfl⟩
    refine (congrArg (· ∈ A) ((twistedProjection_III_1_9 K X).map_smul g _)).mpr ?_
    refine A.smul_mem g ?_
    exact (congrArg (· ∈ A) ((twistedProjection_III_1_9_mk K X 1 a).trans (one_smul G a))).mpr ha
  · rintro _ ⟨g, a, ha, rfl⟩
    exact A.smul_mem g ha

end Induction

/-! ### (1.10): the Thom isomorphism -/

section Thom

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (V : Type) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [ContinuousSMul G V] (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (k : Type) [CommRing k]

/-- **Display (1.10)** (p. 179), the Thom isomorphism, for a topological group `G`. Let `V` be a
complex representation of `G` of dimension `r` with an invariant norm, with unit disc `DV` and unit
sphere `SV`. There is a class `t ∈ H²ʳ_G(DV × X, SV × X; k)` such that
`Hⁱ_G(X; M) → Hⁱ⁺²ʳ_G(DV × X, SV × X; M)`, `a ↦ pr^*(a) ⌣ t`, is an isomorphism for all `i` and all
`k`-modules `M`. For `M = k` it is linear over `H*_G(X; k)`: `pr^*(a) ⌣ (pr^*(c) ⌣ t)` is the image
of `a ⌣ c`. -/
theorem display_III_1_10_topological {r : ℕ} (hr : finrank ℂ V = r) :
    ∃ t : PairCohomology.Group k (JoinBorel.pair (JoinBorel.sphereSub G X V hV)) (2 * r),
      (∀ (M : ModuleCat.{0} k) (i m : ℕ) (h : i + 2 * r = m),
        Function.Bijective ((JoinBorel.pair (JoinBorel.sphereSub G X V hV)).pullbackCup M
          (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) _ i m h t)) ∧
      ∀ (i j l m m' : ℕ) (hj : j + 2 * r = l) (hi : i + l = m) (hij : i + j = m')
        (hm : m' + 2 * r = m) (a : CohomologyGroup k (TopCat.of (JoinBorel.Space G X)) i)
        (c : CohomologyGroup k (TopCat.of (JoinBorel.Space G X)) j),
        PairCohomology.cup (P := JoinBorel.pair (JoinBorel.sphereSub G X V hV)) hi
            (cohomologyMap (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) i a)
            (PairCohomology.cup (P := JoinBorel.pair (JoinBorel.sphereSub G X V hV)) hj
              (cohomologyMap (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) j c)
              t) =
          PairCohomology.cup (P := JoinBorel.pair (JoinBorel.sphereSub G X V hV)) hm
            (cohomologyMap (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) m'
              (cohomologyCup hij a c)) t := by
  obtain ⟨t, ht⟩ := JoinBorel.exists_bijective_thom_disc G X V hV k (congrArg (2 * ·) hr)
  refine ⟨t, ht, fun i j l m m' hj hi hij hm a c ↦ ?_⟩
  have h₁ := PairCohomology.cup_assoc (P := JoinBorel.pair (JoinBorel.sphereSub G X V hV)) hij hm hj
    hi (cohomologyMap (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) i a)
    (cohomologyMap (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) j c) t
  have h₂ := cohomologyMap_cup (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) hij
    a c
  exact h₁.symm.trans (congrArg (fun z ↦ PairCohomology.cup
    (P := JoinBorel.pair (JoinBorel.sphereSub G X V hV)) hm z t) h₂.symm)

end Thom

/-! ### (1.11): free actions -/

section Free

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- **Display (1.11)** (p. 180): let `X` be a numerable free `G`-space, that is, `X → X/G` is a
numerable `G`-principal bundle. Then `EG ×_G X → X/G`, `[e, x] ↦ G x`, is a homotopy equivalence,
and `(X_G, A_G) → (X/G, A/G)` induces isomorphisms `Hⁿ(X/G, A/G) ≅ Hⁿ_G(X, A)` for every invariant
subset `A` and all coefficients. -/
theorem display_III_1_11_topological (hX : MilnorJoin.IsNumerablePrincipal G X)
    (A : SubMulAction G X) {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
    (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    (∃ e : ContinuousMap.HomotopyEquiv (JoinBorel.Space G X) (MulAction.orbitRel.Quotient G X),
      e.toFun = JoinBorel.toOrbit G X) ∧
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (JoinBorel.toOrbitPair A) n) :=
  ⟨JoinBorel.exists_homotopyEquiv_toOrbit hX, JoinBorel.isIso_toOrbitPair R k M hX A n⟩

/-- **Free actions of compact Lie groups** (p. 180): a free action of a compact Lie group `G` on a
paracompact Hausdorff space is numerable. -/
theorem display_III_1_11_topological_compact [CompactSpace G] [T2Space X] [ParacompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : MilnorJoin.IsNumerablePrincipal G X :=
  JoinBorel.isNumerablePrincipal_of_free hG hfree

/-- **Naturality of (1.11)** (p. 180): for `G`-maps of pairs `f : (X, A) → (Y, B)` the maps
`(X_G, A_G) → (X/G, A/G)` form a commutative square with `f_G` and `f/G`. -/
theorem display_III_1_11_topological_natural (A : SubMulAction G X) (B : SubMulAction G Y)
    (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) :
    JoinBorel.inducedPair A B f hf ≫ JoinBorel.toOrbitPair B =
      JoinBorel.toOrbitPair A ≫ JoinBorel.orbitPairMap A B f hf :=
  JoinBorel.toOrbitPair_naturality A B f hf

/-- **The module structures in (1.11)** (p. 180): let `l : X → EG` be a `G`-map and
`κ : X/G → BG` the induced classifying map of `X → X/G`. Then `κ` corresponds to `p_X : X_G → BG` up
to homotopy, and the isomorphism `c^* : H*(X/G, A/G; k) ≅ H*_G(X, A; k)` satisfies
`c^*(κ^*(x) y) = x c^*(y)` for `x ∈ H*(BG; k)`. -/
theorem display_III_1_11_topological_module (l : EquivariantMap G X (MilnorJoin G))
    (A : SubMulAction G X) {k : Type} [CommRing k] {p q n : ℕ} (h : p + q = n)
    (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
    (y : PairCohomology.Group k (JoinBorel.orbitPair A) q) :
    ((JoinBorel.orbitClassifyingMap l).comp (JoinBorel.toOrbit G X)).Homotopic
        (JoinBorel.proj G X) ∧
      PairLocalization.rel (ModuleCat.of k k) (JoinBorel.toOrbitPair A) n
          (PairCohomology.cup (P := JoinBorel.orbitPair A) h
            (cohomologyMap (TopCat.ofHom (JoinBorel.orbitClassifyingMap l)) p x) y) =
        JoinBorel.baseAct A h x
          (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.toOrbitPair A) q y) :=
  ⟨JoinBorel.homotopic_orbitClassifyingMap l, JoinBorel.toOrbitPair_cup l A h x y⟩

end Free

/-! ### p. 180: trivial actions -/

section Trivial

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x) {k : Type} [CommRing k]

include hX in
omit [ContinuousSMul G X] in
/-- **Trivial actions** (p. 180): if `G` acts trivially on `X`, then `[e, x] ↦ ([e], x)` is a
homeomorphism `X_G ≅ BG × X`. -/
theorem unnumbered_III_1_p180_trivial_topological :
    ∃ e : JoinBorel.Space G X ≃ₜ MilnorJoin.Base G × X,
      ∀ (a : MilnorJoin G) (x : X), e (Quotient.mk _ (a, x)) = (Quotient.mk _ a, x) :=
  ⟨JoinBorel.trivialHomeomorph hX, fun _ _ ↦ rfl⟩

/-- **The Künneth formula for trivial actions** (p. 180): let `G` act trivially on `X` and let
`H*(X; k)` be free and finitely generated in every degree. There is an isomorphism
`φ : H*(BG; k) ⊗ H*(X; k) ≅ H*_G(X; k)`, `φ(u ⊗ v) = p_X^*(u) pr^*(v)`, of algebras over
`H*(BG; k)`: it is linear over `H*(BG; k)`, preserves the unit, and is multiplicative for the
product `(u ⊗ v)(u' ⊗ v') = (-1)^{|v| |u'|} u u' ⊗ v v'`. -/
theorem unnumbered_III_1_p180_kunneth_topological
    (hfree : ∀ q, Module.Free k (CohomologyGroup k (TopCat.of X) q))
    (hfin : ∀ q, Module.Finite k (CohomologyGroup k (TopCat.of X) q)) :
    ∃ φ : (CohomologyRing k (TopCat.of (MilnorJoin.Base G)) ⊗[k] CohomologyRing k (TopCat.of X))
        ≃ₗ[k] CohomologyRing k (TopCat.of (JoinBorel.Space G X)),
      (∀ u v, φ (u ⊗ₜ v) = cohomologyRingMap (JoinBorel.projHom G X) u *
        cohomologyRingMap (TopCat.ofHom (JoinBorel.trivialProj hX)) v) ∧
      φ (1 ⊗ₜ 1) = 1 ∧
      (∀ (a : CohomologyRing k (TopCat.of (MilnorJoin.Base G))) z,
        φ (a • z) = cohomologyRingMap (JoinBorel.projHom G X) a * φ z) ∧
      ∀ (q p : ℕ) (u : CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
        (v : CohomologyGroup k (TopCat.of X) q)
        (u' : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
        (v' : CohomologyRing k (TopCat.of X)),
        φ (u ⊗ₜ cohomologyOf q v) * φ (cohomologyOf p u' ⊗ₜ v') =
          (-1 : ℤ) ^ (p * q) • φ ((u * cohomologyOf p u') ⊗ₜ (cohomologyOf q v * v')) :=
  JoinBorel.exists_kunnethAlgebraEquiv hX hfree hfin

/-- **The Künneth formula for pairs** (p. 180): let `G` act trivially on `X`, let `A ⊆ X` be a
subset, and let `H*(X, A; k)` be free and finitely generated in every degree. Then
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ pr^*(v)`, is
bijective. -/
theorem unnumbered_III_1_p180_kunneth_topological_pairs (A : SubMulAction G X)
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (n : ℕ) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} _ fun pq ↦
      JoinBorel.extensionMap A (fun n ↦ PairLocalization.rel (ModuleCat.of k k)
        (JoinBorel.trivialPair hX A) n) pq.1.1 pq.1.2 n pq.2) :=
  JoinBorel.bijective_trivialKunneth hX A hfree hfin n

omit [ContinuousSMul G X] in
/-- **The Künneth formula for trivial actions and arbitrary spaces `X`** (p. 180): let `k` be a
field and let the homology `H_p(BG; k)` be finite dimensional for every `p`. Then
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, the composite of the cross product with the
isomorphism induced by `X_G ≅ BG × X`, is bijective for every space `X` with trivial action. -/
theorem unnumbered_III_1_p180_kunneth_topological_field (F : Type) [Field F]
    (hG : ∀ p, Module.Finite F (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) p).obj
      (𝟙_ (ModuleCat.{0} F))).obj (TopCat.of (MilnorJoin.Base G)))) (n : ℕ) :
    Function.Bijective ((TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
        (M := 𝟙_ (ModuleCat.{0} F)) (JoinBorel.trivialIso hX).hom n).hom ∘ₗ
      Volovikov.kunnethCup F (TopCat.of (MilnorJoin.Base G)) (TopCat.of X) n) :=
  JoinBorel.bijective_kunnethCup_trivial hX F hG n

end Trivial

/-! ### (1.12)–(1.15): cohomology extensions of the fibre -/

section Extensions

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X) {k : Type}
  [CommRing k]

/-- **The inclusions of the fibre** (p. 180): for `e ∈ EG` let `j_e : (X, A) → (X_G, A_G)`,
`x ↦ [e, x]`. Any two of these maps are homotopic as maps of pairs, so that
`j_e^* : Hⁿ_G(X, A; k) → Hⁿ(X, A; k)` does not depend on `e`. -/
theorem unnumbered_III_1_p180_fibre_topological (e e' : MilnorJoin G) :
    (∀ x : X, TopPair.Hom.fst (JoinBorel.fiberAt A e) x = Quotient.mk _ (e, x)) ∧
    (∃ F : C(unitInterval × X, JoinBorel.Space G X), (∀ x, F (0, x) = Quotient.mk _ (e, x)) ∧
      (∀ x, F (1, x) = Quotient.mk _ (e', x)) ∧
      ∀ t, ∀ x ∈ A, F (t, x) ∈ Set.range (JoinBorel.incl A)) ∧
    ∀ n, TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (JoinBorel.fiberAt A e) n = TopPair.singularCohomologyMap (JoinBorel.fiberAt A e') n := by
  refine ⟨fun _ ↦ rfl, ?_, JoinBorel.singularCohomologyMap_fiberAt_eq' A e e'⟩
  have := Lashof.contractible G
  let δ : Path e e' := (PathConnectedSpace.joined _ _).somePath
  refine ⟨⟨fun z ↦ Quotient.mk _ (δ z.1, z.2), continuous_quotient_mk'.comp (by fun_prop)⟩,
    fun x ↦ ?_, fun x ↦ ?_, fun t x hx ↦ ⟨Quotient.mk _ (δ t, ⟨x, hx⟩), rfl⟩⟩
  · exact congrArg (fun a ↦ Quotient.mk _ (a, x)) δ.source
  · exact congrArg (fun a ↦ Quotient.mk _ (a, x)) δ.target

/-- **Definition (1.12)** (p. 180): a *cohomology extension of the fibre* consists of `k`-linear
maps `t : Hⁿ(X, A; k) → Hⁿ_G(X, A; k)` with `j_e^* t = id` (`JoinBorel.IsFiberExtension A e t`).
The notion does not depend on `e ∈ EG`. -/
theorem definition_III_1_12_topological (e : MilnorJoin G)
    (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (JoinBorel.pair A) n) :
    JoinBorel.IsFiberExtension A e t ↔ ∀ (e' : MilnorJoin G) (n : ℕ) (v : pairCohomology A k n),
      PairLocalization.rel (ModuleCat.of k k) (JoinBorel.fiberAt A e') n (t n v) = v :=
  ⟨fun h e' ↦ (JoinBorel.isFiberExtension_congr A e e' t).1 h, fun h ↦ h e⟩

/-- **Display (1.13)** (p. 180): the map
`φ_t : Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)`, `p + q = n`, is
`φ_t(u ⊗ v) = p_X^*(u) ⌣ t(v)`, and it is linear over `H*(BG; k)`:
`φ_t(x u ⊗ v) = x φ_t(u ⊗ v)`. -/
theorem display_III_1_13_topological
    (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (JoinBorel.pair A) n) :
    (∀ (p q n : ℕ) (h : p + q = n) (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
      (v : pairCohomology A k q), JoinBorel.extensionMap A t p q n h (u ⊗ₜ v) =
        JoinBorel.baseAct A h u (t q v)) ∧
    ∀ {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
      (x : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
      (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) q) (v : pairCohomology A k r),
      JoinBorel.extensionMap A t m r n hmr (cohomologyCup hpq x u ⊗ₜ v) =
        JoinBorel.baseAct A hpm x (JoinBorel.extensionMap A t q r m' hqr (u ⊗ₜ v)) :=
  ⟨JoinBorel.extensionMap_tmul A t, fun hpq hmr hqr hpm x u v ↦
    JoinBorel.extensionMap_baseAct A t hpq hmr hqr hpm x u v⟩

variable {A} {e : MilnorJoin G}
  {t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (JoinBorel.pair A) n}

/-- **Proposition (1.14)** (p. 181), the Leray–Hirsch theorem, for a topological group `G`, a pair
`(X, A)` and a commutative ring `k`: let `H^q(X, A; k)` be free and finitely generated for every
`q`, and let `t` be a cohomology extension of the fibre. Then
`φ_t : ⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)` is bijective for every `n`. -/
theorem proposition_III_1_14_topological (ht : JoinBorel.IsFiberExtension A e t)
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (n : ℕ) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} _
      fun pq ↦ JoinBorel.extensionMap A t pq.1.1 pq.1.2 n pq.2) :=
  JoinBorel.bijective_extensionMap ht hfree hfin n

/-- **Proposition (1.14)** (p. 181) for the total cohomology: `φ_t` is an isomorphism
`H*(BG; k) ⊗ H*(X, A; k) ≅ H*_G(X, A; k)` of modules over the graded ring `H*(BG; k)`. -/
theorem proposition_III_1_14_topological_total (ht : JoinBorel.IsFiberExtension A e t)
    (hfree : ∀ q, Module.Free k (pairCohomology A k q))
    (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := JoinBorel.pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (JoinBorel.projHom G X)
    ∃ φ : (CohomologyRing k (TopCat.of (MilnorJoin.Base G)) ⊗[k] ⨁ q, pairCohomology A k q)
        ≃ₗ[CohomologyRing k (TopCat.of (MilnorJoin.Base G))]
          PairCohomology.Total k (JoinBorel.pair A),
      ∀ (p q n : ℕ) (h : p + q = n) (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
        (v : pairCohomology A k q),
        φ (cohomologyOf p u ⊗ₜ DirectSum.lof k ℕ (fun q ↦ pairCohomology A k q) q v) =
          PairCohomology.of n (JoinBorel.baseAct A h u (t q v)) :=
  JoinBorel.exists_extensionEquiv ht hfree hfin

variable (A e) in
/-- **Display (1.15)** (p. 181): `(X, A)` is *totally nonhomologous to zero* in `(X_G, A_G)` if
`j_e^* : H*_G(X, A; k) → H*(X, A; k)` is surjective. If this holds and `H*(X, A; k)` is a free
module, or more generally a projective module, then there is a cohomology extension of the fibre.
Conversely `j_e^*` is surjective if there is such an extension. -/
theorem display_III_1_15_topological :
    ((∀ q, Module.Projective k (pairCohomology A k q)) →
      (∀ n, Function.Surjective
        (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.fiberAt A e) n)) →
      ∃ t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (JoinBorel.pair A) n,
        JoinBorel.IsFiberExtension A e t) ∧
    ∀ t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (JoinBorel.pair A) n,
      JoinBorel.IsFiberExtension A e t →
        ∀ n, Function.Surjective
          (PairLocalization.rel (ModuleCat.of k k) (JoinBorel.fiberAt A e) n) :=
  ⟨fun hproj h ↦ JoinBorel.exists_isFiberExtension hproj h, fun _ ht n ↦ ht.surjective n⟩

end Extensions

end TomDieck
