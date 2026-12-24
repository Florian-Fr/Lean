module

public import TomDieck.ChapterII.Section9StableTheories
public import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange
public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory
public import TopComb.EquivariantHomotopy.StableCohomotopy.PairCohomologyMackeyStructure

/-!
# tom Dieck, Chapter II: stable cohomotopy, further gradings, Mackey structures for pairs

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987.

* (6.8), p. 144–146: stable equivariant cohomotopy is a stable equivariant cohomology theory.
* p. 145: theories which are graded over `RO(G)`, and over `ℤ` with the augmentation
  `V ↦ dim_ℝ V`.
* p. 163 and (9.16), Exercise 5, p. 168: the canonical Mackey structure for pairs `(X, A)` of
  `G`-spaces, and the additivity of the theories `h[S]`.

The group `G` is finite, with the discrete topology where a topology is needed.

* The cohomology theory of the first item is graded over `R(G) × ℤ`. In the degree `V - U` of
  complex representations with trivial real summands its group is `ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`.
* A theory which is graded over `R(G) × ℤ` gives a theory which is graded over `RO(G)` or over `ℤ`:
  the group in the degree `b` is the direct sum of the groups in the degrees over `b`. A theory
  whose groups in the degree `b` are single groups of the given theory needs natural isomorphisms
  between the groups in degrees with the same image. `theory_II_6_8_gradings_condition` gives a
  necessary condition: if `V` and `W` have the same image in the group of degrees, then
  `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)` for all `a` and `X`, naturally in `X`. For the grading over `ℤ` the
  condition concerns all representations `V`, `W` of the same dimension.
* The groups of a pair `(X, A)` are the groups of the mapping cone `C(A⁺ → X⁺)`, where `A⁺` and `X⁺`
  belong to the category of pointed `G`-spaces on which the theory is defined; this category is
  closed under isomorphisms. If `A ⊂ X` is a closed `G`-cofibration, then `C(A⁺ → X⁺) → X/A` is a
  homotopy equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.GTopPair Limits

universe u v w t

namespace TomDieck

/-! ### Stable cohomotopy, p. 144–146 -/

section StableCohomotopy

/-- **Stable equivariant cohomotopy is a stable equivariant cohomology theory**, (6.8): the groups
`ω_Gᵃ(X; Y)`, `a ∈ R(G) × ℤ`, for a pointed `G`-space `Y`. -/
def theory_II_6_8_cohomology {G : Type v} [Group G] [Finite G]
    (C : ObjectProperty (PointedGSpace.{u} G)) (Y : PointedGSpace.{u} G) :
    StableCohomologyTheory.{u, v, max u v} C (repRing ℂ G × ℤ) :=
  stableCohomotopyTheory C Y

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (Y : PointedGSpace.{u} G)

omit [Finite G] in
theorem cohomotopy_II_6_8_degree (U₀ V₀ : ComplexRep G) (m n : ℕ) :
    DegreePair.degree (⟨⟨U₀, m⟩, ⟨V₀, n⟩⟩ : DegreePair G) =
      -(V₀.repClass - U₀.repClass, (n : ℤ) - m) := by
  rw [Prod.neg_mk, neg_sub, neg_sub]
  rfl

/-- **The groups of the theory**: for `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` the group in the degree
`(V₀ - U₀, n - m)` is isomorphic to `ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`, naturally in `X`. -/
theorem theory_II_6_8_cohomology_groups (U₀ V₀ : ComplexRep G) (m n : ℕ) :
    ∃ θ : ∀ X : C.FullSubcategory,
      ((theory_II_6_8_cohomology C Y).h
          (V₀.repClass - U₀.repClass, (n : ℤ) - m)).obj (.op X) ≃+
        StableClasses (suspBase (U₀ × TrivialRep G m) X.obj.smul_pt)
          (suspBase (V₀ × TrivialRep G n) Y.smul_pt),
      ∀ {X X' : C.FullSubcategory} (f : X ⟶ X') z,
        θ X (((theory_II_6_8_cohomology C Y).h _).map f.op z) =
          classesComap (⟨⟨U₀, m⟩, ⟨V₀, n⟩⟩ : DegreePair G) f.hom (θ X' z) :=
  ⟨stableCohomotopyTheoryEquiv Y ⟨⟨U₀, m⟩, ⟨V₀, n⟩⟩ (cohomotopy_II_6_8_degree U₀ V₀ m n),
    stableCohomotopyTheoryEquiv_map Y _ (cohomotopy_II_6_8_degree U₀ V₀ m n)⟩

/-- **The integral degrees**: the group in the degree `(0, n)` is
`ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)`, p. 140–141, naturally in `X`. -/
theorem theory_II_6_8_cohomology_integral (n : ℤ) : ∃ θ : ∀ X : C.FullSubcategory,
    GradedStableClasses X.obj.smul_pt Y.smul_pt (-n) ≃+
      ((theory_II_6_8_cohomology C Y).h ((theory_II_6_8_cohomology C Y).ι n)).obj (.op X),
    ∀ {X X' : C.FullSubcategory} (f : X ⟶ X') z,
      θ X (gradedMapHom (map f.hom) (.id G Y.pt) (-n) z) =
        ((theory_II_6_8_cohomology C Y).h
          ((theory_II_6_8_cohomology C Y).ι n)).map f.op (θ X' z) :=
  ⟨stableCohomotopyTheoryIntEquiv Y n, stableCohomotopyTheoryIntEquiv_map Y n⟩

end StableCohomotopy

/-! ### The gradings over `RO(G)` and over `ℤ`, p. 145 -/

section Gradings

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}

variable (G) in
/-- **The homomorphisms from `R(G) × ℤ` to `RO(G)` and to `ℤ`**, p. 145. The first one maps a
complex representation to the underlying real representation and `1 ∈ ℤ` to the trivial
representation `ℝ`; the second one is given by `V ↦ dim_ℝ V` and the identity of `ℤ`, and it is
the composition of the first one with the dimension `RO(G) → ℤ`. -/
theorem display_II_6_gradings :
    (∀ V : ComplexRep G, gradingToReal G (V.repClass, 0) = realClass (G := G) V) ∧
      (∀ n : ℤ, gradingToReal G (0, n) = n • realClass (TrivialRep G 1)) ∧
      (∀ V : ComplexRep G, gradingToInt G (V.repClass, 0) = Module.finrank ℝ V) ∧
      (∀ n : ℤ, gradingToInt G (0, n) = n) ∧
      ∀ a, realDimension G (gradingToReal G a) = gradingToInt G a :=
  ⟨gradingToReal_repClass, gradingToReal_int, fun V ↦ by
    rw [gradingToInt_repClass, finrank_real_of_complex, Nat.cast_mul, Nat.cast_ofNat],
    gradingToInt_int, realDimension_gradingToReal⟩

/-- **The homology theory with the grading over `RO(G)`** which belongs to a theory with the
grading over `R(G) × ℤ`. The group in the degree `b` is the direct sum of the groups in the degrees
over `b`. -/
def theory_II_6_8_gradingRO (T : definition_II_6_8.{u, v, max w v} C (repRing ℂ G × ℤ)) :
    definition_II_6_8.{u, v, max w v} C (repRing ℝ G) :=
  T.pushGrading (gradingToReal G)

/-- **The homology theory with the grading over `ℤ`** and the augmentation `V ↦ dim_ℝ V`. -/
def theory_II_6_8_gradingInt (T : definition_II_6_8.{u, v, max w v} C (repRing ℂ G × ℤ)) :
    definition_II_6_8.{u, v, max w v} C ℤ :=
  T.pushGrading (gradingToInt G)

/-- **The cohomology theory with the grading over `RO(G)`**. -/
def theory_II_6_8_cohomology_gradingRO
    (T : StableCohomologyTheory.{u, v, max w v} C (repRing ℂ G × ℤ)) :
    StableCohomologyTheory.{u, v, max w v} C (repRing ℝ G) :=
  T.pushGrading (gradingToReal G)

/-- **The cohomology theory with the grading over `ℤ`** and the augmentation `V ↦ dim_ℝ V`. -/
def theory_II_6_8_cohomology_gradingInt
    (T : StableCohomologyTheory.{u, v, max w v} C (repRing ℂ G × ℤ)) :
    StableCohomologyTheory.{u, v, max w v} C ℤ :=
  T.pushGrading (gradingToInt G)

variable {A : Type t} [AddCommGroup A] (V W : ComplexRep G)

/-- **A necessary condition for a grading**, homology: if `V` and `W` have the same image in the
group of degrees, then there are isomorphisms `h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)`, natural in `X`. For the
grading over `ℤ` with the augmentation this concerns all `V` and `W` of the same dimension. -/
theorem theory_II_6_8_gradings_condition (T : definition_II_6_8.{u, v, w} C A)
    (hC : IsSuspensionStable C) (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) :
    ∃ θ : ∀ X : C.FullSubcategory, (T.h a).obj (hC.obj V X) ≃+ (T.h a).obj (hC.obj W X),
      ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
        θ Y ((T.h a).map (suspHom hC V f) z) =
          (T.h a).map (suspHom hC W f) (θ X z) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + T.ρ V.repClass := ⟨a - T.ρ V.repClass, (sub_add_cancel _ _).symm⟩
  exact ⟨fun X ↦ (T.compareSpheres V W h b X _ _).addCommGroupIsoToAddEquiv, fun f z ↦
    ConcreteCategory.congr_hom (T.compareSpheres_naturality V W h b f
      (hC.obj V _).property (hC.obj W _).property (hC.obj V _).property (hC.obj W _).property) z⟩

/-- **A necessary condition for a grading**, cohomology; see `theory_II_6_8_gradings_condition`. -/
theorem theory_II_6_8_cohomology_gradings_condition (T : StableCohomologyTheory.{u, v, w} C A)
    (hC : IsSuspensionStable C) (h : T.ρ V.repClass = T.ρ W.repClass) (a : A) :
    ∃ θ : ∀ X : C.FullSubcategory,
        (T.h a).obj (.op (hC.obj V X)) ≃+ (T.h a).obj (.op (hC.obj W X)),
      ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
        θ X ((T.h a).map (suspHom hC V f).op z) = (T.h a).map (suspHom hC W f).op (θ Y z) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + T.ρ V.repClass := ⟨a - T.ρ V.repClass, (sub_add_cancel _ _).symm⟩
  exact ⟨fun X ↦ (T.compareSpheres V W h b X _ _).addCommGroupIsoToAddEquiv, fun f z ↦
    ConcreteCategory.congr_hom (T.compareSpheres_naturality V W h b f
      (hC.obj V _).property (hC.obj W _).property (hC.obj V _).property (hC.obj W _).property) z⟩

end Gradings

/-! ### Mackey structures for pairs, p. 163 and Exercise 5 of (9.16) -/

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  (hC : IsTransferStable C) {A : Type*} [AddCommGroup A] {P : GTopPair G}

section Homology

variable {T : definition_II_6_8.{u, u, w} C A} (μ : definition_II_9_mackeyStructure_stable hC T)

/-- **The transfer `f^! : h_a(S' × X, S' × A) → h_a(S × X, S × A)`** of a Mackey structure, p. 163,
for a map `f : S → S'` of finite `G`-sets and a pair `(X, A)`. -/
def display_II_9_pairTransfer {S S' : Action FintypeCat.{u} G} (f : S ⟶ S') (hP : IsPairIn C P)
    (a : A) : (T.h a).obj (pairObj hC (hP.setProd hC S'.V)) ⟶
      (T.h a).obj (pairObj hC (hP.setProd hC S.V)) := μ.pairTransfer hC f hP a

/-- **The Mackey functor `S ↦ h_a(S × X, S × A)`** of a pair `(X, A)` and a Mackey structure on a
stable equivariant homology theory, p. 163. -/
def display_II_9_mackeyFunctor_pair (hP : IsPairIn C P) (a : A) : MackeyFunctor.{u, w, u} G :=
  μ.pairMackeyFunctor hC hP a

/-- In the Mackey functor of a pair the covariant part is induced by the maps
`f × id : S × X → S' × X`, and the contravariant part consists of the transfers. -/
theorem display_II_9_mackeyFunctor_pair_maps {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (hP : IsPairIn C P) (a : A) :
    (∀ x, (display_II_9_mackeyFunctor_pair hC μ hP a).push f x =
        (T.h a).map (pairObjMap hC (hP.setProd hC S.V) (hP.setProd hC S'.V)
          (setProdPush (BurnsideCat.toHom f) P)) x) ∧
      ∀ x, (display_II_9_mackeyFunctor_pair hC μ hP a).pull f x =
        display_II_9_pairTransfer hC μ f hP a x :=
  ⟨μ.pairMackeyFunctor_push hC f hP a, μ.pairMackeyFunctor_pull hC f hP a⟩

/-- **The transfers are transformations of homology theories on pairs**, p. 163: they are natural in
the pair, and they commute with the homomorphisms `∂ : h_{a+1}(X, A) → h_a(A)`. On `(X, A)` and on
`A` they correspond to the transformations `h[S'] → h[S]` of theories on pointed `G`-spaces. -/
theorem display_II_9_pairTransfer_natural {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (hP : IsPairIn C P) (a : A) :
    (∀ {Q : GTopPair G} (hQ : IsPairIn C Q) (k : P ⟶ Q),
      display_II_9_pairTransfer hC μ f hP a ≫ (T.h a).map
          (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)) =
        (T.h a).map
            (pairObjMap hC (hP.setProd hC S'.V) (hQ.setProd hC S'.V) (setProdMap S'.V k)) ≫
          display_II_9_pairTransfer hC μ f hQ a) ∧
      display_II_9_pairTransfer hC μ f hP (a + T.ι 1) ≫
          T.boundaryOfPair hC (hP.setProd hC S.V) a =
        T.boundaryOfPair hC (hP.setProd hC S'.V) a ≫ μ.pairSubTransfer hC f hP a ∧
      display_II_9_pairTransfer hC μ f hP a ≫ (T.h a).map (pairIso hC S.V hP).hom =
        (T.h a).map (pairIso hC S'.V hP).hom ≫ ((μ.transfer f).t a).app (pairObj hC hP) ∧
      μ.pairSubTransfer hC f hP a ≫ (T.h a).map (pairSubIso hC S.V hP).hom =
        (T.h a).map (pairSubIso hC S'.V hP).hom ≫ ((μ.transfer f).t a).app (pairSubObj hP) := by
  refine ⟨fun hQ k ↦ μ.pairTransfer_naturality hC f hP hQ k a, μ.pairTransfer_boundary hC f hP a,
    ?_, ?_⟩
  · exact (Iso.eq_comp_inv ((T.h a).mapIso (pairIso hC S.V hP))).1 (Category.assoc _ _ _).symm
  · exact (Iso.eq_comp_inv ((T.h a).mapIso (pairSubIso hC S.V hP))).1 (Category.assoc _ _ _).symm

/-- **Exercise II(9.16), 5**, p. 168, for homology and pairs `(X, A)`: the Mackey functor
`S ↦ h_a(S × X, S × A)` of the canonical Mackey structure. -/
def exercise_II_9_16_5_homology_pair (T : definition_II_6_8.{u, u, w} C A) (hP : IsPairIn C P)
    (a : A) : MackeyFunctor.{u, w, u} G :=
  display_II_9_mackeyFunctor_pair hC (exercise_II_9_16_5_homology hC T) hP a

/-- **The theories `h[S]` are additive** if `h` is additive, p. 146 and p. 163. -/
theorem display_II_9_additive (hT : T.IsAdditive) (S : Type u) [MulAction G S] [Finite S] :
    (T.smashSet hC S).IsAdditive := T.isAdditive_smashSet hC hT S

/-- The theories `X ↦ ω_aᴳ(K; S⁺ ∧ X)` for a compact pointed `G`-space `K` are additive. -/
theorem display_II_9_additive_stableHomotopy (K : PointedGSpace.{u} G) [CompactSpace K]
    (S : Type u) [MulAction G S] [Finite S] :
    ((theory_II_6_8 C K).smashSet hC S).IsAdditive :=
  (theory_II_6_8 C K).isAdditive_smashSet hC (additive_II_6 C K) S

end Homology

section Cohomology

variable {T : StableCohomologyTheory.{u, u, w} C A}
  (μ : definition_II_9_mackeyStructure_stableCohomology hC T)

/-- **The transfer `f_! : h^a(S × X, S × A) → h^a(S' × X, S' × A)`** of a Mackey structure on a
cohomology theory, p. 163, for a map `f : S → S'` of finite `G`-sets and a pair `(X, A)`. -/
def display_II_9_pairTransfer_cohomology {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (hP : IsPairIn C P) (a : A) : (T.h a).obj (.op (pairObj hC (hP.setProd hC S.V))) ⟶
      (T.h a).obj (.op (pairObj hC (hP.setProd hC S'.V))) := μ.pairTransfer hC f hP a

/-- **The Mackey functor `S ↦ h^a(S × X, S × A)`** of a pair `(X, A)` and a Mackey structure on a
stable equivariant cohomology theory, p. 163. -/
def display_II_9_mackeyFunctor_pairCohomology (hP : IsPairIn C P) (a : A) :
    MackeyFunctor.{u, w, u} G := μ.pairMackeyFunctor hC hP a

/-- In the Mackey functor of a pair the contravariant part is induced by the maps
`f × id : S × X → S' × X`, and the covariant part consists of the transfers. -/
theorem display_II_9_mackeyFunctor_pairCohomology_maps {S S' : Action FintypeCat.{u} G}
    (f : S ⟶ S') (hP : IsPairIn C P) (a : A) :
    (∀ x, (display_II_9_mackeyFunctor_pairCohomology hC μ hP a).pull f x =
        (T.h a).map (pairObjMap hC (hP.setProd hC S.V) (hP.setProd hC S'.V)
          (setProdPush (BurnsideCat.toHom f) P)).op x) ∧
      ∀ x, (display_II_9_mackeyFunctor_pairCohomology hC μ hP a).push f x =
        display_II_9_pairTransfer_cohomology hC μ f hP a x :=
  ⟨μ.pairMackeyFunctor_pull hC f hP a, μ.pairMackeyFunctor_push hC f hP a⟩

/-- **The transfers are transformations of cohomology theories on pairs**, p. 163: they are natural
in the pair, and they commute with the homomorphisms `δ : h^a(A) → h^{a+1}(X, A)`. On `(X, A)` and
on `A` they correspond to the transformations `h[S] → h[S']` of theories on pointed `G`-spaces. -/
theorem display_II_9_pairTransfer_cohomology_natural {S S' : Action FintypeCat.{u} G} (f : S ⟶ S')
    (hP : IsPairIn C P) (a : A) :
    (∀ {Q : GTopPair G} (hQ : IsPairIn C Q) (k : P ⟶ Q),
      display_II_9_pairTransfer_cohomology hC μ f hQ a ≫ (T.h a).map
          (pairObjMap hC (hP.setProd hC S'.V) (hQ.setProd hC S'.V) (setProdMap S'.V k)).op =
        (T.h a).map
            (pairObjMap hC (hP.setProd hC S.V) (hQ.setProd hC S.V) (setProdMap S.V k)).op ≫
          display_II_9_pairTransfer_cohomology hC μ f hP a) ∧
      μ.pairSubTransfer hC f hP a ≫ T.coboundaryOfPair hC (hP.setProd hC S'.V) a =
        T.coboundaryOfPair hC (hP.setProd hC S.V) a ≫
          display_II_9_pairTransfer_cohomology hC μ f hP (a + T.ι 1) ∧
      (T.h a).map (pairIso hC S.V hP).hom.op ≫ display_II_9_pairTransfer_cohomology hC μ f hP a =
        ((μ.transfer f).t a).app (.op (pairObj hC hP)) ≫
          (T.h a).map (pairIso hC S'.V hP).hom.op ∧
      (T.h a).map (pairSubIso hC S.V hP).hom.op ≫ μ.pairSubTransfer hC f hP a =
        ((μ.transfer f).t a).app (.op (pairSubObj hP)) ≫
          (T.h a).map (pairSubIso hC S'.V hP).hom.op :=
  ⟨fun hQ k ↦ μ.pairTransfer_naturality hC f hP hQ k a, μ.pairTransfer_coboundary hC f hP a,
    Iso.hom_inv_id_assoc ((T.h a).mapIso (pairIso hC S.V hP).op) _,
    Iso.hom_inv_id_assoc ((T.h a).mapIso (pairSubIso hC S.V hP).op) _⟩

/-- **Exercise II(9.16), 5**, p. 168, for cohomology and pairs `(X, A)`: the Mackey functor
`S ↦ h^a(S × X, S × A)` of the canonical Mackey structure. -/
def exercise_II_9_16_5_cohomology_pair (T : StableCohomologyTheory.{u, u, w} C A)
    (hP : IsPairIn C P) (a : A) : MackeyFunctor.{u, w, u} G :=
  display_II_9_mackeyFunctor_pairCohomology hC (exercise_II_9_16_5_cohomology hC T) hP a

/-- **The theories `h[S]` are additive** if the cohomology theory `h` is additive: if `h` takes
wedges to products, then so does `X ↦ h(S⁺ ∧ X)`. -/
theorem display_II_9_additive_cohomology
    (hT : ∀ (a : A) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
      Function.Bijective fun (x : (T.h a).obj (.op ⟨_, hX⟩)) (j : J) ↦
        (T.h a).map (Quiver.Hom.op (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) :
          X j ⟶ ⟨_, hX⟩)) x)
    (S : Type u) [MulAction G S] [Finite S] (a : A) (J : Type u) (X : J → C.FullSubcategory)
    (hX : C (wedge fun j ↦ (X j).obj)) :
    Function.Bijective fun (x : ((T.smashSet hC S).h a).obj (.op ⟨_, hX⟩)) (j : J) ↦
      ((T.smashSet hC S).h a).map (Quiver.Hom.op (ObjectProperty.homMk
        (wedgeIncl (fun j ↦ (X j).obj) j) : X j ⟶ ⟨_, hX⟩)) x :=
  T.bijective_wedge_smashSet hC hT S a J X hX

end Cohomology

end TomDieck
