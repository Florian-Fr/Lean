module

public import TopComb.SerreCollapse.LocalProductTower
public import TopComb.RelativeLerayHirsch.Borel
public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Relative

/-!
# Extension of invariant classes over the one-skeleton

Let `G` be a discrete group, `F` a `G`-space and `A ⊆ F` an invariant subset. A cohomology class of
`(F, A)` that is invariant under `G` extends to the part of the Borel pair `(F_G, A_G)` over the
one-skeleton of `BG` (`TopComb.exists_extension_oneSkeleton`).

The proof uses the barycentric coordinates of Milnor's model of `EG`, whose vertices are the pairs
`(i, g)`, `i ∈ ℕ`, `g ∈ G`. Over the points of the one-skeleton with a coordinate greater than `1/2`
the label of this vertex, and over the points outside the vertices the label of the vertex with
smaller index, give trivialisations of the bundle. They differ by a locally constant map to `G`, so
the two extensions of an invariant class agree on the intersection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti RelCWComplex AlgebraicTopology

namespace TopComb

/-! ### Invariant classes and locally constant translations -/

section Invariant

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [Field k]

/-- The translation `f ↦ g f` of the pair `(F, A)`. -/
def smulPairMap (g : G) : TopPair.ofSubset (X := of F) (A : Set F) ⟶
    TopPair.ofSubset (X := of F) (A : Set F) :=
  TopPair.ofSubsetMap (ofHom ⟨fun f ↦ g • f, continuous_const_smul g⟩) fun _ h ↦ A.smul_mem g h

@[simp]
theorem smulPairMap_fst_apply (g : G) (f : F) :
    @Eq F (TopPair.Hom.fst (smulPairMap A g) f) (g • f) :=
  TopPair.ofSubsetMap_fst_apply ..

/-- A class of `(F, A)` is invariant if all translations fix it. -/
def IsInvariantClass {n : ℕ} (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) n) : Prop :=
  ∀ g : G, TopPair.singularCohomologyMap (smulPairMap A g) n u = u

/-- Two maps of pairs to `(F, A)` that differ by a locally constant map to `G` have the same effect
on an invariant class. -/
theorem singularCohomologyMap_eq_of_isInvariantClass {P : TopPair.{0}}
    (φ ψ : P ⟶ TopPair.ofSubset (X := of F) (A : Set F)) (h : P.fst → G) (hh : IsLocallyConstant h)
    (hφ : ∀ x, @Eq F (TopPair.Hom.fst φ x) (h x • show F from TopPair.Hom.fst ψ x)) {n : ℕ}
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n} (hu : IsInvariantClass A u) :
    TopPair.singularCohomologyMap φ n u = TopPair.singularCohomologyMap ψ n u := by
  let Q : G → TopPair.{0} := fun _ ↦ TopPair.ofSubset (X := of F) (A : Set F)
  have hc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {h : X → G}
      (hh : IsLocallyConstant h) (f : C(X, Y)) :
      Continuous fun x ↦ (⟨h x, f x⟩ : Σ _ : G, Y) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have : (fun y ↦ (⟨h x, f y⟩ : Σ _ : G, Y)) =ᶠ[𝓝 x] fun y ↦ ⟨h y, f y⟩ := by
      filter_upwards [(IsLocallyConstant.iff_eventually_eq h).1 hh x] with y hy
      rw [hy]
    exact ((continuous_sigmaMk.comp f.continuous).continuousAt).congr this
  let Φ : P ⟶ TopPair.sigma Q := TopPair.ofHom
    (ofHom ⟨fun x ↦ ⟨h x, TopPair.Hom.fst ψ x⟩, hc hh (TopPair.Hom.fst ψ).hom⟩)
    (ofHom ⟨fun x ↦ ⟨h (P.map x), TopPair.Hom.snd ψ x⟩,
      hc (hh.comp_continuous P.map.hom.continuous) (TopPair.Hom.snd ψ).hom⟩)
    (TopCat.ext fun x ↦ Sigma.ext rfl (heq_of_eq (TopPair.Hom.w_apply ψ x)))
  let α : TopPair.sigma Q ⟶ TopPair.ofSubset (X := of F) (A : Set F) :=
    Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit Q) fun g ↦ smulPairMap A g
  let β : TopPair.sigma Q ⟶ TopPair.ofSubset (X := of F) (A : Set F) :=
    Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit Q) fun _ ↦ 𝟙 _
  have h₁ : Φ ≫ α = φ := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.sigmaCofanIsColimit_desc_fst]
    exact (smulPairMap_fst_apply A (h x) _).trans (hφ x).symm)
  have h₂ : Φ ≫ β = ψ := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.sigmaCofanIsColimit_desc_fst]
    rfl)
  have h₃ : TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      α n u = TopPair.singularCohomologyMap β n u := by
    refine Concrete.isLimit_ext _ (TopPair.isLimitFanSingularCohomology Q (ModuleCat.{0} k)
      (ModuleCat.of k k) k (ModuleCat.of k k) n) _ _ fun ⟨g⟩ ↦ ?_
    change TopPair.singularCohomologyMap (TopPair.sigmaι Q g) n _ =
      TopPair.singularCohomologyMap (TopPair.sigmaι Q g) n _
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
    have hα : TopPair.sigmaι Q g ≫ α = smulPairMap A g :=
      Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit Q) _ g
    have hβ : TopPair.sigmaι Q g ≫ β = 𝟙 _ :=
      Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit Q) _ g
    rw [hα, hβ, hu g, TopPair.singularCohomologyMap_id]
    rfl
  rw [← h₁, ← h₂, TopPair.singularCohomologyMap_comp_apply, h₃,
    TopPair.singularCohomologyMap_comp_apply]

end Invariant

/-! ### Gluing of classes over two sets of the base -/

section Glue

variable {k : Type} [Field k] {E Y : TopCat.{0}} (π : E ⟶ Y) (Z : Set E)

/-- **Gluing.** Let `U` and `V` be open in their union `S ⊆ Y`. Classes over `U` and `V` that agree
over `U ∩ V` are the restrictions of a class over `S`. -/
theorem exists_glue_overPair {U V S : Set Y} (hS : U ∪ V = S)
    (hU : IsOpen (Subtype.val ⁻¹' U : Set S)) (hV : IsOpen (Subtype.val ⁻¹' V : Set S)) {n : ℕ}
    (a : (overPair π Z U).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (b : (overPair π Z V).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (hab : TopPair.singularCohomologyMap (overPairMap π (inter_subset_left : U ∩ V ⊆ U)) n a =
      TopPair.singularCohomologyMap (overPairMap π (inter_subset_right : U ∩ V ⊆ V)) n b) :
    ∃ c : (overPair π Z S).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n,
      TopPair.singularCohomologyMap (overPairMap π (hS ▸ subset_union_left : U ⊆ S)) n c = a ∧
        TopPair.singularCohomologyMap (overPairMap π (hS ▸ subset_union_right : V ⊆ S)) n c =
          b := by
  subst hS
  have hCA : π ⁻¹' U ∩ Z ⊆ π ⁻¹' U := inter_subset_left
  have hDB : π ⁻¹' V ∩ Z ⊆ π ⁻¹' V := inter_subset_left
  have ho {W : Set Y} (hW : IsOpen (Subtype.val ⁻¹' W : Set ↥(U ∪ V))) :
      IsOpen (Subtype.val ⁻¹' (π ⁻¹' W) : Set ↥(π ⁻¹' U ∪ π ⁻¹' V)) :=
    hW.preimage (π.hom.restrictPreimage (U ∪ V)).continuous
  have ho' {W : Set Y} (hW : IsOpen (Subtype.val ⁻¹' W : Set ↥(U ∪ V))) :
      IsOpen (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z)) := by
    have h : (Subtype.val ⁻¹' (π ⁻¹' W ∩ Z) : Set ↥(π ⁻¹' U ∩ Z ∪ π ⁻¹' V ∩ Z)) =
        inclusion (union_subset_union hCA hDB) ⁻¹' (Subtype.val ⁻¹' (π ⁻¹' W)) := by
      ext x
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2.elim (fun h ↦ h.2) fun h ↦ h.2⟩⟩
    rw [h]
    exact (ho hW).preimage (continuous_inclusion _)
  let H (P : TopPair.{0}) := P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
  let i₁ : H (overPair π Z U) ⟶ H (overPair π Z U) ⊞ H (overPair π Z V) := biprod.inl
  let p₁ : H (overPair π Z U) ⊞ H (overPair π Z V) ⟶ H (overPair π Z U) := biprod.fst
  let p₂ : H (overPair π Z U) ⊞ H (overPair π Z V) ⟶ H (overPair π Z V) := biprod.snd
  let i₂ : H (overPair π Z V) ⟶ H (overPair π Z U) ⊞ H (overPair π Z V) := biprod.inr
  have hU₀ : TopPair.ofInclusionMap (inter_subset_inter hCA hDB) hCA
      (ContinuousMap.inclusion inter_subset_left) (fun _ hx ↦ inter_subset_left hx) =
        (restrictPreimagePairInterIso π Z U V).hom ≫ overPairMap π inter_subset_left :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [overPairMap_fst_apply, TopPair.ofInclusionMap_fst_apply]
      exact (restrictPreimagePairInterIso_hom_fst_apply π Z U V x).symm))
  have hV₀ : TopPair.ofInclusionMap (inter_subset_inter hCA hDB) hDB
      (ContinuousMap.inclusion inter_subset_right) (fun _ hx ↦ inter_subset_right hx) =
        (restrictPreimagePairInterIso π Z U V).hom ≫ overPairMap π inter_subset_right :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [overPairMap_fst_apply, TopPair.ofInclusionMap_fst_apply]
      exact (restrictPreimagePairInterIso_hom_fst_apply π Z U V x).symm))
  have hU₁ : overPairMap (Z := Z) π (subset_union_left : U ⊆ U ∪ V) ≫
      (restrictPreimagePairUnionIso π Z U V).inv = TopPair.ofInclusionMap hCA
        (union_subset_union hCA hDB) (ContinuousMap.inclusion subset_union_left)
          fun _ hx ↦ subset_union_left hx :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [restrictPreimagePairUnionIso_inv_fst_apply, overPairMap_fst_apply,
        TopPair.ofInclusionMap_fst_apply]
      rfl))
  have hV₁ : overPairMap (Z := Z) π (subset_union_right : V ⊆ U ∪ V) ≫
      (restrictPreimagePairUnionIso π Z U V).inv = TopPair.ofInclusionMap hDB
        (union_subset_union hCA hDB) (ContinuousMap.inclusion subset_union_right)
          fun _ hx ↦ subset_union_right hx :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      erw [restrictPreimagePairUnionIso_inv_fst_apply, overPairMap_fst_apply,
        TopPair.ofInclusionMap_fst_apply]
      rfl))
  obtain ⟨d, hd⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (singularCohomologyPairMayerVietoris_exact₂ (ModuleCat.of k k) k (ModuleCat.of k k) hCA hDB
      (ho hU) (ho hV) (ho' hU) (ho' hV) n) (i₁ a + i₂ b) (by
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (ConcreteCategory.congr_hom
      (inl_singularCohomologyPairMayerVietorisFromBiprod _ k _ hCA hDB n) a)
      (ConcreteCategory.congr_hom
        (inr_singularCohomologyPairMayerVietorisFromBiprod _ k _ hCA hDB n) b)).trans ?_
    rw [hU₀, hV₀]
    refine (congrArg₂ (· + ·) (TopPair.singularCohomologyMap_comp_apply _ _ n a)
      (congrArg Neg.neg (TopPair.singularCohomologyMap_comp_apply _ _ n b))).trans ?_
    rw [hab]
    exact add_neg_cancel _)
  refine ⟨TopPair.singularCohomologyMap (restrictPreimagePairUnionIso π Z U V).inv n d, ?_, ?_⟩
  · rw [← TopPair.singularCohomologyMap_comp_apply, hU₁]
    refine (ConcreteCategory.congr_hom
      (singularCohomologyPairMayerVietorisToBiprod_fst _ k _ hCA hDB n) d).symm.trans ?_
    refine (congrArg (ConcreteCategory.hom p₁) hd).trans ((map_add p₁.hom _ _).trans ?_)
    refine (congrArg₂ (· + ·) (ConcreteCategory.congr_hom biprod.inl_fst a)
      (ConcreteCategory.congr_hom biprod.inr_fst b)).trans ?_
    exact add_zero a
  · rw [← TopPair.singularCohomologyMap_comp_apply, hV₁]
    refine (ConcreteCategory.congr_hom
      (singularCohomologyPairMayerVietorisToBiprod_snd _ k _ hCA hDB n) d).symm.trans ?_
    refine (congrArg (ConcreteCategory.hom p₂) hd).trans ((map_add p₂.hom _ _).trans ?_)
    refine (congrArg₂ (· + ·) (ConcreteCategory.congr_hom biprod.inl_snd a)
      (ConcreteCategory.congr_hom biprod.inr_snd b)).trans ?_
    exact zero_add b

end Glue

/-! ### Trivialisations by labels -/

section Label

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F)

/-- A label on `S ⊆ BG`: a locally constant equivariant map from the preimage of `S` in `EG` to
`G`. -/
structure Label (S : Set (classifyingSpace G)) where
  /-- The map; its values outside the preimage of `S` play no role. -/
  toFun : universalGSpace G → G
  map_smul : ∀ (g : G) (e : universalGSpace G), classifyingSpaceProj G e ∈ S →
    toFun (g • e) = g * toFun e
  isLocallyConstant : IsLocallyConstant fun e : classifyingSpaceProj G ⁻¹' S ↦ toFun e

variable (G F) in
/-- The part of the quotient map `EG × F → F_G` over `S ⊆ BG`. -/
def quotientOver (S : Set (classifyingSpace G)) :
    C((classifyingSpaceProj G ⁻¹' S) × F, ↥(borelBaseProj G F ⁻¹' S)) where
  toFun p := ⟨borelMk G p.1.1 p.2, by
    rw [mem_preimage, borelBaseProj_mk]
    exact p.1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_quotient_mk'.comp (by fun_prop :
      Continuous fun p : (classifyingSpaceProj G ⁻¹' S) × F ↦ (p.1.1, p.2)))

theorem isQuotientMap_quotientOver (S : Set (classifyingSpace G)) :
    IsQuotientMap (quotientOver G F S) := by
  let e : (classifyingSpaceProj G ⁻¹' S) × F ≃ₜ
      ↥((fun p : universalGSpace G × F ↦ borelMk G p.1 p.2) ⁻¹' (borelBaseProj G F ⁻¹' S)) :=
    { toFun p := ⟨(p.1.1, p.2), by
        rw [mem_preimage, mem_preimage, borelBaseProj_mk]
        exact p.1.2⟩
      invFun q := (⟨q.1.1, by
        have h := q.2
        rw [mem_preimage, mem_preimage, borelBaseProj_mk] at h
        exact h⟩, q.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ((isOpenQuotientMap_borelMk (G := G) (Y := F)).restrictPreimage
    (borelBaseProj G F ⁻¹' S)).isQuotientMap.comp e.isQuotientMap

variable {S : Set (classifyingSpace G)}

omit [ContinuousConstSMul G F] in
/-- Two points of `EG × F` over `S` with the same image differ by an element of `G`. -/
theorem exists_smul_of_quotientOver_eq {p q : (classifyingSpaceProj G ⁻¹' S) × F}
    (h : quotientOver G F S p = quotientOver G F S q) :
    ∃ g : G, g • q.1.1 = p.1.1 ∧ g • q.2 = p.2 :=
  borelMk_eq_borelMk_iff.1 (congrArg Subtype.val h)

/-- The map `(e, f) ↦ h(e)⁻¹ f` of a label `h`. -/
def Label.coverMap (h : Label S) : C((classifyingSpaceProj G ⁻¹' S) × F, F) where
  toFun p := (h.toFun p.1)⁻¹ • p.2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have h₁ : (fun q : (classifyingSpaceProj G ⁻¹' S) × F ↦ (h.toFun p.1)⁻¹ • q.2) =ᶠ[𝓝 p]
        fun q ↦ (h.toFun q.1)⁻¹ • q.2 := by
      filter_upwards [((IsLocallyConstant.iff_eventually_eq _).1
        (h.isLocallyConstant.comp_continuous (f := Prod.fst) continuous_fst) p)] with q hq
      rw [show h.toFun q.1 = h.toFun p.1 from hq]
    exact ((continuous_snd.const_smul _).continuousAt).congr h₁

theorem Label.coverMap_eq (h : Label S) (p q : (classifyingSpaceProj G ⁻¹' S) × F)
    (hpq : quotientOver G F S p = quotientOver G F S q) : h.coverMap p = h.coverMap q := by
  obtain ⟨g, h₁, h₂⟩ := exists_smul_of_quotientOver_eq hpq
  change (h.toFun p.1)⁻¹ • p.2 = (h.toFun q.1)⁻¹ • q.2
  rw [← h₁, ← h₂, h.map_smul g _ q.1.2, mul_inv_rev, mul_smul, inv_smul_smul]

/-- The map `(F_G)|_S → F`, `[e, f] ↦ h(e)⁻¹ f`, of a label `h`. -/
def Label.fiberMap (h : Label S) : C(↥(borelBaseProj G F ⁻¹' S), F) :=
  IsQuotientMap.lift (f := quotientOver G F S) (isQuotientMap_quotientOver S) h.coverMap
    h.coverMap_eq

theorem Label.fiberMap_quotientOver (h : Label S) (p : (classifyingSpaceProj G ⁻¹' S) × F) :
    h.fiberMap (quotientOver G F S p) = (h.toFun p.1)⁻¹ • p.2 :=
  ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := quotientOver G F S)
    (isQuotientMap_quotientOver S) h.coverMap h.coverMap_eq) p

variable (G F) in
/-- The projection of the Borel construction as a morphism of topological spaces. -/
abbrev borelProjHom : of (borelSpace G F) ⟶ of (classifyingSpace G) := ofHom (borelBaseProj G F)

/-- The subspace `A_G ⊆ F_G`. -/
abbrev borelRange : Set (of (borelSpace G F)) := range (borelMap (Volovikov.subMulActionIncl A))

omit [ContinuousConstSMul G F] in
theorem quotientOver_mem_borelRange_iff (p : (classifyingSpaceProj G ⁻¹' S) × F) :
    (quotientOver G F S p).1 ∈ borelRange A ↔ p.2 ∈ A :=
  borelMk_mem_range_subMulActionIncl_iff A p.1.1 p.2

/-- The map of pairs `(F_G, A_G)|_S → (F, A)`, `[e, f] ↦ h(e)⁻¹ f`, of a label `h`. -/
def Label.pairMap (h : Label S) : overPair (borelProjHom G F) (borelRange A) S ⟶
    TopPair.ofSubset (X := of F) (A : Set F) :=
  have hA (y : ↥(borelBaseProj G F ⁻¹' S)) (hy : y.1 ∈ borelRange A) : h.fiberMap y ∈ A := by
    obtain ⟨p, rfl⟩ := (isQuotientMap_quotientOver (G := G) (F := F) S).surjective y
    rw [h.fiberMap_quotientOver]
    exact A.smul_mem _ ((quotientOver_mem_borelRange_iff A p).1 hy)
  TopPair.ofHom (ofHom h.fiberMap)
    (ofHom ⟨fun y ↦ ⟨h.fiberMap ⟨y.1, y.2.1⟩, hA _ y.2.2⟩, by fun_prop⟩) rfl

/-- The classes over `S` defined by two labels and an invariant class agree over the
intersection. -/
theorem Label.singularCohomologyMap_pairMap_eq {S' : Set (classifyingSpace G)} (h : Label S)
    (h' : Label S') {k : Type} [Field k] {n : ℕ}
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n} (hu : IsInvariantClass A u) :
    TopPair.singularCohomologyMap (overPairMap (Z := borelRange A) (borelProjHom G F)
        (inter_subset_left : S ∩ S' ⊆ S)) n (TopPair.singularCohomologyMap (h.pairMap A) n u) =
      TopPair.singularCohomologyMap (overPairMap (borelProjHom G F)
        (inter_subset_right : S ∩ S' ⊆ S')) n (TopPair.singularCohomologyMap (h'.pairMap A) n u) :=
    by
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
  have hq := isQuotientMap_quotientOver (G := G) (F := F) (S ∩ S')
  let δ (e : universalGSpace G) : G := (h.toFun e)⁻¹ * h'.toFun e
  let d : ↥(borelBaseProj G F ⁻¹' (S ∩ S')) → G := fun y ↦ δ (hq.surjective y).choose.1
  have hd (p) : d (quotientOver G F (S ∩ S') p) = δ p.1 := by
    obtain ⟨g, h₁, -⟩ := exists_smul_of_quotientOver_eq
      (hq.surjective (quotientOver G F (S ∩ S') p)).choose_spec
    change (h.toFun _)⁻¹ * h'.toFun _ = (h.toFun p.1)⁻¹ * h'.toFun p.1
    rw [← h₁, h.map_smul g _ p.1.2.1, h'.map_smul g _ p.1.2.2]
    group
  have hδ : IsLocallyConstant fun p : (classifyingSpaceProj G ⁻¹' (S ∩ S')) × F ↦ δ p.1 :=
    ((h.isLocallyConstant.comp_continuous (f := inclusion (preimage_mono inter_subset_left))
      (continuous_inclusion _)).inv.mul
      (h'.isLocallyConstant.comp_continuous (f := inclusion (preimage_mono inter_subset_right))
        (continuous_inclusion _))).comp_continuous continuous_fst
  refine singularCohomologyMap_eq_of_isInvariantClass A _ _ d (fun s ↦ ?_) (fun y ↦ ?_) hu
  · refine hq.isOpen_preimage.1 ?_
    have h₁ : quotientOver G F (S ∩ S') ⁻¹' (d ⁻¹' s) =
        (fun p : (classifyingSpaceProj G ⁻¹' (S ∩ S')) × F ↦ δ p.1) ⁻¹' s := by
      ext p
      exact iff_of_eq (congrArg (· ∈ s) (hd p))
    exact h₁ ▸ hδ s
  · obtain ⟨p, rfl⟩ := hq.surjective y
    have h₁ : TopPair.Hom.fst (overPairMap (Z := borelRange A) (borelProjHom G F)
        (inter_subset_left : S ∩ S' ⊆ S)) (quotientOver G F (S ∩ S') p) =
          quotientOver G F S (⟨p.1.1, p.1.2.1⟩, p.2) :=
      overPairMap_fst_apply ..
    have h₂ : TopPair.Hom.fst (overPairMap (Z := borelRange A) (borelProjHom G F)
        (inter_subset_right : S ∩ S' ⊆ S')) (quotientOver G F (S ∩ S') p) =
          quotientOver G F S' (⟨p.1.1, p.1.2.2⟩, p.2) :=
      overPairMap_fst_apply ..
    have h₃ := (congrArg h.fiberMap h₁).trans (h.fiberMap_quotientOver _)
    have h₄ := (congrArg h'.fiberMap h₂).trans (h'.fiberMap_quotientOver _)
    refine Eq.trans h₃ (Eq.trans ?_ (congrArg₂ (fun (g : G) (f : F) ↦ g • f) (hd p) h₄).symm)
    change (h.toFun p.1.1)⁻¹ • p.2 = ((h.toFun p.1.1)⁻¹ * h'.toFun p.1.1) • (h'.toFun p.1.1)⁻¹ • p.2
    rw [mul_smul, smul_inv_smul]

end Label

/-! ### The one-skeleton in barycentric coordinates -/

section Skeleton

variable {G : Type}

theorem coord_nonneg (e : universalGSpace G) (v : Σ _ : ℕ, G) : 0 ≤ e.1 v := by
  obtain ⟨σ, -, hσ⟩ := AbstractSimplicialComplex.mem_realization_iff.1 e.2
  exact AbstractSimplicialComplex.StandardSimplex.nonneg ⟨e.1, hσ⟩ v

theorem sum_coord (e : universalGSpace G) : ∑ v ∈ e.1.support, e.1 v = 1 := by
  obtain ⟨σ, -, hσ⟩ := AbstractSimplicialComplex.mem_realization_iff.1 e.2
  exact AbstractSimplicialComplex.StandardSimplex.sum_eq_one ⟨e.1, hσ⟩

theorem coord_pos_iff (e : universalGSpace G) (v : Σ _ : ℕ, G) : 0 < e.1 v ↔ v ∈ e.1.support := by
  rw [Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ (coord_nonneg e v).lt_of_ne' h⟩

theorem continuous_coord (v : Σ _ : ℕ, G) : Continuous fun e : universalGSpace G ↦ e.1 v :=
  (continuous_apply v).comp (AbstractSimplicialComplex.continuous_realization_coe _)

theorem eq_of_half_lt_coord {e : universalGSpace G} {v w : Σ _ : ℕ, G} (hv : 1 / 2 < e.1 v)
    (hw : 1 / 2 < e.1 w) : v = w := by
  classical
  by_contra hvw
  have h₁ : ∑ x ∈ {v, w}, e.1 x ≤ ∑ x ∈ e.1.support, e.1 x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ coord_nonneg e x
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(coord_pos_iff e _).1 (by linarith), (coord_pos_iff e _).1 (by linarith)]
  rw [sum_coord, Finset.sum_pair hvw] at h₁
  linarith

theorem support_nonempty (e : universalGSpace G) : e.1.support.Nonempty :=
  (mem_indexedJoin_iff.1 (AbstractSimplicialComplex.support_mem _ e)).1

theorem eq_of_mem_support {e : universalGSpace G} {v w : Σ _ : ℕ, G} (hv : v ∈ e.1.support)
    (hw : w ∈ e.1.support) (h : v.1 = w.1) : v = w :=
  (mem_indexedJoin_iff.1 (AbstractSimplicialComplex.support_mem _ e)).2 hv hw h

variable [Group G]

theorem exists_smul_eq_of_classifyingSpaceProj_eq {e e' : universalGSpace G}
    (h : classifyingSpaceProj G e = classifyingSpaceProj G e') : ∃ g : G, g • e' = e :=
  classifyingSpaceProj_eq_iff.1 h

theorem support_smul (g : G) (e : universalGSpace G) :
    (g • e : universalGSpace G).1.support =
      e.1.support.map ((Equiv.sigmaCongrRight fun _ ↦ Equiv.mulLeft g).toEmbedding) := by
  ext v
  rw [Finset.mem_map_equiv, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    universalGSpace_smul_apply]
  rfl

theorem card_support_smul (g : G) (e : universalGSpace G) :
    (g • e : universalGSpace G).1.support.card = e.1.support.card := by
  rw [support_smul, Finset.card_map]

/-- A point `[e]` of `BG` lies in the `q`-skeleton if and only if `e` has at most `q + 1` non-zero
barycentric coordinates. -/
theorem classifyingSpaceProj_mem_skeletonStage_iff (e : universalGSpace G) (q : ℤ) :
    classifyingSpaceProj G e ∈ skeletonStage (of (classifyingSpace G)) q ↔
      (e.1.support.card : ℤ) ≤ q + 1 := by
  change classifyingSpaceProj G e ∈ skeletonLT (univ : Set (classifyingSpace G)) _ ↔ _
  rw [CWComplex.mem_skeletonLT_iff]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain ⟨c, rfl⟩ := (classifyingSpaceCellEquiv G m).symm.surjective j
    obtain ⟨c, rfl⟩ := Quotient.exists_rep c
    rw [openCell_classifyingSpaceCellEquiv_symm_mk] at hj
    obtain ⟨e', he', h⟩ := hj
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_classifyingSpaceProj_eq h
    have h₁ : e.1.support.card = m + 1 := by
      rw [← card_support_smul g, he']
      exact c.2
    rw [Nat.cast_lt] at hm
    lia
  · intro h
    have h₀ := (support_nonempty e).card_pos
    let c : (indexedJoin fun _ : ℕ ↦ G).RealizationCell (e.1.support.card - 1) :=
      ⟨⟨e.1.support, AbstractSimplicialComplex.support_mem _ e⟩, by
        change e.1.support.card = _
        lia⟩
    refine ⟨_, by rw [Nat.cast_lt]; lia, (classifyingSpaceCellEquiv G _).symm (Quotient.mk'' c), ?_⟩
    rw [openCell_classifyingSpaceCellEquiv_symm_mk]
    exact ⟨e, rfl, rfl⟩

/-- The points of the one-skeleton of `BG` that are not vertices. -/
def edgeSet (G : Type) [Group G] : Set (classifyingSpace G) :=
  classifyingSpaceProj G '' {e | e.1.support.card = 2}

/-- The points of the one-skeleton of `BG` with a barycentric coordinate greater than `1/2`. -/
def starSet (G : Type) [Group G] : Set (classifyingSpace G) :=
  classifyingSpaceProj G '' {e | e.1.support.card ≤ 2 ∧ ∃ v, 1 / 2 < e.1 v}

theorem proj_mem_edgeSet_iff (e : universalGSpace G) :
    classifyingSpaceProj G e ∈ edgeSet G ↔ e.1.support.card = 2 := by
  refine ⟨fun ⟨e', he', h⟩ ↦ ?_, fun h ↦ ⟨e, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_classifyingSpaceProj_eq h
  rwa [← card_support_smul g]

theorem proj_mem_starSet_iff (e : universalGSpace G) :
    classifyingSpaceProj G e ∈ starSet G ↔ e.1.support.card ≤ 2 ∧ ∃ v, 1 / 2 < e.1 v := by
  refine ⟨fun ⟨e', he', h⟩ ↦ ?_, fun h ↦ ⟨e, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_classifyingSpaceProj_eq h.symm
  obtain ⟨h₁, v, hv⟩ := he'
  rw [card_support_smul]
  exact ⟨h₁, ⟨v.1, g * v.2⟩, by rwa [universalGSpace_smul_apply, inv_mul_cancel_left]⟩

theorem starSet_union_edgeSet :
    starSet G ∪ edgeSet G = skeletonStage (of (classifyingSpace G)) 1 := by
  ext b
  obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b
  rw [mem_union, proj_mem_starSet_iff, proj_mem_edgeSet_iff,
    classifyingSpaceProj_mem_skeletonStage_iff]
  have h₀ := (support_nonempty e).card_pos
  constructor
  · rintro (h | h) <;> lia
  · intro h
    by_cases h₂ : e.1.support.card = 2
    · exact Or.inr h₂
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show e.1.support.card = 1 by lia)
      have h₁ := sum_coord e
      rw [hv, Finset.sum_singleton] at h₁
      exact Or.inl ⟨by lia, v, by rw [h₁]; norm_num⟩

theorem isOpen_preimage_oneSkeleton {S : Set (classifyingSpace G)}
    (h : IsOpen (Subtype.val ⁻¹' (classifyingSpaceProj G ⁻¹' S) :
      Set ↥(classifyingSpaceProj G ⁻¹' skeletonStage (of (classifyingSpace G)) 1))) :
    IsOpen (Subtype.val ⁻¹' S : Set ↥(skeletonStage (of (classifyingSpace G)) 1)) :=
  ((isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.restrictPreimage
    (skeletonStage (of (classifyingSpace G)) 1)).isQuotientMap.isOpen_preimage.1 h

theorem isOpen_starSet : IsOpen (Subtype.val ⁻¹' starSet G :
    Set ↥(skeletonStage (of (classifyingSpace G)) 1)) := by
  refine isOpen_preimage_oneSkeleton ?_
  have h : (Subtype.val ⁻¹' (classifyingSpaceProj G ⁻¹' starSet G) :
      Set ↥(classifyingSpaceProj G ⁻¹' skeletonStage (of (classifyingSpace G)) 1)) =
        ⋃ v, Subtype.val ⁻¹' {e : universalGSpace G | 1 / 2 < e.1 v} := by
    ext e
    have he := (classifyingSpaceProj_mem_skeletonStage_iff e.1 1).1 e.2
    rw [mem_iUnion]
    exact (proj_mem_starSet_iff e.1).trans ⟨fun h ↦ h.2, fun h ↦ ⟨by lia, h⟩⟩
  rw [h]
  exact isOpen_iUnion fun v ↦ (isOpen_lt continuous_const (continuous_coord v)).preimage
    continuous_subtype_val

omit [Group G] in
/-- The support of the barycentric coordinates can only grow near a point. -/
theorem eventually_support_subset (e : universalGSpace G) :
    ∀ᶠ e' in 𝓝 e, e.1.support ⊆ e'.1.support := by
  have h : ∀ᶠ e' : universalGSpace G in 𝓝 e, ∀ v ∈ e.1.support, 0 < e'.1 v :=
    (Finset.eventually_all e.1.support).2 fun v hv ↦
      (isOpen_lt continuous_const (continuous_coord v)).mem_nhds ((coord_pos_iff e v).2 hv)
  filter_upwards [h] with e' he' v hv
  exact (coord_pos_iff e' v).1 (he' v hv)

theorem isOpen_edgeSet : IsOpen (Subtype.val ⁻¹' edgeSet G :
    Set ↥(skeletonStage (of (classifyingSpace G)) 1)) := by
  refine isOpen_preimage_oneSkeleton (isOpen_iff_eventually.2 fun e he ↦ ?_)
  have he₂ := (proj_mem_edgeSet_iff e.1).1 he
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_support_subset e.1)]
    with e' he'
  have h₁ := (classifyingSpaceProj_mem_skeletonStage_iff e'.1 1).1 e'.2
  have h₂ := Finset.card_le_card he'
  exact (proj_mem_edgeSet_iff e'.1).2 (by lia)

open Classical in
/-- The label of the vertex with a barycentric coordinate greater than `1/2`. -/
def halfLabel (e : universalGSpace G) : G := if h : ∃ v, 1 / 2 < e.1 v then h.choose.2 else 1

theorem halfLabel_eq {e : universalGSpace G} {v : Σ _ : ℕ, G} (hv : 1 / 2 < e.1 v) :
    halfLabel e = v.2 := by
  have h : ∃ v, 1 / 2 < e.1 v := ⟨v, hv⟩
  rw [halfLabel, dite_eq_left h, eq_of_half_lt_coord h.choose_spec hv]

/-- Over the points with a barycentric coordinate greater than `1/2`: the label of its vertex. -/
def starLabel (G : Type) [Group G] : Label (starSet G) where
  toFun := halfLabel
  map_smul g e he := by
    obtain ⟨-, v, hv⟩ := (proj_mem_starSet_iff e).1 he
    rw [halfLabel_eq hv, halfLabel_eq (v := ⟨v.1, g * v.2⟩)
      (by rwa [universalGSpace_smul_apply, inv_mul_cancel_left])]
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun e ↦ by
    obtain ⟨-, v, hv⟩ := (proj_mem_starSet_iff e.1).1 e.2
    filter_upwards [((isOpen_lt continuous_const (continuous_coord v)).preimage
      continuous_subtype_val).mem_nhds hv] with e' he'
    rw [halfLabel_eq hv, halfLabel_eq he']

/-- The label of the vertex with the smallest index and non-zero barycentric coordinate. -/
def minLabel (e : universalGSpace G) : G :=
  (e.1.support.exists_min_image Sigma.fst (support_nonempty e)).choose.2

omit [Group G] in
theorem minLabel_eq {e : universalGSpace G} {v : Σ _ : ℕ, G} (hv : v ∈ e.1.support)
    (hv' : ∀ w ∈ e.1.support, v.1 ≤ w.1) : minLabel e = v.2 := by
  obtain ⟨h₁, h₂⟩ := (e.1.support.exists_min_image Sigma.fst (support_nonempty e)).choose_spec
  rw [minLabel, eq_of_mem_support h₁ hv (le_antisymm (h₂ v hv) (hv' _ h₁))]

/-- Over the points that are not vertices: the label of the vertex with the smallest index and
non-zero barycentric coordinate. -/
def edgeLabel (G : Type) [Group G] : Label (edgeSet G) where
  toFun := minLabel
  map_smul g e he := by
    obtain ⟨v, hv, hv'⟩ := e.1.support.exists_min_image Sigma.fst (support_nonempty e)
    rw [minLabel_eq hv hv', minLabel_eq (v := ⟨v.1, g * v.2⟩)]
    · rw [support_smul]
      exact Finset.mem_map_of_mem _ hv
    · intro w hw
      rw [support_smul, Finset.mem_map] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      exact hv' w hw
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun e ↦ by
    obtain ⟨v, hv, hv'⟩ := e.1.1.support.exists_min_image Sigma.fst (support_nonempty e.1)
    filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_support_subset e.1)]
      with e' he'
    have h := Finset.eq_of_subset_of_card_le he' (by
      rw [(proj_mem_edgeSet_iff e.1).1 e.2, (proj_mem_edgeSet_iff e'.1).1 e'.2])
    rw [minLabel_eq hv hv', minLabel_eq (h ▸ hv) (h ▸ hv')]

end Skeleton

/-! ### Extension of invariant classes -/

section Extension

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {S : Set (classifyingSpace G)}

/-- The inclusion `f ↦ [e, f]` of the fibre pair `(F, A)` over a point `[e]` of `S` into the part
of `(F_G, A_G)` over `S`. -/
def fiberOver (e : universalGSpace G) (he : classifyingSpaceProj G e ∈ S) :
    TopPair.ofSubset (X := of F) (A : Set F) ⟶
      overPair (borelProjHom G F) (borelRange A) S :=
  TopPair.ofHom (ofHom ((quotientOver G F S).comp
      ⟨fun f ↦ (⟨e, he⟩, f), by fun_prop⟩))
    (ofHom ⟨fun f ↦ ⟨(quotientOver G F S (⟨e, he⟩, f.1)).1, (quotientOver G F S _).2,
      (quotientOver_mem_borelRange_iff A _).2 f.2⟩, by fun_prop⟩) rfl

omit [ContinuousConstSMul G F] in
theorem fiberOver_overPairMap {S' : Set (classifyingSpace G)} (h : S ⊆ S') (e : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ S) :
    fiberOver A e he ≫ overPairMap (borelProjHom G F) h = fiberOver A e (h he) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ overPairMap_fst_apply ..)

/-- The pair `(F_G, A_G)` as a subset pair. -/
def borelRangeIso : borelPair A ≅ TopPair.ofSubset (borelRange A) :=
  TopPair.isoOfSubsetRange (borelPair A)

theorem fiberOver_restrictPreimagePairMap (e : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ S) :
    fiberOver A e he ≫ restrictPreimagePairMap (borelProjHom G F) (borelRange A) S =
      borelPairFiberInclAt A e ≫ (borelRangeIso A).hom := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, borelRangeIso, TopPair.isoOfSubsetRange_hom_fst]
  exact TopCat.ext fun _ ↦ restrictPreimagePairMap_fst_apply ..

theorem fiberOver_pairMap (h : Label S) (e : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ S) :
    fiberOver A e he ≫ h.pairMap A = smulPairMap A (h.toFun e)⁻¹ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦
    (h.fiberMap_quotientOver (F := F) (⟨e, he⟩, f)).trans
      (smulPairMap_fst_apply (F := F) A _ f).symm)

variable {k : Type} [Field k] {n : ℕ}

/-- **Extension over the one-skeleton.** A `G`-invariant class of `(F, A)` is the restriction to the
fibres over the vertices of a class of the part of `(F_G, A_G)` over the one-skeleton of `BG`. -/
theorem exists_extension_oneSkeleton
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n} (hu : IsInvariantClass A u) :
    ∃ c : (overPair (borelProjHom G F) (borelRange A)
        (skeletonStage (of (classifyingSpace G)) 1)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n,
      ∀ (e : universalGSpace G) (he : classifyingSpaceProj G e ∈
          skeletonStage (of (classifyingSpace G)) 0),
        TopPair.singularCohomologyMap (fiberOver A e
          (monotone_skeletonStage (of (classifyingSpace G)) zero_le_one he)) n c = u := by
  obtain ⟨c, hc, -⟩ := exists_glue_overPair (borelProjHom G F) (borelRange A)
    (starSet_union_edgeSet (G := G)) (isOpen_starSet (G := G)) (isOpen_edgeSet (G := G))
    (TopPair.singularCohomologyMap ((starLabel G).pairMap A) n u)
    (TopPair.singularCohomologyMap ((edgeLabel G).pairMap A) n u)
    (Label.singularCohomologyMap_pairMap_eq A (starLabel G) (edgeLabel G) hu)
  refine ⟨c, fun e he ↦ ?_⟩
  have he₁ : classifyingSpaceProj G e ∈ starSet G := by
    have h₀ : classifyingSpaceProj G e ∈ starSet G ∪ edgeSet G := by
      rw [starSet_union_edgeSet]
      exact monotone_skeletonStage (of (classifyingSpace G)) zero_le_one he
    refine h₀.resolve_right fun h ↦ ?_
    have h₁ := (classifyingSpaceProj_mem_skeletonStage_iff e 0).1 he
    have h₂ := (proj_mem_edgeSet_iff e).1 h
    lia
  rw [← fiberOver_overPairMap A ((starSet_union_edgeSet (G := G)) ▸ subset_union_left) e he₁,
    TopPair.singularCohomologyMap_comp_apply, hc, ← TopPair.singularCohomologyMap_comp_apply,
    fiberOver_pairMap]
  exact hu _

variable (k) in
/-- **The tower of the Borel pair** over the skeleta of `BG`; its spectral sequence is the Serre
spectral sequence of `(F_G, A_G) → BG` for cohomology with coefficients in `k`. -/
abbrev borelTower := preimageTower (borelProjHom G F) (borelRange A) (ModuleCat.of k k)
  (ModuleCat.of k k) (monotone_skeletonStage (of (classifyingSpace G)))

/-- **Extension of invariant classes from degeneration.** If the differentials `d_r`, `r ≥ 2`, of
the spectral sequence of `(F_G, A_G) → BG` vanish on the column `0`, every invariant class of
`(F, A)` is the restriction of a class of `(F_G, A_G)` to the fibre. -/
theorem exists_extension_of_degenerates (hT : (borelTower A k).ColumnDegenerates 0)
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n} (hu : IsInvariantClass A u) :
    ∃ w : (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n,
      ∀ (e : universalGSpace G), classifyingSpaceProj G e ∈
          skeletonStage (of (classifyingSpace G)) 0 →
        TopPair.singularCohomologyMap (borelPairFiberInclAt A e) n w = u := by
  obtain ⟨c, hc⟩ := exists_extension_oneSkeleton A hu
  have hB := monotone_skeletonStage (of (classifyingSpace G))
  obtain ⟨w, hw⟩ := exists_singularCohomology_of_forall_stage (borelProjHom G F)
    (Z := borelRange A) (B := fun j : ℕ ↦ skeletonStage (of (classifyingSpace G)) (j : ℤ))
    (hB.comp Nat.mono_cast) (fun K hK ↦ by
      obtain ⟨m, hm⟩ := exists_subset_skeletonLT_of_isCompact
        (hK.image (borelProjHom G F).hom.continuous) (subset_univ _)
      exact ⟨m, fun x hx ↦ skeletonLT_mono (by exact_mod_cast (by lia : m ≤ ((m : ℤ) + 1).toNat))
        (hm (mem_image_of_mem _ hx))⟩) (n := n)
    (TopPair.singularCohomologyMap (overPairMap (borelProjHom G F) (hB zero_le_one)) n c)
    (fun j ↦ RestrictionTower.exists_lift_of_degenerates _ hT
      (isZero_preimageTower_obj _ _ _ _ _ (skeletonStage_eq_empty _ (by lia))) c j)
  refine ⟨TopPair.singularCohomologyMap (borelRangeIso A).hom n w,
    fun e he ↦ ?_⟩
  have h₁ := congrArg (TopPair.singularCohomologyMap (fiberOver A e he) n) hw
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply] at h₁
  rw [← TopPair.singularCohomologyMap_comp_apply, ← fiberOver_restrictPreimagePairMap A e he]
  refine h₁.trans ?_
  rw [fiberOver_overPairMap]
  exact hc e he

end Extension

end TopComb
