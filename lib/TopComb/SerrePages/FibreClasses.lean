module

public import TopComb.SerreCollapse.BorelPairs
public import TopComb.ClassifyingSpaces.Circle.NumerableThom
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Classes over the one-skeleton of `BG`, coefficients in a commutative ring

Let `G` be a discrete group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a commutative
ring. The results of `TopComb.SerreCollapse.OneSkeleton` on invariant classes hold for coefficients
in `k`:

* `TopComb.SerrePages.exists_extension_oneSkeleton`: a `G`-invariant class of `(F, A)` extends to
  the part of `(F_G, A_G)` over the one-skeleton of `BG`;
* `TopComb.SerrePages.isInvariantClass_of_joinedIn`: the restriction to a fibre of a class over the
  one-skeleton is invariant;
* `TopComb.SerrePages.restrict_zeroSkeleton_eq_zero`: the restriction of a class over the
  one-skeleton to the zero-skeleton is zero if its restriction to one fibre is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti RelCWComplex AlgebraicTopology

namespace TopComb.SerrePages

section Invariant

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [CommRing k]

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

section Glue

variable {k : Type} [CommRing k] {E Y : TopCat.{0}} (π : E ⟶ Y) (Z : Set E)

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

section Label

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {S : Set (classifyingSpace G)}

/-- The classes over `S` defined by two labels and an invariant class agree over the
intersection. -/
theorem singularCohomologyMap_pairMap_eq {S' : Set (classifyingSpace G)} (h : Label S)
    (h' : Label S') {k : Type} [CommRing k] {n : ℕ}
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

section Extension

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [CommRing k] {n : ℕ}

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
    (singularCohomologyMap_pairMap_eq A (starLabel G) (edgeLabel G) hu)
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

/-! ### Paths in the one-skeleton of `EG` -/

open AbstractSimplicialComplex in
/-- Two points of one closed simplex with at most two vertices of a realization are joined by a
path of points with at most two non-zero barycentric coordinates. -/
theorem joinedIn_faceInclusion {ι : Type*} {K : AbstractSimplicialComplex ι}
    (σ : TauCeti.SetLike.Face K) (hσ : σ.1.card ≤ 2)
    (x y : StandardSimplex σ.1) :
    JoinedIn {e : AbstractSimplicialComplex.Realization K | e.1.support.card ≤ 2}
      (faceInclusion K σ x) (faceInclusion K σ y) := by
  have hc : Continuous (StandardSimplex.lineMap x y) := by
    refine continuous_induced_rng.2 (continuous_pi fun v ↦ ?_)
    have h (t : unitInterval) : (StandardSimplex.lineMap x y t).1 v =
        (1 - (t : ℝ)) * x.1 v + (t : ℝ) * y.1 v := by
      rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
      rfl
    refine Continuous.congr ?_ fun t ↦ (h t).symm
    fun_prop
  let γ : Path (faceInclusion K σ x) (faceInclusion K σ y) :=
    { toFun := fun t ↦ faceInclusion K σ (StandardSimplex.lineMap x y t)
      continuous_toFun := (continuous_faceInclusion K σ).comp hc
      source' := by rw [StandardSimplex.lineMap_zero]
      target' := by rw [StandardSimplex.lineMap_one] }
  refine ⟨γ, fun t ↦ (Finset.card_le_card ?_).trans hσ⟩
  change (faceInclusion K σ _).1.support ⊆ _
  rw [faceInclusion_val]
  exact StandardSimplex.support_subset _

open AbstractSimplicialComplex in
/-- The vertex set of a simplex spans the vertices of the simplex. -/
theorem vertex_mem_convexHull {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    (AbstractSimplicialComplex.vertex K v).1 ∈
      convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [vertex_val]
  exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))

open AbstractSimplicialComplex in
/-- Two points of a realization which lie in one closed simplex with at most two vertices are joined
by a path of points with at most two non-zero barycentric coordinates. -/
theorem joinedIn_of_mem_convexHull {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hK : σ ∈ K) (hσ : σ.card ≤ 2) {x y : AbstractSimplicialComplex.Realization K}
    (hx : x.1 ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)))
    (hy : y.1 ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))) :
    JoinedIn {e : AbstractSimplicialComplex.Realization K | e.1.support.card ≤ 2} x y := by
  simp only [Finset.coe_image] at hx hy
  have h (z : AbstractSimplicialComplex.Realization K) (hz) :
      faceInclusion K ⟨σ, hK⟩ ⟨z.1, hz⟩ = z := Subtype.ext (faceInclusion_val ..)
  have h₁ := joinedIn_faceInclusion (K := K) ⟨σ, hK⟩ hσ
    ⟨x.1, by simpa only [Finset.coe_image] using hx⟩
    ⟨y.1, by simpa only [Finset.coe_image] using hy⟩
  rwa [h x, h y] at h₁

open AbstractSimplicialComplex in
/-- The points of `EG` with at most two non-zero barycentric coordinates form a path connected
set. -/
theorem joinedIn_card_support_le_two (e e' : universalGSpace G) (he : e.1.support.card ≤ 2)
    (he' : e'.1.support.card ≤ 2) :
    JoinedIn {e : universalGSpace G | e.1.support.card ≤ 2} e e' := by
  classical
  let K := indexedJoin fun _ : ℕ ↦ G
  have h₁ (v w : Σ _ : ℕ, G) (h : v.1 ≠ w.1) :
      JoinedIn {e : universalGSpace G | e.1.support.card ≤ 2} (AbstractSimplicialComplex.vertex K v)
        (AbstractSimplicialComplex.vertex K w) := by
    have hK : {v, w} ∈ K := by
      refine mem_indexedJoin_iff.2 ⟨Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.coe_pair, Set.injOn_pair]
      exact fun h' ↦ absurd h' h
    exact joinedIn_of_mem_convexHull hK Finset.card_le_two
      (vertex_mem_convexHull K (Finset.mem_insert_self v {w}))
      (vertex_mem_convexHull K (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  have h₂ (v w : Σ _ : ℕ, G) :
      JoinedIn {e : universalGSpace G | e.1.support.card ≤ 2} (AbstractSimplicialComplex.vertex K v)
        (AbstractSimplicialComplex.vertex K w) :=
    (h₁ v ⟨v.1 + w.1 + 1, 1⟩ (by simp; lia)).trans (h₁ ⟨v.1 + w.1 + 1, 1⟩ w (by simp; lia))
  have h₃ (e : universalGSpace G) (he : e.1.support.card ≤ 2) :
      ∃ v, JoinedIn {e : universalGSpace G | e.1.support.card ≤ 2} e
        (AbstractSimplicialComplex.vertex K v) := by
    have hK : e.1.support ∈ K := support_mem K e
    obtain ⟨v, hv⟩ := (mem_indexedJoin_iff.1 hK).1
    refine ⟨v, joinedIn_of_mem_convexHull hK he ?_ (vertex_mem_convexHull K hv)⟩
    simpa only [Finset.coe_image, carrier_val] using mem_convexHull_carrier K e
  obtain ⟨v, hv⟩ := h₃ e he
  obtain ⟨w, hw⟩ := h₃ e' he'
  exact (hv.trans (h₂ v w)).trans hw.symm

/-- The points of `EG` over the one-skeleton of `BG` form a path connected set. -/
theorem joinedIn_oneSkeleton (e e' : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ skeletonStage (of (classifyingSpace G)) 1)
    (he' : classifyingSpaceProj G e' ∈ skeletonStage (of (classifyingSpace G)) 1) :
    JoinedIn (classifyingSpaceProj G ⁻¹' skeletonStage (of (classifyingSpace G)) 1) e e' := by
  have h (e : universalGSpace G) : classifyingSpaceProj G e ∈
      skeletonStage (of (classifyingSpace G)) 1 ↔ e.1.support.card ≤ 2 := by
    rw [classifyingSpaceProj_mem_skeletonStage_iff]
    norm_cast
  exact (joinedIn_card_support_le_two e e' ((h e).1 he) ((h e').1 he')).mono fun x hx ↦ (h x).2 hx

omit [ContinuousConstSMul G F] in
/-- The restrictions of a class over `S ⊆ BG` to the fibres over two points of `EG` which are joined
by a path over `S` agree. -/
theorem singularCohomologyMap_fiberOver_eq {S : Set (classifyingSpace G)} {e e' : universalGSpace G}
    (h : JoinedIn (classifyingSpaceProj G ⁻¹' S) e e') (he : classifyingSpaceProj G e ∈ S)
    (he' : classifyingSpaceProj G e' ∈ S) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (fiberOver A e he) n = TopPair.singularCohomologyMap (fiberOver A e' he') n := by
  obtain ⟨δ, hδ⟩ := h
  have hc : Continuous fun t ↦ (⟨δ t, hδ t⟩ : classifyingSpaceProj G ⁻¹' S) :=
    δ.continuous.subtype_mk _
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (fiberOver A e he))
      (TopPair.Hom.fst (fiberOver A e' he')) :=
    { toFun := fun z : unitInterval × F ↦ quotientOver G F S (⟨δ z.1, hδ z.1⟩, z.2)
      continuous_toFun := (quotientOver G F S).continuous.comp (hc.prodMap continuous_id)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (fiberOver A e he))
      (TopPair.Hom.snd (fiberOver A e' he')) :=
    { toFun := fun z : unitInterval × A ↦
        ⟨(quotientOver G F S (⟨δ z.1, hδ z.1⟩, z.2.1)).1, (quotientOver G F S _).2,
          (quotientOver_mem_borelRange_iff A _).2 z.2.2⟩
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        ((quotientOver G F S).continuous.comp (hc.prodMap continuous_subtype_val))) _
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun z ↦ rfl⟩ _ _ _ n

theorem smulPairMap_fiberOver {S : Set (classifyingSpace G)} (g : G) (e : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ S) (he' : classifyingSpaceProj G (g⁻¹ • e) ∈ S) :
    smulPairMap A g ≫ fiberOver A e he = fiberOver A (g⁻¹ • e) he' :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    refine Subtype.ext ((congrArg (borelMk G e) (smulPairMap_fst_apply (F := F) A g f)).trans ?_)
    exact borelMk_eq_borelMk_iff.2 ⟨g, smul_inv_smul g e, rfl⟩)

/-- The restriction to a fibre of a class over a set `S ⊆ BG` with path connected preimage in `EG`
is invariant under `G`. -/
theorem isInvariantClass_of_joinedIn {S : Set (classifyingSpace G)}
    (hS : ∀ e e' : universalGSpace G, classifyingSpaceProj G e ∈ S →
      classifyingSpaceProj G e' ∈ S → JoinedIn (classifyingSpaceProj G ⁻¹' S) e e')
    (e : universalGSpace G) (he : classifyingSpaceProj G e ∈ S)
    (c : (overPair (borelProjHom G F) (borelRange A) S).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    IsInvariantClass A (TopPair.singularCohomologyMap (fiberOver A e he) n c) := by
  intro g
  have he' : classifyingSpaceProj G (g⁻¹ • e) ∈ S := by
    rwa [show classifyingSpaceProj G (g⁻¹ • e) = classifyingSpaceProj G e from
      classifyingSpaceProj_eq_iff.2 ⟨g⁻¹, rfl⟩]
  rw [← TopPair.singularCohomologyMap_comp_apply, smulPairMap_fiberOver A g e he he',
    singularCohomologyMap_fiberOver_eq A (hS _ _ he' he) he' he]

theorem zeroSkeleton_subset_starSet :
    skeletonStage (of (classifyingSpace G)) 0 ⊆ starSet G := by
  intro b hb
  obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b
  have h₀ : classifyingSpaceProj G e ∈ starSet G ∪ edgeSet G := by
    rw [starSet_union_edgeSet]
    exact monotone_skeletonStage (of (classifyingSpace G)) zero_le_one hb
  refine h₀.resolve_right fun h ↦ ?_
  have h₁ := (classifyingSpaceProj_mem_skeletonStage_iff e 0).1 hb
  have h₂ := (proj_mem_edgeSet_iff e).1 h
  lia

/-- **Classes over the zero-skeleton.** Let `c` be a class over the one-skeleton of `BG` whose
restriction to one fibre is zero. Then the restriction of `c` to the zero-skeleton is zero. -/
theorem restrict_zeroSkeleton_eq_zero (e : universalGSpace G)
    (he : classifyingSpaceProj G e ∈ skeletonStage (of (classifyingSpace G)) 1)
    (c : (overPair (borelProjHom G F) (borelRange A)
      (skeletonStage (of (classifyingSpace G)) 1)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (hc : TopPair.singularCohomologyMap (fiberOver A e he) n c = 0) :
    TopPair.singularCohomologyMap (overPairMap (Z := borelRange A) (borelProjHom G F)
      (monotone_skeletonStage (of (classifyingSpace G)) zero_le_one)) n c = 0 := by
  classical
  let B₀ := skeletonStage (of (classifyingSpace G)) 0
  have hB : B₀ ⊆ skeletonStage (of (classifyingSpace G)) 1 :=
    monotone_skeletonStage (of (classifyingSpace G)) zero_le_one
  have : DiscreteTopology B₀ := TauCeti.zeroSkeletonDiscreteTopology _
  -- every point of the zero-skeleton is the image of a vertex with label `1`
  have hv (b : B₀) : ∃ e : universalGSpace G, classifyingSpaceProj G e = b.1 ∧
      (starLabel G).toFun e = 1 := by
    obtain ⟨e, he⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).surjective b.1
    have hs : classifyingSpaceProj G e ∈ starSet G := zeroSkeleton_subset_starSet (he ▸ b.2)
    refine ⟨((starLabel G).toFun e)⁻¹ • e, (classifyingSpaceProj_eq_iff.2 ⟨_, rfl⟩).trans he, ?_⟩
    rw [(starLabel G).map_smul _ _ hs, inv_mul_cancel]
  choose v hv₁ hv₂ using hv
  have hvB (b : B₀) : classifyingSpaceProj G (v b) ∈ B₀ := (hv₁ b).symm ▸ b.2
  let P (_ : B₀) := TopPair.ofSubset (X := of F) (A : Set F)
  let φ : TopPair.sigma P ⟶ overPair (borelProjHom G F) (borelRange A) B₀ :=
    TopPair.ofHom
      (ofHom ⟨fun x ↦ TopPair.Hom.fst (fiberOver A (v x.1) (hvB x.1)) x.2,
        continuous_sigma fun b ↦ (TopPair.Hom.fst (fiberOver A (v b) (hvB b))).hom.continuous⟩)
      (ofHom ⟨fun x ↦ TopPair.Hom.snd (fiberOver A (v x.1) (hvB x.1)) x.2,
        continuous_sigma fun b ↦ (TopPair.Hom.snd (fiberOver A (v b) (hvB b))).hom.continuous⟩)
      rfl
  let L : overPair (borelProjHom G F) (borelRange A) B₀ ⟶
      TopPair.ofSubset (X := of F) (A : Set F) :=
    overPairMap (borelProjHom G F) zeroSkeleton_subset_starSet ≫ (starLabel G).pairMap A
  have hprod (Z : Type) [TopologicalSpace Z] : Continuous fun z : B₀ × Z ↦
      (⟨z.1, z.2⟩ : Σ _ : B₀, Z) := continuous_prod_of_discrete_left.2 fun b ↦
      continuous_sigmaMk (σ := fun _ : B₀ ↦ Z) (i := b)
  let ψ : overPair (borelProjHom G F) (borelRange A) B₀ ⟶ TopPair.sigma P :=
    TopPair.ofHom
      (ofHom ⟨fun x ↦ ⟨⟨borelBaseProj G F x.1, x.2⟩, TopPair.Hom.fst L x⟩,
        (hprod F).comp ((((borelBaseProj G F).continuous.comp continuous_subtype_val).subtype_mk
          _).prodMk (TopPair.Hom.fst L).hom.continuous)⟩)
      (ofHom ⟨fun x ↦ ⟨⟨borelBaseProj G F x.1, x.2.1⟩, TopPair.Hom.snd L x⟩,
        (hprod A).comp ((((borelBaseProj G F).continuous.comp continuous_subtype_val).subtype_mk
          _).prodMk (TopPair.Hom.snd L).hom.continuous)⟩)
      (TopCat.ext fun x ↦ congrArg (Sigma.mk _) (ConcreteCategory.congr_hom (TopPair.Hom.w L) x))
  have hψ : ψ ≫ φ = 𝟙 _ := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    obtain ⟨⟨⟨e₀, he₀⟩, f⟩, rfl⟩ := (isQuotientMap_quotientOver (G := G) (F := F) B₀).surjective x
    let b : B₀ := ⟨borelBaseProj G F (borelMk G e₀ f), (quotientOver G F B₀ (⟨e₀, he₀⟩, f)).2⟩
    have hb : classifyingSpaceProj G (v b) = classifyingSpaceProj G e₀ :=
      (hv₁ b).trans (borelBaseProj_mk e₀ f)
    obtain ⟨g, hg⟩ := exists_smul_eq_of_classifyingSpaceProj_eq hb
    have hg' : g * (starLabel G).toFun e₀ = 1 := by
      rw [← (starLabel G).map_smul g e₀ (zeroSkeleton_subset_starSet he₀), hg, hv₂]
    have hL : TopPair.Hom.fst L (quotientOver G F B₀ (⟨e₀, he₀⟩, f)) = (g • f : F) := by
      have h₁ := overPairMap_fst_apply (Z := borelRange A) (borelProjHom G F)
        (zeroSkeleton_subset_starSet (G := G)) (quotientOver G F B₀ (⟨e₀, he₀⟩, f))
      refine (congrArg (TopPair.Hom.fst ((starLabel G).pairMap A)) h₁).trans ?_
      refine ((starLabel G).fiberMap_quotientOver (F := F)
        (⟨e₀, zeroSkeleton_subset_starSet he₀⟩, f)).trans ?_
      exact congrArg (· • f) (eq_inv_of_mul_eq_one_left hg').symm
    refine Subtype.ext ?_
    refine (congrArg (fun y : F ↦ borelMk G (v b) y) hL).trans ?_
    exact (borelMk_eq_borelMk_iff (G := G) (X := F)).2 ⟨g, hg, rfl⟩)
  let w := TopPair.singularCohomologyMap (overPairMap (Z := borelRange A) (borelProjHom G F)
    hB) n c
  have hw : TopPair.singularCohomologyMap φ n w = 0 := by
    refine (bijective_of_isLimit_fan _ (TauCeti.TopPair.isLimitFanSingularCohomology P
      (ModuleCat.{0} k) (ModuleCat.of k k) k (ModuleCat.of k k) n)).1 (funext fun b ↦ ?_)
    refine Eq.trans ?_ (map_zero _).symm
    change TopPair.singularCohomologyMap (TopPair.sigmaι P b) n
      (TopPair.singularCohomologyMap φ n w) = 0
    have h₁ : TopPair.sigmaι P b ≫ φ = fiberOver A (v b) (hvB b) :=
      TopPair.hom_ext_of_fst _ rfl
    rw [← TopPair.singularCohomologyMap_comp_apply (TopPair.sigmaι P b) φ, h₁,
      ← TopPair.singularCohomologyMap_comp_apply, fiberOver_overPairMap,
      singularCohomologyMap_fiberOver_eq A (joinedIn_oneSkeleton (v b) e (hB (hvB b)) he)
        (hB (hvB b)) he, hc]
  have h := congrArg (TopPair.singularCohomologyMap ψ n) hw
  rwa [← TopPair.singularCohomologyMap_comp_apply, hψ, map_zero,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply] at h

end Extension

end TopComb.SerrePages
