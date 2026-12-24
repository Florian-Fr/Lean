module

public import TopComb.SerreCollapse.RestrictionTower
public import TopComb.Cohomology.LerayHirschCover
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# The tower of restrictions of a pair over a filtered base

Let `π : E → Y` be a map, `Z ⊆ E`, and let `B j`, `j ∈ ℤ`, be an increasing family of subsets of
`Y`. The relative singular cochains of `(E, Z)` restrict to those of the pairs
`(π⁻¹ B j, π⁻¹ B j ∩ Z)`. These restrictions are surjective in every degree
(`TopComb.surjective_singularCochainComplexMap_f`), so they form a tower of restrictions
`TopComb.preimageTower` with its spectral sequence. If `Y` is a CW complex with the skeleta `B j`,
this is the Serre spectral sequence of `(E, Z) → Y` for cohomology, with the grading in which
`E₁^{p,q}` is the cohomology of the pair over `B p` relative to `B (p - 1)`.

* `TopComb.exists_singularCohomology_of_forall_stage`: with field coefficients, a class over `B 0`
  that extends over every `B j` extends to `(E, Z)`, if every compact subset of `E` lies over some
  `B j`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology

universe w

namespace TopComb

/-! ### Restriction of relative cochains to a subpair -/

section Surjective

variable {k : Type*} [CommRing k]

open Classical in
/-- The map `Cₙ(Q.fst) ⟶ Cₙ(P)` that is the identity on the simplices of `P` and zero on the other
simplices. -/
def chainRetraction (R : ModuleCat.{w} k) {P Q : TopPair.{w}} (f : P ⟶ Q) (n : ℕ) :
    ((TopCat.toSSet.obj Q.fst).chainComplex R).X n ⟶ (P.singularChainComplex R).X n :=
  ((TopCat.toSSet.obj Q.fst).isColimitChainComplexXCofan R n).desc (Cofan.mk _ fun σ ↦
    if h : ∃ τ, (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ = σ then
      (TopCat.toSSet.obj P.fst).ιChainComplex h.choose ≫ (P.singularChainComplexπ R).f n
    else 0)

open Classical in
theorem ι_chainRetraction (R : ModuleCat.{w} k) {P Q : TopPair.{w}} (f : P ⟶ Q) (n : ℕ) (σ) :
    (TopCat.toSSet.obj Q.fst).ιChainComplex σ ≫ chainRetraction R f n =
      if h : ∃ τ, (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ = σ then
        (TopCat.toSSet.obj P.fst).ιChainComplex h.choose ≫ (P.singularChainComplexπ R).f n
      else 0 :=
  ((TopCat.toSSet.obj Q.fst).isColimitChainComplexXCofan R n).fac _ ⟨σ⟩

/-- **Restriction of relative cochains is surjective.** Let `f : P ⟶ Q` be a map of pairs that is an
embedding of the ambient spaces and for which `P.snd` is the preimage of `Q.snd`. Then the
restriction of relative singular cochains along `f` is surjective in every degree. -/
theorem surjective_singularCochainComplexMap_f [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k)
    {P Q : TopPair.{w}} (f : P ⟶ Q) (hf : IsEmbedding (TopPair.Hom.fst f))
    (h : ∀ x, TopPair.Hom.fst f x ∈ range Q.map → x ∈ range P.map) (n : ℕ) :
    Function.Surjective ((TopPair.singularCochainComplexMap (R := R) (k := k) (M := M) f).f n) := by
  have hinj : Function.Injective ((TopCat.toSSet.map (TopPair.Hom.fst f)).app
      (Opposite.op (SimplexCategory.mk n))) := by
    intro σ τ hστ
    refine (P.fst.toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦ hf.injective ?_)
    exact DFunLike.congr_fun (congrArg (Q.fst.toSSetObjEquiv _) hστ) t
  have h₁ (τ) : (TopCat.toSSet.obj Q.fst).ιChainComplex
      ((TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ) ≫ chainRetraction R f n =
        (TopCat.toSSet.obj P.fst).ιChainComplex τ ≫ (P.singularChainComplexπ R).f n := by
    have hex : ∃ τ', (TopCat.toSSet.map (TopPair.Hom.fst f)).app
      (Opposite.op (SimplexCategory.mk n)) τ' =
        (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ := ⟨τ, rfl⟩
    rw [ι_chainRetraction, dite_eq_left hex, hinj hex.choose_spec]
  have h₀ : (SSet.chainComplexMap (TopCat.toSSet.map Q.map) R).f n ≫ chainRetraction R f n = 0 := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [SSet.ι_chainComplexMap_f_assoc, comp_zero, ι_chainRetraction]
    split_ifs with hσ
    · have hτ := hσ.choose_spec
      set τ := hσ.choose
      obtain ⟨ρ, hρ⟩ : τ ∈ range ((TopCat.toSSet.map P.map).app
          (Opposite.op (SimplexCategory.mk n))) := by
        rw [P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff]
        rintro _ ⟨t, rfl⟩
        exact h _ ⟨Q.snd.toSSetObjEquiv _ σ t,
          (DFunLike.congr_fun (congrArg (Q.fst.toSSetObjEquiv _) hτ) t).symm⟩
      have h₂ := congrArg (fun g ↦ (TopCat.toSSet.obj P.snd).ιChainComplex ρ ≫ g.f n)
        (P.chainComplexMap_comp_singularChainComplexπ R)
      have h₃ := (SSet.ι_chainComplexMap_f_assoc (f := TopCat.toSSet.map P.map) (R := R) (x := ρ)
        (h :=
        (P.singularChainComplexπ R).f n)).symm.trans h₂
      rw [← hρ]
      exact h₃.trans comp_zero
    · rfl
  have hc := (TopPair.toSSetPair.obj Q).isColimitCokernelCoforkChainComplexX R n
  obtain ⟨r, hr⟩ : ∃ r : (Q.singularChainComplex R).X n ⟶ (P.singularChainComplex R).X n,
      (Q.singularChainComplexπ R).f n ≫ r = chainRetraction R f n :=
    ⟨hc.desc (CokernelCofork.ofπ _ h₀), hc.fac (CokernelCofork.ofπ _ h₀) WalkingParallelPair.one⟩
  have hs : (TopPair.singularChainComplexMap f R).f n ≫ r = 𝟙 _ := by
    have hP := (TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX R n
    refine Cofork.IsColimit.hom_ext hP ?_
    change (P.singularChainComplexπ R).f n ≫ _ = (P.singularChainComplexπ R).f n ≫ _
    have h₄ := congrArg (fun g ↦ HomologicalComplex.Hom.f g n)
      (TopPair.singularChainComplexπ_pair_naturality f R)
    rw [Category.comp_id, ← Category.assoc]
    refine (congrArg (· ≫ r) h₄.symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hr).trans (SSet.chainComplex_hom_ext fun τ ↦ ?_)
    refine (SSet.ι_chainComplexMap_f_assoc (x := τ) ..).trans (h₁ τ)
  intro α
  refine ⟨r ≫ α, (TopPair.singularCochainComplexMap_f_apply f n _).trans ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) hs).trans (Category.id_comp _))

end Surjective

/-! ### The tower -/

section Tower

variable {E Y : TopCat.{w}} (π : E ⟶ Y) (Z : Set E)

/-- The part `(π⁻¹ S, π⁻¹ S ∩ Z)` over `S ⊆ Y` of a pair `(E, Z)` over `Y`. -/
abbrev overPair (S : Set Y) : TopPair.{w} :=
  TopPair.ofInclusion (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)

variable {Z} in
/-- The inclusion of the part over `S` into the part over `T`, for `S ⊆ T`. -/
abbrev overPairMap {S T : Set Y} (h : S ⊆ T) : overPair π Z S ⟶ overPair π Z T :=
  TopPair.ofInclusionMap (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S) inter_subset_left
    (ContinuousMap.inclusion (preimage_mono h)) fun _ hx ↦ ⟨h hx.1, hx.2⟩

@[simp]
theorem overPairMap_fst_apply {S T : Set Y} (h : S ⊆ T) (x : ↥(π ⁻¹' S)) :
    TopPair.Hom.fst (overPairMap (Z := Z) π h) x = ⟨x.1, h x.2⟩ :=
  TopPair.ofInclusionMap_fst_apply ..

theorem overPairMap_refl {S : Set Y} (h : S ⊆ S) : overPairMap (Z := Z) π h = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ overPairMap_fst_apply π Z h x)

theorem overPairMap_comp {S T W : Set Y} (h : S ⊆ T) (h' : T ⊆ W) :
    overPairMap (Z := Z) π h ≫ overPairMap π h' = overPairMap π (h.trans h') :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    erw [overPairMap_fst_apply, overPairMap_fst_apply, overPairMap_fst_apply])

theorem isEmbedding_fst_restrictPreimagePairMap (S : Set Y) :
    IsEmbedding (TopPair.Hom.fst (restrictPreimagePairMap π Z S)) := by
  rw [restrictPreimagePairMap_fst]
  exact IsEmbedding.subtypeVal

/-- The relative singular cochains of a pair of empty spaces are zero. -/
theorem isZero_singularCochainComplex_of_isEmpty {k : Type*} [CommRing k]
    [Linear k (ModuleCat.{w} k)] (R M : ModuleCat.{w} k) (P : TopPair.{w}) [IsEmpty P.fst] :
    IsZero (P.singularCochainComplex R k M) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_))
  change (P.singularChainComplex R).X n ⟶ M at α
  change α = 0
  have hP := (TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX R n
  refine Cofork.IsColimit.hom_ext hP ?_
  change (P.singularChainComplexπ R).f n ≫ _ = (P.singularChainComplexπ R).f n ≫ _
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  exact isEmptyElim (P.fst.toSSetObjEquiv _ σ (Classical.arbitrary _))

variable {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} k)]

/-- **The tower of restrictions** of the relative singular cochains of `(E, Z)` to the pairs
`(π⁻¹ B j, π⁻¹ B j ∩ Z)` for an increasing family of subsets `B j` of the base, `j ∈ ℤ`. -/
def preimageTower (R M : ModuleCat.{w} k) {B : ℤ → Set Y} (hB : Monotone B) :
    RestrictionTower ((TopPair.ofSubset Z).singularCochainComplex R k M) where
  obj j := (overPair π Z (B j)).singularCochainComplex R k M
  res j := TopPair.singularCochainComplexMap (restrictPreimagePairMap π Z (B j))
  trans h := TopPair.singularCochainComplexMap (overPairMap π (hB h))
  res_trans h := by
    rw [← TopPair.singularCochainComplexMap_comp,
      ofInclusionMap_inclusion_comp_restrictPreimagePairMap (h := hB h)]
  surjective j n := surjective_singularCochainComplexMap_f R M _
    (isEmbedding_fst_restrictPreimagePairMap π Z _) (fun x ⟨z, hz⟩ ↦
      ⟨⟨x.1, x.2, (hz.trans (restrictPreimagePairMap_fst_apply π Z _ x) : z.1 = x.1) ▸ z.2⟩,
        rfl⟩) n

/-- If `B j` is empty, the complex over `B j` is zero. -/
theorem isZero_preimageTower_obj (R M : ModuleCat.{w} k) {B : ℤ → Set Y} (hB : Monotone B) {j : ℤ}
    (hj : B j = ∅) : IsZero ((preimageTower π Z R M hB).obj j) := by
  have : IsEmpty (overPair π Z (B j)).fst := ⟨fun x ↦ by simpa [hj] using x.2⟩
  exact isZero_singularCochainComplex_of_isEmpty R M _

end Tower

section Extension

variable {k : Type} [Field k] {E Y : TopCat.{0}} (π : E ⟶ Y) (Z : Set E)

variable {Z} in
/-- **Extension over an exhausting filtration of the base, field coefficients.** Let `B j`, `j ∈ ℕ`,
be an increasing family of subsets of `Y` such that every compact subset of `E` lies over some
`B j`. A class over `B 0` that extends over every `B j` extends to `(E, Z)`. -/
theorem exists_singularCohomology_of_forall_stage {B : ℕ → Set Y} (hB : Monotone B)
    (hK : ∀ K : Set E, IsCompact K → ∃ j, K ⊆ π ⁻¹' B j) {n : ℕ}
    (u : (overPair π Z (B 0)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (hu : ∀ j, ∃ v : (overPair π Z (B j)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n, TopPair.singularCohomologyMap (overPairMap π (hB (Nat.zero_le j))) n v =
        u) :
    ∃ v : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n,
      TopPair.singularCohomologyMap (restrictPreimagePairMap π Z (B 0)) n v = u := by
  let D : ℕ ⥤ TopPair.{0} :=
    { obj j := overPair π Z (B j)
      map f := overPairMap π (hB f.le)
      map_id _ := overPairMap_refl π Z _
      map_comp f g := (overPairMap_comp π Z (hB f.le) (hB g.le)).symm }
  let c : Cocone D :=
    { pt := TopPair.ofSubset Z
      ι := { app j := restrictPreimagePairMap π Z (B j)
             naturality _ _ f := (ofInclusionMap_inclusion_comp_restrictPreimagePairMap π Z
              (hB f.le)).trans (Category.comp_id _).symm } }
  have hc := TopPair.isColimitMapCoconeSingularHomology (ModuleCat.of k k) n c
    (fun j ↦ isEmbedding_fst_restrictPreimagePairMap π Z _)
    (fun K hK' ↦ by
      obtain ⟨j, hj⟩ := hK K hK'
      exact ⟨j, fun x hx ↦ ⟨⟨x, hj hx⟩, restrictPreimagePairMap_fst_apply π Z _ _⟩⟩)
    (fun K hK' ↦ by
      obtain ⟨j, hj⟩ := hK (Subtype.val '' K) (hK'.image continuous_subtype_val)
      exact ⟨j, fun x hx ↦ ⟨⟨x.1, hj ⟨x, hx, rfl⟩, x.2⟩,
        restrictPreimagePairMap_snd_apply π Z _ _⟩⟩)
  have hbij (P : TopPair.{0}) := P.singularKronecker_bijective_of_projective_homology_lt
    (ModuleCat.of k k) (ModuleCat.of k k) n
      fun m _ ↦ (IsProjective.iff_projective _).1 inferInstance
  let f₀ := TopPair.singularHomologyMap (restrictPreimagePairMap π Z (B 0)) (ModuleCat.of k k) n
  let φ := (overPair π Z (B 0)).singularKronecker k n u
  have hker (x) (hx : f₀ x = 0) : φ x = 0 := by
    let e (P : TopPair.{0}) : (TopPair.singularHomologyFunctor (ModuleCat.of k k) n).obj P ≅
      P.singularHomology (ModuleCat.of k k) n := eqToIso (TopPair.singularHomologyFunctor_obj P _ n)
    have he {P Q : TopPair.{0}} (f : P ⟶ Q) (y) :
        (e Q).hom ((TopPair.singularHomologyFunctor (ModuleCat.of k k) n).map f ((e P).inv y)) =
          TopPair.singularHomologyMap f (ModuleCat.of k k) n y := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      refine ConcreteCategory.congr_hom ?_ y
      rw [TopPair.singularHomologyFunctor_map]
      simp [e]
    obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq (j := 0) _ hc ((e _).inv x) 0
      ((e (TopPair.ofSubset Z)).toLinearEquiv.injective (by
        refine (he (restrictPreimagePairMap π Z (B 0)) x).trans (hx.trans ?_)
        exact ((congrArg (e _).hom (map_zero _)).trans (map_zero _)).symm))
    obtain ⟨v, hv⟩ := hu j
    have h₁ : TopPair.singularHomologyMap (overPairMap (Z := Z) π (hB f.le)) (ModuleCat.of k k) n
        x = 0 := by
      rw [← he]
      exact (congrArg (e _).hom (hfg.trans (map_zero _))).trans (map_zero _)
    have h₂ : φ = TopPair.singularHomologyMap (overPairMap (Z := Z) π (hB f.le)) (ModuleCat.of k k)
        n ≫ (overPair π Z (B j)).singularKronecker k n v := by
      rw [← TopPair.singularKronecker_naturality, hv]
    rw [h₂, ConcreteCategory.comp_apply, h₁, map_zero]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ ∘ₗ f₀.hom = φ.hom := by
    have hle : f₀.hom.rangeRestrict.ker ≤ φ.hom.ker :=
      fun x hx ↦ hker x (congrArg Subtype.val hx)
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
      (LinearMap.liftOfSurjective f₀.hom.surjective_rangeRestrict ⟨φ.hom, hle⟩)
    exact ⟨ψ, LinearMap.ext fun x ↦ (LinearMap.congr_fun hψ (f₀.hom.rangeRestrict x)).trans
      (LinearMap.equivOfSurjective_apply f₀.hom.surjective_rangeRestrict hle)⟩
  obtain ⟨v, hv⟩ := (hbij (TopPair.ofSubset Z)).2 (ModuleCat.ofHom ψ)
  refine ⟨v, (hbij _).1 ?_⟩
  rw [TopPair.singularKronecker_naturality, hv]
  exact ModuleCat.hom_ext hψ

end Extension

end TopComb
