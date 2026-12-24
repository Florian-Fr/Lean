module

public import TopComb.CircleSerreCollapse.JoinStages
public import TopComb.CircleFixedSpheres.PairGysin
public import TopComb.SerreCollapse.PairTower

/-!
# The spectral sequence of a pair of circle spaces over the skeleta of the classifying space

Let the circle `G = S¹` act on `X`, let `A ⊆ X` be an invariant subset and let `K` be a field. The
filtration of `BG = P(ℂ^∞)` by the skeleta `P(ℂᵈ)` gives a tower of restrictions
`TopComb.circleTower` of the singular cochains of `(X_G, A_G)`, whose spectral sequence is the
Leray–Serre spectral sequence of `(X, A) → (X_G, A_G) → BG` for cohomology with coefficients in `K`.

* `TopComb.surjective_fiberPull_iff_degenerates`: the spectral sequence degenerates if and only if
  the restriction `H*_G(X, A; K) → H*(X, A; K)` to the fibre is surjective;
* `TopComb.surjective_fiberPull_iff_columnDegenerates`: it suffices that the differentials
  `d_r`, `r ≥ 2`, vanish on the column `E^{0,*}`.

No finiteness of `H*(X, A; K)` is needed. The proof uses that the part of the pair over `P(ℂᵈ)` is
`(S(ℂᵈ) ×_G X, S(ℂᵈ) ×_G A)`, and that the restriction of `H*_G(X, A; K)` to this part is
surjective in degrees `n < 2 d - 1`, and in all degrees if the multiplication by `t ∈ H²(BG; K)` on
`H*_G(X, A; K)` is injective.

Compare T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.16), (iii) ⇔ (v).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology MulAction TopCat Module

namespace TopComb

open CircleBorel CircleStages CirclePairs CircleNumeration
open CirclePeriodicity (total)
open CircleRelative (underlying)
open OrbitDimension (sphereMap sphereMap_smul toSphere surjective_toSphere fromModel_relScalarProj
  bijective_fromModel borelOperator)
open OrbitPairs (orbitPairMap prodRight balanced balancedMap)
open RelativeDouble (orbitSet pair)
open PairLocalization (rel R)

/-! ### Embeddings onto the part over a subset of the base -/

section Over

variable {W : Type} [TopologicalSpace W] {E Y : TopCat.{0}} (π : E ⟶ Y) (Z : Set E) (S : Set Y)

/-- An embedding with image `π⁻¹ S` identifies a pair with the part of `(E, Z)` over `S`. -/
theorem exists_isIso_overPair (j : C(W, E)) (hj : IsEmbedding j) (hr : range j = π ⁻¹' S)
    (C : Set W) (hC : ∀ w, w ∈ C ↔ j w ∈ Z) :
    ∃ u : TopPair.ofSubset (X := of W) C ⟶ overPair π Z S, IsIso u ∧
      ∀ w, (TopPair.Hom.fst u w).1 = j w := by
  let h : W ≃ₜ ↥(π ⁻¹' S) := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  let e₁ := TopPair.ofSubsetIso (X := of W) (Y := of ↥(π ⁻¹' S)) (B := C)
    (B' := Subtype.val ⁻¹' (π ⁻¹' S ∩ Z)) h
      fun w ↦ (hC w).trans ⟨fun hw ↦ ⟨(h w).2, hw⟩, fun hw ↦ hw.2⟩
  let e₂ := TopPair.ofSubsetPreimageValIso (X := E) (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)
  refine ⟨e₁.hom ≫ e₂.hom, inferInstance, fun w ↦ ?_⟩
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  have h₁ : TopPair.Hom.fst e₁.hom w = h w := by
    rw [TopPair.ofSubsetIso_hom]
    exact TopPair.ofSubsetMap_fst_apply (ofHom (h : C(W, ↥(π ⁻¹' S)))) _ w
  exact (congrArg Subtype.val (TopPair.ofSubsetPreimageValIso_hom_fst_apply _)).trans
    (congrArg Subtype.val h₁)

/-- A map with values in `π⁻¹ S` gives a map of pairs to the part of `(E, Z)` over `S`. -/
theorem exists_toOverPair (j : C(W, E)) (hj : ∀ w, j w ∈ π ⁻¹' S) (C : Set W)
    (hC : ∀ w ∈ C, j w ∈ Z) : ∃ u : TopPair.ofSubset (X := of W) C ⟶ overPair π Z S,
      ∀ w, (TopPair.Hom.fst u w).1 = j w := by
  let f : of W ⟶ of ↥(π ⁻¹' S) := ofHom ⟨fun w ↦ ⟨j w, hj w⟩, j.continuous.subtype_mk _⟩
  let e₁ := TopPair.ofSubsetMap (B := C) (B' := Subtype.val ⁻¹' (π ⁻¹' S ∩ Z)) f
    fun w hw ↦ ⟨hj w, hC w hw⟩
  let e₂ := TopPair.ofSubsetPreimageValIso (X := E) (inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)
  refine ⟨e₁ ≫ e₂.hom, fun w ↦ ?_⟩
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  have h₁ : TopPair.Hom.fst e₁ w = f w := TopPair.ofSubsetMap_fst_apply f _ w
  exact (congrArg Subtype.val (TopPair.ofSubsetPreimageValIso_hom_fst_apply _)).trans
    (congrArg Subtype.val h₁)

end Over

section Tower

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X)

/-- The projection `X_G → BG` as a morphism. -/
abbrev circleBaseHom (X : Type) [TopologicalSpace X] [MulAction Circle X] :
    of (Base X) ⟶ of (MilnorJoin.Base Circle) := ofHom (baseProj X)

/-- The part of `(X_G, A_G)` over a subset `S` of `BG`. -/
abbrev circlePart (S : Set (MilnorJoin.Base Circle)) : TopPair.{0} :=
  overPair (circleBaseHom X) (orbitSet (total A)) S

/-- The inclusion of the part of `(X_G, A_G)` over a subset `S` of `BG`. -/
abbrev circlePartIncl (S : Set (MilnorJoin.Base Circle)) :
    circlePart A S ⟶ CirclePeriodicity.borelPair A :=
  restrictPreimagePairMap (circleBaseHom X) (orbitSet (total A)) S

/-- **The tower of restrictions** of the singular cochains of `(X_G, A_G)` with coefficients in `K`
to the skeleta of `BG = P(ℂ^∞)`. Its spectral sequence is the Leray–Serre spectral sequence of
`(X_G, A_G) → BG`. -/
abbrev circleTower (K : Type) [Field K] :
    RestrictionTower ((CirclePeriodicity.borelPair A).singularCochainComplex (ModuleCat.of K K) K
      (ModuleCat.of K K)) :=
  preimageTower (circleBaseHom X) (orbitSet (total A)) (ModuleCat.of K K) (ModuleCat.of K K)
    monotone_skeleton

omit [ContinuousSMul Circle X] in
theorem baseProj_mk (e : MilnorJoin Circle) (x : X) :
    baseProj X (Quotient.mk _ (e, x)) = Quotient.mk _ e := rfl

/-! ### The part over a projective space -/

/-- The map `S(ℂᵈ) ×_G (X, A) → (X_G, A_G)` given by the inclusion `S(ℂᵈ) ⊆ ES¹`. -/
abbrev stagePairMap (d : ℕ) : balanced (Sphere d) A ⟶ CirclePeriodicity.borelPair A :=
  balancedMap (A := A) (A' := A) (stageMap d) (stageMap_smul d) (ContinuousMap.id X)
    (fun _ _ ↦ rfl) fun _ h ↦ h

/-- The part of `(X_G, A_G)` over the skeleton `P(ℂᵈ)` is `S(ℂᵈ) ×_G (X, A)`. -/
theorem exists_isIso_circlePart {j : ℤ} {d : ℕ} (h : (d : ℤ) = j / 2 + 1) :
    ∃ u : balanced (Sphere d) A ⟶ circlePart A (skeleton j),
      IsIso u ∧ u ≫ circlePartIncl A (skeleton j) = stagePairMap A d := by
  let F : C(Sphere d × X, MilnorJoin Circle × X) := (stageMap d).prodMap (ContinuousMap.id X)
  have hF (g : Circle) (z) : F (g • z) = g • F z := Prod.ext (stageMap_smul d g z.1) rfl
  have hc : IsClosedEmbedding F := (isClosedEmbedding_stageMap d).prodMap .id
  let k := MilnorJoin.onOrbits F hF
  have hk : IsClosedEmbedding k := isClosedEmbedding_onOrbits F hF hc
  obtain ⟨u, hu, hu'⟩ := exists_isIso_overPair (circleBaseHom X) (orbitSet (total A)) (skeleton j)
    k hk.isEmbedding (by
      ext b
      induction b using Quotient.inductionOn with | _ b
      obtain ⟨e, x⟩ := b
      constructor
      · rintro ⟨z, hz⟩
        rw [← hz]
        induction z using Quotient.inductionOn with | _ z
        exact (mk_mem_skeleton_iff_stage h _).2 (range_stageMap d ▸ mem_range_self z.1)
      · intro he
        obtain ⟨z, rfl⟩ := (range_stageMap d).symm ▸ (mk_mem_skeleton_iff_stage h e).1 he
        exact ⟨Quotient.mk _ (z, x), rfl⟩) (orbitSet (prodRight (Sphere d) A)) (fun w ↦ by
      induction w using Quotient.inductionOn with | _ w
      exact (RelativeDouble.mk_mem_orbitSet (prodRight (Sphere d) A)).trans
        (RelativeDouble.mk_mem_orbitSet (total A) (x := F w)).symm)
  refine ⟨u, hu, TopPair.hom_ext_of_fst _ (TopCat.ext fun w ↦ ?_)⟩
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  exact (restrictPreimagePairMap_fst_apply _ _ _ _).trans
    ((hu' w).trans (TopPair.ofSubsetMap_fst_apply _ _ w).symm)

variable {A} in
/-- **The restriction to the skeleta.** The restriction of `Hⁿ_G(X, A; K)` to the part over the
skeleton of `BG` of dimension `j ≥ 0` is surjective if `n < j`, or if the multiplication by `t` is
injective. -/
theorem surjective_circlePartIncl {K : Type} [Field K] {j : ℤ} (hj : 0 ≤ j) (n : ℕ)
    (h : (n : ℤ) < j ∨ Function.Injective (borelOperator K A)) :
    Function.Surjective (rel (ModuleCat.of K K) (circlePartIncl A (skeleton j)) n) := by
  let M := ModuleCat.of K K
  let d := (j / 2 + 1).toNat
  have hd : (d : ℤ) = j / 2 + 1 := Int.toNat_of_nonneg (by omega)
  let V := EuclideanSpace ℂ (Fin d)
  have hV : finrank ℂ V = d := finrank_euclideanSpace_fin
  have hs : Function.Surjective (toSphere M V A n) := by
    rcases h with h | h
    · have h₁ := (bijective_fromModel M V A n).2.comp (surjective_relScalarProj_low M
        (ContinuousMap.fst : C(MilnorJoin Circle × X, MilnorJoin Circle)) (fun _ _ ↦ rfl)
        (total A) V (r := 2 * d) (by rw [finrank_real_eq_two_mul_finrank_complex, hV])
        (n := n) (by omega))
      exact fun y ↦ (h₁ y).imp fun x hx ↦ (fromModel_relScalarProj M V A n x).symm.trans hx
    · exact surjective_toSphere K V hV (by omega) n h
  obtain ⟨W⟩ := MilnorJoin.equivariant_homotopy (K := Circle) (f := sphereMap V)
    (g := stageMap d) (sphereMap_smul V) (stageMap_smul d)
  have he (x) : toSphere M V A n x = rel M (stagePairMap A d) n x :=
    OrbitPairs.rel_eq_of_homotopy M (C := prodRight (Sphere d) A)
      (B := prodRight (MilnorJoin Circle) A)
      (f₀ := (sphereMap V).prodMap (ContinuousMap.id X))
      (f₁ := (stageMap d).prodMap (ContinuousMap.id X))
      (fun g z ↦ Prod.ext (sphereMap_smul V g z.1) rfl)
      (fun g z ↦ Prod.ext (stageMap_smul d g z.1) rfl) (fun _ h ↦ h) (fun _ h ↦ h)
      ⟨⟨fun z ↦ (W (z.1, z.2.1), z.2.2), by fun_prop⟩,
        fun z ↦ Prod.ext (W.map_zero_left z.1) rfl, fun z ↦ Prod.ext (W.map_one_left z.1) rfl⟩
      (fun t g z ↦ Prod.ext (W.prop' t g z.1) rfl) (fun _ _ h ↦ h) n x
  obtain ⟨u, hu, hu'⟩ := exists_isIso_circlePart A hd
  intro y
  obtain ⟨x, hx⟩ := hs (rel M u n y)
  refine ⟨x, (bijective_rel_of_isIso M u n).1 ?_⟩
  rw [← hx, he, ← hu']
  exact RelativeDouble.rel_rel _ _ n x

/-! ### The fibre -/

omit [ContinuousSMul Circle X] in
/-- The inclusion of the fibre over the class of `e ∈ ES¹`, as a map to the part over a subset of
`BG`. -/
theorem exists_fiberOver (e : MilnorJoin Circle) {S : Set (MilnorJoin.Base Circle)}
    (he : Quotient.mk _ e ∈ S) : ∃ i : underlying A ⟶ circlePart A S,
      ∀ x : X, (TopPair.Hom.fst i x).1 = (Quotient.mk _ (e, x) : Base X) := by
  exact exists_toOverPair (circleBaseHom X) (orbitSet (total A)) S
    ⟨fun x ↦ Quotient.mk _ (e, x), continuous_quotient_mk'.comp (by fun_prop)⟩ (fun _ ↦ he)
    (A : Set X) fun x hx ↦ (RelativeDouble.mk_mem_orbitSet (total A) (x := (e, x))).2 hx

/-- The part of `(X_G, A_G)` over the point `P(ℂ¹)` of `BG` is the fibre `(X, A)`. -/
theorem isIso_fiberOver {e : MilnorJoin Circle} (he : e ∈ stage 1) {j : ℤ} (hj : 1 = j / 2 + 1)
    (i : underlying A ⟶ circlePart A (skeleton j))
    (hi : ∀ x : X, (TopPair.Hom.fst i x).1 = (Quotient.mk _ (e, x) : Base X)) : IsIso i := by
  let k : C(X, Base X) := ⟨fun x ↦ Quotient.mk _ (e, x), continuous_quotient_mk'.comp (by fun_prop)⟩
  have hinj : Function.Injective k := fun x y hxy ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    obtain rfl := CircleStages.eq_one_of_smul_eq (congrArg Prod.fst hg)
    exact (congrArg Prod.snd hg).symm.trans (one_smul _ _)
  have hk : IsClosedEmbedding k := by
    refine .of_continuous_injective_isClosedMap k.continuous hinj fun C hC ↦ ?_
    have h₁ : k '' C = Quotient.mk (orbitRel Circle (MilnorJoin Circle × X)) '' ({e} ×ˢ C) := by
      ext b
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(e, x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨_, x⟩, ⟨rfl, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [h₁]
    exact MulAction.isClosedMap_quotient (α := Circle) _ (isClosed_singleton.prod hC)
  obtain ⟨u, hu, hu'⟩ := exists_isIso_overPair (circleBaseHom X) (orbitSet (total A)) (skeleton j)
    k hk.isEmbedding (by
      ext b
      induction b using Quotient.inductionOn with | _ b
      obtain ⟨e', x⟩ := b
      constructor
      · rintro ⟨z, hz⟩
        rw [← hz]
        exact (mk_mem_skeleton_iff_stage (d := 1) hj _).2 he
      · intro he'
        obtain ⟨g, hg⟩ := exists_smul_eq_of_mem_stage_one he
          ((mk_mem_skeleton_iff_stage (d := 1) hj e').1 he')
        exact ⟨g • x, Quotient.sound ⟨g, Prod.ext hg rfl⟩⟩) (A : Set X) fun x ↦
      (RelativeDouble.mk_mem_orbitSet (total A) (x := (e, x))).symm
  have hiu : i = u := TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦
    Subtype.ext ((hi x).trans (hu' x).symm))
  exact hiu ▸ hu

theorem nonempty_stage_one : (stage 1).Nonempty := by
  rw [← range_stageMap]
  exact ⟨_, ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩, rfl⟩⟩

/-! ### Degeneration -/

variable {K : Type} [Field K] {A}

/-- If the multiplications by `t` in the single degrees are injective, the multiplication by `t` on
the total cohomology is injective. -/
theorem injective_borelOperator_of_chernMul (h : ∀ n, Function.Injective (chernMul K A n)) :
    Function.Injective (borelOperator K A) := by
  have hT (n : ℕ) : Function.Injective (CirclePeriodicity.mulT (ModuleCat.of K K) A n) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦
      (injective_iff_map_eq_zero _).1 (bijective_rel_of_isIso _ (toOrbitPair A) n).1 x
        ((injective_iff_map_eq_zero _).1 (h n) _ (by rw [← rel_toOrbitPair_mulT, hx, map_zero]))
  have hs (x) : borelOperator K A x =
      GysinRanks.shift (CirclePeriodicity.mulT (ModuleCat.of K K) A) x := by
    refine PairCohomology.directSum_ext_apply (K := K) (borelOperator K A).toAddMonoidHom
      (GysinRanks.shift (CirclePeriodicity.mulT (ModuleCat.of K K) A)).toAddMonoidHom
      (fun n z ↦ ?_) x
    exact (OrbitDimension.chernOperator_of _ _ (total A) n (n + 2) (add_comm 2 n) z).trans
      (GysinRanks.shift_lof (c := CirclePeriodicity.mulT (ModuleCat.of K K) A) n z).symm
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
  refine (injective_iff_map_eq_zero _).1 (hT n) _ ?_
  rw [← GysinRanks.shift_apply_add_two, ← hs, hx]
  rfl

/-- **Degeneration.** If the restriction to the fibre is surjective, the spectral sequence of
`(X_G, A_G) → BG` degenerates. -/
theorem degenerates_circleTower {e : MilnorJoin Circle}
    (h : ∀ n, Function.Surjective (fiberPull K A e n)) : (circleTower A K).Degenerates := by
  have hT := injective_borelOperator_of_chernMul ((surjective_fiberPull_iff_injective e).1 h)
  refine RestrictionTower.degenerates_of_lifts _ fun i j hij n α ↦ ?_
  rcases lt_or_ge j 0 with hj | hj
  · have hz : Limits.IsZero (((circleTower A K).obj j).homology n) :=
      (HomologicalComplex.homologyFunctor _ _ n).map_isZero
        (isZero_preimageTower_obj _ _ _ _ _ (skeleton_eq_empty hj))
    have := ModuleCat.subsingleton_of_isZero hz
    exact ⟨0, by rw [Subsingleton.elim α 0, map_zero, map_zero]⟩
  · obtain ⟨β, rfl⟩ := surjective_circlePartIncl hj n (.inr hT) α
    exact ⟨β, (RestrictionTower.homologyMap_res_trans (circleTower A K) hij.le β).symm⟩

/-- **Permanent cocycles in the column** `E₂^{0,*}`. If the differentials `d_r`, `r ≥ 2`, of the
spectral sequence of `(X_G, A_G) → BG` vanish on the column `E^{0,*}`, the restriction to the fibre
is surjective. -/
theorem surjective_fiberPull_of_columnDegenerates (hT : (circleTower A K).ColumnDegenerates 0)
    {e : MilnorJoin Circle} (he : e ∈ stage 1) (n : ℕ) :
    Function.Surjective (fiberPull K A e n) := by
  let M := ModuleCat.of K K
  have hmem {j : ℤ} (hj : 0 ≤ j) : (Quotient.mk _ e : MilnorJoin.Base Circle) ∈ skeleton j :=
    (mk_mem_skeleton e).2 fun n hn ↦ he n (by omega)
  obtain ⟨i₀, h₀⟩ := exists_fiberOver A e (hmem le_rfl)
  obtain ⟨i₁, h₁⟩ := exists_fiberOver A e (hmem zero_le_one)
  obtain ⟨i₂, h₂⟩ := exists_fiberOver A e (hmem (Int.natCast_nonneg (n + 1)))
  have hc {S T : Set (MilnorJoin.Base Circle)} (hST : S ⊆ T) (i : underlying A ⟶ circlePart A S)
      (i' : underlying A ⟶ circlePart A T)
      (hi : ∀ x : X, (TopPair.Hom.fst i x).1 = (Quotient.mk _ (e, x) : Base X))
      (hi' : ∀ x : X, (TopPair.Hom.fst i' x).1 = (Quotient.mk _ (e, x) : Base X)) :
      i ≫ overPairMap (circleBaseHom X) hST = i' :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      exact (congrArg Subtype.val (overPairMap_fst_apply _ _ _ _)).trans
        ((hi x).trans (hi' x).symm)))
  have hf : i₂ ≫ circlePartIncl A _ = fiberIncl A e ≫ toOrbitPair A :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      refine (restrictPreimagePairMap_fst_apply _ _ _ _).trans ((h₂ x).trans ?_)
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom (toOrbitPair_fst A) _).symm)
  intro u
  have := isIso_fiberOver A he (j := 1) (by norm_num) i₁ h₁
  obtain ⟨α, rfl⟩ := (bijective_rel_of_isIso M i₁ n).2 u
  obtain ⟨β, hβ⟩ := RestrictionTower.exists_lift_of_degenerates _ hT
    (isZero_preimageTower_obj _ _ _ _ _ (skeleton_eq_empty (by norm_num))) α (n + 1)
  obtain ⟨γ, rfl⟩ := surjective_circlePartIncl (Int.natCast_nonneg (n + 1)) n
    (.inl (by push_cast; omega)) β
  refine ⟨rel M (toOrbitPair A) n γ, ?_⟩
  have e₁ := congrArg (rel M i₀ n) hβ
  refine (RelativeDouble.rel_rel _ _ n γ).trans ?_
  rw [← hf]
  refine (RelativeDouble.rel_rel _ _ n γ).symm.trans ?_
  rw [← hc (monotone_skeleton (Int.natCast_nonneg (n + 1))) i₀ i₂ h₀ h₂]
  refine (RelativeDouble.rel_rel _ _ n _).symm.trans (e₁.trans ?_)
  refine (RelativeDouble.rel_rel _ _ n α).trans ?_
  rw [hc (monotone_skeleton zero_le_one) i₀ i₁ h₀ h₁]

/-- **Totally nonhomologous to zero and the column** `E₂^{0,*}`: the restriction
`H*_G(X, A; K) → H*(X, A; K)` to the fibre is surjective if and only if the differentials `d_r`,
`r ≥ 2`, of the spectral sequence of `(X_G, A_G) → BG` vanish on the column `E^{0,*}`. -/
theorem surjective_fiberPull_iff_columnDegenerates (e : MilnorJoin Circle) :
    (∀ n, Function.Surjective (fiberPull K A e n)) ↔ (circleTower A K).ColumnDegenerates 0 := by
  refine ⟨fun h ↦ (degenerates_circleTower h).column 0, fun h ↦ ?_⟩
  obtain ⟨e', he'⟩ := nonempty_stage_one
  exact (surjective_fiberPull_iff_injective e).2 ((surjective_fiberPull_iff_injective e').1
    (surjective_fiberPull_of_columnDegenerates h he'))

/-- **Totally nonhomologous to zero and degeneration** (T. tom Dieck, *Transformation Groups*,
III.(4.16), (iii) ⇔ (v), for `p = 0`): the restriction `H*_G(X, A; K) → H*(X, A; K)` to the fibre
is surjective if and only if the Leray–Serre spectral sequence of `(X_G, A_G) → BG` degenerates. -/
theorem surjective_fiberPull_iff_degenerates (e : MilnorJoin Circle) :
    (∀ n, Function.Surjective (fiberPull K A e n)) ↔ (circleTower A K).Degenerates :=
  ⟨degenerates_circleTower, fun h ↦ (surjective_fiberPull_iff_columnDegenerates e).2 (h.column 0)⟩

end Tower

end TopComb
