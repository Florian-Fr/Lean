module

public import TopComb.GenusLocalization.NormalSigns

/-!
# The Euler class of the normal bundle of the fixed set of an element

Let `z` be an element of finite order of the circle, let `N` be a component of the fixed set of
`w = z²` in a closed manifold `M`, such that the tangent bundle of the complement of a point is
stably trivial, and let `ξ` be the normal bundle of `N`.

* `TopComb.GenusLocalization.exists_normalClass`: there is a class `s` of `ξ` over a stage and there
  are signs `c_B` for the components `B ⊆ N` of the fixed set of the circle, such that the
  restriction of the Euler class of `s` to `B` is `c_B` times the product of the Euler classes of
  the parts of the weights `i` with `wⁱ ≠ 1` of `TM ⊗ ℂ`, and the product `c_B δ_B` with the sign
  `δ_B` of the component is the same for all `B`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology unitInterval TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate Finset

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

/-- Every class is the image of a class with support in the whole space. -/
theorem surjective_forget_of_eq_univ {K : Type} [CommRing K] {X : Type} [TopologicalSpace X]
    {A : Set X} (hA : ∀ x, x ∈ A) (n : ℕ) : Surjective (forget (K := K) A n) := by
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of X) Aᶜ).snd := ⟨fun x ↦ x.2 (hA x.1)⟩
  let e := CategoryTheory.asIso ((TopPair.ofSubset (X := TopCat.of X) Aᶜ).singularCohomologyπ
    (ModuleCat.of K K) K (ModuleCat.of K K) n)
  exact e.toLinearEquiv.surjective

/-- The Chern polynomial of a bundle of rank zero has the value `1`. -/
theorem eval₂_chernPoly_of_rank_eq_zero {X V R : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {G : ComplexProjectionBundle X V} {r : ℕ}
    (hr : G.HasRank r) (h : r = 0) (K : Type) [CommRing K] [CommRing R]
    (a : EvenCohomology K (TopCat.of X) →+* R) (b : R) : (hr.chernPoly K).eval₂ a b = 1 := by
  subst h
  simp [HasRank.chernPoly]

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] {E : CircleBundle M n} {EA : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type}
  [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]
  [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContinuousSMul Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
  (hfr : HasFraming IM U V W) (hd : 3 ≤ finrank ℝ EM) {f : A → M} (hf : IsEmbedding f)
  {T : TangentModel IM E} [IsManifold IA ∞ A]
  {ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A} {φ : ξ.Total → M}
  (hφ : IsInvariantTube Circle IA IM f φ) (hcl : IsClosed (range f)) {z : Circle}
  (hw : ∀ x, z ^ 2 • f x = f x) (hwA : ∀ x : A, z ^ 2 • x = x)
  (hξ : ∀ x (v : ξ.Fiber x), z ^ 2 • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩ → v = 0)
  [PathConnectedSpace A] (hA : (∀ y : M, z ^ 2 • y = y) → Surjective f) (hz : IsOfFinOrder z)
  {q m : ℕ} (hq : finrank ℝ EM = 2 * q) (hm : ∀ l, |E.weight l| ≤ m)
  [DecidablePred fun i : Fin m ↦ (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1]

section Lift

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContMDiffConstSMul IM ∞ Circle M]
  [ContMDiffSMul (𝓡 1) IM ∞ Circle M] [IsManifold IA ∞ A] [PathConnectedSpace A] in
/-- **Classes with given restriction to a fibre.** If `ξ` is orientable of rank `k > 0`, then every
relative class of the degree `k` of a fibre is the restriction of a class of `ξ` over a stage. -/
theorem exists_supportPull_fiber_eq {N : ℕ} {K : Type} [CommRing K]
    (o : VectorBundleOrientation ξ.Model ξ.Fiber (Fin (finrank ℝ ξ.Model)))
    (hk : 0 < finrank ℝ ξ.Model) (z₀ : ScalarSphere N) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {x : A} (β : Z ≃ₗ[ℝ] ξ.Fiber x)
    (hβ : Continuous fun z ↦ (⟨x, β z⟩ : ξ.Total))
    (t : SupportGroup K ({0} : Set Z) (finrank ℝ ξ.Model)) :
    ∃ s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup K (finrank ℝ ξ.Model),
      supportPull (A := {0}) ((fiberIncl (smoothTube ξ hφ hcl).Total z₀).comp ⟨_, hβ⟩)
        (fun _ h ↦ β.map_eq_zero_iff.1 (fiberIncl_mem_support ξ hφ hcl h)) _ s = t := by
  have : ContinuousSMul Circle (smoothTube ξ hφ hcl).Total :=
    ⟨ξ.isGBundle.contMDiff_smul.continuous⟩
  let e : (smoothTube ξ hφ hcl).Total ≃ₜ TotalSpace ξ.Model ξ.Fiber := Homeomorph.refl _
  have he (y : (smoothTube ξ hφ hcl).Total) :
      y ∈ (smoothTube ξ hφ hcl).support ↔ (e y).2 = 0 := by
    obtain ⟨y, v⟩ := y
    refine ⟨?_, ?_⟩
    · rintro ⟨y', hy⟩
      obtain rfl : y' = y := congrArg TotalSpace.proj hy
      exact (TotalSpace.mk_injective (F := ξ.Model) _ hy).symm
    · rintro (h : v = 0)
      exact ⟨y, by rw [h]; rfl⟩
  have hstage := bijective_supportPull_fiberIncl K (ScalarSphere.toJoin N)
    (ScalarSphere.toJoin_smul N) (T := (smoothTube ξ hφ hcl).Total) e he
      (fun z ↦ (smoothTube ξ hφ hcl).stageMk_mem_support) hk z₀
  -- the isomorphism `β` of the fibre
  have hβc : Continuous β := by
    rw [(FiberBundle.totalSpaceMk_isInducing ξ.Model ξ.Fiber x).continuous_iff]
    exact hβ
  have hβc' : Continuous β.symm := by
    let L : ξ.Model ≃L[ℝ] ξ.Fiber x :=
      (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber x).symm
    have h₁ : Continuous (β.symm.toLinearMap ∘ₗ L.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    refine (h₁.comp L.symm.continuous).congr fun v ↦ ?_
    exact congrArg β.symm (L.apply_symm_apply v)
  let g : C(Z, ξ.Fiber x) := ⟨β, hβc⟩
  let g' : C(ξ.Fiber x, Z) := ⟨β.symm, hβc'⟩
  have hg : Bijective (supportPull (K := K) (A := {0}) (B := {0}) g
      (fun _ ↦ β.map_eq_zero_iff.1) (finrank ℝ ξ.Model)) :=
    bijective_rel_of_inverse K (mapsTo_compl_of_preimage g fun _ ↦ β.map_eq_zero_iff.1)
      (mapsTo_compl_of_preimage g' fun _ ↦ β.symm.map_eq_zero_iff.1) β.symm_apply_apply
        β.apply_symm_apply _
  obtain ⟨t', rfl⟩ := hg.2 t
  -- the multiple of the Thom class
  obtain ⟨u, hu'⟩ := o.exists_isThomClass (Fintype.card_fin _) K
  have hu := (isThomClass_iff.1 hu').2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    ((hu x).symm ▸ Submodule.mem_top (x := t') : t' ∈ Submodule.span K _)
  have h₁ : MapsTo (ContinuousMap.id (smoothTube ξ hφ hcl).Total)
      ((smoothTube ξ hφ hcl).support)ᶜ (zeroSectionCompl ξ.Model ξ.Fiber) :=
    fun y hy ↦ mem_zeroSectionCompl.2 fun h ↦ hy ((he y).2 h)
  let u' : SupportGroup K (smoothTube ξ hφ hcl).support (finrank ℝ ξ.Model) :=
    TopComb.PairLocalization.rel (ModuleCat.of K K) (TopComb.RelativeDouble.pairMap _ h₁) _ u
  obtain ⟨s, hs⟩ := hstage.2 (c • u')
  let i : C(ξ.Fiber x, (smoothTube ξ hφ hcl).Total) :=
    ⟨TotalSpace.mk x, FiberBundle.continuous_totalSpaceMk ξ.Model ξ.Fiber x⟩
  have hi : MapsTo i ({0}ᶜ : Set (ξ.Fiber x)) (zeroSectionCompl ξ.Model ξ.Fiber) :=
    fun _ hv ↦ mem_zeroSectionCompl.2 hv
  have hi' (v : ξ.Fiber x) (h : i v ∈ (smoothTube ξ hφ hcl).support) : v ∈ ({0} : Set _) :=
    (he _).1 h
  have hf : fiberThomPairMap ξ.Model ξ.Fiber x = TopComb.RelativeDouble.pairMap i hi :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ (fiberThomPairMap_fst_apply _ _ x v).trans
      (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom i) _ v).symm)
  have h₂ : supportPull i hi' _ u' = TopPair.singularCohomologyMap (R := ModuleCat.of K K)
      (fiberThomPairMap ξ.Model ξ.Fiber x) _ u := by
    rw [hf]
    exact rel_comp_eq K (mapsTo_compl_of_preimage i hi') h₁ hi (fun _ ↦ rfl) _ u
  refine ⟨s, ?_⟩
  have h₃ := supportPull_comp (A := {0}) (fiberIncl (smoothTube ξ hφ hcl).Total z₀)
    (fun _ h ↦ (smoothTube ξ hφ hcl).stageMk_mem_support.1 h) (i.comp g)
      (fun _ h ↦ β.map_eq_zero_iff.1 (hi' _ h))
        ((fiberIncl (smoothTube ξ hφ hcl).Total z₀).comp ⟨_, hβ⟩)
          (fun _ h ↦ β.map_eq_zero_iff.1 (fiberIncl_mem_support ξ hφ hcl h)) (fun _ ↦ rfl) _ s
  refine h₃.symm.trans ((congrArg _ hs).trans ?_)
  refine (supportPull_comp (A := {0}) i hi' g (fun _ ↦ β.map_eq_zero_iff.1) (i.comp g) _
    (fun _ ↦ rfl) _ _).symm.trans (congrArg _ ?_)
  exact (map_smul _ _ _).trans ((congrArg (c • ·) h₂).trans hc)

end Lift

section Pair

variable (D D' : NormalPart T ξ φ f (z ^ 2) m) {R N : ℕ}
  (hG : (normalStageBundle E D.trivial (z ^ 2) m N).HasRank R)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContinuousSMul Circle M]
  [ContMDiffConstSMul IM ∞ Circle M] [ContMDiffSMul (𝓡 1) IM ∞ Circle M] [IsManifold IA ∞ A]
  [PathConnectedSpace A] in
theorem NormalPart.finrank_model [IsManifold IM 1 M] {T : TangentModel IM E}
    (D : NormalPart T ξ φ f (z ^ 2) m) (x : D.carrier) :
    finrank ℝ ξ.Model = 2 * D.normalRank :=
  (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber (D.incl x)).toLinearEquiv.finrank_eq
    |>.symm.trans (D.finrank_eq x)

include hU hfr hd hf hφ hw hwA hξ hA hz hq hm in
omit [ContinuousSMul Circle M] in
/-- **The signs of two components of an open set of fixed points.** If the rank of the normal bundle
is zero, then the signs of the components agree. -/
theorem NormalPart.normalSign_eq_of_rank_eq_zero (x : D.carrier) (x' : D'.carrier)
    (h₀ : finrank ℝ ξ.Model = 0) : normalSign z D.rank = normalSign z D'.rank := by
  let P : Set ℕ := {i | (((z ^ 2) ^ i : Circle) : ℂ).im < 0}
  have hP (i) : i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0 := Iff.rfl
  obtain ⟨k, b, e, he, hk, hr⟩ := D.exists_frame hq hm P x
  obtain ⟨k', b', e', he', hk', hr'⟩ := D'.exists_frame hq hm P x'
  let η (j : Fin q) : ℂ := (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ)
  have hη (j) : η j = (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ) := rfl
  have hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η) := by
    rw [finrank_normalCoord hk hr hη, D.finrank_model x, NormalPart.normalRank]
  obtain ⟨ρ, e₂, β, β', L, hβ, hβ', he₂, hη', hβ₁, hβ₂, hL, hcomp, hsign⟩ :=
    exists_fibre_comparison hU hfr hd hf hw ξ hφ hwA hξ hA hz rfl hP (x := D.incl x)
      (x' := D'.incl x') (by rw [D.apply_incl]; exact he) (by rw [D'.apply_incl]; exact he') hη
        hrank
  have hs : Subsingleton (NormalCoord η) := finrank_zero_iff.1 (hrank.symm.trans h₀)
  have hem : IsEmpty {j // η j ≠ 1} := ⟨fun j ↦ zero_ne_one
    (congrFun (Subsingleton.elim (0 : NormalCoord η) 1) j)⟩
  have hc (k : Fin q → ℕ) : conjSign P (fun j : {j // η j ≠ 1} ↦ k j) = 1 := by
    rw [conjSign, Fintype.prod_empty]
  have h₅ := conjSign_mul_prod_signOf hP hk hr hη
  have h₆ := conjSign_mul_prod_signOf (k := k' ∘ ρ) (r := D'.rank) hP (fun j ↦ hk' _) (fun i ↦ by
    rw [← hr' i, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp ρ fun j ↦ if k' j = i + 1 then 1 else 0) hη'
  have h₇ : ∏ j, signOf z ((k' ∘ ρ) j) = ∏ j, signOf z (k' j) :=
    Equiv.prod_comp ρ fun j ↦ signOf z (k' j)
  rw [← h₅, ← h₆, h₇, hsign, hc, hc, LinearMap.det_eq_one_of_subsingleton]
  simp

include hU hfr hd hf hφ hw hwA hξ hA hz hq hm in
/-- A class of `ξ` over a stage restricts to a multiple of the class of the splitting over `B`. -/
theorem NormalPart.exists_restrictClass_eq [PathConnectedSpace D.carrier] (hR : 0 < R)
    (hR' : finrank ℝ ξ.Model = 2 * R)
    (s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup ℂ (2 * R)) :
    ∃ c : ℂ, restrictClass ξ hφ hcl D.incl_smul s = c • D.model.thom D.trivial N hG ℂ := by
  let P : Set ℕ := {i | (((z ^ 2) ^ i : Circle) : ℂ).im < 0}
  have hP (i) : i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0 := Iff.rfl
  let z₀ : ScalarSphere N := Classical.arbitrary _
  let x : D.carrier := Classical.arbitrary _
  obtain ⟨k, b, e, he, hk, hr⟩ := D.exists_frame hq hm P x
  let η (j : Fin q) : ℂ := (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ)
  have hη (j) : η j = (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ) := rfl
  have hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η) := by
    rw [finrank_normalCoord hk hr hη, D.finrank_model x, NormalPart.normalRank]
  have he' : IsTangentFrame T (f (D.incl x)) P k b e := by rw [D.apply_incl]; exact he
  obtain ⟨-, -, β, -, -, hβ, -, -, -, hβ₁, -⟩ :=
    exists_fibre_comparison hU hfr hd hf hw ξ hφ hwA hξ hA hz rfl hP he' he' hη hrank
  obtain ⟨Γ, Λ, hΛ, hΓ⟩ := exists_supportPull_thom ξ hφ D.trivial D.incl_smul D.apply_incl
    D.model D.model_map N z₀ he hη β hβ .id surjective_id hβ₁ hG ℂ
  obtain ⟨c, hc⟩ := (bijective_smul_fibreClass hG ℂ Γ).2 (supportPull (A := {0})
    (stageVector ξ D.incl_smul z₀ x β hβ)
      (fun _ h ↦ β.map_eq_zero_iff.1 ((stageVector_mem_support ξ D.incl_smul).1 h)) (2 * R)
        (restrictClass ξ hφ hcl D.incl_smul s))
  refine ⟨c, sub_eq_zero.1 (eq_zero_of_supportPull_stageVector ξ D.incl_smul z₀ β hβ (by omega)
    hR' _ ?_)⟩
  refine (map_sub _ _ _).trans (sub_eq_zero.2 (hc.symm.trans ?_))
  exact ((map_smul _ _ _).trans (congrArg (c • ·) hΓ)).symm

omit [ContinuousSMul Circle M] [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M] [ContMDiffConstSMul IM ∞ Circle M]
  [ContMDiffSMul (𝓡 1) IM ∞ Circle M] [IsManifold IA ∞ A] [PathConnectedSpace A] in
/-- The Euler class of the class of the splitting, for the rank `R`. -/
theorem NormalPart.evenClass_euler_thom' (h : D.normalRank = R) :
    evenClass (even_two_mul R) (Tube.euler (D.model.thom D.trivial N hG ℂ)) =
      ∏ i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1},
        WeightModel.eulerFactor D.trivial (fun i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1} ↦
          D.hasRank i) N ℂ (fun i ↦ ((i : Fin m) : ℕ) + 1) i := by
  subst h
  exact D.evenClass_euler_thom N ℂ

end Pair

section Main

variable {J₀ : Type} (D : J₀ → NormalPart T ξ φ f (z ^ 2) m)
  [∀ j, PathConnectedSpace (D j).carrier] {R : ℕ} (hR : finrank ℝ ξ.Model = 2 * R) (N : ℕ)

include hU hfr hd hf hw hwA hξ hA hz hq hm hR in
/-- **The class of the normal bundle.** Over every stage there is a class of the normal bundle `ξ`
of a component of the fixed set of `w = z²` whose Euler class restricts to every component `B` of
the fixed set of the circle in it as `δ_B` times the product of the Euler classes of the parts of
the weights `i` with `wⁱ ≠ 1`, with the sign `δ_B = normalSign z r`. -/
theorem exists_normalClass [LocallyPathConnectedSpace A] :
    ∃ s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup ℂ (2 * R), ∀ j,
      evenClass (even_two_mul R) (pull (stageMap (ScalarSphere N) (D j).incl (D j).incl_smul)
        (2 * R) (Tube.euler s)) = normalSign z (D j).rank •
          ∏ i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1},
            WeightModel.eulerFactor (D j).trivial
              (fun i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1} ↦ (D j).hasRank i) N ℂ
                (fun i ↦ ((i : Fin m) : ℕ) + 1) i := by
  have hRD (j) : (D j).normalRank = R := by
    have := (D j).finrank_model (Classical.arbitrary _)
    omega
  rcases isEmpty_or_nonempty J₀ with hJ | ⟨⟨j₀⟩⟩
  · exact ⟨0, fun j ↦ hJ.elim j⟩
  let x₀ : (D j₀).carrier := Classical.arbitrary _
  rcases R.eq_zero_or_pos with rfl | hR₀
  · have : Subsingleton ξ.Model := finrank_zero_iff.1 hR
    have hξ₀ (y : A) : Subsingleton (ξ.Fiber y) :=
      (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber y).injective.subsingleton
    obtain ⟨s, hs⟩ := surjective_forget_of_eq_univ (K := ℂ)
      (A := ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).support) (fun y ↦ by
        induction y using Quotient.inductionOn with | _ y
        obtain ⟨y, x, v⟩ := y
        exact (smoothTube ξ hφ hcl).stageMk_mem_support.2
          ⟨x, by rw [(hξ₀ x).elim v 0]; rfl⟩) 0 cohomologyOne
    refine ⟨normalSign z (D j₀).rank • s, fun j ↦ ?_⟩
    have h₁ : Tube.euler s = cohomologyOne :=
      (congrArg (pull _ 0) hs).trans (cohomologyMap_one _)
    have h₂ (i : {i : Fin m // (z ^ 2) ^ ((i : ℕ) + 1) ≠ 1}) : (D j).rank i = 0 :=
      Finset.sum_eq_zero_iff.1 (hRD j) i (Finset.mem_univ _)
    rw [Finset.prod_eq_one fun i _ ↦ eval₂_chernPoly_of_rank_eq_zero _ (h₂ i) ℂ _ _,
      NormalPart.normalSign_eq_of_rank_eq_zero hU hfr hd hf hφ hw hwA hξ hA hz hq hm (D j) (D j₀)
        (Classical.arbitrary _) x₀ hR, ← evenClass_one (K := ℂ), ← map_smul]
    refine congrArg (evenClass (even_two_mul 0)) ?_
    rw [Tube.euler, map_smul, map_smul, map_smul]
    exact congrArg (normalSign z (D j₀).rank • ·)
      ((congrArg (pull _ 0) h₁).trans (cohomologyMap_one _))
  have hG (j) : (normalStageBundle E (D j).trivial (z ^ 2) m N).HasRank R :=
    hRD j ▸ (D j).hasRank_normalStageBundle N
  let P : Set ℕ := {i | (((z ^ 2) ^ i : Circle) : ℂ).im < 0}
  have hP (i) : i ∈ P ↔ (((z ^ 2) ^ i : Circle) : ℂ).im < 0 := Iff.rfl
  let z₀ : ScalarSphere N := Classical.arbitrary _
  obtain ⟨k, b, e, he, hk, hr⟩ := (D j₀).exists_frame hq hm P x₀
  let η (j : Fin q) : ℂ := (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ)
  have hη (j) : η j = (((z ^ 2) ^ signWeight P (k j) : Circle) : ℂ) := rfl
  have hrank : finrank ℝ ξ.Model = finrank ℝ (NormalCoord η) := by
    rw [finrank_normalCoord hk hr hη, (D j₀).finrank_model x₀, NormalPart.normalRank]
  have he' : IsTangentFrame T (f ((D j₀).incl x₀)) P k b e := by rw [(D j₀).apply_incl]; exact he
  -- the element `w` acts non-trivially
  have hwt : ∃ y : M, z ^ 2 • y ≠ y := by
    by_contra! h
    have : Nontrivial ξ.Model := nontrivial_of_finrank_pos (R := ℝ) (by rw [hR]; omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : ξ.Model)
    let L := VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber ((D j₀).incl x₀)
    refine hv ((map_eq_zero_iff L.symm L.symm.injective).1 (hξ _ (L.symm v) (hφ.injective ?_)))
    rw [hφ.map_smul]
    exact h _
  obtain ⟨o⟩ := nonempty_normalOrientation hU hfr hd hw ξ hφ hwA hξ hz.pow hwt hP he' hη hrank
  obtain ⟨-, -, β, -, -, hβ, -, -, -, hβ₁, -⟩ :=
    exists_fibre_comparison hU hfr hd hf hw ξ hφ hwA hξ hA hz rfl hP he' he' hη hrank
  obtain ⟨Γ, Λ, hΛ, hΓ⟩ := exists_supportPull_thom ξ hφ (D j₀).trivial (D j₀).incl_smul
    (D j₀).apply_incl (D j₀).model (D j₀).model_map N z₀ he hη β hβ .id surjective_id hβ₁ (hG j₀) ℂ
  obtain ⟨s, hs⟩ : ∃ s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup ℂ (2 * R),
      supportPull (A := {0}) ((fiberIncl (smoothTube ξ hφ hcl).Total z₀).comp ⟨_, hβ⟩)
        (fun _ h ↦ β.map_eq_zero_iff.1 (fiberIncl_mem_support ξ hφ hcl h)) _ s =
          normalSign z (D j₀).rank • fibreClass (hG j₀) ℂ Γ := by
    have hk₀ : 0 < finrank ℝ ξ.Model := by omega
    have := exists_supportPull_fiber_eq hφ hcl (K := ℂ) (N := N) o hk₀ z₀ β hβ
    rw [hR] at this
    exact this _
  have hc (j) : ∃ c : ℂ, restrictClass ξ hφ hcl (D j).incl_smul s =
      c • (D j).model.thom (D j).trivial N (hG j) ℂ :=
    (D j).exists_restrictClass_eq hU hfr hd hf hφ hcl hw hwA hξ hA hz hq hm (hG j) hR₀ hR s
  choose c hc using hc
  have hc₀ : c j₀ = normalSign z (D j₀).rank := by
    refine (bijective_smul_fibreClass (hG j₀) ℂ Γ).1 (Eq.trans ?_ hs)
    refine Eq.trans ?_ (supportPull_restrictClass ξ hφ hcl (D j₀).incl_smul z₀ β hβ s)
    exact ((congrArg _ (hc j₀)).trans ((map_smul _ _ _).trans (congrArg (c j₀ • ·) hΓ))).symm
  have hc₁ (j) : c j = normalSign z (D j).rank := by
    have h := NormalPart.mul_normalSign_eq hU hfr hd hf hφ hcl hw hwA hξ hA hz hq hm (D j) (D j₀)
      (hG j) (hG j₀) (Classical.arbitrary _) x₀ s (hc j) (hc j₀)
    rw [hc₀, normalSign_mul_self] at h
    calc c j = c j * normalSign z (D j).rank * normalSign z (D j).rank := by
          rw [mul_assoc, normalSign_mul_self, mul_one]
      _ = _ := by rw [h, one_mul]
  refine ⟨s, fun j ↦ ?_⟩
  rw [← euler_restrictClass ξ hφ hcl, hc j, hc₁ j, ← (D j).evenClass_euler_thom' (hG j) (hRD j),
    ← map_smul]
  refine congrArg _ ?_
  rw [Tube.euler, map_smul, map_smul]
  rfl

end Main

end TopComb.GenusLocalization
