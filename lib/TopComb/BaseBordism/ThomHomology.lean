module

public import TopComb.BaseBordism.ThomConnectivity
public import TopComb.Cohomology.ThomArbitraryBase
public import TopComb.GCW.LefschetzCompact.SingularLefschetz
public import TopComb.StableTorsion.StableRange
public import TopComb.Volovikov.FieldAcyclic
public import TauCeti.Topology.VectorBundle.IdempotentRange

@[expose] public section

/-!
# The cohomology of a Thom space

Let `P` be a bounded family of projections of rank `r ≥ 2` over an arbitrary space `K`, with a class
`Θ ∈ Hʳ(Tot, Tot ∖ 0; ℝ)` that is nonzero on each fibre. If `Hᵖ(K; ℝ) = 0`, then
`Hᵖ⁺ʳ(Th(P); ℝ) = 0` (`TopComb.BaseBordism.subsingleton_absH_thomSpace`). The complement of the zero
section in `Th(P)` contracts to `∞`
(`TopComb.BaseBordism.contractibleSpace_zeroSection_compl`), the excision of `∞` gives the pair
`(Tot, Tot ∖ 0)`, and this pair has the cohomology of `K` by the Thom isomorphism over an arbitrary
base with coefficients in a field.

If moreover `r ≥ p + 2`, then the elements of `πₚ₊ᵣ(Th(P))` have finite order
(`TopComb.BaseBordism.exists_pow_eq_one_thomSpace`).
-/

noncomputable section

open Set Function Topology TauCeti Module Bundle
open TopComb.FramedManifolds
open scoped unitInterval

namespace TopComb.BaseBordism

variable {K E F : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)}

variable (P) in
/-- The zero section in the Thom space. -/
def thomZero : Set (ThomSpace P) := ThomSpace.coe '' {z : Tot P | ‖z.vec‖ ≤ 0}

theorem coe_mem_thomZero {z : Tot P} : ThomSpace.coe z ∈ thomZero P ↔ z.vec = 0 := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain rfl := ThomSpace.coe_injective h
    exact norm_le_zero_iff.1 hw
  · exact fun h => ⟨z, norm_le_zero_iff.2 h, rfl⟩

theorem infty_notMem_thomZero : ThomSpace.infty ∉ thomZero P := by
  rintro ⟨w, -, h⟩
  exact ThomSpace.coe_ne_infty w h

/-- If the cohomology with real coefficients vanishes in degree `n`, then so does the rational
homology. -/
theorem subsingleton_homology_rat {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : Subsingleton (AbsH ℝ X n)) :
    Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology n) := by
  have h₁ : Subsingleton (((singularChains ℝ).obj (TopCat.of X)).homology n) :=
    ModuleCat.subsingleton_of_isZero
      ((Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology ℝ (TopCat.of X) n).2
        h)
  let _ := (algebraMap ℚ ℝ).toAlgebra
  obtain ⟨e⟩ := nonempty_singularHomology_linearEquiv (X := X) (algebraMap ℚ ℝ) n
  have h₂ := e.injective.subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality ℚ ℝ _

/-- If the rational homology vanishes in degree `n`, then so does the cohomology with real
coefficients. -/
theorem subsingleton_absH_of_rat {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology n)) :
    Subsingleton (AbsH ℝ X n) := by
  let _ := (algebraMap ℚ ℝ).toAlgebra
  obtain ⟨e⟩ := nonempty_singularHomology_linearEquiv (X := X) (algebraMap ℚ ℝ) n
  have h₁ : Subsingleton (((singularChains ℝ).obj (TopCat.of X)).homology n) :=
    e.symm.injective.subsingleton
  exact (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology ℝ
    (TopCat.of X) n).1 (ModuleCat.isZero_iff_subsingleton.2 h₁)

/-- **The complement of the zero section is contractible**: the homotopy
`(t, z) ↦ z / (1 - t)` moves all nonzero vectors to `∞`. -/
theorem contractibleSpace_zeroSection_compl :
    ContractibleSpace ((thomZero P)ᶜ : Set (ThomSpace P)) := by
  let A : Set (ThomSpace P) := (thomZero P)ᶜ
  let D : Set (I × A) := {z | z.2.1 ≠ ThomSpace.infty ∧ (z.1 : ℝ) < 1}
  have hD : IsOpen D := (ThomSpace.isOpen_ne_infty.preimage
    (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
  let pr : C(D, Tot P) := ⟨fun z => z.1.2.1.toTot z.2.1, ThomSpace.continuous_toTot.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
      fun z : D => z.2.1)⟩
  have hpr (z : D) : ThomSpace.coe (pr z) = z.1.2.1 := ThomSpace.coe_toTot _ z.2.1
  have hvec (z : D) : (pr z).vec = z.1.2.1.vec := ThomSpace.vec_toTot _ z.2.1
  have hpr₀ (z : D) : (pr z).vec ≠ 0 := fun h => z.1.2.2 (hpr z ▸ coe_mem_thomZero.2 h)
  let u : C(D, Tot P) := ⟨fun z => .of (pr z).pt ((1 - (z.1.1 : ℝ))⁻¹ • (pr z).vec) (by
      rw [map_smul, Tot.apply_vec]), Tot.continuous_iff.2 ⟨by
        change Continuous fun z => (pr z).pt
        fun_prop,
        (Continuous.inv₀ (by fun_prop) fun z => (sub_pos.2 z.2.2).ne').smul
          (Tot.continuous_vec.comp pr.continuous)⟩⟩
  obtain ⟨H, h, h'⟩ := ThomSpace.exists_extension hD u fun R => by
    let T : Set (I × A) := (fun z => z.2.1) ⁻¹' (ThomSpace.coe '' {z : Tot P | ‖z.vec‖ ≤ |R|})
    have hT : IsClosed T := (ThomSpace.isClosed_norm_le _).preimage
      (continuous_subtype_val.comp continuous_snd)
    have hTi : MapsTo (fun z : I × A => z.2.1) T {z | z ≠ ThomSpace.infty} := by
      rintro z ⟨w, -, hw⟩
      exact hw ▸ ThomSpace.coe_ne_infty w
    have h₃ : ContinuousOn (fun z : I × A => R * (1 - (z.1 : ℝ)) - ‖z.2.1.vec‖) T :=
      (by fun_prop : ContinuousOn (fun z : I × A => R * (1 - (z.1 : ℝ))) _).sub
        (ThomSpace.continuousOn_vec.comp
          (continuous_subtype_val.comp continuous_snd).continuousOn hTi).norm
    convert h₃.preimage_isClosed_of_isClosed hT (isClosed_Ici (a := (0 : ℝ))) using 1
    ext z
    have key (hz : (z.1 : ℝ) < 1) (w : E) : ‖(1 - (z.1 : ℝ))⁻¹ • w‖ ≤ R ↔
        0 ≤ R * (1 - (z.1 : ℝ)) - ‖w‖ := by
      have h₄ : 0 < 1 - (z.1 : ℝ) := sub_pos.2 hz
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h₄.le, inv_mul_le_iff₀ h₄, sub_nonneg, mul_comm]
    constructor
    · rintro ⟨h, h'⟩
      have h₅ := (key h.2 _).1 h'
      refine ⟨⟨pr ⟨z, h⟩, ?_, hpr ⟨z, h⟩⟩, by
        change 0 ≤ _ - ‖z.2.1.vec‖
        rw [← hvec ⟨z, h⟩]
        exact h₅⟩
      have h₈ : R * (1 - (z.1 : ℝ)) ≤ |R| := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self R) (sub_nonneg.2 z.1.2.2)).trans ?_
        exact mul_le_of_le_one_right (abs_nonneg R) (by linarith [z.1.2.1])
      exact (sub_nonneg.1 h₅).trans h₈
    · rintro ⟨⟨w, hw, hwz⟩, h'⟩
      have hwz' : ThomSpace.coe w = z.2.1 := hwz
      have hw₀ : w.vec ≠ 0 := fun h => z.2.2 (hwz' ▸ coe_mem_thomZero.2 h)
      have h₇ : 0 ≤ R * (1 - (z.1 : ℝ)) - ‖w.vec‖ := by
        have h₈ : 0 ≤ R * (1 - (z.1 : ℝ)) - ‖z.2.1.vec‖ := h'
        rwa [show z.2.1 = _ from hwz.symm, ThomSpace.vec_coe] at h₈
      have h₅ : (z.1 : ℝ) < 1 := by
        refine lt_of_le_of_ne z.1.2.2 fun h₆ => hw₀ ?_
        rw [h₆, sub_self, mul_zero, zero_sub, neg_nonneg] at h₇
        exact norm_le_zero_iff.1 h₇
      have hzD : z ∈ D := ⟨hTi ⟨w, hw, hwz⟩, h₅⟩
      refine ⟨hzD, (key h₅ _).2 ?_⟩
      rwa [show pr ⟨z, hzD⟩ = w from ThomSpace.coe_injective ((hpr _).trans hwz.symm)]
  have hA (z) : H z ∈ A := by
    by_cases hz : z ∈ D
    · rw [h ⟨z, hz⟩]
      refine fun h₁ => smul_ne_zero (inv_ne_zero (sub_pos.2 hz.2).ne') (hpr₀ ⟨z, hz⟩)
        (coe_mem_thomZero.1 h₁)
    · rw [h' z hz]
      exact infty_notMem_thomZero
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨ThomSpace.infty, infty_notMem_thomZero⟩, ⟨?_⟩⟩
  exact
    { toFun := fun z => ⟨H z, hA z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun a => Subtype.ext (by
        by_cases ha : a.1 = ThomSpace.infty
        · exact (h' (0, a) fun h => h.1 ha).trans ha.symm
        · refine (h ⟨(0, a), ha, zero_lt_one⟩).trans (Eq.trans ?_ (hpr ⟨(0, a), ha, zero_lt_one⟩))
          refine congrArg _ (Tot.ext rfl ?_)
          change (1 - (0 : ℝ))⁻¹ • _ = _
          rw [sub_zero, inv_one, one_smul])
      map_one_left := fun a => Subtype.ext (h' (1, a) fun h => lt_irrefl _ h.2) }

section Range

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- The total space of the bundle of the ranges of the projections is the space `Tot(P)`. -/
def rangeHomeomorph (hP : ∀ x, IsIdempotentElem (P x)) :
    TotalSpace F (fun x => (P x).range) ≃ₜ Tot P where
  toFun v := .of v.proj (v.2 : E) (by
    obtain ⟨w, hw⟩ := v.2.2
    rw [← hw]
    exact congrArg (fun φ : E →L[ℝ] E => φ w) (hP v.proj))
  invFun z := ⟨z.pt, ⟨z.vec, z.vec, z.apply_vec⟩⟩
  left_inv v := rfl
  right_inv z := rfl
  continuous_toFun := Tot.continuous_iff.2
    ⟨continuous_fst.comp (isEmbedding_totalSpace_range F P).continuous,
      continuous_snd.comp (isEmbedding_totalSpace_range F P).continuous⟩
  continuous_invFun := (isEmbedding_totalSpace_range F P).continuous_iff.2
    (Tot.continuous_pt.prodMk Tot.continuous_vec)

variable {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)}

/-- A homeomorphism of pairs and its inverse cancel in cohomology. -/
theorem pairPull_symm_pairPull_self {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (h : MapsTo (e : C(X, Y)) A B)
    (h' : MapsTo (e.symm : C(Y, X)) B A) (n : ℕ) (b : PairH ℝ Y B n) :
    pairPull (e.symm : C(Y, X)) h' n (pairPull (e : C(X, Y)) h n b) = b := by
  refine (pairPull_pairPull _ h' _ h n b).trans ?_
  exact (DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext e.apply_symm_apply) _
    (mapsTo_id B) n) b).trans (pairPull_id _ n b)

/-- The composition of three maps of pairs. -/
theorem pairPull_comp_three {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y} {C : Set Z} {D : Set W}
    (f : C(X, Y)) (hf : MapsTo f A B) (g : C(Y, Z)) (hg : MapsTo g B C) (h : C(Z, W))
    (hh : MapsTo h C D) (l : C(X, W)) (hl : MapsTo l A D) (H : ∀ x, h (g (f x)) = l x) (n : ℕ)
    (a : PairH ℝ W D n) :
    pairPull f hf n (pairPull g hg n (pairPull h hh n a)) = pairPull l hl n a := by
  obtain rfl : (h.comp g).comp f = l := ContinuousMap.ext H
  rw [pairPull_pairPull, pairPull_pairPull]
  rfl

/-- A class that is nonzero on each fibre generates the cohomology of each fibre. -/
theorem span_pairPull_eq_top {V : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (φ : F ≃L[ℝ] V)
    {a : PairH ℝ V {0}ᶜ (finrank ℝ F)}
    (hφ : MapsTo (φ : C(F, V)) {0}ᶜ {0}ᶜ) (ha : pairPull (φ : C(F, V)) hφ (finrank ℝ F) a ≠ 0) :
    Submodule.span ℝ {a} = ⊤ := by
  obtain ⟨u, -, -, hu⟩ := exists_generator F
  have hφ' : MapsTo (φ.symm : C(V, F)) {0}ᶜ {0}ᶜ := fun _ hx h => hx (φ.symm.map_eq_zero_iff.1 h)
  have hinv (b : PairH ℝ V {0}ᶜ (finrank ℝ F)) :
      pairPull (φ.symm : C(V, F)) hφ' _ (pairPull (φ : C(F, V)) hφ _ b) = b :=
    pairPull_symm_pairPull_self φ.toHomeomorph hφ hφ' _ b
  refine Submodule.eq_top_iff'.2 fun b => Submodule.mem_span_singleton.2 ?_
  obtain ⟨c, hc⟩ := hu (pairPull (φ : C(F, V)) hφ _ a)
  obtain ⟨c', hc'⟩ := hu (pairPull (φ : C(F, V)) hφ _ b)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact ha (hc.trans (zero_smul ℝ u))
  refine ⟨c' * c⁻¹, ?_⟩
  rw [← hinv b, hc', ← hinv a, hc, ← map_smul, smul_smul, inv_mul_cancel_right₀ hc₀]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The Thom isomorphism, for a class whose restriction to each fibre is not zero: the cohomology of
the pair of the total space and the nonzero vectors vanishes in degree `p + r` if that of the base
vanishes in degree `p`. -/
theorem subsingleton_pairH_totalSpace {V : K → Type} [TopologicalSpace (TotalSpace F V)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    [FiberBundle F V] [VectorBundle ℝ F V] (hF : 2 ≤ finrank ℝ F)
    (mk : ∀ b, C(V b, TotalSpace F V)) (hmk : ∀ b v, mk b v = ⟨b, v⟩)
    (hmk' : ∀ b, MapsTo (mk b) {0}ᶜ (zeroSectionCompl F V))
    {u : PairH ℝ (TotalSpace F V) (zeroSectionCompl F V) (finrank ℝ F)}
    (φ : ∀ b, F ≃L[ℝ] V b) (hφ : ∀ b, MapsTo (φ b : C(F, V b)) {0}ᶜ {0}ᶜ)
    (hu : ∀ b, pairPull (φ b : C(F, V b)) (hφ b) _ (pairPull (mk b) (hmk' b) _ u) ≠ 0)
    {p m : ℕ} (hm : p + finrank ℝ F = m) (hK : Subsingleton (AbsH ℝ K p)) :
    Subsingleton (PairH ℝ (TotalSpace F V) (zeroSectionCompl F V) m) := by
  obtain rfl : mk = fun b => ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F V b⟩ :=
    funext fun b => ContinuousMap.ext (hmk b)
  have hu' : IsThomClass (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) F V u := by
    refine isThomClass_iff.2 ⟨inferInstance, fun b => ?_⟩
    rw [fiberThomPairMap_eq_ofSubsetMap]
    exact span_pairPull_eq_top (φ b) (hφ b) (hu b)
  exact (IsThomClass.bijective_thomMap_of_field (ModuleCat.of ℝ ℝ) hF hu' hm).2.subsingleton

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The Thom isomorphism for a pair `(T, D)` that is homeomorphic to the pair of the total space and
the nonzero vectors of a vector bundle. -/
theorem subsingleton_pairH_of_homeomorph {V : K → Type} [TopologicalSpace (TotalSpace F V)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    [FiberBundle F V] [VectorBundle ℝ F V] (hF : 2 ≤ finrank ℝ F)
    (φ : ∀ b, F ≃L[ℝ] V b) {T : Type} [TopologicalSpace T] {D : Set T} (h : TotalSpace F V ≃ₜ T)
    (hD : ∀ v, h v ∈ D ↔ v.2 ≠ 0) (j : ∀ _ : K, C(F, T)) (hj : ∀ b y, j b y = h ⟨b, φ b y⟩)
    (hj' : ∀ b, MapsTo (j b) {0}ᶜ D) {u : PairH ℝ T D (finrank ℝ F)}
    (hu : ∀ b, pairPull (j b) (hj' b) _ u ≠ 0) {p m : ℕ} (hm : p + finrank ℝ F = m)
    (hK : Subsingleton (AbsH ℝ K p)) : Subsingleton (PairH ℝ T D m) := by
  have hh : MapsTo (h : C(TotalSpace F V, T)) (zeroSectionCompl F V) D :=
    fun v hv => (hD v).2 (mem_zeroSectionCompl.1 hv)
  have hh' : MapsTo (h.symm : C(T, TotalSpace F V)) D (zeroSectionCompl F V) := fun z hz =>
    mem_zeroSectionCompl.2 ((hD _).1 (show h (h.symm z) ∈ D from (h.apply_symm_apply z).symm ▸ hz))
  have hφ (b) : MapsTo (φ b : C(F, V b)) {0}ᶜ {0}ᶜ :=
    fun _ hx h => hx ((φ b).map_eq_zero_iff.1 h)
  let mk (b : K) : C(V b, TotalSpace F V) :=
    ⟨fun v => ⟨b, v⟩, FiberBundle.continuous_totalSpaceMk F V b⟩
  have hmk (b) : MapsTo (mk b) {0}ᶜ (zeroSectionCompl F V) :=
    fun _ hx => mem_zeroSectionCompl.2 hx
  have h₂ : Subsingleton (PairH ℝ (TotalSpace F V) (zeroSectionCompl F V) m) := by
    refine subsingleton_pairH_totalSpace hF mk (fun _ _ => rfl) hmk
      (u := pairPull (h : C(TotalSpace F V, T)) hh _ u) φ hφ (fun b h₀ => ?_) hm hK
    refine hu b (Eq.trans (Eq.symm ?_) h₀)
    exact pairPull_comp_three (φ b : C(F, V b)) (hφ b) (mk b) (hmk b) (h : C(TotalSpace F V, T))
      hh (j b) (hj' b) (fun y => (hj b y).symm) _ u
  exact (LeftInverse.surjective (g := pairPull (h : C(TotalSpace F V, T)) hh m)
    (pairPull_symm_pairPull_self h hh hh' m)).subsingleton

/-- **The cohomology of the pair of the total space and the nonzero vectors** vanishes in degree
`p + r` if that of the base vanishes in degree `p`. -/
theorem subsingleton_pairH_tot (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F)
    (hF : 2 ≤ finrank ℝ F) (hΘ : IsFibrewiseNonzero F Θ) {p m : ℕ} (hm : p + finrank ℝ F = m)
    (hK : Subsingleton (AbsH ℝ K p)) : Subsingleton (PairH ℝ (Tot P) {z | z.vec ≠ 0} m) := by
  have hφ (x) : Nonempty (F ≃L[ℝ] (P x).range) := ⟨ContinuousLinearEquiv.ofFinrankEq (hr x).symm⟩
  let _ : FiberBundle F fun x => (P x).range := rangeFiberBundle P.continuous hP hφ
  have : VectorBundle ℝ F fun x => (P x).range := rangeVectorBundle P.continuous hP hφ
  let φ (x) : F ≃L[ℝ] (P x).range := (hφ x).some
  let ι (x : K) : F →L[ℝ] E := (P x).range.subtypeL.comp (φ x : F →L[ℝ] (P x).range)
  have hι (x y) : P x (ι x y) = ι x y := by
    obtain ⟨w, hw⟩ := (φ x y).2
    change P x (φ x y : E) = (φ x y : E)
    rw [← hw]
    exact congrArg (fun φ : E →L[ℝ] E => φ w) (hP x)
  have hι' (x) : Injective (ι x) := Subtype.val_injective.comp (φ x).injective
  have hD (v : TotalSpace F fun x => (P x).range) :
      rangeHomeomorph F hP v ∈ {z : Tot P | z.vec ≠ 0} ↔ v.2 ≠ 0 :=
    ⟨fun h h₀ => h (congrArg Subtype.val h₀), fun h h₀ => h (Subtype.ext h₀)⟩
  exact subsingleton_pairH_of_homeomorph hF φ (rangeHomeomorph F hP)
    hD
    (fun x => fibreMap x (ι x) (hι x)) (fun _ _ => rfl)
    (fun x => mapsTo_fibreMap (hι x) (hι' x)) (fun x => hΘ x (ι x) (hι x) (hι' x)) hm hK

/-- **The cohomology of the Thom space**: if `Hᵖ(K; ℝ) = 0`, then `Hᵖ⁺ʳ(Th(P); ℝ) = 0`. -/
theorem subsingleton_absH_thomSpace (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F)
    (hF : 2 ≤ finrank ℝ F) (hΘ : IsFibrewiseNonzero F Θ) {p m : ℕ} (hm : p + finrank ℝ F = m)
    (hK : Subsingleton (AbsH ℝ K p)) : Subsingleton (AbsH ℝ (ThomSpace P) m) := by
  have h₀ := subsingleton_pairH_tot hP hr hF hΘ hm hK
  have h₁ : MapsTo (⟨ThomSpace.coe, ThomSpace.continuous_coe⟩ : C(Tot P, ThomSpace P))
      {z | z.vec ≠ 0} (thomZero P)ᶜ := fun _ hz h => hz (coe_mem_thomZero.1 h)
  have h₂ : Subsingleton (PairH ℝ (ThomSpace P) (thomZero P)ᶜ m) :=
    (bijective_pairPull_of_isOpenEmbedding (k := ℝ)
      (e := (⟨ThomSpace.coe, ThomSpace.continuous_coe⟩ : C(Tot P, ThomSpace P)))
      ThomSpace.isOpenEmbedding_coe (ThomSpace.isClosed_norm_le 0) (image_subset_range _ _) h₁
      (fun _ hx h => hx (coe_mem_thomZero.2 h)) m).1.subsingleton
  have : ContractibleSpace ((thomZero P)ᶜ : Set (ThomSpace P)) :=
    contractibleSpace_zeroSection_compl
  have h₃ : Subsingleton (AbsH ℝ ((thomZero P)ᶜ : Set (ThomSpace P)) m) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _ _
      (by omega))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, rfl⟩ := (absPull_val_eq_zero_iff (thomZero P)ᶜ m x).1 (Subsingleton.elim _ _)
  exact (congrArg _ (Subsingleton.elim a 0)).trans (map_zero _)

/-- **The homotopy groups of the Thom space in the stable range**: if `Hᵖ(K; ℝ) = 0` and `r ≥ p + 2`
is the rank of the bundle, then each element of `πₚ₊ᵣ(Th(P))` has finite order. -/
theorem exists_pow_eq_one_thomSpace (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ}
    (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F)
    (hΘ : IsFibrewiseNonzero F Θ) {p L : ℕ} [Nonempty (Fin L)] (hF : p + 2 ≤ finrank ℝ F)
    (hL : p + finrank ℝ F = L) (hK : Subsingleton (AbsH ℝ K p))
    (a : HomotopyGroup (Fin L) (ThomSpace P) ThomSpace.infty) : ∃ m : ℕ, a ^ (m + 1) = 1 := by
  refine StableTorsion.exists_pow_eq_one_homotopyGroup (N := finrank ℝ F) ThomSpace.infty
    (by omega) (fun k hk => subsingleton_homotopyGroup_thomSpace hP hC fun x => (hr x).symm ▸ hk)
    (by omega) (by omega) ?_ a
  exact subsingleton_homology_rat (subsingleton_absH_thomSpace hP hr (by omega) hΘ hL hK)

end Range

end TopComb.BaseBordism
