module

public import TopComb.EquivariantHomotopy.DegreeCongruences.PoleProjection
public import TopComb.TransformationGroups.CircleDegrees.SumDegree

/-!
# Degrees of maps between one-point compactifications of complex vector spaces

Let `V` and `W` be finite-dimensional complex inner product spaces and let `f : S^V → S^W` be a map
of the one-point compactifications.

* `TopComb.suspMap`: the suspension of `f`, as a radial map `V ⊕ ℂ → W ⊕ ℂ`.
* `TopComb.onePointDegree`: the degree `d(f)`, defined as the degree of this radial map. It is `0`
  if `V` and `W` have different dimensions (`TopComb.onePointDegree_of_finrank_ne`), it does not
  change under complex isometries (`TopComb.onePointDegree_congr`), and for `V = W ≠ 0` it is the
  degree in cohomology (`TopComb.onePointDegree_eq_selfMapDegree`). For `V = W = 0` and pointed maps
  it is `1` for the identity of `S⁰` and `0` for the constant map.
* `TopComb.UnitaryRep.fixedOnePointMap`: the map `f^H : S^(V^H) → S^(W^H)` of the fixed point sets
  given by an equivariant map `f`.
* `TopComb.UnitaryRep.suspEquivariant`, `TopComb.UnitaryRep.fixedDegree_suspEquivariant`: the
  suspension of `f` as an equivariant map `S(V ⊕ ℂ) → S(W ⊕ ℂ)`, and its fixed point degrees.
-/

@[expose] public section

noncomputable section

open Metric Module Topology Filter
open scoped OnePoint

namespace TopComb

section Suspension

variable {V W V' W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']

variable (V) in
/-- The identification `V ⊕ ℂ = (V ⊕ ℝ) ⊕ ℝ`. -/
def splitComplex : WithLp 2 (V × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (V × ℝ) × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst, x.snd.re), x.snd.im)
  invFun y := WithLp.toLp 2 (y.fst.fst, ⟨y.fst.snd, y.snd⟩)
  map_add' _ _ := rfl
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)) ?_)
    · exact Complex.smul_re c x.snd
    · exact Complex.smul_im c x.snd
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine Eq.trans ?_ (WithLp.prod_norm_sq_eq_of_L2 x).symm
    refine (congrArg (· + _) (WithLp.prod_norm_sq_eq_of_L2 _)).trans ?_
    change ‖x.fst‖ ^ 2 + ‖x.snd.re‖ ^ 2 + ‖x.snd.im‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring

/-- **The suspension** of a map `S^V → S^W`, as a radial map `V ⊕ ℂ → W ⊕ ℂ`. -/
def suspMap (f : C(OnePoint V, OnePoint W)) :
    RadialMap (WithLp 2 (V × ℂ)) (WithLp 2 (W × ℂ)) :=
  (RadialMap.ofIsometry (splitComplex W).symm).comp
    (((poleRadialMap f).prod (RadialMap.id ℝ)).comp (RadialMap.ofIsometry (splitComplex V)))

theorem suspMap_apply (f : C(OnePoint V, OnePoint W)) (x : WithLp 2 (V × ℂ)) :
    suspMap f x = WithLp.toLp 2 ((poleRadialMap f (WithLp.toLp 2 (x.fst, x.snd.re))).fst,
      ⟨(poleRadialMap f (WithLp.toLp 2 (x.fst, x.snd.re))).snd, x.snd.im⟩) := rfl

/-- The suspension is natural for isometries. -/
theorem suspMap_isometry (i : V' →ₗᵢ[ℂ] V) (j : W' →ₗᵢ[ℂ] W) {f : C(OnePoint V, OnePoint W)}
    {f' : C(OnePoint V', OnePoint W')} (h : ∀ p, f (OnePoint.map i p) = OnePoint.map j (f' p))
    (x : WithLp 2 (V' × ℂ)) : suspMap f (WithLp.toLp 2 (i x.fst, x.snd)) =
      WithLp.toLp 2 (j (suspMap f' x).fst, (suspMap f' x).snd) := by
  let i' : V' →ₗᵢ[ℝ] V := ⟨i.toLinearMap.restrictScalars ℝ, i.norm_map⟩
  let j' : W' →ₗᵢ[ℝ] W := ⟨j.toLinearMap.restrictScalars ℝ, j.norm_map⟩
  have h1 := poleRadialMap_isometryCone i' j' h (WithLp.toLp 2 (x.fst, x.snd.re))
  rw [suspMap_apply, suspMap_apply]
  exact congrArg (fun y : WithLp 2 (W × ℝ) ↦
    (WithLp.toLp 2 (y.fst, (⟨y.snd, x.snd.im⟩ : ℂ)) : WithLp 2 (W × ℂ))) h1

/-- **The degree of a map `S^V → S^W`** of one-point compactifications of complex vector spaces. -/
def onePointDegree (f : C(OnePoint V, OnePoint W)) : ℤ := (suspMap f).complexDegree

theorem finrank_prod_complex (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : finrank ℂ (WithLp 2 (V × ℂ)) = finrank ℂ V + 1 := by
  rw [(WithLp.linearEquiv 2 ℂ (V × ℂ)).finrank_eq, finrank_prod, finrank_self]

/-- The degree is `0` if the dimensions are different. -/
theorem onePointDegree_of_finrank_ne (h : finrank ℂ V ≠ finrank ℂ W)
    (f : C(OnePoint V, OnePoint W)) : onePointDegree f = 0 := by
  refine RadialMap.complexDegree_of_finrank_ne ?_ _
  rw [finrank_prod_complex, finrank_prod_complex]
  omega

/-- The degree does not change under complex isometries of the source and of the target. -/
theorem onePointDegree_congr (a : V' ≃ₗᵢ[ℂ] V) (b : W' ≃ₗᵢ[ℂ] W) {f : C(OnePoint V, OnePoint W)}
    {f' : C(OnePoint V', OnePoint W')} (h : ∀ p, f (OnePoint.map a p) = OnePoint.map b (f' p)) :
    onePointDegree f = onePointDegree f' :=
  RadialMap.complexDegree_congr (LinearIsometryEquiv.withLpProdCongr 2 a (.refl ℂ ℂ))
    (LinearIsometryEquiv.withLpProdCongr 2 b (.refl ℂ ℂ)) _ _
      (suspMap_isometry a.toLinearIsometry b.toLinearIsometry h)

end Suspension

/-! ### Self-maps -/

section SelfMaps

/-- The identification `(E ⊕ ℝ) ⊕ ℂ = E ⊕ (ℝ ⊕ ℂ)`. -/
def assocReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WithLp 2 (WithLp 2 (E × ℝ) × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (E × WithLp 2 (ℝ × ℂ)) where
  toFun x := WithLp.toLp 2 (x.fst.fst, WithLp.toLp 2 (x.fst.snd, x.snd))
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (y.fst, y.snd.fst), y.snd.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine Eq.trans ?_ (WithLp.prod_norm_sq_eq_of_L2 x).symm
    refine (congrArg (_ + ·) (WithLp.prod_norm_sq_eq_of_L2 _)).trans ?_
    refine Eq.trans ?_ (congrArg (· + _) (WithLp.prod_norm_sq_eq_of_L2 x.fst)).symm
    exact (add_assoc _ _ _).symm

/-- The degree does not change under suspension. -/
theorem RadialMap.degree_prod_id_real {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E) (F : RadialMap E E) :
    (F.prod (RadialMap.id ℝ)).degree = F.degree := by
  have hC : 2 ≤ finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  have h1 : 2 ≤ finrank ℝ (WithLp 2 (E × ℝ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, finrank_prod]
    omega
  have h2 : 2 ≤ finrank ℝ (WithLp 2 (ℝ × ℂ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, finrank_prod]
    omega
  have h3 := RadialMap.degree_prod h1 hC (F.prod (RadialMap.id ℝ)) (RadialMap.id ℂ)
  have h4 := RadialMap.degree_prod hE h2 F (RadialMap.id (WithLp 2 (ℝ × ℂ)))
  rw [RadialMap.degree_id, mul_one] at h3 h4
  rw [← h3, ← h4]
  exact (RadialMap.degree_conj (assocReal E) _ _ fun x ↦ rfl).symm

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- For a self-map of `S^V` the degree is the degree of the suspension. -/
theorem onePointDegree_eq_degree (f : C(OnePoint V, OnePoint V)) :
    onePointDegree f = ((poleRadialMap f).prod (RadialMap.id ℝ)).degree := by
  rw [onePointDegree, RadialMap.complexDegree_eq_degree]
  refine (RadialMap.degree_conj (splitComplex V) _ _ fun x ↦ ?_).symm
  exact ((splitComplex V).apply_symm_apply _).symm

/-- **For self-maps of `S^V`, `V ≠ 0`, the degree is the degree in cohomology.** -/
theorem onePointDegree_eq_selfMapDegree [Nontrivial V] (f : C(OnePoint V, OnePoint V)) :
    onePointDegree f = selfMapDegree (finrank ℝ V) f := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have h1 : 0 < finrank ℂ V := finrank_pos
  have h2 : finrank ℝ V = 2 * finrank ℂ V := finrank_real_of_complex V
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ V = m + 2 := ⟨finrank ℝ V - 2, by omega⟩
  rw [onePointDegree_eq_degree, RadialMap.degree_prod_id_real, degree_poleRadialMap hm, hm]
  rw [(WithLp.linearEquiv 2 ℝ (V × ℝ)).finrank_eq, finrank_prod]
  omega

theorem poleRadialMap_id : poleRadialMap (ContinuousMap.id (OnePoint V)) = RadialMap.id _ :=
  RadialMap.eq_of_poleFun fun p ↦ poleRadialMap_poleFun _ p

/-- The degree of the identity is `1`. -/
theorem onePointDegree_id : onePointDegree (ContinuousMap.id (OnePoint V)) = 1 := by
  rw [onePointDegree_eq_degree, poleRadialMap_id,
    ← RadialMap.degree_id (E := WithLp 2 (WithLp 2 (V × ℝ) × ℝ))]
  rfl

end SelfMaps

/-! ### Constant maps and maps of `S⁰` -/

section Constant

/-- The reflection `z ↦ -conj z` of `ℂ`, as a radial map. -/
def complexReflection : RadialMap ℂ ℂ where
  toFun z := -starRingEnd ℂ z
  continuous_toFun := Complex.continuous_conj.neg
  norm_map' z := by rw [norm_neg, Complex.norm_conj]
  map_smul' c _ z := by
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_neg]

/-- The reflection has the degree `-1`. -/
theorem complexDegree_complexReflection : complexReflection.complexDegree = -1 := by
  let n : ℂ ≃ₗᵢ[ℂ] ℂ := LinearIsometryEquiv.neg ℂ
  have h : complexReflection = (RadialMap.ofIsometry (realIsometry n)).comp (RadialMap.pow (-1)) :=
    RadialMap.ext_sphere fun z ↦ by
      have h1 := RadialMap.pow_coe (-1) (⟨z, z.2⟩ : Circle)
      refine Eq.symm ((congrArg (fun w : ℂ ↦ -w) h1).trans ?_)
      refine congrArg Neg.neg ?_
      exact (zpow_neg_one (z : ℂ)).trans (Complex.inv_eq_conj (mem_sphere_zero_iff_norm.1 z.2))
  rw [h, RadialMap.complexDegree_comp rfl rfl, RadialMap.complexDegree_ofIsometry,
    RadialMap.complexDegree_eq_degree, RadialMap.degree_pow, one_mul]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The degree of a constant map is `0`. -/
theorem onePointDegree_const (q : OnePoint W) :
    onePointDegree (ContinuousMap.const (OnePoint V) q) = 0 := by
  by_cases hd : finrank ℂ V = finrank ℂ W
  swap
  · exact onePointDegree_of_finrank_ne hd _
  have h1 (x : WithLp 2 (V × ℝ)) :
      poleRadialMap (ContinuousMap.const (OnePoint V) q) x = ‖x‖ • poleFun q := by
    have h2 (y : sphere (0 : WithLp 2 (V × ℝ)) 1) :
        poleRadialMap (ContinuousMap.const (OnePoint V) q) y = poleFun q := by
      obtain ⟨p, hp⟩ := exists_poleFun_eq y.2
      rw [← hp, poleRadialMap_poleFun]
      rfl
    by_cases hx : x = 0
    · rw [hx, RadialMap.map_zero, norm_zero, zero_smul]
    · have h3 : ‖x‖⁻¹ • x ∈ sphere (0 : WithLp 2 (V × ℝ)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      rw [← h2 ⟨_, h3⟩, ← RadialMap.map_smul _ (norm_nonneg x), smul_inv_smul₀
        (norm_ne_zero_iff.2 hx)]
  let R := (RadialMap.id V).prod complexReflection
  have h4 : (suspMap (ContinuousMap.const (OnePoint V) q)).comp R =
      suspMap (ContinuousMap.const (OnePoint V) q) := RadialMap.ext fun x ↦ by
    change suspMap (ContinuousMap.const (OnePoint V) q)
      (WithLp.toLp 2 (x.fst, -starRingEnd ℂ x.snd)) = _
    have h5 : ‖(WithLp.toLp 2 (x.fst, (-starRingEnd ℂ x.snd).re) : WithLp 2 (V × ℝ))‖ =
        ‖(WithLp.toLp 2 (x.fst, x.snd.re) : WithLp 2 (V × ℝ))‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      change _ + ‖(-starRingEnd ℂ x.snd).re‖ ^ 2 = _ + ‖x.snd.re‖ ^ 2
      rw [Complex.neg_re, Complex.conj_re, norm_neg]
      rfl
    have h6 : (-starRingEnd ℂ x.snd).im = x.snd.im := by
      rw [Complex.neg_im, Complex.conj_im, neg_neg]
    rw [suspMap_apply, suspMap_apply, h1, h1]
    change WithLp.toLp 2 ((‖(WithLp.toLp 2 (x.fst, (-starRingEnd ℂ x.snd).re) :
      WithLp 2 (V × ℝ))‖ • poleFun q).fst, (⟨(‖(WithLp.toLp 2 (x.fst,
        (-starRingEnd ℂ x.snd).re) : WithLp 2 (V × ℝ))‖ • poleFun q).snd,
          (-starRingEnd ℂ x.snd).im⟩ : ℂ)) = _
    rw [h5, h6]
  have h7 := congrArg RadialMap.complexDegree h4
  rw [RadialMap.complexDegree_comp rfl (by rw [finrank_prod_complex, finrank_prod_complex, hd]),
    RadialMap.complexDegree_prod rfl rfl, RadialMap.complexDegree_id,
    complexDegree_complexReflection] at h7
  change (suspMap (ContinuousMap.const (OnePoint V) q)).complexDegree = 0
  omega

/-- A map of `S⁰` which fixes both points has the degree `1`. -/
theorem onePointDegree_of_subsingleton [Subsingleton V] [Subsingleton W]
    {f : C(OnePoint V, OnePoint W)} (h : f ∞ = ∞) (h0 : f (0 : V) = (0 : W)) :
    onePointDegree f = 1 := by
  let e : V ≃ₗᵢ[ℂ] W := isometryOfFinrankEq
    ((finrank_zero_of_subsingleton).trans (finrank_zero_of_subsingleton).symm)
  let E := LinearIsometryEquiv.withLpProdCongr 2 e (.refl ℂ ℂ)
  have h1 : poleRadialMap f = coneIsometry (realIsometry e).toLinearIsometry :=
    RadialMap.eq_of_poleFun fun p ↦ by
      rw [poleRadialMap_poleFun]
      refine Eq.trans ?_ (poleFun_map (realIsometry e).toLinearIsometry p)
      induction p using OnePoint.rec with
      | infty => rw [h]; rfl
      | coe v =>
        rw [Subsingleton.elim v 0, h0]
        exact congrArg (fun w : W ↦ poleFun (w : OnePoint W)) (Subsingleton.elim _ _)
  have h2 : suspMap f = RadialMap.ofIsometry (realIsometry E) := RadialMap.ext fun x ↦ by
    rw [suspMap_apply, h1]
    rfl
  rw [onePointDegree, h2, RadialMap.complexDegree_ofIsometry]

end Constant

/-! ### Equivariant maps -/

namespace UnitaryRep

section Fixed

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

variable (ρ) in
/-- The inclusion `S^(V^H) → S^V`. -/
def onePointIncl (H : Subgroup G) : OnePoint (fixed ρ H) → OnePoint V :=
  OnePoint.map (fixed ρ H).subtypeₗᵢ

theorem onePointIncl_injective (H : Subgroup G) : Function.Injective (onePointIncl ρ H) :=
  Option.map_injective Subtype.val_injective

variable (ρ) in
theorem continuous_onePointIncl [FiniteDimensional ℂ V] (H : Subgroup G) :
    Continuous (onePointIncl ρ H) := by
  have hc : IsClosedEmbedding (fixed ρ H).subtypeₗᵢ :=
    (fixed ρ H).subtypeₗᵢ.isometry.isClosedEmbedding
  refine OnePoint.continuous_map hc.continuous ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact hc.tendsto_cocompact

/-- The points of `S^V` fixed by `H` are the points of `S^(V^H)`. -/
theorem exists_onePointIncl_eq {H : Subgroup G} {p : OnePoint V}
    (hp : ∀ g ∈ H, OnePoint.map (ρ g) p = p) : ∃ q, onePointIncl ρ H q = p := by
  induction p using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe v => exact ⟨((⟨v, fun g hg ↦ OnePoint.coe_injective (hp g hg)⟩ : fixed ρ H) :
      OnePoint (fixed ρ H)), rfl⟩

theorem map_onePointIncl {H : Subgroup G} {g : G} (hg : g ∈ H) (p : OnePoint (fixed ρ H)) :
    OnePoint.map (ρ g) (onePointIncl ρ H p) = onePointIncl ρ H p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg (fun v : V ↦ (v : OnePoint V)) (v.2 g hg)

/-- A map `S^V → S^W` is equivariant if it commutes with the action of all elements of `G`. -/
def IsOnePointEquivariant (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (f : C(OnePoint V, OnePoint W)) : Prop :=
  ∀ g p, f (OnePoint.map (ρ g) p) = OnePoint.map (σ g) (f p)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {f : C(OnePoint V, OnePoint W)}

theorem exists_fixedOnePointMap (hf : IsOnePointEquivariant ρ σ f) (H : Subgroup G) :
    ∃ f' : C(OnePoint (fixed ρ H), OnePoint (fixed σ H)),
      ∀ p, f (onePointIncl ρ H p) = onePointIncl σ H (f' p) := by
  have h1 (p) : ∃ q, onePointIncl σ H q = f (onePointIncl ρ H p) :=
    exists_onePointIncl_eq fun g hg ↦ by rw [← hf, map_onePointIncl hg]
  choose f' hf' using h1
  have h2 : IsClosedEmbedding (onePointIncl σ H) :=
    (continuous_onePointIncl σ H).isClosedEmbedding (onePointIncl_injective H)
  refine ⟨⟨f', h2.isInducing.continuous_iff.2 ?_⟩, fun p ↦ (hf' p).symm⟩
  exact (f.continuous.comp (continuous_onePointIncl ρ H)).congr fun p ↦ (hf' p).symm

/-- **The map `f^H : S^(V^H) → S^(W^H)`** of the fixed point sets of an equivariant map
`f : S^V → S^W`. -/
def fixedOnePointMap (hf : IsOnePointEquivariant ρ σ f) (H : Subgroup G) :
    C(OnePoint (fixed ρ H), OnePoint (fixed σ H)) := (exists_fixedOnePointMap hf H).choose

/-- `f^H` is the restriction of `f`. -/
theorem onePointIncl_fixedOnePointMap (hf : IsOnePointEquivariant ρ σ f) (H : Subgroup G)
    (p : OnePoint (fixed ρ H)) :
    onePointIncl σ H (fixedOnePointMap hf H p) = f (onePointIncl ρ H p) :=
  ((exists_fixedOnePointMap hf H).choose_spec p).symm

variable (ρ) in
/-- The representation `V ⊕ ℂ` with the trivial action on `ℂ`. -/
abbrev addTrivial : G →* (WithLp 2 (V × ℂ) ≃ₗᵢ[ℂ] WithLp 2 (V × ℂ)) :=
  sumRep ρ (1 : G →* (ℂ ≃ₗᵢ[ℂ] ℂ))

theorem suspMap_addTrivial (hf : IsOnePointEquivariant ρ σ f) (g : G) (x : WithLp 2 (V × ℂ)) :
    suspMap f (addTrivial ρ g x) = addTrivial σ g (suspMap f x) :=
  suspMap_isometry (ρ g).toLinearIsometry (σ g).toLinearIsometry (hf g) x

/-- **The suspension** of an equivariant map `S^V → S^W`, as an equivariant map
`S(V ⊕ ℂ) → S(W ⊕ ℂ)` of unit spheres. -/
def suspEquivariant (hf : IsOnePointEquivariant ρ σ f) :
    EquivariantMap G (Sphere (addTrivial ρ)) (Sphere (addTrivial σ)) :=
  ofRadial (suspMap f) (suspMap_addTrivial hf)

variable (ρ) in
/-- The identification `(V ⊕ ℂ)^H = V^H ⊕ ℂ`. -/
def fixedAddTrivial (H : Subgroup G) :
    fixed (addTrivial ρ) H ≃ₗᵢ[ℂ] WithLp 2 (fixed ρ H × ℂ) :=
  (fixedSumEquiv ρ (1 : G →* (ℂ ≃ₗᵢ[ℂ] ℂ)) H).trans
    (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℂ _)
      (LinearIsometryEquiv.ofTop ℂ _ (eq_top_iff.2 fun _ _ _ _ ↦ rfl)))

/-- **The fixed point degrees of the suspension** are the degrees `d(f^H)`. -/
theorem fixedDegree_suspEquivariant (hf : IsOnePointEquivariant ρ σ f) (H : Subgroup G) :
    fixedDegree (suspEquivariant hf) H = onePointDegree (fixedOnePointMap hf H) := by
  rw [fixedDegree_eq]
  refine (RadialMap.complexDegree_congr (fixedAddTrivial ρ H) (fixedAddTrivial σ H) _ _
    fun v ↦ (fixedAddTrivial σ H).symm.injective (Subtype.ext ?_)).symm
  rw [LinearIsometryEquiv.symm_apply_apply, coe_fixedRadial, suspEquivariant, radial_ofRadial]
  exact (suspMap_isometry (fixed ρ H).subtypeₗᵢ (fixed σ H).subtypeₗᵢ
    (fun p ↦ (onePointIncl_fixedOnePointMap hf H p).symm) (fixedAddTrivial ρ H v)).symm

end Fixed

end UnitaryRep

end TopComb
