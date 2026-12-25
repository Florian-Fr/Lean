module

public import TopComb.ConfigurationBundle.DualClasses
public import TopComb.InvariantTheory.ProjectivePolynomialRing
public import TopComb.StiefelWhitney.TwoRegular

/-!
# Products of real projective spaces in the space of unordered configurations

Let `ξ_n = configurationBundle d n` be the vector bundle `F(ℝ^d, n) ×_{𝔖_n} ℝ^n` over
`F(ℝ^d, n)/𝔖_n`, and let `γ` be the canonical line bundle over `ℝP^{d-1}`.

* `ProjectionBundle.piSum E n`: the bundle `E × ⋯ × E` over `X^n`, for a bundle `E` over `X`;
  its total class is `w(E) × ⋯ × w(E)` (`HasRank.totalSW_piSum`);
* `Configuration.exists_fiberMap_piSum`: the product of `n` copies of `ξ_l` is the pullback of
  `ξ_{nl}` along a map `(F(ℝ^d, l)/𝔖_l)^n → F(ℝ^d, nl)/𝔖_{nl}`;
* `Configuration.antipodalPair`, `Configuration.antipodalPairFiberMap`: the map
  `ℝP^{d-1} → F(ℝ^d, 2)/𝔖_2`, `[x] ↦ {x, -x}`; the pullback of `ξ_2` is `ℝ ⊕ γ`;
* `Configuration.dualSW_piSum_projective`: the dual class of degree `(d - 1) n` of the product of
  `n` copies of `ℝ ⊕ γ` is `u^{d-1} × ⋯ × u^{d-1} ≠ 0`, where `u` generates `H¹(ℝP^{d-1}; 𝔽₂)`;
* `Configuration.exists_projective_product`: so **`w̄_{(d-1)n}(ξ_{2n}) ≠ 0`, and this class is
  detected on a product of `n` real projective spaces**.

This is the argument in Remark 5.10 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry
open TopComb.Postnikov (pull)

namespace TopComb

namespace ProjectionBundle

/-! ### External powers of a bundle -/

section PiSum

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The operator `(v₁, …, v_n) ↦ (a₁ v₁, …, a_n v_n)`. -/
def piOp {n : ℕ} (a : Fin n → V →L[ℝ] W) :
    PiLp 2 (fun _ : Fin n => V) →L[ℝ] PiLp 2 (fun _ : Fin n => W) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun i => a i (v i)
      map_add' v w := by ext i; exact map_add (a i) (v i) (w i)
      map_smul' c v := by ext i; exact map_smul (a i) c (v i) }

omit [FiniteDimensional ℝ W] in
@[simp] theorem piOp_apply {n : ℕ} (a : Fin n → V →L[ℝ] W) (v : PiLp 2 (fun _ : Fin n => V))
    (i : Fin n) : piOp a v i = a i (v i) := rfl

omit [FiniteDimensional ℝ W] in
theorem continuous_piOp (n : ℕ) (a : C(X, V →L[ℝ] W)) :
    Continuous fun x : Fin n → X => piOp fun i => a (x i) :=
  continuous_clm_apply.2 fun _ => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (a.continuous.comp (continuous_apply i)).clm_apply continuous_const)

/-- **The external power** `E × ⋯ × E` of a bundle `E` over `X`: the bundle over `X^n` with the
fibre `E_{x₁} ⊕ ⋯ ⊕ E_{x_n}` over `(x₁, …, x_n)`. -/
def piSum (E : ProjectionBundle X V) (n : ℕ) :
    ProjectionBundle (Fin n → X) (PiLp 2 (fun _ : Fin n => V)) where
  pr := ⟨fun x => piOp fun i => E.pr (x i), continuous_piOp n E.pr⟩
  idem x v := by ext i; exact E.idem (x i) (v i)
  symm x v w := by
    change ⟪piOp (fun i => E.pr (x i)) v, w⟫ = ⟪v, piOp (fun i => E.pr (x i)) w⟫
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => E.symm (x i) (v i) (w i)

variable {E : ProjectionBundle X V} {r n : ℕ}

theorem mem_fiber_piSum {x : Fin n → X} {v : PiLp 2 (fun _ : Fin n => V)} :
    v ∈ (E.piSum n).fiber x ↔ ∀ i, v i ∈ E.fiber (x i) := by
  simp only [mem_fiber]
  exact ⟨fun h i => congrArg (fun w => w i) h, fun h => PiLp.ext h⟩

/-- The fibres of the external power are the products of the fibres. -/
def fiberPiSumEquiv (E : ProjectionBundle X V) (n : ℕ) (x : Fin n → X) :
    (E.piSum n).fiber x ≃ₗ[ℝ] ((i : Fin n) → E.fiber (x i)) where
  toFun v i := ⟨v.1 i, mem_fiber_piSum.1 v.2 i⟩
  invFun v := ⟨WithLp.toLp 2 fun i => (v i : V), mem_fiber_piSum.2 fun i => (v i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem HasRank.piSum (hr : E.HasRank r) (n : ℕ) : (E.piSum n).HasRank (n * r) := fun x => by
  rw [(E.fiberPiSumEquiv n x).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ => hr (x i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The external power of a fibrewise injective map. -/
def FiberMap.piSum {E' : ProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') (n : ℕ) :
    FiberMap (⟨fun x i => g (x i), by fun_prop⟩ : C(Fin n → X, Fin n → Y)) (E.piSum n)
      (E'.piSum n) where
  op := ⟨fun x => piOp fun i => φ.op (x i), continuous_piOp n φ.op⟩
  mem x _ hv := mem_fiber_piSum.2 fun i => φ.mem (x i) _ (mem_fiber_piSum.1 hv i)
  inj x _ hv h := PiLp.ext fun i =>
    φ.inj (x i) _ (mem_fiber_piSum.1 hv i) (congrArg (fun w => w i) h)

variable (X) in
/-- The homeomorphism `X^{n+1} → X^n × X` as a map. -/
def splitLast (n : ℕ) : C(Fin (n + 1) → X, (Fin n → X) × X) :=
  ⟨fun x => (fun i => x i.castSucc, x (Fin.last n)), by fun_prop⟩

/-- The isomorphism of the external power with `n + 1` factors with the external sum of the power
with `n` factors and `E`. -/
def FiberMap.piSumSucc (E : ProjectionBundle X V) (n : ℕ) :
    FiberMap (splitLast X n) (E.piSum (n + 1)) ((E.piSum n).prodSum E) where
  op := .const _ (LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin n => v i.castSucc, v (Fin.last n))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl })
  mem _ _ hv := mem_fiber_prodSum.2
    ⟨mem_fiber_piSum.2 fun i => mem_fiber_piSum.1 hv i.castSucc, mem_fiber_piSum.1 hv _⟩
  inj _ v _ h := PiLp.ext fun i => by
    induction i using Fin.lastCases with
    | last => exact congrArg WithLp.snd h
    | cast i => exact congrFun (congrArg WithLp.ofLp (congrArg WithLp.fst h)) i

/-- A bundle of rank zero has the total class `1`. -/
theorem HasRank.totalSW_of_rank_zero (hr : E.HasRank 0) : hr.totalSW = 1 := by
  rw [totalSW, zero_add, Finset.sum_range_one, sw_zero, cls_one]

/-- **The total Stiefel–Whitney class of an external power** is `w(E) × ⋯ × w(E)`. -/
theorem HasRank.totalSW_piSum (hr : E.HasRank r) (n : ℕ) {s : ℕ} (hs : (E.piSum n).HasRank s)
    (h : s = n * r) :
    hs.totalSW = ∏ i, pullRing (.eval i : C(Fin n → X, X)) hr.totalSW := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = 0 := h.trans (zero_mul r)
    rw [hs.totalSW_of_rank_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    obtain rfl : s = n * r + r := h.trans (Nat.succ_mul n r)
    rw [← hs.pullRing_totalSW ((hr.piSum n).prodSum hr) (.piSumSucc E n),
      (hr.piSum n).totalSW_prodSum hr, map_mul, ih (hr.piSum n) rfl, map_prod, map_prod,
      Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · rw [← pullRing_comp, ← pullRing_comp]
      rfl
    · rw [← pullRing_comp]
      rfl

end PiSum

/-! ### The powers of `ℝ ⊕ γ` over the products of projective spaces -/

section Projective

variable (k n : ℕ)

/-- The bundle `ℝ ⊕ γ` over `ℝP^k`, where `γ` is the canonical line bundle. -/
abbrev trivialSumLine : ProjectionBundle (RP k) (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (k + 1)))) :=
  (trivial (RP k) ℝ).sum (canonicalLine k)

theorem hasRank_trivialSumLine : (trivialSumLine k).HasRank 2 :=
  (finrank_self ℝ ▸ hasRank_trivial : (trivial (RP k) ℝ).HasRank 1).sum (hasRank_canonicalLine k)

/-- The class `u_i ∈ H¹((ℝP^k)^n; 𝔽₂)` of the factor with the number `i`. -/
def factorClass (i : Fin n) : HRing (Fin n → RP k) :=
  pullRing (.eval i : C(Fin n → RP k, RP k)) (cls 1 (antipodalClass k))

/-- `w(ℝ ⊕ γ) = 1 + u`. -/
theorem totalSW_trivialSumLine :
    (hasRank_trivialSumLine k).totalSW = 1 + cls 1 (antipodalClass k) := by
  have h1 : (trivial (RP k) ℝ).HasRank 1 := finrank_self ℝ ▸ hasRank_trivial
  exact (h1.totalSW_sum (hasRank_canonicalLine k)).trans (by
    rw [h1.totalSW_trivial, one_mul, (hasRank_canonicalLine k).totalSW_line, sw_canonicalLine])

/-- `u^{k+1} = 0` in `H*(ℝP^k; 𝔽₂)`. -/
theorem cls_antipodalClass_pow : (cls 1 (antipodalClass k) : HRing (RP k)) ^ (k + 1) = 0 := by
  have h : mono (antipodalClass k) (k + 1) = 0 :=
    not_not.1 fun h => lt_irrefl k ((antipodal_power_iff k k).1 h)
  rw [← cls_mono, h, map_zero]

/-- The total class `∏ (1 + u_i)` of the external power of `ℝ ⊕ γ`. -/
theorem totalSW_piSum_projective :
    ((hasRank_trivialSumLine k).piSum n).totalSW = ∏ i, (1 + factorClass k n i) := by
  rw [(hasRank_trivialSumLine k).totalSW_piSum n _ rfl, totalSW_trivialSumLine]
  exact Finset.prod_congr rfl fun i _ => by rw [map_add, map_one]; rfl

/-- **The dual classes** of the external power of `ℝ ⊕ γ` are the components of
`∏ (1 + u_i + ⋯ + u_i^k)`. -/
theorem dualSW_piSum_projective_eq (j : ℕ) :
    ((hasRank_trivialSumLine k).piSum n).dualSW j =
      (∏ i, ∑ l ∈ Finset.range (k + 1), factorClass k n i ^ l : HRing (Fin n → RP k)) j := by
  refine HasRank.dualSW_eq_of_mul_eq_one _ ?_ j
  rw [totalSW_piSum_projective, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have h := mul_neg_geom_sum (factorClass k n i) (k + 1)
  rwa [factorClass, ← map_pow, cls_antipodalClass_pow, map_zero, sub_zero, sub_eq_add_neg,
    hRing_neg] at h

/-- The product `u_1^{e_1} ⋯ u_n^{e_n}` has the degree `e_1 + ⋯ + e_n`. -/
theorem exists_prod_factorClass_eq_cls (e : Fin n → ℕ) (s : Finset (Fin n)) :
    ∃ y, ∏ i ∈ s, factorClass k n i ^ e i = cls (∑ i ∈ s, e i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, cls_one.symm⟩
  | insert i s hi ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨cup (Finset.sum_insert hi).symm
      (mono (pull (.eval i : C(Fin n → RP k, RP k)) R 1 (antipodalClass k)) (e i)) y, ?_⟩
    rw [Finset.prod_insert hi, hy, factorClass, pullRing_cls, ← cls_mono, cls_mul]

/-- **The dual class of the top degree** `k n` of the external power of `ℝ ⊕ γ` is
`u^k × ⋯ × u^k`. -/
theorem dualSW_piSum_projective :
    cls (k * n) (((hasRank_trivialSumLine k).piSum n).dualSW (k * n)) =
      ∏ i, factorClass k n i ^ k := by
  classical
  let c : HRing (Fin n → RP k) →ₗ[F] HRing (Fin n → RP k) :=
    (cls (k * n)).comp (DirectSum.component F ℕ (fun i ↦ H (Fin n → RP k) i) (k * n))
  have hc (x : HRing (Fin n → RP k)) : c x = cls (k * n) (x (k * n)) := rfl
  rw [dualSW_piSum_projective_eq, ← hc, Finset.prod_univ_sum, map_sum,
    Finset.sum_eq_single fun _ => k]
  · obtain ⟨y, hy⟩ := exists_prod_factorClass_eq_cls k n (fun _ => k) Finset.univ
    rw [hy, hc]
    have h : ∑ _i : Fin n, k = k * n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    generalize ∑ _i : Fin n, k = N at y h
    subst h
    rw [cls_apply_same]
  · intro e he hne
    obtain ⟨y, hy⟩ := exists_prod_factorClass_eq_cls k n e Finset.univ
    rw [hy, hc, cls_apply_ne, map_zero]
    have hle (i : Fin n) : e i ≤ k :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 he i))
    have h : ∑ i, e i < ∑ _i : Fin n, k := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, (hle i).lt_of_ne hi⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at h
    exact h.ne'
  · exact fun h => absurd (Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 k.lt_succ_self) h

/-- `u^k × ⋯ × u^k ≠ 0` in `H^{kn}((ℝP^k)^n; 𝔽₂)`. -/
theorem prod_factorClass_pow_ne_zero : ∏ i, factorClass k n i ^ k ≠ 0 := by
  have h := (linearIndependent_prod_pullRing (fun _ : Fin n ↦ RP k)
    (fun _ ↦ WreathSquare.finite_cohomology_projective k)
    fun _ ↦ WreathSquare.linearIndependent_antipodalClass_pow k).ne_zero fun _ => Fin.last k
  intro h0
  refine h (Eq.trans (Finset.prod_congr rfl fun i _ => ?_) h0)
  exact map_pow _ _ _

end Projective

end ProjectionBundle

namespace Configuration

open ProjectionBundle RegularMaps

/-! ### Products of spaces of configurations -/

/-- **The product of `n` copies of `ξ_{ℝ^d,l}`** is the pullback of `ξ_{ℝ^d,nl}` along a map
`(F(ℝ^d, l)/𝔖_l)^n → F(ℝ^d, nl)/𝔖_{nl}`, for `d = k + 1`. -/
theorem exists_fiberMap_piSum (k l n : ℕ) {N : ℕ} (hN : N = n * l) :
    ∃ θ : C(Fin n → UnorderedEuclidean (k + 1) l, UnorderedEuclidean (k + 1) N),
      Nonempty (FiberMap θ ((configurationBundle (k + 1) l).piSum n)
        (configurationBundle (k + 1) N)) := by
  induction n generalizing N with
  | zero =>
    obtain rfl : N = 0 := hN.trans (zero_mul l)
    have hp : Function.Injective fun _ : Fin 0 ↦ (0 : Vec (k + 1)) :=
      Function.injective_of_subsingleton _
    exact ⟨.const _ (proj _ 0 ⟨_, hp⟩), ⟨⟨0, fun x v _ ↦ zero_mem _, fun x v hv _ ↦
      PiLp.ext fun i ↦ i.elim0⟩⟩⟩
  | succ n ih =>
    obtain rfl : N = n * l + l := hN.trans (Nat.succ_mul n l)
    obtain ⟨θ, ⟨φ⟩⟩ := ih rfl
    obtain ⟨s⟩ : Nonempty (Sphere k) := inferInstance
    let i : C(UnorderedEuclidean (k + 1) (n * l) × UnorderedEuclidean (k + 1) l, Sphere k × _) :=
      ⟨fun z ↦ (s, z), by fun_prop⟩
    exact ⟨(((spherePairMap k _ _).comp i).comp (θ.prodMap (.id _))).comp (splitLast _ n),
      ⟨(((spherePairFiberMap k _ _).comp (.ofPullback _ i)).comp (φ.prodSum (.id _))).comp
        (.piSumSucc _ n)⟩⟩

/-! ### Pairs of antipodal points -/

variable (k : ℕ)

theorem sphereVec_ne_neg (x : Sphere k) : sphereVec k x ≠ sphereVec k ((-1 : ℤˣ) • x) := fun h => by
  rw [sphereVec_neg_one_smul] at h
  have h2 : (2 : ℝ) • sphereVec k x = 0 := by
    rw [two_smul]
    exact (congrArg (· + _) h).trans (neg_add_cancel _)
  simpa [(smul_eq_zero.1 h2).resolve_left two_ne_zero] using norm_sphereVec x

/-- The configuration `(x, -x)` for `x ∈ S^k`. -/
def antipodalConf : C(Sphere k, Conf (k + 1) 2) where
  toFun x := ⟨![sphereVec k x, sphereVec k ((-1 : ℤˣ) • x)], fun i j h => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (sphereVec_ne_neg k x)
    · exact absurd h.symm (sphereVec_ne_neg k x)
    · rfl⟩
  continuous_toFun := by
    refine (continuous_pi fun i => ?_).subtype_mk _
    fin_cases i
    · exact (sphereVec k).continuous
    · exact (sphereVec k).continuous.comp (continuous_const_smul _)

theorem factorsThrough_antipodalConf :
    Function.FactorsThrough ((proj (k + 1) 2).comp (antipodalConf k)) (projection k) :=
    fun x y h => by
  rcases (apply_eq_iff (antipodal_principal k)).1 h with rfl | rfl
  · rfl
  · refine proj_eq_iff.2 ⟨Equiv.swap 0 1, fun i => ?_⟩
    fin_cases i
    · rfl
    · change sphereVec k ((-1 : ℤˣ) • (-1 : ℤˣ) • y) = sphereVec k y
      rw [smul_smul, show (-1 : ℤˣ) * -1 = 1 from rfl, one_smul]

/-- **The map `ℝP^k → F(ℝ^{k+1}, 2)/𝔖_2`**, `[x] ↦ {x, -x}`. -/
def antipodalPair : C(RP k, UnorderedEuclidean (k + 1) 2) :=
  (antipodal_principal k).toIsQuotientMap.lift ((proj (k + 1) 2).comp (antipodalConf k))
    (factorsThrough_antipodalConf k)

theorem antipodalPair_projection (x : Sphere k) :
    antipodalPair k (projection k x) = proj (k + 1) 2 (antipodalConf k x) :=
  DFunLike.congr_fun ((antipodal_principal k).toIsQuotientMap.lift_comp
    ((proj (k + 1) 2).comp (antipodalConf k)) (factorsThrough_antipodalConf k)) x

/-- The values of the regular map that defines `ξ_{ℝ^d,2}` on the unit sphere. -/
def sphereMonomialMap : C(Sphere k, ConfigurationAmbient (k + 1) 2) :=
  (⟨monomialMap (k + 1) 2, (isRegular_monomialMap (k + 1) 2).1⟩ :
    C(Vec (k + 1), ConfigurationAmbient (k + 1) 2)).comp (sphereVec k)

theorem linearIndependent_sphereMonomialMap (x : Sphere k) : LinearIndependent ℝ
    ![sphereMonomialMap k x, sphereMonomialMap k ((-1 : ℤˣ) • x)] := by
  have h := (isRegular_monomialMap (k + 1) 2).2 (antipodalConf k x).1 (antipodalConf k x).2
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- **The pullback of `ξ_{ℝ^d,2}`** along the map `ℝP^{d-1} → F(ℝ^d, 2)/𝔖_2` is `ℝ ⊕ γ`, where `γ`
is the canonical line bundle; `d = k + 1`. -/
def antipodalPairFiberMap :
    FiberMap (antipodalPair k) (trivialSumLine k) (configurationBundle (k + 1) 2) where
  op := (twoPointMap (sphereMonomialMap k) (linearIndependent_sphereMonomialMap k)).op
  mem z v hv := by
    obtain ⟨x, rfl⟩ := (antipodal_principal k).surjective z
    have hl := DFunLike.congr_fun ((antipodal_principal k).toIsQuotientMap.lift_comp
      (twoPointOp (sphereMonomialMap k)) (twoPointOp_factorsThrough (sphereMonomialMap k))) x
    have hop : (twoPointMap (sphereMonomialMap k) (linearIndependent_sphereMonomialMap k)).op
      (projection k x) = twoPointOp (sphereMonomialMap k) x := hl
    rw [antipodalPair_projection]
    refine (mem_fiber_regularBundle (isRegular_monomialMap (k + 1) 2)).2
      ⟨WithLp.toLp 2 ![v.fst + ⟪sphereVec k x, v.snd⟫, v.fst - ⟪sphereVec k x, v.snd⟫], ?_⟩
    rw [Fin.sum_univ_two, hop, twoPointOp_apply]
    change (v.fst + ⟪sphereVec k x, v.snd⟫) • sphereMonomialMap k x +
      (v.fst - ⟪sphereVec k x, v.snd⟫) • sphereMonomialMap k ((-1 : ℤˣ) • x) = _
    module
  inj z v hv h :=
    (twoPointMap (sphereMonomialMap k) (linearIndependent_sphereMonomialMap k)).inj z v hv h

/-- **Remark 5.10 of arXiv:2004.12350.** Let `d = k + 1`. There is a map
`g : (ℝP^{d-1})^n → F(ℝ^d, 2n)/𝔖_{2n}`, the composition of the `n`-th power of the map
`[x] ↦ {x, -x}` with a map `θ` such that `θ^* ξ_{ℝ^d,2n} ≅ ξ_{ℝ^d,2} × ⋯ × ξ_{ℝ^d,2}`, with the
following properties: the pullback of `ξ_{ℝ^d,2n}` along `g` is `(ℝ ⊕ γ) × ⋯ × (ℝ ⊕ γ)`, and the
pullback of the dual class `w̄_{(d-1)n}(ξ_{ℝ^d,2n})` is `u^{d-1} × ⋯ × u^{d-1} ≠ 0`. -/
theorem exists_projective_product (n : ℕ) {N : ℕ} (hN : N = n * 2) :
    ∃ θ : C(Fin n → UnorderedEuclidean (k + 1) 2, UnorderedEuclidean (k + 1) N),
      Nonempty (FiberMap θ ((configurationBundle (k + 1) 2).piSum n)
        (configurationBundle (k + 1) N)) ∧
      ∃ g : C(Fin n → RP k, UnorderedEuclidean (k + 1) N),
        (∀ x, g x = θ fun i => antipodalPair k (x i)) ∧
        Nonempty (FiberMap g ((trivialSumLine k).piSum n) (configurationBundle (k + 1) N)) ∧
        pullRing g (cls (k * n) ((hasRank_configurationBundle (k + 1) N).dualSW (k * n))) =
          ∏ i, factorClass k n i ^ k := by
  subst hN
  obtain ⟨θ, ⟨φ⟩⟩ := exists_fiberMap_piSum k 2 n rfl
  let ψ := φ.comp ((antipodalPairFiberMap k).piSum n)
  refine ⟨θ, ⟨φ⟩, _, fun _ => rfl, ⟨ψ⟩, ?_⟩
  rw [← dualSW_piSum_projective, ← HasRank.coeff_dualSeries, ← HasRank.coeff_dualSeries,
    ← ((hasRank_trivialSumLine k).piSum n).dualSeries_fiberMap _ ψ, PowerSeries.coeff_map]

/-- The dual class `w̄_{(d-1)n}(ξ_{ℝ^d,2n})` is not zero, by restriction to a product of `n` real
projective spaces of dimension `d - 1`. -/
theorem dualSW_configurationBundle_ne_zero_of_projective (n : ℕ) {N : ℕ} (hN : N = n * 2) :
    (hasRank_configurationBundle (k + 1) N).dualSW (k * n) ≠ 0 := by
  obtain ⟨-, -, g, -, -, h⟩ := exists_projective_product k n hN
  intro h0
  rw [h0, map_zero, map_zero] at h
  exact prod_factorClass_pow_ne_zero k n h.symm

end Configuration

end TopComb
