module

public import TopComb.StageTangent.CircleBundles

/-!
# The bundle over a stage given by an equivariant bundle

Let `E` be an equivariant complex vector bundle over the circle space `X`. The orbit space of
`S(ℂ^{N+1}) × E` is a complex vector bundle `E_N` over `S(ℂ^{N+1}) ×_{S¹} X`. For the embedding of
`E_N` in a trivial bundle let `E` be a bundle in `ℂⁿ`, on which the circle acts with the weights
`k_1, …, k_n`. The function `z̄_lᵏ` for `k ≥ 0`, and `z_l^{|k|}` for `k < 0`, is multiplied by `g⁻ᵏ`
if `z` is replaced by `g z`. After normalization these functions define isometries
`I_z : ℂⁿ → (ℂⁿ)^{N+1}` with `I_{g z} (g v) = I_z v`, and the fibre of `E_N` over `[z, x]` is
`I_z(E_x)`.

* `TopComb.StageTangent.CircleBundle.stage`: the bundle `E_N`;
* `TopComb.StageTangent.CircleBundle.fiberInclMap`: the restriction of `E_N` to `X` is `E`;
* `TopComb.StageTangent.CircleBundle.stage_pullback`: naturality;
* `TopComb.StageTangent.CircleBundle.stage_part`: compatibility with the parts of `E`.
-/

@[expose] public section

noncomputable section

open Set Function Module

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

variable {n : ℕ}

/-! ### Families of isometries -/

section Spread

variable {ι : Type} [Fintype ι]

/-- The vector `((a_{l,i} v_i)_i)_l`. -/
def matVec (a : ι → Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun l ↦ WithLp.toLp 2 fun i ↦ a l i * v i
      map_add' := fun v w ↦ by ext l i; exact mul_add _ _ _
      map_smul' := fun c v ↦ by ext l i; exact mul_left_comm _ _ _ }

@[simp] theorem matVec_apply (a : ι → Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n)) (l : ι)
    (i : Fin n) : matVec a v l i = a l i * v i := rfl

/-- The adjoint of `v ↦ ((a_{l,i} v_i)_i)_l`. -/
def matAdj (a : ι → Fin n → ℂ) :
    (PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ ∑ l, conj (a l i) * w l i
      map_add' := fun v w ↦ by
        ext i
        exact (Finset.sum_congr rfl fun l _ ↦ mul_add _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun c v ↦ by
        ext i
        exact (Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _).trans
          (Finset.mul_sum _ _ _).symm }

@[simp] theorem matAdj_apply (a : ι → Fin n → ℂ) (w : PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n))
    (i : Fin n) : matAdj a w i = ∑ l, conj (a l i) * w l i := rfl

theorem matAdj_matVec {a : ι → Fin n → ℂ} (ha : ∀ i, ∑ l, conj (a l i) * a l i = 1)
    (v : EuclideanSpace ℂ (Fin n)) : matAdj a (matVec a v) = v := by
  ext i
  simp only [matAdj_apply, matVec_apply, ← mul_assoc]
  rw [← Finset.sum_mul, ha, one_mul]

theorem inner_matVec (a : ι → Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n))
    (w : PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n)) :
    ⟪matVec a v, w⟫_ℂ = ⟪v, matAdj a w⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, matVec_apply, matAdj_apply, map_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem inner_matAdj (a : ι → Fin n → ℂ) (v : EuclideanSpace ℂ (Fin n))
    (w : PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n)) :
    ⟪matAdj a w, v⟫_ℂ = ⟪w, matVec a v⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_matVec, inner_conj_symm]

variable {X : Type} [TopologicalSpace X]

/-- **The image of a bundle under a family of isometries**: the bundle with the fibres
`{((a_{l,i}(x) v_i)_i)_l | v ∈ E_x}`, where `∑_l |a_{l,i}(x)|² = 1`. -/
def spread (E : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n))) (a : C(X, ι → Fin n → ℂ))
    (ha : ∀ x i, ∑ l, conj (a x l i) * a x l i = 1) :
    ComplexProjectionBundle X (PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n)) where
  pr := ⟨fun x ↦ (matVec (a x)).comp ((E.pr x).comp (matAdj (a x))), by
    have h₁ : Continuous fun x ↦ matVec (a x) := continuous_clm_apply.2 fun v ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ by fun_prop))
    have h₂ : Continuous fun x ↦ matAdj (a x) := continuous_clm_apply.2 fun v ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
        (Complex.continuous_conj.comp (by fun_prop)).mul continuous_const)
    exact h₁.clm_comp (E.pr.continuous.clm_comp h₂)⟩
  idem x w := by
    change matVec (a x) (E.pr x (matAdj (a x) (matVec (a x) (E.pr x (matAdj (a x) w))))) = _
    rw [matAdj_matVec (ha x), E.idem]
    rfl
  symm x v w := by
    change ⟪matVec (a x) (E.pr x (matAdj (a x) v)), w⟫_ℂ =
      ⟪v, matVec (a x) (E.pr x (matAdj (a x) w))⟫_ℂ
    rw [inner_matVec, E.symm, inner_matAdj]

theorem mem_fiber_spread {E : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin n))}
    {a : C(X, ι → Fin n → ℂ)} {ha : ∀ x i, ∑ l, conj (a x l i) * a x l i = 1} {x : X}
    {w : PiLp 2 fun _ : ι ↦ EuclideanSpace ℂ (Fin n)} :
    w ∈ (spread E a ha).fiber x ↔ ∃ v ∈ E.fiber x, matVec (a x) v = w := by
  constructor
  · rintro ⟨w', rfl⟩
    exact ⟨_, E.pr_mem x _, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [ComplexProjectionBundle.mem_fiber]
    change matVec (a x) (E.pr x (matAdj (a x) (matVec (a x) v))) = _
    rw [matAdj_matVec (ha x), E.mem_fiber.1 hv]

end Spread

/-! ### The coordinate functions -/

/-- The function `a ↦ āᵐ` for `m ≥ 0` and `a ↦ a^{|m|}` for `m < 0`. -/
def weightCoord (m : ℤ) (a : ℂ) : ℂ := if 0 ≤ m then conj a ^ m.natAbs else a ^ m.natAbs

theorem continuous_weightCoord (m : ℤ) : Continuous (weightCoord m) := by
  unfold weightCoord
  split_ifs
  · exact Complex.continuous_conj.pow _
  · exact continuous_id.pow _

theorem weightCoord_ne_zero (m : ℤ) {a : ℂ} (h : a ≠ 0) : weightCoord m a ≠ 0 := by
  unfold weightCoord
  split_ifs
  · exact pow_ne_zero _ ((map_ne_zero _).2 h)
  · exact pow_ne_zero _ h

theorem weightCoord_smul (m : ℤ) (g : Circle) (a : ℂ) :
    weightCoord m ((g : ℂ) * a) * ((g ^ m : Circle) : ℂ) = weightCoord m a := by
  unfold weightCoord
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.natAbs_natCast, zpow_natCast, map_mul, mul_pow, Circle.coe_pow, mul_right_comm,
      ← mul_pow, Complex.conj_mul', Circle.norm_coe]
    norm_num
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, m = -p := ⟨m.natAbs, by omega⟩
    subst hp
    rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, Circle.coe_inv, mul_pow,
      Circle.coe_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero g)),
      one_mul]

theorem norm_weightCoord (m : ℤ) (a : ℂ) : ‖weightCoord m a‖ = ‖a‖ ^ m.natAbs := by
  unfold weightCoord
  split_ifs
  · rw [norm_pow, Complex.norm_conj]
  · rw [norm_pow]

theorem conj_weightCoord (m : ℤ) (a : ℂ) : conj (weightCoord m a) = weightCoord (-m) a := by
  rw [weightCoord, weightCoord, Int.natAbs_neg]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), map_pow]
  · simp
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), map_pow, Complex.conj_conj]

variable {N : ℕ}

/-- The norm of the vector `(z_lᵐ)_l`. -/
def weightNorm (N : ℕ) (m : ℤ) (z : ScalarSphere N) : ℝ :=
  Real.sqrt (∑ l, (‖z.vec l‖ ^ m.natAbs) ^ 2)

theorem weightNorm_pos (m : ℤ) (z : ScalarSphere N) : 0 < weightNorm N m z := by
  refine Real.sqrt_pos.2 ?_
  obtain ⟨l, hl⟩ : ∃ l, z.vec l ≠ 0 := by
    by_contra! H
    have h : z.vec = 0 := WithLp.ofLp_injective 2 (funext H)
    have := z.norm_vec
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨l, Finset.mem_univ l, pow_pos (pow_pos (norm_pos_iff.2 hl) _) 2⟩

theorem weightNorm_smul (m : ℤ) (g : Circle) (z : ScalarSphere N) :
    weightNorm N m (g • z) = weightNorm N m z := by
  unfold weightNorm
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (‖(g : ℂ) * z.vec l‖ ^ _) ^ 2 = _
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem weightNorm_neg (m : ℤ) (z : ScalarSphere N) : weightNorm N (-m) z = weightNorm N m z := by
  rw [weightNorm, weightNorm, Int.natAbs_neg]

variable (N) in
/-- The coefficients `a_{l,i}(z)` of the isometry `I_z`. -/
def stageCoord (k : Fin n → ℤ) (X : Type) [TopologicalSpace X] :
    C(ScalarSphere N × X, Fin (N + 1) → Fin n → ℂ) where
  toFun z l i := ((weightNorm N (k i) z.1)⁻¹ : ℝ) * weightCoord (k i) (z.1.vec l)
  continuous_toFun := by
    have hv (l : Fin (N + 1)) : Continuous fun z : ScalarSphere N × X ↦ z.1.vec l :=
      (EuclideanSpace.proj (𝕜 := ℂ) l).continuous.comp
        (ScalarSphere.continuous_vec.comp continuous_fst)
    refine continuous_pi fun l ↦ continuous_pi fun i ↦ (Complex.continuous_ofReal.comp
      (Continuous.inv₀ ?_ fun z ↦ (weightNorm_pos _ _).ne')).mul
        ((continuous_weightCoord _).comp (hv l))
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ ↦ ((hv l).norm.pow _).pow 2)

theorem sum_stageCoord (k : Fin n → ℤ) {X : Type} [TopologicalSpace X] (z : ScalarSphere N × X)
    (i : Fin n) : ∑ l, conj (stageCoord N k X z l i) * stageCoord N k X z l i = 1 := by
  have h (l : Fin (N + 1)) : conj (stageCoord N k X z l i) * stageCoord N k X z l i =
      (((weightNorm N (k i) z.1)⁻¹ ^ 2 * (‖z.1.vec l‖ ^ (k i).natAbs) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    congr 1
    change ‖(((weightNorm N (k i) z.1)⁻¹ : ℝ) : ℂ) * weightCoord (k i) (z.1.vec l)‖ ^ 2 = _
    rw [norm_mul, norm_weightCoord, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun l _ ↦ h l, ← Complex.ofReal_sum, ← Finset.mul_sum, inv_pow,
    weightNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), inv_mul_cancel₀,
    Complex.ofReal_one]
  exact (Real.sqrt_pos.1 (weightNorm_pos (k i) z.1)).ne'

theorem matVec_stageCoord_smul (k : Fin n → ℤ) {X : Type} [TopologicalSpace X] (g : Circle)
    (z : ScalarSphere N) (x x' : X) (v : EuclideanSpace ℂ (Fin n)) :
    matVec (stageCoord N k X (g • z, x)) (weightOp k g v) =
      matVec (stageCoord N k X (z, x')) v := by
  ext l i
  change ((((weightNorm N (k i) (g • z))⁻¹ : ℝ) : ℂ) * weightCoord (k i) ((g : ℂ) * z.vec l)) *
    (((g ^ k i : Circle) : ℂ) * v i) =
      (((weightNorm N (k i) z)⁻¹ : ℝ) : ℂ) * weightCoord (k i) (z.vec l) * v i
  rw [weightNorm_smul]
  linear_combination (((weightNorm N (k i) z)⁻¹ : ℝ) : ℂ) * v i *
    weightCoord_smul (k i) g (z.vec l)

/-! ### The bundle over the stage -/

namespace CircleBundle

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] (E : CircleBundle X n)

/-- The bundle over `S(ℂ^{N+1}) × X` with the fibres `I_z(E_x)`. -/
def preStage (N : ℕ) : ComplexProjectionBundle (ScalarSphere N × X)
    (PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)) :=
  spread (E.bundle.pullback .snd) (stageCoord N E.weight X) (sum_stageCoord E.weight)

theorem fiber_preStage (z z' : ScalarSphere N × X)
    (h : (stageMk z : Stage (ScalarSphere N) X) = stageMk z') :
    (E.preStage N).fiber z = (E.preStage N).fiber z' := by
  obtain ⟨g, rfl⟩ := Quotient.exact h
  obtain ⟨z, x⟩ := z'
  ext w
  refine mem_fiber_spread.trans (Iff.trans ⟨?_, ?_⟩ mem_fiber_spread.symm)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨weightOp E.weight g⁻¹ v, ?_, ?_⟩
    · exact (inv_smul_smul g x) ▸ E.smul_mem g⁻¹ (g • x) v hv
    · refine (matVec_stageCoord_smul E.weight g z (g • x) x _).symm.trans ?_
      rw [← weightOp_mul, mul_inv_cancel, weightOp_one]
      rfl
  · rintro ⟨v, hv, rfl⟩
    exact ⟨weightOp E.weight g v, E.smul_mem g x v hv, matVec_stageCoord_smul E.weight g z _ x v⟩

/-- **The bundle `E_N` over the stage** `S(ℂ^{N+1}) ×_{S¹} X`, the orbit space of
`S(ℂ^{N+1}) × E`. -/
def stage (N : ℕ) : ComplexProjectionBundle (Stage (ScalarSphere N) X)
    (PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)) :=
  (E.preStage N).descend (q := stageQuot (ScalarSphere N) X) isQuotientMap_quotient_mk'
    E.fiber_preStage

variable {E}

theorem mem_fiber_stage {z : ScalarSphere N × X}
    {w : PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)} :
    w ∈ (E.stage N).fiber (stageMk z) ↔
      ∃ v ∈ E.bundle.fiber z.2, matVec (stageCoord N E.weight X z) v = w := by
  have h := fiber_descend (E.preStage N) (q := stageQuot (ScalarSphere N) X)
    isQuotientMap_quotient_mk' E.fiber_preStage z
  exact (iff_of_eq (congrArg (w ∈ ·) h)).trans mem_fiber_spread

omit [MulAction Circle X] in
theorem matVec_stageCoord_injective (k : Fin n → ℤ) (z : ScalarSphere N × X) :
    Injective (matVec (stageCoord N k X z)) :=
  (LeftInverse.injective (g := matAdj (stageCoord N k X z)) fun v ↦
    matAdj_matVec (sum_stageCoord k z) v)

/-- The rank of `E_N` is the rank of `E`. -/
theorem hasRank_stage {r : ℕ} (hr : E.bundle.HasRank r) (N : ℕ) : (E.stage N).HasRank r := by
  intro w
  induction w using Quotient.inductionOn with | _ z
  let f : E.bundle.fiber z.2 →ₗ[ℂ] (E.stage N).fiber (stageMk z) :=
    ((matVec (stageCoord N E.weight X z)).toLinearMap.comp (E.bundle.fiber z.2).subtype).codRestrict
      _ fun v ↦ mem_fiber_stage.2 ⟨v, v.2, rfl⟩
  have hf : Bijective f := by
    refine ⟨fun v v' h ↦ Subtype.ext (matVec_stageCoord_injective _ z (congrArg Subtype.val h)),
      fun w ↦ ?_⟩
    obtain ⟨v, hv, h⟩ := mem_fiber_stage.1 w.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm.trans (hr z.2)

/-- **Naturality** for equivariant maps. -/
theorem stage_pullback {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] (f : C(Y, X))
    (hf : ∀ (g : Circle) y, f (g • y) = g • f y) (N : ℕ) :
    (E.pullback f hf).stage N = (E.stage N).pullback (stageMap (ScalarSphere N) f hf) := by
  refine ext_fiber fun w ↦ ?_
  induction w using Quotient.inductionOn with | _ z
  ext w
  exact mem_fiber_stage.trans (mem_fiber_stage (E := E) (z := (z.1, f z.2))).symm

/-- **The restriction of `E_N` to the fibre** `{z} × X` is isomorphic to `E`. -/
def fiberInclMap (E : CircleBundle X n) (z : ScalarSphere N) :
    FiberMap (fiberIncl X z) E.bundle (E.stage N) where
  op := .const _ (matVec (n := n) (fun l i ↦
    ((weightNorm N (E.weight i) z)⁻¹ : ℝ) * weightCoord (E.weight i) (z.vec l)))
  mem x _ hv := mem_fiber_stage (z := (z, x)).2 ⟨_, hv, rfl⟩
  inj x _ _ h := matVec_stageCoord_injective E.weight (z, x) (h.trans (map_zero _).symm)

/-! ### Parts -/

variable (N) in
/-- The projection to the coordinates with weights in `A`, applied to each component. -/
def stageProjOp (k : Fin n → ℤ) (A : Set ℤ) :
    (PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)) →L[ℂ]
      PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun l ↦ coordProj k A (w l)
      map_add' := fun v w ↦ PiLp.ext fun l ↦ map_add (coordProj k A) (v l) (w l)
      map_smul' := fun c v ↦ PiLp.ext fun l ↦ map_smul (coordProj k A) c (v l) }

theorem stageProjOp_matVec (k : Fin n → ℤ) (A : Set ℤ) (a : Fin (N + 1) → Fin n → ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    stageProjOp N k A (matVec a v) = matVec a (coordProj k A v) := by
  ext l i
  change coordProj k A (matVec a v l) i = a l i * coordProj k A v i
  rw [coordProj_apply, coordProj_apply]
  split_ifs
  · rfl
  · exact (mul_zero _).symm

theorem IsSplit.isPart_stage {A : Set ℤ} (h : E.IsSplit A) (N : ℕ) :
    IsPart (E.stage N) (stageProjOp N E.weight A) where
  idem w := by
    ext l : 1
    exact coordProj_idem _ _ _
  symm v w := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ inner_coordProj_left _ _ _ _
  mem w _ hv := by
    induction w using Quotient.inductionOn with | _ z
    obtain ⟨v, hv', rfl⟩ := mem_fiber_stage.1 hv
    exact mem_fiber_stage.2 ⟨_, h _ v hv', (stageProjOp_matVec _ _ _ _).symm⟩

/-- The bundle over the stage given by a part of `E` is the corresponding part of `E_N`. -/
theorem stage_part {A : Set ℤ} (h : E.IsSplit A) (N : ℕ) :
    (E.part A h).stage N = compress (E.stage N) _ (h.isPart_stage N) := by
  refine ext_fiber fun w ↦ ?_
  induction w using Quotient.inductionOn with | _ z
  ext w
  refine mem_fiber_stage.trans (Iff.trans ⟨?_, ?_⟩ (mem_fiber_compress _).symm)
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_fiber_part.1 hv
    exact ⟨mem_fiber_stage.2 ⟨v, h₁, rfl⟩, (stageProjOp_matVec _ _ _ _).trans (congrArg _ h₂)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨v, hv, rfl⟩ := mem_fiber_stage.1 h₁
    exact ⟨v, mem_fiber_part.2 ⟨hv, matVec_stageCoord_injective E.weight z
      ((stageProjOp_matVec _ _ _ _).symm.trans h₂)⟩, rfl⟩

end CircleBundle

end TopComb.StageTangent
