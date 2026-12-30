module

public import TopComb.Hedetniemi.KU.ScaledPair

/-!
# Powers of the tautological line on `ℂP¹` and products of projective lines

The squaring map `ℂP¹ → ℂP¹` pulls the reduced tautological class back to twice itself, hence
the `2^r`-th power pulls it back to `2^r` times itself (`pull_cpPower_cpY`). Iterated products
`CPProduct B n = B × (ℂP¹)ⁿ`, the injectivity of the suspension maps in K-theory
(`cpIterSusp_injective`), and the disk model `CDisk → ℂP¹` collapsing the boundary circle
(`cpDisk_isQuotientMap`).
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix Metric Set WithLp
open scoped Kronecker
/-- The complex projective line. -/
abbrev CP1 := TauCeti.ComplexProjectiveSpace 1
/-- The unit sphere `S³` of `ℂ²`. -/
abbrev S3 := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The vector of squares of the coordinates of a point of `S³`. -/
def squareVec (z : S3) : EuclideanSpace ℂ (Fin 2) :=
  toLp 2 (fun i => (z.val i)^2)

theorem squareVec_ne_zero (z : S3) : squareVec z ≠ 0 := by
  intro h
  have hz : z.val = 0 := by
    ext i
    have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v i) h
    change (z.val i)^2 = 0 at h'
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using h')
  have hn := norm_eq_of_mem_sphere z
  rw [hz, norm_zero] at hn
  norm_num at hn

theorem continuous_squareVec : Continuous squareVec :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).pow 2)

/-- The normalized vector of squares of the coordinates of a point of `S³`. -/
def squareS (z : S3) : S3 :=
  ⟨NormedSpace.normalize (squareVec z),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr (squareVec_ne_zero z))⟩

theorem continuous_squareS : Continuous squareS := by
  apply Continuous.subtype_mk
  unfold NormedSpace.normalize
  exact (continuous_squareVec.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (squareVec_ne_zero z))).smul
    continuous_squareVec

/-- The square of a unit complex number. -/
def squarePhase (c : sphere (0 : ℂ) 1) : sphere (0 : ℂ) 1 :=
  ⟨(c:ℂ)^2, mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, norm_eq_of_mem_sphere c, one_pow])⟩

theorem squareVec_phase (c : sphere (0 : ℂ) 1) (z : S3) :
    squareVec (c • z) = (c.val)^2 • squareVec z := by
  ext i
  change ((c.val * z.val i)^2) = c.val^2 * z.val i^2
  ring

theorem squareS_phase (c : sphere (0 : ℂ) 1) (z : S3) :
    squareS (c • z) = squarePhase c • squareS z := by
  apply Subtype.ext
  change NormedSpace.normalize (squareVec (c • z)) = (c.val)^2 • NormedSpace.normalize (squareVec z)
  rw [squareVec_phase]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_pow, norm_eq_of_mem_sphere c, one_pow, one_mul,
    smul_comm (‖squareVec z‖⁻¹ : ℝ) ((c.val)^2)]

theorem square_projective_phase (c : sphere (0 : ℂ) 1) (z : S3) :
    TauCeti.ComplexProjectiveSpace.mk 1 (squareS (c • z)) =
      TauCeti.ComplexProjectiveSpace.mk 1 (squareS z) := by
  rw [squareS_phase]
  exact (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff 1 _ _).mpr ⟨squarePhase c,rfl⟩

/-- The squaring map `[z₀ : z₁] ↦ [z₀² : z₁²]` of the complex projective line. -/
def cpSquare : C(CP1,CP1) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift 1 _ square_projective_phase,
    continuous_cpLift square_projective_phase
      ((TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk 1).continuous.comp continuous_squareS)⟩

@[simp] theorem cpSquare_mk (z : S3) :
    cpSquare (TauCeti.ComplexProjectiveSpace.mk 1 z)
        = TauCeti.ComplexProjectiveSpace.mk 1 (squareS z) := by
  exact TauCeti.ComplexProjectiveSpace.lift_mk 1
      (fun z => TauCeti.ComplexProjectiveSpace.mk 1 (squareS z)) square_projective_phase z

/-- The rank-one matrix comparing the line of `squareS z` with the line of `z ⊗ z`. -/
def squareIsoRep (z : S3) : Matrix (Fin 2) (Fin 4) ℂ :=
  vecMulVec (ofLp (squareS z).val) (star (kronVec (ofLp z.val) (ofLp z.val)))

theorem squareIsoRep_cont : Continuous squareIsoRep := by
  unfold squareIsoRep
  apply Continuous.matrix_vecMulVec
  · exact (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_squareS)
  · exact continuous_star.comp (continuous_kronVec.comp
      (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))

theorem squareIsoRep_phase (c : sphere (0 : ℂ) 1) (z : S3) :
    squareIsoRep (c • z) = squareIsoRep z := by
  unfold squareIsoRep
  rw [squareS_phase]
  change vecMulVec ((c.val^2) • ofLp (squareS z).val)
    (star (kronVec (c.val • ofLp z.val) (c.val • ofLp z.val))) = _
  rw [kronVec_smul]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', sq]
  have hc := unit_mul_star c
  calc
    _ = (c.val * star c.val)^2 *
        (ofLp (squareS z).val i * star (kronVec (ofLp z.val) (ofLp z.val) j)) := by ring
    _ = _ := by rw [hc, one_pow, one_mul]

/-- The matrix-valued map on `ℂP¹` induced by `squareIsoRep`. -/
def squareIso : C(CP1, Matrix (Fin 2) (Fin 4) ℂ) :=
  ⟨TauCeti.ComplexProjectiveSpace.lift 1 _ squareIsoRep_phase,
    continuous_cpLift squareIsoRep_phase squareIsoRep_cont⟩

@[simp] theorem squareIso_mk (z : S3) : squareIso (TauCeti.ComplexProjectiveSpace.mk 1 z)
    = squareIsoRep z := by
  exact TauCeti.ComplexProjectiveSpace.lift_mk 1 squareIsoRep squareIsoRep_phase z

theorem square_bundle : MvNEquiv (cpLineSq 1) ((cpLine 1).comp cpSquare) := by
  refine ⟨(cpLineSq 1).mul_self, ((cpLine 1).comp cpSquare).mul_self, squareIso,
    squareIso.continuous, ?_, ?_⟩
  · intro x
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h z =>
      rw [squareIso_mk, cpLineSq_mk, squareIsoRep, conjTranspose_vecMulVec, star_star,
        vecMulVec_mul_vecMulVec, dotProduct_comm, dotProduct_star_of_mem_sphere, one_smul]
      rfl
  · intro x
    induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h z =>
      change squareIso (TauCeti.ComplexProjectiveSpace.mk 1 z) *
        (squareIso (TauCeti.ComplexProjectiveSpace.mk 1 z))ᴴ =
          cpLine 1 (cpSquare (TauCeti.ComplexProjectiveSpace.mk 1 z))
      rw [squareIso_mk, cpSquare_mk, cpLine_mk, squareIsoRep, conjTranspose_vecMulVec, star_star,
        vecMulVec_mul_vecMulVec, dotProduct_comm, kronVec_dotProduct,
        dotProduct_star_of_mem_sphere, one_mul, one_smul]
      rfl

theorem pull_cpSquare_cpY : pull cpSquare (cpY 1) = 2 * cpY 1 := by
  have he : pull cpSquare (cpLine 1).toK = (cpLineSq 1).toK := by
    rw [pull_toK]
    exact (Proj.toK_eq_of_mvnEquiv square_bundle).symm
  have hs : cpY 1 ^ 2 = 0 := cpY_pow_eq_zero 1
  unfold cpY at hs ⊢
  rw [map_sub,map_one,he,toK_cpLineSq]
  linear_combination hs

/-- The `2^r`-th power map of the complex projective line, the `r`-fold iterate of squaring. -/
def cpPower : ℕ → C(CP1, CP1)
  | 0 => ContinuousMap.id CP1
  | r+1 => cpSquare.comp (cpPower r)

theorem pull_cpPower_cpY (r : ℕ) : pull (cpPower r) (cpY 1) = (2:K CP1)^r * cpY 1 := by
  induction r with
  | zero => simp [cpPower,pull_id]
  | succ r ih =>
    rw [cpPower,pull_comp,RingHom.comp_apply,pull_cpSquare_cpY,map_mul,map_ofNat,ih,pow_succ]
    ring

theorem cp1_normal_form (x : K CP1) :
    ∃ a b : ℤ, x = a + b * cpY 1 := by
  obtain ⟨p, rfl⟩ := exists_cpEval_eq 1 x
  obtain ⟨q, a, rfl⟩ := exists_eq_X_mul_add_intCast p
  obtain ⟨s, b, rfl⟩ := exists_eq_X_mul_add_intCast q
  refine ⟨a,b,?_⟩
  rw [cpEval_X_mul_add_intCast,cpEval_X_mul_add_intCast]
  have hs := cpY_pow_eq_zero 1
  linear_combination cpEval 1 s * hs

theorem rankAt_nilpotent_sq {X : Type} [TopologicalSpace X] (x : X) (u : K X)
    (hu : u^2=0) : K.rankAt x u = 0 := by
  have h := congrArg (K.rankAt x) hu
  rw [map_pow,map_zero,pow_two,mul_self_eq_zero] at h
  exact h

/-- The Hopf homeomorphism from `ℂP¹` to `S²`. -/
def ph : CP1 ≃ₜ Sphere2 := TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2

/-- A homeomorphism as a continuous map. -/
def hmap {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (h : V ≃ₜ W) : C(V,W) :=
    ⟨h,h.continuous⟩

theorem pull_sphereBott_multiple :
    ∃ m : ℤ, pull (hmap ph) sphereBott = (m:K CP1) * cpY 1 := by
  obtain ⟨a,b,h⟩ := cp1_normal_form (pull (hmap ph) sphereBott)
  have hx : Nonempty CP1 := inferInstance
  let x : CP1 := Classical.choice hx
  have hr := congrArg (K.rankAt x) h
  rw [K.rankAt_pull, rankAt_nilpotent_sq _ _ sphereBott_sq, map_add,map_intCast,map_mul,map_intCast,
    rankAt_nilpotent_sq _ _ (cpY_pow_eq_zero 1), mul_zero,add_zero] at hr
  have ha0 : a=0 := by exact_mod_cast hr.symm
  rw [ha0,Int.cast_zero,zero_add] at h
  exact ⟨b,h⟩

section CPProduct
variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The suspension map `a ↦ a × y` in K-theory, with `y` the reduced class of the tautological line
on `ℂP¹`. -/
def cpSusp : K X →+ K (X×CP1) where
  toFun a := pull (ContinuousMap.fst : C(X×CP1,X)) a *
    pull (ContinuousMap.snd : C(X×CP1,CP1)) (cpY 1)
  map_zero' := by simp
  map_add' a b := by rw [map_add,add_mul]

theorem cpSusp_injective : Function.Injective (cpSusp X) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨m,hm⟩ := pull_sphereBott_multiple
  let e : (X×CP1) ≃ₜ (X×Sphere2) := (Homeomorph.refl X).prodCongr ph
  have he1 : (ContinuousMap.fst : C(X×Sphere2,X)).comp (hmap e) =
      (ContinuousMap.fst : C(X×CP1,X)) := rfl
  have he2 : (ContinuousMap.snd : C(X×Sphere2,Sphere2)).comp (hmap e) =
      (hmap ph).comp (ContinuousMap.snd : C(X×CP1,CP1)) := rfl
  have hE : Function.Injective (pull (hmap e)) := by
    intro v w h
    have H := congrArg (pull (hmap e.symm)) h
    rw [show pull (hmap e.symm) (pull (hmap e) v) =
        (RingHom.comp (pull (hmap e.symm)) (pull (hmap e))) v by rfl,
      show pull (hmap e.symm) (pull (hmap e) w) =
        (RingHom.comp (pull (hmap e.symm)) (pull (hmap e))) w by rfl,
      ← pull_comp] at H
    have he : (hmap e).comp (hmap e.symm) = ContinuousMap.id _ :=
        by apply ContinuousMap.ext; intro x; exact e.apply_symm_apply x
    rw [he,pull_id] at H
    exact H
  have hvan : pull (hmap e)
      (pull (sphereFst X) a * (bottK X - 1)) = 0 := by
    rw [← pull_snd_sphereBott, map_mul]
    change ((pull (hmap e)).comp (pull (ContinuousMap.fst : C(X×Sphere2,X)))) a *
      ((pull (hmap e)).comp (pull (ContinuousMap.snd : C(X×Sphere2,Sphere2)))) sphereBott = 0
    rw [← pull_comp, he1, ← pull_comp, he2, pull_comp, RingHom.comp_apply,hm,map_mul,map_intCast]
    change pull (ContinuousMap.fst : C(X×CP1,X)) a *
      ((m:K (X×CP1)) * pull (ContinuousMap.snd : C(X×CP1,CP1)) (cpY 1)) = 0
    rw [mul_left_comm]
    change (m:K (X×CP1)) * cpSusp X a = 0
    rw [ha,mul_zero]
  have hv := hE (hvan.trans (map_zero _).symm)
  have hB : bottSplitHom X (0,a) = bottSplitHom X (0,0) := by
    rw [bottSplitHom_apply,bottSplitHom_apply,map_zero,zero_add,hv,zero_mul,add_zero]
  exact congrArg Prod.snd (bottSplitHom_injective X hB)

/-- The product `X × (ℂP¹)ⁿ`. -/
@[reducible] def CPProduct : ℕ → Type
  | 0 => X
  | n+1 => CPProduct n × CP1

@[reducible] instance instCPProductTop : ∀ n, TopologicalSpace (CPProduct X n)
  | 0 => inferInstanceAs (TopologicalSpace X)
  | n+1 => @instTopologicalSpaceProd _ _ (instCPProductTop n) inferInstance

instance instCPProductCompact : ∀ n, CompactSpace (CPProduct X n)
  | 0 => inferInstanceAs (CompactSpace X)
  | n+1 => by
    change CompactSpace (CPProduct X n × CP1)
    let := instCPProductCompact n
    infer_instance

instance instCPProductT2 : ∀ n, T2Space (CPProduct X n)
  | 0 => inferInstanceAs (T2Space X)
  | n+1 => by
    change T2Space (CPProduct X n × CP1)
    let := instCPProductT2 n
    infer_instance

/-- The `n`-fold iterated suspension map `K X → K (X × (ℂP¹)ⁿ)`. -/
def cpIterSusp : (n : ℕ) → K X →+ K (CPProduct X n)
  | 0 => AddMonoidHom.id _
  | n+1 => (cpSusp (CPProduct X n)).comp (cpIterSusp n)

theorem cpIterSusp_injective (n : ℕ) : Function.Injective (cpIterSusp X n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (cpSusp_injective (CPProduct X n)).comp ih

end CPProduct

open scoped ComplexOrder

/-- The closed unit disk in `ℂ`. -/
abbrev CDisk := closedBall (0:ℂ) 1

/-- The unit vector `(√(1 - |z|²), z)` in `ℂ²` attached to a point of the disk. -/
def cpDiscVec (z : CDisk) : EuclideanSpace ℂ (Fin 2) :=
  toLp 2 ![(Real.sqrt (1-‖z.val‖^2):ℂ), z.val]

theorem cpDiscVec_norm (z : CDisk) : ‖cpDiscVec z‖=1 := by
  have hz : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
  have hn : 0 ≤ 1-‖z.val‖^2 := by nlinarith [norm_nonneg z.val]
  apply norm_toLp_eq_one
  rw [dotProduct,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.star_apply,
    Complex.star_def,Complex.conj_ofReal]
  rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hn,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- The map from the closed unit disk to `S³` given by `cpDiscVec`. -/
def cpDiscSphere : C(CDisk,S3) :=
  ⟨fun z => ⟨cpDiscVec z,mem_sphere_zero_iff_norm.mpr (cpDiscVec_norm z)⟩,
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_subtype_val.norm).pow 2)))
      · exact continuous_subtype_val)).subtype_mk _⟩

/-- The map from the closed unit disk onto `ℂP¹` collapsing the boundary circle. -/
def cpDisk : C(CDisk,CP1) :=
  (⟨TauCeti.ComplexProjectiveSpace.mk 1,
    (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk 1).continuous⟩ : C(S3,CP1)).comp
        cpDiscSphere

/-- The point `(0, 1)` of `S³`. -/
def cpSouth : S3 := ⟨toLp 2 ![0,1],by
  apply mem_sphere_zero_iff_norm.mpr
  apply norm_toLp_eq_one
  simp [dotProduct,Fin.sum_univ_two]⟩
/-- The point of `ℂP¹` to which the boundary circle of the disk is collapsed. -/
def cpInfinity : CP1 := TauCeti.ComplexProjectiveSpace.mk 1 cpSouth

theorem cpDisk_boundary (z : CDisk) (hz : ‖z.val‖=1) : cpDisk z = cpInfinity := by
  change TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere z)
      = TauCeti.ComplexProjectiveSpace.mk 1 cpSouth
  apply (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff 1 _ _).mpr
  refine ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩,?_⟩
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [cpDiscSphere,cpSouth,cpDiscVec,hz]

/-- The second coordinate of the normalized square of `cpDiscVec z`, a self-map of the disk. -/
def cpDiscSquare (z : CDisk) : CDisk :=
  ⟨(squareS (cpDiscSphere z)).val 1,by
    rw [mem_closedBall_zero_iff]
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) (squareS (cpDiscSphere z)).val)
    rw [Fin.sum_univ_two,norm_eq_of_mem_sphere,one_pow] at h
    nlinarith [sq_nonneg ‖(squareS (cpDiscSphere z)).val 0‖,
        norm_nonneg ((squareS (cpDiscSphere z)).val 1)]⟩

theorem continuous_cpDiscSquare : Continuous cpDiscSquare := by
  apply Continuous.subtype_mk
  exact (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
    (continuous_subtype_val.comp (continuous_squareS.comp cpDiscSphere.continuous)))

theorem cpDiscSquare_first (z : CDisk) :
    (squareS (cpDiscSphere z)).val 0 =
      (Real.sqrt (1-‖(cpDiscSquare z).val‖^2):ℂ) := by
  let w := squareS (cpDiscSphere z)
  have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) w.val)
  rw [Fin.sum_univ_two,norm_eq_of_mem_sphere,one_pow] at h
  have hr : ∃ a : ℝ, 0≤a ∧ w.val 0=(a:ℂ) := by
    refine ⟨‖squareVec (cpDiscSphere z)‖⁻¹ * (Real.sqrt (1-‖z.val‖^2))^2,by positivity,?_⟩
    change ((‖squareVec (cpDiscSphere z)‖⁻¹ : ℝ) •
      squareVec (cpDiscSphere z)) 0 = _
    simp [squareVec,cpDiscSphere,cpDiscVec,Complex.ofReal_mul,Complex.ofReal_pow]
  obtain ⟨a,ha,hwa⟩ := hr
  change w.val 0 = (Real.sqrt (1-‖w.val 1‖^2):ℂ)
  rw [hwa] at h ⊢
  rw [Complex.norm_real,Real.norm_of_nonneg ha] at h
  congr 1
  rw [← show a^2=1-‖w.val 1‖^2 by linarith,Real.sqrt_sq ha]

theorem cpDisk_square (z : CDisk) :
    cpDisk (cpDiscSquare z) = cpSquare (cpDisk z) := by
  change TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere (cpDiscSquare z)) =
    cpSquare (TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere z))
  rw [cpSquare_mk]
  congr 1
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (cpDiscSquare_first z).symm
  · rfl

theorem cpDiscSquare_boundary (z : CDisk) (hz : ‖z.val‖=1) :
    ‖(cpDiscSquare z).val‖=1 := by
  let w := squareS (cpDiscSphere z)
  have hw0 : w.val 0=0 := by
    change ((‖squareVec (cpDiscSphere z)‖⁻¹ : ℝ) • squareVec (cpDiscSphere z)) 0=0
    simp [squareVec,cpDiscSphere,cpDiscVec,hz]
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) w.val
  rw [Fin.sum_univ_two,norm_eq_of_mem_sphere,one_pow,hw0,norm_zero,zero_pow
      (by decide : 2≠0),zero_add] at h
  change ‖w.val 1‖=1
  nlinarith [norm_nonneg (w.val 1)]

theorem cpDisk_infty_of_boundary (z : CDisk) (hz : ‖z.val‖=1) :
    cpSquare (cpDisk z) = cpInfinity := by
  rw [← cpDisk_square,cpDisk_boundary _ (cpDiscSquare_boundary z hz)]

theorem cpDisk_surjective : Function.Surjective cpDisk := by
  intro x
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    have hv := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℂ) v.val
    rw [Fin.sum_univ_two,norm_eq_of_mem_sphere,one_pow] at hv
    have ha : ‖v.val 0‖ ≤ 1 := by nlinarith [norm_nonneg (v.val 0),sq_nonneg ‖v.val 1‖]
    have hb : ‖v.val 1‖ ≤ 1 := by nlinarith [norm_nonneg (v.val 1),sq_nonneg ‖v.val 0‖]
    by_cases hv0 : v.val 0=0
    · let z : CDisk := ⟨v.val 1,mem_closedBall_zero_iff.mpr hb⟩
      have hz : ‖z.val‖=1 := by
        rw [hv0,norm_zero,zero_pow (by decide : 2≠0),zero_add] at hv
        change ‖v.val 1‖=1
        nlinarith [norm_nonneg (v.val 1)]
      refine ⟨z,?_⟩
      change TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere z) =
        TauCeti.ComplexProjectiveSpace.mk 1 v
      congr 1
      apply Subtype.ext
      ext i
      fin_cases i
      · simp [cpDiscSphere,cpDiscVec,hz,hv0]
      · rfl
    · let c : ℂ := star (v.val 0) / (‖v.val 0‖:ℂ)
      have hcn : ‖c‖=1 := by
        dsimp [c]
        rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg
            (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hv0)]
      have hcA : c*v.val 0 = (‖v.val 0‖:ℂ) := by
        dsimp [c]
        have hn : (‖v.val 0‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv0
        field_simp
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      let z : CDisk := ⟨c*v.val 1,mem_closedBall_zero_iff.mpr
          (by rw [norm_mul,hcn,one_mul];exact hb)⟩
      refine ⟨z,?_⟩
      change TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere z) =
        TauCeti.ComplexProjectiveSpace.mk 1 v
      apply (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff 1 _ _).mpr
      refine ⟨⟨c,mem_sphere_zero_iff_norm.mpr hcn⟩,?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · change c*v.val 0 = (Real.sqrt (1-‖c*v.val 1‖^2):ℂ)
        rw [hcA,norm_mul,hcn,one_mul,← show ‖v.val 0‖^2=1-‖v.val 1‖^2 by linarith,Real.sqrt_sq
            (norm_nonneg _)]
      · rfl

theorem cpDisk_fiber {z w : CDisk} (h : cpDisk z=cpDisk w) :
    z=w ∨ ‖z.val‖=1 ∧ ‖w.val‖=1 := by
  change TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere z) =
    TauCeti.ComplexProjectiveSpace.mk 1 (cpDiscSphere w) at h
  obtain ⟨c,hc⟩ := (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff 1 _ _).mp h
  have h1 : c.val*(Real.sqrt (1-‖w.val‖^2):ℂ) = (Real.sqrt (1-‖z.val‖^2):ℂ) :=
    congrArg (fun v:S3=>v.val 0) hc
  have h2 : c.val*w.val=z.val := congrArg (fun v:S3=>v.val 1) hc
  have hn : ‖z.val‖=‖w.val‖ := by
    rw [← h2,norm_mul,norm_eq_of_mem_sphere c,one_mul]
  by_cases hw : ‖w.val‖=1
  · exact Or.inr ⟨hn.trans hw,hw⟩
  · left
    rw [hn] at h1
    have hp : 0<1-‖w.val‖^2 := by
      have hle : ‖w.val‖≤1 := mem_closedBall_zero_iff.mp w.property
      have hlt : ‖w.val‖<1 := lt_of_le_of_ne hle hw
      nlinarith [norm_nonneg w.val]
    have hs : (Real.sqrt (1-‖w.val‖^2):ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr hp
    have he : c.val = 1 := mul_right_cancel₀ hs (by simpa only [one_mul] using h1)
    rw [he,one_mul] at h2
    exact Subtype.ext h2.symm

theorem cpDisk_isQuotientMap : Topology.IsQuotientMap cpDisk :=
  cpDisk.continuous.isClosedMap.isQuotientMap cpDisk.continuous cpDisk_surjective

end TopComb.Hedetniemi.KU
