module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TopComb.EquivariantHomotopy.Suspension.SuspensionClasses
public import TopComb.KTheory.EquivariantThom.SphereQuantization

/-!
# The projective completion of a representation

Let `V` be a unitary representation of `G`. The projective completion of `V` is the space `P(V ⊕ ℂ)`
of the lines in the direct sum of `V` and the trivial representation `ℂ`
(`TopComb.EquivariantThom.ExtRep`). The map `[v : a] ↦ a⁻¹ v` to the one-point compactification of
`V` collapses the space `P(V)` of the lines `[v : 0]` to the point at infinity
(`TopComb.EquivariantThom.chart`, `TopComb.EquivariantThom.chart_eq_iff`).
-/

@[expose] public section

noncomputable section

open Topology Filter Set
open scoped ComplexConjugate InnerProductSpace OnePoint

namespace TopComb.EquivariantThom

open UnitSphere

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The hermitian space `V ⊕ ℂ`. -/
def ExtRep : Type := WithLp 2 (V × ℂ)

namespace ExtRep

instance : NormedAddCommGroup (ExtRep V) := inferInstanceAs (NormedAddCommGroup (WithLp 2 (V × ℂ)))

instance : InnerProductSpace ℂ (ExtRep V) :=
  inferInstanceAs (InnerProductSpace ℂ (WithLp 2 (V × ℂ)))

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (ExtRep V) :=
  inferInstanceAs (FiniteDimensional ℂ (WithLp 2 (V × ℂ)))

/-- The component in `V`. -/
def fst : ExtRep V →L[ℂ] V := WithLp.fstL 2 ℂ V ℂ

/-- The component in `ℂ`. -/
def snd : ExtRep V →L[ℂ] ℂ := WithLp.sndL 2 ℂ V ℂ

variable {V}

/-- The vector `(v, a)`. -/
def mk (v : V) (a : ℂ) : ExtRep V := WithLp.toLp 2 (v, a)

@[simp] theorem fst_mk (v : V) (a : ℂ) : fst V (mk v a) = v := rfl

@[simp] theorem snd_mk (v : V) (a : ℂ) : snd V (mk v a) = a := rfl

@[ext]
theorem ext {x y : ExtRep V} (h1 : fst V x = fst V y) (h2 : snd V x = snd V y) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem inner_eq (x y : ExtRep V) :
    ⟪x, y⟫_ℂ = ⟪fst V x, fst V y⟫_ℂ + ⟪snd V x, snd V y⟫_ℂ :=
  WithLp.prod_inner_apply (𝕜 := ℂ) (E := V) (F := ℂ) x y

theorem norm_sq_eq (x : ExtRep V) : ‖x‖ ^ 2 = ‖fst V x‖ ^ 2 + ‖snd V x‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (α := V) (β := ℂ) x

instance : Nontrivial (ExtRep V) := ⟨mk 0 1, 0, fun h ↦ one_ne_zero (congrArg (snd V) h)⟩

variable {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℂ V]

instance : DistribMulAction G (ExtRep V) where
  smul g x := mk (g • fst V x) (snd V x)
  one_smul _ := ext (one_smul G _) rfl
  mul_smul g h _ := ext (mul_smul g h _) rfl
  smul_zero g := ext (smul_zero g) rfl
  smul_add g x y := ext ((congrArg (g • ·) (map_add (fst V) x y)).trans (smul_add g _ _))
    (map_add (snd V) x y)

omit [SMulCommClass G ℂ V] in
@[simp] theorem fst_smul (g : G) (x : ExtRep V) : fst V (g • x) = g • fst V x := rfl

omit [SMulCommClass G ℂ V] in
@[simp] theorem snd_smul (g : G) (x : ExtRep V) : snd V (g • x) = snd V x := rfl

instance : SMulCommClass G ℂ (ExtRep V) := ⟨fun g c x ↦ ext
  ((congrArg (g • ·) (map_smul (fst V) c x)).trans (smul_comm g c _)) rfl⟩

instance [IsIsometricSMul G V] : IsIsometricSMul G (ExtRep V) := ⟨fun g ↦ by
  refine AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom (ExtRep V) g)
    fun x ↦ ?_
  change ‖g • x‖ = ‖x‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, fst_smul, snd_smul,
    norm_smul_eq]⟩

end ExtRep

open ExtRep

variable {V}

/-! ### The collapse onto the one-point compactification -/

/-- The point `a⁻¹ v` of the one-point compactification of `V` given by a unit vector `(v, a)`. -/
def chartFun (s : UnitSphere (ExtRep V)) : OnePoint V := by
  classical exact if snd V s = 0 then ∞ else (((snd V s)⁻¹ • fst V s : V) : OnePoint V)

theorem chartFun_of_eq {s : UnitSphere (ExtRep V)} (h : snd V s = 0) : chartFun s = ∞ := by
  rw [chartFun, ite_eq_left h]

theorem chartFun_of_ne {s : UnitSphere (ExtRep V)} (h : snd V s ≠ 0) :
    chartFun s = (((snd V s)⁻¹ • fst V s : V) : OnePoint V) := by
  rw [chartFun, ite_eq_right h]

theorem chartFun_eq_infty_iff {s : UnitSphere (ExtRep V)} : chartFun s = ∞ ↔ snd V s = 0 := by
  refine ⟨fun h ↦ by_contra fun h' ↦ ?_, chartFun_of_eq⟩
  rw [chartFun_of_ne h'] at h
  exact OnePoint.coe_ne_infty _ h

theorem norm_fst_of_snd_eq {s : UnitSphere (ExtRep V)} (h : snd V s = 0) : ‖fst V s‖ = 1 := by
  have h1 := norm_sq_eq (s : ExtRep V)
  rw [norm_coe, h, norm_zero] at h1
  nlinarith [norm_nonneg (fst V (s : ExtRep V))]

theorem continuous_chartFun : Continuous (chartFun (V := V)) := by
  have hf : Continuous fun s : UnitSphere (ExtRep V) ↦ fst V s :=
    (fst V).continuous.comp continuous_coe
  have hg : Continuous fun s : UnitSphere (ExtRep V) ↦ snd V s :=
    (snd V).continuous.comp continuous_coe
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  by_cases hs : snd V s = 0
  · rw [ContinuousAt, chartFun_of_eq hs, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hU : IsOpen {t : UnitSphere (ExtRep V) | |R| * ‖snd V t‖ < ‖fst V t‖} :=
      isOpen_lt (continuous_const.mul hg.norm) hf.norm
    have hsU : s ∈ {t : UnitSphere (ExtRep V) | |R| * ‖snd V t‖ < ‖fst V t‖} := by
      change |R| * ‖snd V s‖ < ‖fst V s‖
      rw [hs, norm_zero, mul_zero, norm_fst_of_snd_eq hs]
      exact one_pos
    filter_upwards [hU.mem_nhds hsU] with t (ht : |R| * ‖snd V t‖ < ‖fst V t‖)
    by_cases h : snd V t = 0
    · exact .inr (chartFun_of_eq h)
    · refine .inl ⟨_, fun h1 ↦ ?_, (chartFun_of_ne h).symm⟩
      have h2 := (hR _ h1).trans (le_abs_self R)
      have h3 : 0 < ‖snd V t‖ := norm_pos_iff.2 h
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ h3, mul_comm] at h2
      exact absurd ht (not_lt.2 h2)
  · have h1 : ContinuousAt (fun t : UnitSphere (ExtRep V) ↦
        (((snd V t)⁻¹ • fst V t : V) : OnePoint V)) s :=
      OnePoint.continuous_coe.continuousAt.comp ((hg.continuousAt.inv₀ hs).smul hf.continuousAt)
    refine h1.congr ?_
    filter_upwards [hg.continuousAt.eventually_ne hs] with t ht
    exact (chartFun_of_ne ht).symm

theorem chartFun_eq_of_mk_eq {s t : UnitSphere (ExtRep V)} (h : ProjSpace.mk s = ProjSpace.mk t) :
    chartFun s = chartFun t := by
  obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 (ProjSpace.mk_eq_iff.1 h)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have h2 : snd V s = c * snd V t := by rw [h1, map_smul, smul_eq_mul]
  have h3 : fst V s = c • fst V t := by rw [h1, map_smul]
  by_cases ht : snd V t = 0
  · rw [chartFun_of_eq ht, chartFun_of_eq (by rw [h2, ht, mul_zero])]
  · rw [chartFun_of_ne ht, chartFun_of_ne (by rw [h2]; exact mul_ne_zero hc0 ht), h2, h3, smul_smul,
      mul_inv, mul_right_comm, inv_mul_cancel₀ hc0, one_mul]

/-- **The collapse** `P(V ⊕ ℂ) → S^V`, `[v : a] ↦ a⁻¹ v`, of the space `P(V)`. -/
def chart : ProjSpace (ExtRep V) → OnePoint V :=
  Quotient.lift chartFun fun _ _ h ↦ chartFun_eq_of_mk_eq (Quotient.sound h)

theorem chart_mk (s : UnitSphere (ExtRep V)) : chart (ProjSpace.mk s) = chartFun s := rfl

theorem continuous_chart : Continuous (chart (V := V)) :=
  continuous_chartFun.quotient_lift _

variable (V) in
/-- The subset `P(V)` of the lines `[v : 0]`. -/
def horizon : Set (ProjSpace (ExtRep V)) := {x | chart x = ∞}

theorem mk_mem_horizon {s : UnitSphere (ExtRep V)} : ProjSpace.mk s ∈ horizon V ↔ snd V s = 0 :=
  chartFun_eq_infty_iff

/-- The unit vector of the line through `(v, 1)`. -/
def affinePoint (v : V) : UnitSphere (ExtRep V) :=
  UnitSphere.mk ((‖ExtRep.mk v 1‖ : ℂ)⁻¹ • ExtRep.mk v 1) (by
    have h : ExtRep.mk v 1 ≠ 0 := fun h ↦ one_ne_zero (congrArg (snd V) h)
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])

theorem chart_affinePoint (v : V) : chart (ProjSpace.mk (affinePoint v)) = (v : OnePoint V) := by
  have h : ExtRep.mk v 1 ≠ 0 := fun h ↦ one_ne_zero (congrArg (snd V) h)
  have h0 : (‖ExtRep.mk v 1‖ : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))
  have h1 : snd V (affinePoint v) = (‖ExtRep.mk v 1‖ : ℂ)⁻¹ :=
    ((snd V).map_smul _ _).trans (mul_one _)
  have h2 : fst V (affinePoint v) = (‖ExtRep.mk v 1‖ : ℂ)⁻¹ • v := (fst V).map_smul _ _
  rw [chart_mk, chartFun_of_ne (by rw [h1]; exact h0), h1, h2, smul_smul, inv_mul_cancel₀ h0,
    one_smul]

/-- Two points outside of `P(V)` with the same image agree. -/
theorem eq_of_chart_eq {x y : ProjSpace (ExtRep V)} (h : chart x = chart y) (hx : x ∉ horizon V) :
    x = y := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
  obtain ⟨t, rfl⟩ := ProjSpace.mk_surjective y
  have hs : snd V s ≠ 0 := fun h ↦ hx (mk_mem_horizon.2 h)
  have ht : snd V t ≠ 0 := fun h' ↦ hx (h.trans (chartFun_of_eq h'))
  rw [chart_mk, chart_mk, chartFun_of_ne hs, chartFun_of_ne ht, OnePoint.coe_eq_coe] at h
  have h1 : (s : ExtRep V) = (snd V s * (snd V t)⁻¹) • (t : ExtRep V) := by
    refine ExtRep.ext ?_ ?_
    · rw [map_smul, mul_smul, ← h, smul_smul, mul_inv_cancel₀ hs, one_smul]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ ht]
  refine ProjSpace.mk_eq_iff.2 (lineProjection_eq_iff_smul.2 ⟨_, ?_, h1⟩)
  have h2 := congrArg norm h1
  rw [norm_smul, norm_coe, norm_coe, mul_one] at h2
  exact h2.symm

section Action

variable {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]

theorem chart_smul (g : G) (x : ProjSpace (ExtRep V)) : chart (g • x) = g • chart x := by
  obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective x
  rw [ProjSpace.smul_mk, chart_mk, chart_mk]
  by_cases hs : snd V s = 0
  · rw [chartFun_of_eq hs, chartFun_of_eq (s := g • s) hs]
    rfl
  · rw [chartFun_of_ne hs, chartFun_of_ne (s := g • s) hs]
    exact congrArg (fun v : V ↦ (v : OnePoint V)) (smul_comm g (snd V s)⁻¹ (fst V s)).symm

/-- The line `[0 : 1]`, a fixed point. -/
theorem smul_affinePoint_zero (g : G) : g • affinePoint (0 : V) = affinePoint 0 := by
  refine UnitSphere.ext ?_
  change g • ((‖ExtRep.mk (0 : V) 1‖ : ℂ)⁻¹ • ExtRep.mk (0 : V) 1) =
    (‖ExtRep.mk (0 : V) 1‖ : ℂ)⁻¹ • ExtRep.mk (0 : V) 1
  rw [smul_comm]
  exact congrArg _ (ExtRep.ext (smul_zero g) rfl)

end Action

end TopComb.EquivariantThom
