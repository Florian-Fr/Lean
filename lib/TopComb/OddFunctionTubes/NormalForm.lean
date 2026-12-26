module

public import TopComb.OddFunctionTubes.TotalSpace
public import TopComb.OddFunctionTubes.TubeModel

/-!
# The normal form of an odd function near its critical points on the fixed set

In the situation of `TopComb.OddFunctionTubes.TubeModel`, `g` is a smooth function on an invariant
submanifold `W = {R(v) = v}` of a Euclidean space `V` with an isometric involution `σ`, `g ∘ σ =
-g`, and `Y` is the set of the critical points of `g` on `W^σ`; the section `dg|ν` of the dual of
the normal bundle `ν` of `W^σ` is transverse to zero at `Y`. Then there is a tube of `Y`

`e : {(y, a, b) | y ∈ Y, a, b ∈ ν_y, |a|² + |b|² < ε²} → W`

with `e(y, 0, 0) = y`, `e(y, a, -b) = σ e(y, a, b)` and `g(e(y, a, b)) = ⟨a, b⟩`
(`TopComb.OddFunctionTubes.TubeModel.exists_normalForm`).

The tube is the composite `e₁ ∘ Φ⁻¹`, `e₁(y, a, b) = R(y + S_y a + b)`, where `S_y` is the Hessian
of `g`. By Hadamard's lemma `g(e₁(y, a, b)) = ⟨Γ(y + S_y a, b), b⟩` for an average `Γ` of the
gradient of `g`, and `Φ(y, a, b) = (y, P_y Γ(y + S_y a, b), b)`. The maps `e₁` and `Φ` are local
homeomorphisms at the points `(y, 0, 0)` by the inverse function theorem.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff InnerProductSpace

namespace TopComb.OddFunctionTubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The averaged gradient -/

/-- The average `∫₀¹ dg(p + t b) dt`. -/
def averagedDeriv (g : V → ℝ) (p b : V) : V →L[ℝ] ℝ :=
  segmentAverage (fun _ => 1) (fun v => fderiv ℝ g (p + v)) 0 b

omit [FiniteDimensional ℝ V] in
theorem averagedDeriv_eq (g : V → ℝ) (p b : V) :
    averagedDeriv g p b = ∫ t in (0 : ℝ)..1, fderiv ℝ g (p + t • b) := by
  rw [averagedDeriv, segmentAverage_eq_integral_Icc,
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp

omit [FiniteDimensional ℝ V] in
theorem contDiff_averagedDeriv {g : V → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun q : V × V => averagedDeriv g q.1 q.2 :=
  _root_.ContDiff.contDiff_segmentAverage_param (n := ⊤)
    (g := fun q : V × V => fderiv ℝ g (q.1 + q.2))
    ((contDiff_fderiv hg).comp (contDiff_fst.add contDiff_snd)) intervalIntegrable_const 0

omit [FiniteDimensional ℝ V] in
theorem averagedDeriv_zero (g : V → ℝ) (p : V) : averagedDeriv g p 0 = fderiv ℝ g p := by
  simp [averagedDeriv_eq]

omit [FiniteDimensional ℝ V] in
theorem averagedDeriv_apply {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (p b : V) :
    averagedDeriv g p b b = g (p + b) - g p := by
  rw [_root_.ContDiff.sub_eq_hadamardFactor_apply g (hg.of_le (by simp)) p (p + b),
    add_sub_cancel_left, averagedDeriv_eq, hadamardFactor_eq_integral_Icc,
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp

/-! ### The two maps -/

/-- The map `(v, a, b) ↦ v + S_v a + b`. -/
def tubeSum (g : V → ℝ) (p : V × V × V) : V := p.1 + hess g p.1 p.2.1 + p.2.2

/-- The map `(v, a, b) ↦ (v, P_v Γ(v + S_v a, b), b)`. -/
def tubeChange (σ : V →L[ℝ] V) (R : V → V) (g : V → ℝ) (p : V × V × V) : V × V × V :=
  (p.1, normalProj σ R p.1 (sharp V (averagedDeriv g (p.1 + hess g p.1 p.2.1) p.2.2)), p.2.2)

theorem contDiff_tubeSum {g : V → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (tubeSum g) :=
  (contDiff_fst.add (((contDiff_hess hg).comp contDiff_fst).clm_apply
    (contDiff_fst.comp contDiff_snd))).add (contDiff_snd.comp contDiff_snd)

theorem hasFDerivAt_tubeSum {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (y : V) (d : V × V × V) :
    fderiv ℝ (tubeSum g) (y, 0, 0) d = d.1 + hess g y d.2.1 + d.2.2 := by
  have h1 : HasFDerivAt (fun p : V × V × V => p.1) (.fst ℝ V (V × V)) (y, 0, 0) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : V × V × V => p.2) (.snd ℝ V (V × V)) (y, 0, 0) := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : V × V × V => p.2.1)
      ((ContinuousLinearMap.fst ℝ V V).comp (.snd ℝ V (V × V))) (y, 0, 0) :=
    hasFDerivAt_fst.comp _ h2
  have h4 : HasFDerivAt (fun p : V × V × V => p.2.2)
      ((ContinuousLinearMap.snd ℝ V V).comp (.snd ℝ V (V × V))) (y, 0, 0) :=
    hasFDerivAt_snd.comp _ h2
  have h5 : HasFDerivAt (fun p : V × V × V => hess g p.1)
      ((fderiv ℝ (hess g) y).comp (.fst ℝ V (V × V))) (y, 0, 0) :=
    HasFDerivAt.comp (y, 0, 0) (g := hess g)
      ((contDiff_hess hg).differentiable (by simp) y).hasFDerivAt h1
  have h6 : HasFDerivAt (tubeSum g) _ (y, 0, 0) := (h1.add (h5.clm_apply h3)).add h4
  rw [h6.fderiv]
  simp

theorem contDiffAt_tubeChange {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    {p : V × V × V} (hR : ContDiffAt ℝ ∞ R p.1) : ContDiffAt ℝ ∞ (tubeChange σ R g) p := by
  have h1 : ContDiff ℝ ∞ fun p : V × V × V => p.1 + hess g p.1 p.2.1 :=
    contDiff_fst.add (((contDiff_hess hg).comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : V × V × V =>
      sharp V (averagedDeriv g (p.1 + hess g p.1 p.2.1) p.2.2) :=
    (sharp V).contDiff.comp ((contDiff_averagedDeriv hg).comp
      (h1.prodMk (contDiff_snd.comp contDiff_snd)))
  exact contDiffAt_fst.prodMk ((((contDiffAt_normalProj σ hR).comp p contDiffAt_fst).clm_apply
    h2.contDiffAt).prodMk (contDiff_snd.comp contDiff_snd).contDiffAt)

theorem fderiv_tubeChange {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    {y : V} (hR : ContDiffAt ℝ ∞ R y) (d : V × V × V) :
    (fderiv ℝ (tubeChange σ R g) (y, 0, 0) d).1 = d.1 ∧
    (fderiv ℝ (tubeChange σ R g) (y, 0, 0) d).2.2 = d.2.2 ∧
    (d.1 = 0 → d.2.2 = 0 → (fderiv ℝ (tubeChange σ R g) (y, 0, 0) d).2.1 =
      normalProj σ R y (hess g y (hess g y d.2.1))) := by
  have h0 := ((contDiffAt_tubeChange (σ := σ) (p := (y, 0, 0)) hg hR).differentiableAt
    (by simp)).hasFDerivAt
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · exact DFunLike.congr_fun (h0.fst.unique
      (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V × V) (p := (y, 0, 0)))) d
  · exact DFunLike.congr_fun (h0.snd.snd.unique
      (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V × V) (p := (y, 0, 0))).snd) d
  · -- restrict to the points `(y, a, 0)`
    obtain ⟨d1, a, d3⟩ := d
    obtain rfl : d1 = 0 := h1
    obtain rfl : d3 = 0 := h2
    let i : V →L[ℝ] V × V × V := (ContinuousLinearMap.inr ℝ V (V × V)).comp (.inl ℝ V V)
    have h3 : HasFDerivAt (fun a : V => (y, a, (0 : V))) i 0 := by
      convert i.hasFDerivAt.const_add (x := (0 : V)) (y, (0 : V), (0 : V)) using 1
      ext a <;> simp [i]
    have h4 := (HasFDerivAt.comp (0 : V) h0 h3).snd.fst
    have h5 : HasFDerivAt (fun a : V => y + hess g y a) (hess g y) 0 :=
      (hess g y).hasFDerivAt.const_add y
    have h6 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (y + hess g y 0) := by
      rw [map_zero, add_zero]
      exact ((contDiff_fderiv hg).differentiable (by simp) y).hasFDerivAt
    have h7 := (normalProj σ R y).hasFDerivAt.comp (0 : V)
      ((sharp V).hasFDerivAt.comp (0 : V) (h6.comp (0 : V) h5))
    exact DFunLike.congr_fun (h4.unique (h7.congr_of_eventuallyEq (.of_forall fun a => by
      change normalProj σ R y (sharp V (averagedDeriv g (y + hess g y a) 0)) = _
      rw [averagedDeriv_zero]
      rfl))) a

namespace TubeModel

variable {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ} {Y : Set V} (M : TubeModel σ R g Y)

include M

/-- `P_v Γ(p, b)` is even in `b` for `σ(p) = p`. -/
theorem normalProj_averagedDeriv_neg {y : V} (hy : y ∈ Y) {p b : V} (hp : σ p = p)
    (hb : σ b = -b) : normalProj σ R y (sharp V (averagedDeriv g p (-b))) =
      normalProj σ R y (sharp V (averagedDeriv g p b)) := by
  have hc : ∀ b : V, IntervalIntegrable (fun t : ℝ => fderiv ℝ g (p + t • b))
      MeasureTheory.volume 0 1 := fun b =>
    ((contDiff_fderiv M.contDiff).continuous.comp (by fun_prop)).intervalIntegrable _ _
  have h1 : ∀ c, averagedDeriv g p (-b) (σ c) = -averagedDeriv g p b c := fun c => by
    rw [averagedDeriv_eq, averagedDeriv_eq, ContinuousLinearMap.intervalIntegral_apply (hc _),
      ContinuousLinearMap.intervalIntegral_apply (hc _), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change fderiv ℝ g (p + t • -b) (σ c) = -fderiv ℝ g (p + t • b) c
    rw [← M.fderiv_invol, map_add, map_smul, hp, hb]
  refine ext_inner_right ℝ fun c => ?_
  have h2 : σ (normalProj σ R y c) = -normalProj σ R y c :=
    ((M.normalProj_eq_iff hy).1 (M.normalProj_idem hy c)).2
  rw [M.inner_normalProj hy, M.inner_normalProj hy, inner_sharp, inner_sharp]
  have h3 := h1 (normalProj σ R y c)
  rw [h2, map_neg, neg_inj] at h3
  exact h3

/-- **Hadamard's lemma**: `g(p + b) = ⟨P_y Γ(p, b), b⟩` for `σ(p) = p` and `b ∈ ν_y`. -/
theorem apply_add_eq {y : V} (hy : y ∈ Y) {p b : V} (hp : σ p = p) (hb : normalProj σ R y b = b) :
    g (p + b) = ⟪normalProj σ R y (sharp V (averagedDeriv g p b)), b⟫_ℝ := by
  have h1 : g p = 0 := by
    have := M.odd p
    rw [hp] at this
    linarith
  rw [M.inner_normalProj hy, hb, inner_sharp, averagedDeriv_apply M.contDiff, h1, sub_zero]

/-- The set of the `(y, a, b)`, `y ∈ Y`, `a, b ∈ ν_y`. -/
abbrev total (_ : TubeModel σ R g Y) : Set (V × V × V) := totalSpace Y (normalProj σ R)

omit [FiniteDimensional ℝ V] in
/-- The points `(y, 0, 0)`. -/
theorem zero_mem {y : V} (hy : y ∈ Y) : (y, 0, 0) ∈ M.total := ⟨hy, map_zero _, map_zero _⟩

theorem tubeChange_mem {p : V × V × V} (hp : p ∈ M.total) : tubeChange σ R g p ∈ M.total :=
  ⟨hp.1, M.normalProj_idem hp.1 _, hp.2.2⟩

theorem tubeChange_zero {y : V} (hy : y ∈ Y) : tubeChange σ R g (y, 0, 0) = (y, 0, 0) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change normalProj σ R y (sharp V (averagedDeriv g (y + hess g y 0) 0)) = 0
  rw [map_zero, add_zero, averagedDeriv_zero, M.fderiv_eq_zero hy, map_zero, map_zero]

omit M in
theorem tubeSum_zero (y : V) : tubeSum g (y, 0, 0) = y := by simp [tubeSum]

/-- The change of the coordinate `a` as a map of the total space. -/
def change (p : M.total) : M.total := ⟨tubeChange σ R g p, M.tubeChange_mem p.2⟩

open Classical in
/-- The map `e₁(y, a, b) = R(y + S_y a + b)` as a map to `W`. -/
def tube (p : M.total) : {v : V | R v = v} :=
  if h : R (R (tubeSum g p)) = R (tubeSum g p) then ⟨R (tubeSum g p), h⟩
  else ⟨p.1.1, M.retr_eq p.2.1⟩

theorem tendsto_tubeSum (y : V) : Tendsto (tubeSum g) (𝓝 (y, 0, 0)) (𝓝 y) := by
  have := (contDiff_tubeSum M.contDiff).continuous.tendsto (y, 0, 0)
  rwa [tubeSum_zero] at this

/-- **The change of coordinates is a local homeomorphism** at the zero section. -/
theorem exists_change_homeomorph {y : V} (hy : y ∈ Y) :
    ∃ (e : OpenPartialHomeomorph M.total M.total) (H : V × V × V → V × V × V),
      ⟨(y, 0, 0), M.zero_mem hy⟩ ∈ e.source ∧ (∀ s ∈ e.source, e s = M.change s) ∧
      (∀ s ∈ e.target, (e.symm s : V × V × V) = H s) ∧
      ∀ᶠ s in 𝓝 (y, 0, 0), ContDiffAt ℝ ∞ H s := by
  obtain ⟨T, P, hP, hPd, hT, -⟩ := M.exists_isSubsetParam hy
  obtain ⟨P', hP', hPd'⟩ := hP.exists_totalSpace
    ((M.contDiffAt_retr y hy).mono fun v hv => contDiffAt_normalProj σ hv)
    fun v hv => M.normalProj_idem hv
  refine hP'.exists_openPartialHomeomorph hP' rfl (G := tubeChange σ R g) (g := M.change) ?_
    (M.tubeChange_zero hy) (.of_forall fun s => rfl) ?_
  · have h1 : Tendsto (Prod.fst : V × V × V → V) (𝓝 (y, 0, 0)) (𝓝 y) :=
      continuous_fst.tendsto (y, 0, 0)
    exact (h1.eventually (M.contDiffAt_retr y hy)).mono fun p hp =>
      contDiffAt_tubeChange M.contDiff hp
  · rintro ⟨t, a, b⟩ h
    rw [hPd', hPd] at h
    obtain ⟨h1, h2, h3⟩ := fderiv_tubeChange (σ := σ) M.contDiff (M.contDiffAt hy)
      ((t.1 : V), (a : V), (b : V))
    rw [h] at h1 h2 h3
    have h4 := h3 h1.symm h2.symm
    have h5 : (a : V) = 0 := M.eq_zero_of_hess_hess hy a.2 (by
      have h6 : normalProj σ R y (a : V) = a := a.2
      rw [← h6, ← M.inner_normalProj hy, h6, ← h4]
      exact inner_zero_left _)
    exact Prod.ext (Subtype.ext (Subtype.ext h1.symm))
      (Prod.ext (Subtype.ext h5) (Subtype.ext h2.symm))

/-- **The map `e₁` is a local homeomorphism** at the zero section. -/
theorem exists_tube_homeomorph {y : V} (hy : y ∈ Y) :
    ∃ (e : OpenPartialHomeomorph M.total {v : V | R v = v}) (H : V → V × V × V),
      ⟨(y, 0, 0), M.zero_mem hy⟩ ∈ e.source ∧ (∀ s ∈ e.source, e s = M.tube s) ∧
      (∀ s ∈ e.target, (e.symm s : V × V × V) = H s) ∧ ∀ᶠ s in 𝓝 y, ContDiffAt ℝ ∞ H s := by
  obtain ⟨T, P, hP, hPd, hT, hdim⟩ := M.exists_isSubsetParam hy
  obtain ⟨P', hP', hPd'⟩ := hP.exists_totalSpace
    ((M.contDiffAt_retr y hy).mono fun v hv => contDiffAt_normalProj σ hv)
    fun v hv => M.normalProj_idem hv
  obtain ⟨Q, hQ, -⟩ := exists_isSubsetParam_retract (S := {v : V | R v = v})
    (M.contDiffAt_retr y hy) (M.retr_eq hy) (M.retr_retr y hy) (.of_forall fun v => Iff.rfl)
  have hc := M.tendsto_tubeSum y
  refine hP'.exists_openPartialHomeomorph hQ ?_ (G := R ∘ tubeSum g) (g := M.tube) ?_ ?_ ?_ ?_
  · rw [Module.finrank_prod, Module.finrank_prod, ← hdim, two_mul]
  · exact (hc.eventually (M.contDiffAt_retr y hy)).mono fun p hp =>
      hp.comp p (contDiff_tubeSum M.contDiff).contDiffAt
  · rw [Function.comp_apply, tubeSum_zero, M.retr_eq hy]
  · have h1 : ∀ᶠ p in 𝓝 (y, 0, 0), R (R (tubeSum g p)) = R (tubeSum g p) :=
      hc.eventually (M.retr_retr y hy)
    filter_upwards [(continuous_subtype_val.tendsto
      (⟨(y, 0, 0), M.zero_mem hy⟩ : M.total)).eventually h1] with s hs
    exact congrArg Subtype.val (dite_eq_left hs)
  · rintro ⟨t, a, b⟩ h
    have h1 : HasFDerivAt R (fderiv ℝ R y) (tubeSum g (y, 0, 0)) := by
      rw [tubeSum_zero]
      exact ((M.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp (y, 0, 0) ((contDiff_tubeSum M.contDiff).differentiable (by simp)
      (y, 0, 0)).hasFDerivAt
    obtain ⟨h3, h4⟩ := (M.fixedVectors_fixedRetr hy).1 t.1.2
    obtain ⟨h5, h6⟩ := (M.normalProj_eq_iff hy).1 b.2
    have h7 := M.invol_hess_of_mem hy a.2
    rw [hPd', hPd, h2.fderiv, ContinuousLinearMap.comp_apply, hasFDerivAt_tubeSum M.contDiff,
      map_add, map_add, h3, h5, M.retr_hess hy] at h
    have h8 : (b : V) = 0 := by
      have h9 := congrArg σ h
      rw [map_add, map_add, h4, h6, h7, map_zero] at h9
      refine eq_zero_of_eq_neg ?_
      rw [← sub_eq_zero, ← sub_self (0 : V)]
      nth_rewrite 1 [← h]
      rw [← h9]
      abel
    rw [h8, add_zero] at h
    have h9 : (a : V) = 0 := M.eq_zero_of_hess_hess hy a.2 (by
      have h10 := congrArg (hess g y) h
      rw [map_add, hT, zero_add, map_zero] at h10
      rw [h10, inner_zero_left])
    rw [h9, map_zero, add_zero] at h
    exact Prod.ext (Subtype.ext (Subtype.ext h)) (Prod.ext (Subtype.ext h9) (Subtype.ext h8))

omit [FiniteDimensional ℝ V] in
theorem continuousOn_normalProj : ContinuousOn (normalProj σ R) Y := fun _ hy =>
  (contDiffAt_normalProj σ (M.contDiffAt hy)).continuousAt.continuousWithinAt

theorem tubeChange_neg {y a b : V} (hy : y ∈ Y) (ha : normalProj σ R y a = a)
    (hb : normalProj σ R y b = b) : tubeChange σ R g (y, a, -b) =
      ((tubeChange σ R g (y, a, b)).1, (tubeChange σ R g (y, a, b)).2.1,
        -(tubeChange σ R g (y, a, b)).2.2) := by
  have h1 : σ (y + hess g y a) = y + hess g y a := by
    rw [map_add, M.invol_eq hy, M.invol_hess_of_mem hy ha]
  have h2 := M.normalProj_averagedDeriv_neg hy h1 ((M.normalProj_eq_iff hy).1 hb).2
  unfold tubeChange
  dsimp only
  rw [h2]

theorem change_negTotal (p : M.total) : M.change (negTotal p) = negTotal (M.change p) :=
  Subtype.ext (M.tubeChange_neg p.2.1 p.2.2.1 p.2.2.2)

theorem smoothOnSubset_change (O : Set M.total) :
    SmoothOnSubset (fun p => (M.change p : V × V × V)) O :=
  .of_contDiffAt (F := tubeChange σ R g) fun (p : M.total) _ =>
    contDiffAt_tubeChange M.contDiff (M.contDiffAt p.2.1)

/-- The inverse of the change of coordinates near the zero section. -/
theorem exists_inverse_change : ∃ (O : Set M.total) (k : M.total → M.total)
    (H : V × V × V → V × V × V),
    (∀ y, zeroTotal y ∈ O) ∧ (∀ p ∈ O, negTotal p ∈ O) ∧ (∀ p ∈ O, k (M.change p) = p) ∧
      IsSubsetDiffeo k (M.change '' O) H := by
  have hz : ∀ y : Y, M.change (zeroTotal y) = zeroTotal y := fun y =>
    Subtype.ext (M.tubeChange_zero y.2)
  have := isCompact_iff_compactSpace.1 M.isCompact
  obtain ⟨O, H, h1, -, h2⟩ := exists_isSubsetDiffeo (g := M.change) (K := range zeroTotal)
    (isCompact_range continuous_zeroTotal)
    (by rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h; rwa [hz, hz] at h) isOpen_univ (subset_univ _)
    (M.smoothOnSubset_change _) (by
      rintro _ ⟨y, rfl⟩
      rw [hz]
      exact M.exists_change_homeomorph y.2)
  have h3 : IsOpen (O ∩ negTotal ⁻¹' O) := h2.isOpen.inter (h2.isOpen.preimage continuous_negTotal)
  obtain ⟨k, G, h4, h5⟩ := (h2.mono inter_subset_left h3).exists_symm
  refine ⟨O ∩ negTotal ⁻¹' O, k, G, fun y => ⟨h1 ⟨y, rfl⟩, h1 ⟨y, ?_⟩⟩, fun p hp => ⟨hp.2, ?_⟩,
    h4, h5⟩
  · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl neg_zero.symm))
  · rw [mem_preimage, negTotal_negTotal]
    exact hp.1

/-- The map `e₁` is a diffeomorphism near the zero section. -/
theorem exists_isSubsetDiffeo_tube : ∃ (O : Set M.total) (H : V → V × V × V),
    (∀ y, zeroTotal y ∈ O ∧ (M.tube (zeroTotal y) : V) = y) ∧ IsSubsetDiffeo M.tube O H ∧
      (∀ p ∈ O, (M.tube (negTotal p) : V) = σ (M.tube p)) ∧
      ∀ p ∈ O, g (M.tube p) = ⟪(M.change p).1.2.1, p.1.2.2⟫_ℝ := by
  classical
  have hG : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, (R (R v) = R v ∧ R (σ v) = σ (R v)) ∧ g (R v) = g v ∧
      ContDiffAt ℝ ∞ R v := fun y hy =>
    ((M.retr_retr y hy).and (M.retr_invol y hy)).and ((M.retr y hy).and (M.contDiffAt_retr y hy))
  let U : Set V := {v | ∀ᶠ w in 𝓝 v, (R (R w) = R w ∧ R (σ w) = σ (R w)) ∧ g (R w) = g w ∧
      ContDiffAt ℝ ∞ R w}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hc : Continuous fun p : M.total => tubeSum g p :=
    (contDiff_tubeSum M.contDiff).continuous.comp continuous_subtype_val
  let O₀ : Set M.total := {p | tubeSum g p ∈ U ∧ tubeSum g (negTotal p) ∈ U}
  have hO₀ : IsOpen O₀ := (hU.preimage hc).inter (hU.preimage (hc.comp continuous_negTotal))
  have ht : ∀ p : M.total, tubeSum g p ∈ U → (M.tube p : V) = R (tubeSum g p) := fun p hp =>
    congrArg Subtype.val (dite_eq_left hp.self_of_nhds.1.1)
  have hz : ∀ y : Y, zeroTotal y ∈ O₀ := fun y => by
    have h1 : tubeSum g (y, 0, 0) ∈ U := by
      rw [tubeSum_zero]
      exact hG y y.2
    refine ⟨h1, ?_⟩
    change tubeSum g (y, 0, -0) ∈ U
    rwa [neg_zero]
  have hz' : ∀ y : Y, (M.tube (zeroTotal y) : V) = y := fun y => by
    rw [ht _ (hz y).1]
    change R (tubeSum g (y, 0, 0)) = y
    rw [tubeSum_zero, M.retr_eq y.2]
  have := isCompact_iff_compactSpace.1 M.isCompact
  obtain ⟨O, H, h1, h2, h3⟩ := exists_isSubsetDiffeo (g := M.tube) (K := range zeroTotal)
    (isCompact_range continuous_zeroTotal)
    (by
      rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
      have h1 := congrArg Subtype.val h
      rw [hz', hz'] at h1
      rw [Subtype.ext h1]) hO₀ (by rintro _ ⟨y, rfl⟩; exact hz y)
    ((SmoothOnSubset.of_contDiffAt (F := R ∘ tubeSum g) (O := O₀) fun p hp =>
      hp.1.self_of_nhds.2.2.comp _ (contDiff_tubeSum M.contDiff).contDiffAt).congr
        fun p hp => ht p hp.1) (by
      rintro _ ⟨y, rfl⟩
      rw [hz']
      exact M.exists_tube_homeomorph y.2)
  have hσ : ∀ p : M.total, σ (p.1.1 + hess g p.1.1 p.1.2.1) = p.1.1 + hess g p.1.1 p.1.2.1 :=
    fun p => by rw [map_add, M.invol_eq p.2.1, M.invol_hess_of_mem p.2.1 p.2.2.1]
  refine ⟨O, H, fun y => ⟨h1 ⟨y, rfl⟩, hz' y⟩, h3, fun p hp => ?_, fun p hp => ?_⟩
  · have h4 := h2 hp
    have h5 : tubeSum g (negTotal p) = σ (tubeSum g p) := by
      change _ = σ (p.1.1 + hess g p.1.1 p.1.2.1 + p.1.2.2)
      rw [map_add, hσ, ((M.normalProj_eq_iff p.2.1).1 p.2.2.2).2]
      rfl
    rw [ht _ h4.2, ht _ h4.1, h5, h4.1.self_of_nhds.1.2]
  · have h4 := h2 hp
    rw [ht _ h4.1, h4.1.self_of_nhds.2.1]
    exact M.apply_add_eq p.2.1 (hσ p) p.2.2.2

/-- **The normal form of an odd function near its critical points on the fixed set.** There is a
diffeomorphism `e` of a ball bundle `{(y, u, w) | u, w ∈ ν_y, |u|² + |w|² < ρ²}` over `Y` onto an
open subset of `W` with `e(y, 0, 0) = y`, `e(y, w, u) = σ e(y, u, w)` and
`g(e(y, u, w)) = (|w|² - |u|²) / 4`. In the coordinates `a = (u + w) / 2`, `b = (w - u) / 2` the
function is `⟨a, b⟩`. -/
theorem exists_normalForm : ∃ ρ > 0, ∃ (e : M.total → {v : V | R v = v}) (H : V → V × V × V),
    IsSubsetDiffeo e (ballBundle Y (normalProj σ R) ρ) H ∧
      (∀ y, (e (zeroTotal y) : V) = y) ∧
      (∀ p ∈ ballBundle Y (normalProj σ R) ρ, (e (swapTotal p) : V) = σ (e p)) ∧
      ∀ p ∈ ballBundle Y (normalProj σ R) ρ,
        g (e p) = (‖p.1.2.2‖ ^ 2 - ‖p.1.2.1‖ ^ 2) / 4 := by
  obtain ⟨O, k, G, h1, h2, h3, h4⟩ := M.exists_inverse_change
  obtain ⟨O', H, h5, h6, h7, h8⟩ := M.exists_isSubsetDiffeo_tube
  have hz : ∀ y : Y, M.change (zeroTotal y) = zeroTotal y := fun y =>
    Subtype.ext (M.tubeChange_zero y.2)
  have hkz : ∀ y : Y, k (zeroTotal y) = zeroTotal y := fun y => by
    conv_lhs => rw [← hz]
    exact h3 _ (h1 y)
  let Q : Set M.total := M.change '' O ∩ k ⁻¹' O'
  have hQ : IsOpen Q := h4.continuousOn.isOpen_inter_preimage h4.isOpen h6.isOpen
  have h9 : IsSubsetDiffeo (fun q => M.tube (k q)) Q (G ∘ H) :=
    h6.comp (h4.mono inter_subset_left hQ) fun q hq => hq.2
  have h10 : IsOpen (halfTotal ⁻¹' Q : Set M.total) := by
    have := isSubsetDiffeo_halfTotal.continuousOn.isOpen_inter_preimage isOpen_univ hQ
    rwa [univ_inter] at this
  obtain ⟨ρ, hρ, h11⟩ := exists_ballBundle_subset M.isCompact M.continuousOn_normalProj h10
    fun y => by
      rw [mem_preimage, halfTotal_zeroTotal]
      exact ⟨⟨zeroTotal y, h1 y, hz y⟩, by rw [mem_preimage, hkz]; exact (h5 y).1⟩
  refine ⟨ρ, hρ, fun p => M.tube (k (halfTotal p)), _, h9.comp (isSubsetDiffeo_halfTotal.mono
    (subset_univ _) (isOpen_ballBundle ρ)) h11, fun y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change (M.tube (k (halfTotal (zeroTotal y))) : V) = y
    rw [halfTotal_zeroTotal, hkz, (h5 y).2]
  · obtain ⟨⟨s, hs, hsp⟩, hp'⟩ := h11 hp
    have h12 : k (halfTotal (swapTotal p)) = negTotal (k (halfTotal p)) := by
      rw [← negTotal_halfTotal, ← hsp, ← M.change_negTotal, h3 _ (h2 s hs), h3 s hs]
    change (M.tube (k (halfTotal (swapTotal p))) : V) = _
    rw [h12]
    exact h7 _ hp'
  · obtain ⟨⟨s, hs, hsp⟩, hp'⟩ := h11 hp
    rw [mem_preimage, ← hsp, h3 s hs] at hp'
    change g (M.tube (k (halfTotal p))) = _
    rw [← hsp, h3 s hs, h8 s hp', hsp]
    have h13 : s.1.2.2 = (halfTotal p).1.2.2 := by
      rw [← hsp]
      rfl
    rw [h13]
    change ⟪(1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2), (1 / 2 : ℝ) • (p.1.2.2 - p.1.2.1)⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm p.1.2.1 p.1.2.2]
    ring

end TubeModel

end TopComb.OddFunctionTubes
