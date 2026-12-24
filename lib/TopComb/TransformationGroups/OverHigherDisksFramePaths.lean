module

public import TopComb.TransformationGroups.OverHigherDisksFrameMaps
public import TopComb.TransformationGroups.OverHigherDisksExhaust

/-!
# Self-equivalences of `S^{4n-1}` over `D³`: every class is trivial

For Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295. Every frame map `M : D³ → M₂(ℂ)` (`TopComb.IsFrameMap`) is homotopic through frame
maps to the positive square root `R` of `½ (1 + x·σ)`
(`TopComb.homotopicWith_densityRootMap`). The steps are:

* a phase `D³ → S¹` makes `M = R` on `S²` (`TopComb.exists_frameMap_eq_on_sphere`);
* a rotation in the eigenspace of `x·σ` for `-|x|` makes `det M = det R`
  (`TopComb.exists_frameMap_det_eq`);
* then `M = u R` for a map `u : (D³, S²) → (SU(2), 1)` (`TopComb.exists_eq_mul_densityRoot`), which
  is homotopic to `(-exp(iπ x·σ))^d`, `d ∈ ℤ`;
* `e^{iπds} exp(iπds x·σ) R(x)`, `0 ≤ s ≤ 1`, joins `R` to `(-exp(iπ x·σ))^d R`.

So the self-equivalences over `D³` of `S^{4n-1}` with the diagonal action of `U(n)`, `n ≥ 2`, form a
single homotopy class (`TopComb.subsingleton_selfEquivalenceClasses_diagonal`), and the last path
is an explicit homotopy from the identity to a self-equivalence whose class in `π₃(U(2)) ≅ ℤ` is
any given integer.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Module Topology unitInterval

namespace TopComb

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Frame maps** `M : D³ → M₂(ℂ)`: `M(x)ᴴ M(x) = ½ (1 + x·σ)` for all `x`, and `M(x)` is a
multiple of `½ (1 + x·σ)` for `|x| = 1`. -/
def IsFrameMap (M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∀ x : 𝔻³, IsFrameAt x.1 (M x)

theorem homotopicWith_isFrameMap {M M' : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)}
    (N : C(I × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ)) (hN : ∀ t (x : 𝔻³), IsFrameAt x.1 (N (t, x)))
    (h0 : ∀ x, N (0, x) = M x) (h1 : ∀ x, N (1, x) = M' x) :
    ContinuousMap.HomotopicWith M M' IsFrameMap :=
  ⟨⟨⟨N, h0, h1⟩, fun t x => hN t x⟩⟩

theorem isFrameMap_right {M M' : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)}
    (h : ContinuousMap.HomotopicWith M M' IsFrameMap) : IsFrameMap M' := by
  obtain ⟨N⟩ := h
  exact fun x => N.apply_one x ▸ N.prop' 1 x

/-- The frame map `R` of the identity. -/
def densityRootMap : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x => densityRoot x.1, continuous_densityRoot.comp continuous_subtype_val⟩

theorem densityRootMap_apply (x : 𝔻³) : densityRootMap x = densityRoot x.1 :=
  rfl

theorem isFrameMap_densityRootMap : IsFrameMap densityRootMap :=
  isFrameAt_densityRoot

theorem IsFrameAt.smul {x : EuclideanSpace ℝ (Fin 3)} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsFrameAt x M) {c : ℂ} (hc : ‖c‖ = 1) : IsFrameAt x (c • M) := by
  refine ⟨?_, fun hx => ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.1, Complex.star_def,
      Complex.conj_mul', hc]
    norm_num
  · obtain ⟨a, ha⟩ := h.2 hx
    exact ⟨c * a, by rw [ha, smul_smul]⟩

theorem norm_exp_ofReal_mul_I' (a : ℝ) : ‖Complex.exp (a * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

/-! ### The phase on the boundary -/

/-- **A frame map is homotopic to one equal to `R` on `S²`.** -/
theorem exists_frameMap_eq_on_sphere {M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)} (hM : IsFrameMap M) :
    ∃ M' : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ), ContinuousMap.HomotopicWith M M' IsFrameMap ∧
      ∀ x : 𝔻³, ‖x.1‖ = 1 → M' x = densityRoot x.1 := by
  let ι : C(sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1, 𝔻³) :=
    ⟨fun b => ⟨b.1, sphere_subset_closedBall b.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hι : ∀ b, ‖(ι b).1‖ = 1 := fun b => mem_sphere_zero_iff_norm.1 b.2
  have htr : ∀ b, M (ι b) = (M (ι b)).trace • density (ι b).1 := fun b => by
    obtain ⟨c, hc⟩ := (hM (ι b)).2 (hι b)
    rw [hc, trace_smul, trace_density, smul_eq_mul, mul_one]
  have hnorm : ∀ b, ‖(M (ι b)).trace‖ = 1 := fun b => by
    have h := (hM (ι b)).1
    rw [htr b, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      conjTranspose_density, density_mul_self (hι b), Complex.star_def, Complex.conj_mul'] at h
    have h2 := congrArg Matrix.trace h
    rw [trace_smul, trace_density, smul_eq_mul, mul_one] at h2
    have h3 : ‖(M (ι b)).trace‖ ^ 2 = 1 := by exact_mod_cast h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  let c : C(sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1, Circle) :=
    ⟨fun b => ⟨(M (ι b)).trace, mem_sphere_zero_iff_norm.2 (hnorm b)⟩,
      (M.continuous.comp ι.continuous).matrix_trace.subtype_mk _⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    simplyConnectedSpace_euclideanSphere le_rfl
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    locallyPathConnectedSpace_euclideanSphere 2
  let b₀ := TauCeti.sphereNorthPole 2
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (c b₀)
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c b₀ a₀ ha₀
  have hιe : IsClosedEmbedding ι :=
    ι.continuous.isClosedEmbedding fun b b' h => Subtype.ext (congrArg (fun x : 𝔻³ => x.1) h)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension hιe ℓ
  have hL' : ∀ b, Complex.exp (L (ι b) * Complex.I) = (M (ι b)).trace := fun b => by
    have h1 : L (ι b) = ℓ b := ContinuousMap.congr_fun hL b
    have h2 := congrArg (fun z : Circle => (z : ℂ)) (congrFun hℓ b)
    rw [h1, ← Circle.coe_exp]
    exact h2
  let N : C(I × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun p => Complex.exp ((-(p.1.1 * L p.2) : ℝ) * Complex.I) • M p.2, by fun_prop⟩
  have hN : ∀ t x, N (t, x) = Complex.exp ((-(t.1 * L x) : ℝ) * Complex.I) • M x := fun _ _ => rfl
  refine ⟨⟨fun x => N (1, x), by fun_prop⟩, homotopicWith_isFrameMap N (fun t x => ?_)
    (fun x => ?_) (fun x => rfl), fun x hx => ?_⟩
  · rw [hN]
    exact (hM x).smul (norm_exp_ofReal_mul_I' _)
  · rw [hN]
    simp
  · change N (1, x) = _
    let b : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩
    have hb : ι b = x := rfl
    rw [hN, ← hb, htr b, smul_smul, ← hL', ← Complex.exp_add, densityRoot_of_norm_eq_one (hι b)]
    have : (((-((1 : I).1 * L (ι b)) : ℝ) : ℂ) * Complex.I + L (ι b) * Complex.I) = 0 := by
      rw [Icc.coe_one]
      push_cast
      ring
    rw [this, Complex.exp_zero, one_smul]

/-! ### The determinant -/

/-- A matrix `a + b x·σ` commutes with `½ (1 + x·σ)`. -/
theorem commute_density (a b : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    Commute (a • 1 + b • pauli x) (density x) := by
  have h : density x = (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • pauli x := smul_add _ _ _
  rw [h, commute_iff_eq, add_pauli_mul, add_pauli_mul]
  congr 2 <;> ring

/-- `(max(|x|, ½))⁻¹`. -/
def radialCap (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (max ‖x‖ (1 / 2))⁻¹

theorem continuous_radialCap : Continuous radialCap :=
  (continuous_norm.max continuous_const).inv₀ fun x => by positivity

/-- **The rotation `e^{-ia/2} exp(i(a/2) y·σ)`, `y = x / max(|x|, ½)`**: for `|x| ≥ ½` it is `1` on
the eigenspace of `x·σ` for `|x|` and `e^{-ia}` on the eigenspace for `-|x|`. -/
def phaseRotation (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp ((-(a / 2) : ℝ) * Complex.I) • expPauli (a / 2) (radialCap x • x)

theorem continuous_phaseRotation :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => phaseRotation p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Complex.exp ((-(p.1 / 2) : ℝ) * Complex.I) := by fun_prop
  have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((p.1 / 2, radialCap p.2 • p.2) : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (continuous_fst.div_const 2).prodMk
      ((continuous_radialCap.comp continuous_snd).smul continuous_snd)
  have h3 := continuous_expPauli.comp h2
  exact h1.smul h3

theorem phaseRotation_zero (x : EuclideanSpace ℝ (Fin 3)) : phaseRotation 0 x = 1 := by
  rw [phaseRotation, zero_div, expPauli_zero]
  simp

theorem conjTranspose_expPauli_mul (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (expPauli θ x)ᴴ * expPauli θ x = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (expPauli_mem θ x)).1

theorem det_expPauli (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : (expPauli θ x).det = 1 :=
  (mem_specialUnitaryGroup_iff.1 (expPauli_mem θ x)).2

theorem conjTranspose_smul_expPauli_mul (a θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (Complex.exp (a * Complex.I) • expPauli θ x)ᴴ * (Complex.exp (a * Complex.I) • expPauli θ x) =
      1 := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_expPauli_mul,
    Complex.star_def, Complex.conj_mul', norm_exp_ofReal_mul_I']
  norm_num

theorem phaseRotation_commute (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Commute (phaseRotation a x) (density x) := by
  rw [phaseRotation, expPauli_eq, pauli_smul, smul_smul]
  exact (commute_density _ _ x).smul_left _

theorem det_phaseRotation (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (phaseRotation a x).det = Complex.exp ((-a : ℝ) * Complex.I) := by
  rw [phaseRotation, det_smul, det_expPauli, mul_one, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For `|x| ≥ ½` the rotation is `1 + (e^{-ia} - 1) ½ (1 - y·σ)`, `y = x / |x|`. -/
theorem phaseRotation_eq (a : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 / 2 ≤ ‖x‖) :
    phaseRotation a x =
      1 + (Complex.exp ((-a : ℝ) * Complex.I) - 1) • density (-(radialCap x • x)) := by
  have hr : radialCap x = ‖x‖⁻¹ := by rw [radialCap, max_eq_left hx]
  have hn : ‖radialCap x • x‖ = 1 := by
    rw [hr, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  have h1 : a / 2 * Real.sinc (a / 2) = Real.sin (a / 2) := by
    rw [mul_comm, sinc_mul_self]
  have hneg : pauli (-(radialCap x • x)) = (-1 : ℂ) • pauli (radialCap x • x) := by
    rw [← neg_one_smul ℝ (radialCap x • x), pauli_smul]
    norm_num
  rw [phaseRotation, expPauli_eq, hn, mul_one, h1, density, hneg]
  have h2 : Complex.exp ((-a : ℝ) * Complex.I) = Complex.exp ((-(a / 2) : ℝ) * Complex.I) *
      Complex.exp ((-(a / 2) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp ((-(a / 2) : ℝ) * Complex.I) =
      Real.cos (a / 2) - Real.sin (a / 2) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h4 : (Real.cos (a / 2) : ℂ) ^ 2 + (Real.sin (a / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (a / 2)
  rw [h2, h3]
  generalize (Real.cos (a / 2) : ℂ) = c at h4 ⊢
  generalize (Real.sin (a / 2) : ℂ) = s at h4 ⊢
  match_scalars
  · linear_combination (1 / 2 : ℂ) * h4 - (s ^ 2 / 2 : ℂ) * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * h4 - (s ^ 2 / 2 : ℂ) * Complex.I_sq

/-- `½ (1 + x·σ) ½ (1 - x·σ) = 0` for `|x| = 1`. -/
theorem density_mul_density_neg {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    density x * density (-(radialCap x • x)) = 0 := by
  have hr : radialCap x = 1 := by
    rw [radialCap, hx]
    norm_num
  have h1 : density x = (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • pauli x := smul_add _ _ _
  have h2 : density (-(radialCap x • x)) = (1 / 2 : ℂ) • 1 + (-1 / 2 : ℂ) • pauli x := by
    rw [hr, one_smul, density, ← neg_one_smul ℝ x, pauli_smul, smul_add, smul_smul]
    norm_num
  rw [h1, h2, add_pauli_mul, hx]
  norm_num

/-- The open ball in `D³`. -/
def openBall : Set 𝔻³ :=
  {x | ‖x.1‖ < 1}

theorem isOpen_openBall : IsOpen openBall :=
  isOpen_lt (by fun_prop) continuous_const

theorem norm_eq_one_of_notMem_openBall {x : 𝔻³} (hx : x ∉ openBall) : ‖x.1‖ = 1 :=
  le_antisymm (mem_closedBall_zero_iff.1 x.2) (not_lt.1 hx)

/-- **The phase of the determinant of a frame map**: `det M = det R e^{iϑ}` on the open ball, for a
function `ϑ` that is continuous there. -/
theorem exists_phase {M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)} (hM : IsFrameMap M) :
    ∃ ϑ : 𝔻³ → ℝ, ContinuousOn ϑ openBall ∧ ∀ x ∈ openBall,
      (M x).det = (densityRoot x.1).det * Complex.exp (ϑ x * Complex.I) := by
  let B : Set 𝔻³ := openBall
  have hw : ∀ x : B, 0 < √(1 - ‖x.1.1‖ ^ 2) / 2 := fun x => by
    have h1 : ‖x.1.1‖ < 1 := x.2
    have : 0 < 1 - ‖x.1.1‖ ^ 2 := by nlinarith [norm_nonneg x.1.1]
    positivity
  have hdet : ∀ x : B, ‖(M x.1).det‖ = √(1 - ‖x.1.1‖ ^ 2) / 2 := fun x => by
    have h1 := congrArg Matrix.det (hM x.1).1
    rw [← densityRoot_mul_self (mem_closedBall_zero_iff.1 x.1.2), det_mul, det_mul,
      det_conjTranspose, det_densityRoot (mem_closedBall_zero_iff.1 x.1.2), Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h1
    have h2 := Complex.ofReal_injective h1
    rw [← pow_two] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (hw x).le).1 h2
  let c : C(B, Circle) :=
    ⟨fun x => ⟨((√(1 - ‖x.1.1‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹ * (M x.1).det, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, norm_inv, hdet, Complex.norm_real, Real.norm_of_nonneg (hw x).le,
        inv_mul_cancel₀ (hw x).ne'])⟩, by
      refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
      · refine Continuous.inv₀ (Complex.continuous_ofReal.comp (by fun_prop)) fun x => ?_
        exact Complex.ofReal_ne_zero.2 (hw x).ne'
      · exact (M.continuous.comp continuous_subtype_val).matrix_det⟩
  let h𝔹 : B ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨x.1.1, mem_ball_zero_iff.2 x.2⟩
      invFun := fun x => ⟨⟨x.1, ball_subset_closedBall x.2⟩, mem_ball_zero_iff.1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace B := h𝔹.contractibleSpace
  have : LocallyPathConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace B := h𝔹.symm.locallyPathConnectedSpace
  let x₀ : B := h𝔹.symm ⟨0, mem_ball_self one_pos⟩
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (c x₀)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c x₀ a₀ ha₀
  have hθ' : ∀ x : B, (M x.1).det =
      ((√(1 - ‖x.1.1‖ ^ 2) / 2 : ℝ) : ℂ) * Complex.exp (θ x * Complex.I) := fun x => by
    have h2 : Complex.exp (θ x * Complex.I) =
        ((√(1 - ‖x.1.1‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹ * (M x.1).det := by
      rw [← Circle.coe_exp]
      exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hθ x)
    rw [h2, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hw x).ne')]
  classical
  let ϑ : 𝔻³ → ℝ := fun x => if h : x ∈ B then θ ⟨x, h⟩ else 0
  have hϑ : ∀ x : B, ϑ x.1 = θ x := fun x => dite_eq_left x.2
  have hϑc : ContinuousOn ϑ B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact θ.continuous.congr fun x => (hϑ x).symm
  refine ⟨ϑ, hϑc, fun x hx => ?_⟩
  rw [det_densityRoot (mem_closedBall_zero_iff.1 x.2), hϑ ⟨x, hx⟩]
  exact hθ' ⟨x, hx⟩

/-- **The rotated frame maps**: for `M` equal to `R` on `S²` and `ϑ` continuous on the open ball,
the matrices `M(x) e^{-isϑ/2} exp(i(sϑ/2) y·σ)` for `|x| < 1` and `M(x)` for `|x| = 1` depend
continuously on `(s, x)`. -/
theorem exists_rotatedFrame (M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ))
    (hS : ∀ x : 𝔻³, ‖x.1‖ = 1 → M x = densityRoot x.1) {ϑ : 𝔻³ → ℝ}
    (hϑc : ContinuousOn ϑ openBall) :
    ∃ N : C(I × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, ∀ x ∈ openBall, N (t, x) = M x * phaseRotation (t.1 * ϑ x) x.1) ∧
        ∀ t, ∀ x ∉ openBall, N (t, x) = M x := by
  classical
  let B : Set 𝔻³ := openBall
  let F : I × 𝔻³ → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
    if p.2 ∈ B then M p.2 * phaseRotation (p.1.1 * ϑ p.2) p.2.1 else M p.2
  have hF1 : ∀ p : I × 𝔻³, p.2 ∈ B → F p = M p.2 * phaseRotation (p.1.1 * ϑ p.2) p.2.1 :=
    fun p hp => ite_eq_left hp
  have hF2 : ∀ p : I × 𝔻³, p.2 ∉ B → F p = M p.2 := fun p hp => ite_eq_right hp
  have hB : ∀ x : 𝔻³, x ∉ B → ‖x.1‖ = 1 := fun x hx => norm_eq_one_of_notMem_openBall hx
  let Z : 𝔻³ → Matrix (Fin 2) (Fin 2) ℂ := fun x => M x * density (-(radialCap x.1 • x.1))
  have hZc : Continuous Z := M.continuous.matrix_mul (continuous_density.comp
    (((continuous_radialCap.comp continuous_subtype_val).smul continuous_subtype_val).neg))
  have hZ0 : ∀ x : 𝔻³, x ∉ B → Z x = 0 := fun x hx => by
    change M x * _ = 0
    rw [hS x (hB x hx), densityRoot_of_norm_eq_one (hB x hx), density_mul_density_neg (hB x hx)]
  have hF3 : ∀ p : I × 𝔻³, 1 / 2 ≤ ‖p.2.1‖ → F p =
      M p.2 + (Complex.exp ((-(p.1.1 * ϑ p.2) : ℝ) * Complex.I) - 1) • Z p.2 := fun p hp => by
    by_cases h : p.2 ∈ B
    · rw [hF1 p h, phaseRotation_eq _ hp, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    · rw [hF2 p h, hZ0 _ h, smul_zero, add_zero]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.2 ∈ B
    · have hU : IsOpen (Prod.snd ⁻¹' B : Set (I × 𝔻³)) := isOpen_openBall.preimage continuous_snd
      refine ContinuousOn.continuousAt (s := Prod.snd ⁻¹' B) ?_ (hU.mem_nhds hp)
      have h1 : ContinuousOn (fun p : I × 𝔻³ => (p.1.1 * ϑ p.2, p.2.1)) (Prod.snd ⁻¹' B) :=
        ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
          (hϑc.comp continuous_snd.continuousOn fun _ h => h)).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousOn
      have h2 := continuous_phaseRotation.comp_continuousOn h1
      have h3 : ContinuousOn (fun p : I × 𝔻³ => M p.2 *
          phaseRotation (p.1.1 * ϑ p.2) p.2.1) (Prod.snd ⁻¹' B) := by
        rw [continuousOn_iff_continuous_domRestrict] at h2 ⊢
        exact (M.continuous.comp (continuous_snd.comp continuous_subtype_val)).matrix_mul h2
      exact h3.congr fun q hq => hF1 q hq
    · have hev : F =ᶠ[𝓝 p] fun p =>
          M p.2 + (Complex.exp ((-(p.1.1 * ϑ p.2) : ℝ) * Complex.I) - 1) • Z p.2 := by
        have h1 : IsOpen {q : I × 𝔻³ | 1 / 2 < ‖q.2.1‖} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [h1.mem_nhds (show 1 / 2 < ‖p.2.1‖ by rw [hB _ hp]; norm_num)] with q hq
        exact hF3 q hq.le
      refine ContinuousAt.congr ?_ hev.symm
      refine (M.continuous.comp continuous_snd).continuousAt.add ?_
      change Filter.Tendsto _ _ (𝓝 (_ • Z p.2))
      rw [hZ0 _ hp, smul_zero]
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have h1 : Filter.Tendsto (fun q : I × 𝔻³ => 2 * ‖Z q.2 i j‖) (𝓝 p) (𝓝 0) := by
        have h2 : Continuous fun q : I × 𝔻³ => 2 * ‖Z q.2 i j‖ :=
          continuous_const.mul ((hZc.comp continuous_snd).matrix_elem i j).norm
        have h3 := h2.tendsto p
        rwa [hZ0 _ hp, Matrix.zero_apply, norm_zero, mul_zero] at h3
      refine squeeze_zero_norm (fun q => ?_) h1
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_exp_ofReal_mul_I', norm_one]
      norm_num
  exact ⟨⟨F, hFc⟩, fun t x hx => hF1 (t, x) hx, fun t x hx => hF2 (t, x) hx⟩

/-- **A frame map equal to `R` on `S²` is homotopic, through frame maps equal to `R` on `S²`, to one
with determinant `det R`.** -/
theorem exists_frameMap_det_eq {M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)} (hM : IsFrameMap M)
    (hS : ∀ x : 𝔻³, ‖x.1‖ = 1 → M x = densityRoot x.1) :
    ∃ M' : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ), ContinuousMap.HomotopicWith M M' IsFrameMap ∧
      (∀ x : 𝔻³, ‖x.1‖ = 1 → M' x = densityRoot x.1) ∧
        ∀ x, (M' x).det = (densityRoot x.1).det := by
  obtain ⟨ϑ, hϑc, hϑ⟩ := exists_phase hM
  obtain ⟨N, hN1, hN2⟩ := exists_rotatedFrame M hS hϑc
  refine ⟨⟨fun x => N (1, x), by fun_prop⟩, homotopicWith_isFrameMap N (fun t x => ?_)
    (fun x => ?_) (fun x => rfl), fun x hx => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ openBall
    · have hx1 : ‖x.1‖ < 1 := hx
      rw [hN1 _ _ hx]
      refine ⟨?_, fun h => absurd h hx1.ne⟩
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (phaseRotation _ _),
        (hM x).1, ← (phaseRotation_commute _ _).eq, ← Matrix.mul_assoc, phaseRotation,
        conjTranspose_smul_expPauli_mul, Matrix.one_mul]
    · rw [hN2 _ _ hx]
      exact hM x
  · by_cases hx : x ∈ openBall
    · rw [hN1 _ _ hx, Icc.coe_zero, zero_mul, phaseRotation_zero, Matrix.mul_one]
    · exact hN2 _ _ hx
  · change N (1, x) = _
    rw [hN2 _ _ fun h : ‖x.1‖ < 1 => h.ne hx]
    exact hS x hx
  · change (N (1, x)).det = _
    by_cases hx : x ∈ openBall
    · rw [hN1 _ _ hx, det_mul, det_phaseRotation, hϑ x hx, Icc.coe_one, one_mul,
        mul_assoc, ← Complex.exp_add]
      have : (ϑ x : ℂ) * Complex.I + ((-(ϑ x) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [this, Complex.exp_zero, mul_one]
    · rw [hN2 _ _ hx, hS x (norm_eq_one_of_notMem_openBall hx)]

/-! ### The unitary factor -/

/-- The part `½ (M + (adj M)ᴴ)` of a `2 × 2` matrix of the form `(a, -b̄; b, ā)`. -/
def quaternionPart (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (M + M.adjugateᴴ)

theorem continuous_quaternionPart : Continuous quaternionPart :=
  (continuous_id.add continuous_id.matrix_adjugate.matrix_conjTranspose).const_smul (1 / 2 : ℂ)

theorem quaternionPart_mul {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : uᴴ * u = 1) (hd : u.det = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : quaternionPart (u * M) = u * quaternionPart M := by
  have h : u.adjugateᴴ = u := by
    have h1 : u.adjugate = uᴴ := by
      calc u.adjugate = uᴴ * u * u.adjugate := by rw [hu, Matrix.one_mul]
        _ = uᴴ := by rw [Matrix.mul_assoc, mul_adjugate, hd, one_smul, Matrix.mul_one]
    rw [h1, conjTranspose_conjTranspose]
  rw [quaternionPart, quaternionPart, adjugate_mul_distrib, conjTranspose_mul, h,
    Matrix.mul_smul, Matrix.mul_add]

theorem quaternionPart_densityRoot (x : EuclideanSpace ℝ (Fin 3)) :
    quaternionPart (densityRoot x) = ((rootTrace x / 2 : ℝ) : ℂ) • 1 := by
  have h : densityRoot x + (densityRoot x).adjugate = (densityRoot x).trace • 1 := by
    rw [adjugate_fin_two, trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  have h2 : (densityRoot x).trace = (rootTrace x : ℂ) := by
    rw [densityRoot, trace_add, trace_smul, trace_smul, trace_one]
    simp [pauli, trace_fin_two]
  rw [quaternionPart, adjugate_conjTranspose, conjTranspose_densityRoot, h, h2, smul_smul]
  congr 1
  push_cast
  ring

/-- **A frame map `M` with `M = R` on `S²` and `det M = det R` is `u R` for a map
`u : (D³, S²) → (SU(2), 1)`.** -/
theorem exists_eq_mul_densityRoot {M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)} (hM : IsFrameMap M)
    (hS : ∀ x : 𝔻³, ‖x.1‖ = 1 → M x = densityRoot x.1)
    (hd : ∀ x, (M x).det = (densityRoot x.1).det) :
    ∃ u : C(𝔻³, specialUnitaryGroup (Fin 2) ℂ), (∀ x : 𝔻³, ‖x.1‖ = 1 → u x = 1) ∧
      ∀ x, M x = (u x).1 * densityRoot x.1 := by
  let v : 𝔻³ → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    ((rootTrace x.1 / 2 : ℝ) : ℂ)⁻¹ • quaternionPart (M x)
  have ht : ∀ x : 𝔻³, ((rootTrace x.1 / 2 : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (by linarith [rootTrace_pos x.1])
  have hvc : Continuous v := by
    refine Continuous.smul (Continuous.inv₀ (Complex.continuous_ofReal.comp
      ((continuous_rootTrace.comp continuous_subtype_val).div_const 2)) ht) ?_
    exact continuous_quaternionPart.comp M.continuous
  have hv : ∀ x (w : Matrix (Fin 2) (Fin 2) ℂ), wᴴ * w = 1 → w.det = 1 →
      M x = w * densityRoot x.1 → v x = w := fun x w h1 h2 h3 => by
    change _ • quaternionPart (M x) = w
    rw [h3, quaternionPart_mul h1 h2, quaternionPart_densityRoot, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ (ht x), one_smul]
  have hex : ∀ x : 𝔻³, ∃ w : Matrix (Fin 2) (Fin 2) ℂ, wᴴ * w = 1 ∧ w.det = 1 ∧
      M x = w * densityRoot x.1 := fun x => by
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
    · have hu := isUnit_det_densityRoot hx
      refine ⟨M x * (densityRoot x.1)⁻¹, ?_, ?_, ?_⟩
      · rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_densityRoot,
          Matrix.mul_assoc, ← Matrix.mul_assoc _ (M x), (hM x).1, ← densityRoot_mul_self hx.le,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hu]
      · rw [det_mul, hd, ← det_mul, Matrix.mul_nonsing_inv _ hu, det_one]
      · rw [Matrix.nonsing_inv_mul_cancel_right _ _ hu]
    · exact ⟨1, by simp, det_one, by rw [hS x hx, Matrix.one_mul]⟩
  have hmem : ∀ x, v x ∈ specialUnitaryGroup (Fin 2) ℂ := fun x => by
    obtain ⟨w, h1, h2, h3⟩ := hex x
    rw [hv x w h1 h2 h3]
    exact mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 h1, h2⟩
  refine ⟨⟨fun x => ⟨v x, hmem x⟩, hvc.subtype_mk _⟩, fun x hx => Subtype.ext ?_, fun x => ?_⟩
  · exact hv x 1 (by simp) det_one (by rw [hS x hx, Matrix.one_mul])
  · obtain ⟨w, h1, h2, h3⟩ := hex x
    change M x = v x * _
    rw [hv x w h1 h2 h3, ← h3]

/-! ### All frame maps are homotopic -/

/-- **The frame maps `e^{iπa} exp(iπa x·σ) R(x)`, `a ∈ ℝ`.** -/
theorem isFrameAt_expPauli_mul (a : ℝ) (x : 𝔻³) :
    IsFrameAt x.1 (Complex.exp ((Real.pi * a : ℝ) * Complex.I) •
      expPauli (Real.pi * a) x.1 * densityRoot x.1) := by
  refine ⟨?_, fun hx => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (densityRoot x.1),
      conjTranspose_smul_expPauli_mul, Matrix.one_mul,
      DiagonalSphere.conjTranspose_densityRoot_mul]
  · have h : pauli x.1 * density x.1 = density x.1 := by
      have h1 : density x.1 = (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • pauli x.1 := smul_add _ _ _
      have h2 : pauli x.1 = (0 : ℂ) • 1 + (1 : ℂ) • pauli x.1 := by
        rw [zero_smul, zero_add, one_smul]
      rw [h1]
      nth_rewrite 1 [h2]
      rw [add_pauli_mul, hx]
      norm_num
    rw [densityRoot_of_norm_eq_one hx, Matrix.smul_mul, expPauli_eq, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, h, ← add_smul, smul_smul]
    exact ⟨_, rfl⟩

/-- **The homotopy `e^{iπas} exp(iπas x·σ) R(x)`, `0 ≤ s ≤ 1`**, from `R` to
`e^{iπa} exp(iπa x·σ) R(x)`. -/
def expFrameHomotopy (a : ℝ) : C(I × 𝔻³, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun p => Complex.exp ((Real.pi * (a * p.1.1) : ℝ) * Complex.I) •
      expPauli (Real.pi * (a * p.1.1)) p.2.1 * densityRoot p.2.1, by
    have h1 : Continuous fun p : I × 𝔻³ =>
        Complex.exp ((Real.pi * (a * p.1.1) : ℝ) * Complex.I) := by fun_prop
    have h2 : Continuous fun p : I × 𝔻³ =>
        ((Real.pi * (a * p.1.1), p.2.1) : ℝ × EuclideanSpace ℝ (Fin 3)) := by fun_prop
    have h3 := continuous_expPauli.comp h2
    exact (h1.smul h3).matrix_mul
      (continuous_densityRoot.comp (continuous_subtype_val.comp continuous_snd))⟩

theorem expFrameHomotopy_apply (a : ℝ) (t : I) (x : 𝔻³) :
    expFrameHomotopy a (t, x) = Complex.exp ((Real.pi * (a * t.1) : ℝ) * Complex.I) •
      expPauli (Real.pi * (a * t.1)) x.1 * densityRoot x.1 :=
  rfl

theorem expFrameHomotopy_zero (a : ℝ) (x : 𝔻³) :
    expFrameHomotopy a (0, x) = densityRoot x.1 := by
  rw [expFrameHomotopy_apply, Icc.coe_zero, mul_zero, mul_zero, expPauli_zero]
  simp

/-- At `s = 1` and for an integer `d` the homotopy ends at `(-exp(iπ x·σ))^d R(x)`. -/
theorem expFrameHomotopy_one (d : ℤ) (x : 𝔻³) :
    expFrameHomotopy d (1, x) =
      (sphereSU (ballPinch x) ^ d : specialUnitaryGroup (Fin 2) ℂ).1 * densityRoot x.1 := by
  rw [expFrameHomotopy_apply, Icc.coe_one, mul_one, coe_sphereSU_ballPinch_zpow]

/-- **Every frame map is homotopic to `R` through frame maps.** -/
theorem homotopicWith_densityRootMap {M : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ)} (hM : IsFrameMap M) :
    ContinuousMap.HomotopicWith M densityRootMap IsFrameMap := by
  obtain ⟨M₁, h1, h1'⟩ := exists_frameMap_eq_on_sphere hM
  have hM₁ : IsFrameMap M₁ := isFrameMap_right h1
  obtain ⟨M₂, h2, h2', h2d⟩ := exists_frameMap_det_eq hM₁ h1'
  have hM₂ : IsFrameMap M₂ := isFrameMap_right h2
  obtain ⟨u, hu, hu'⟩ := exists_eq_mul_densityRoot hM₂ h2' h2d
  obtain ⟨d, H, H0, H1, HS⟩ := exists_homotopy_ballSU_zpow u hu
  let M₃ : C(𝔻³, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun x => expFrameHomotopy d (1, x), by fun_prop⟩
  have h3 : ContinuousMap.HomotopicWith M₂ M₃ IsFrameMap := by
    refine homotopicWith_isFrameMap ⟨fun p => (H p).1 * densityRoot p.2.1,
      (continuous_subtype_val.comp H.continuous).matrix_mul
        (continuous_densityRoot.comp (continuous_subtype_val.comp continuous_snd))⟩
      (fun t x => ⟨?_, fun hx => ⟨1, ?_⟩⟩) (fun x => ?_) (fun x => ?_)
    · change ((H (t, x)).1 * _)ᴴ * ((H (t, x)).1 * _) = _
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (densityRoot x.1),
        ← star_eq_conjTranspose (H (t, x)).1,
        mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (H (t, x)).2).1, Matrix.one_mul,
        DiagonalSphere.conjTranspose_densityRoot_mul]
    · change (H (t, x)).1 * _ = _
      rw [HS t x hx, one_smul, ← densityRoot_of_norm_eq_one hx]
      exact Matrix.one_mul _
    · change (H (0, x)).1 * _ = _
      rw [H0, hu']
    · change (H (1, x)).1 * _ = expFrameHomotopy d (1, x)
      rw [H1, expFrameHomotopy_one]
  have h4 : ContinuousMap.HomotopicWith densityRootMap M₃ IsFrameMap :=
    homotopicWith_isFrameMap (expFrameHomotopy d) (fun t x => isFrameAt_expPauli_mul _ x)
      (fun x => expFrameHomotopy_zero _ x) fun x => rfl
  exact ((h1.trans h2).trans h3).trans h4.symm

/-! ### Self-equivalences -/

section Classes

variable {n : ℕ} (hn : 2 ≤ n)

/-- **Every self-equivalence over `D³` of `S^{4n-1}`, `n ≥ 2`, with the diagonal action of `U(n)` is
homotopic to the identity through self-equivalences over `D³`.** -/
theorem homotopicWith_id_diagonal {f : C(DiagonalSphere n, DiagonalSphere n)}
    (hf : (diagonalSpaceOver hn).IsSelfEquivalence f) :
    ContinuousMap.HomotopicWith f (ContinuousMap.id _)
      (diagonalSpaceOver hn).IsSelfEquivalence := by
  obtain ⟨M, hM, hfM⟩ := exists_frameMap hn hf
  obtain ⟨N⟩ := homotopicWith_densityRootMap hM
  refine homotopicWith_of_frameMap hn hf
    ((isSelfEquivalence_diagonal_iff hn _).2 ⟨fun _ _ => rfl, fun _ => rfl⟩)
    N.toHomotopy.toContinuousMap (fun t x => N.prop' t x) (fun x => ?_) fun x => ?_
  · rw [hfM x]
    exact congrArg _ (N.apply_zero x).symm
  · exact congrArg (DiagonalSphere.twoFrame n * ·) (N.apply_one x).symm

/-- **The self-equivalences over `D³` of `S^{4n-1}`, `n ≥ 2`, with the diagonal action of `U(n)`
form one class.** -/
instance subsingleton_selfEquivalenceClasses_diagonal :
    Subsingleton (diagonalSpaceOver hn).SelfEquivalenceClasses := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h f =>
  induction b using Quotient.inductionOn with
  | h f' =>
  exact Quotient.sound
    ((homotopicWith_id_diagonal hn f.2).trans (homotopicWith_id_diagonal hn f'.2).symm)

end Classes

end TopComb
