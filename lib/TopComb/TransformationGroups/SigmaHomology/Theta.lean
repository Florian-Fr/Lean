module

public import TopComb.TransformationGroups.SigmaHomology.TorusMap
public import TopComb.TransformationGroups.SigmaSpaceSpheres
public import TopComb.TransformationGroups.SigmaSpaceSymmetry
public import TopComb.TransformationGroups.KnotSpaceGram

/-!
# The equivariant maps `S^{n-1} → O(n)` and the curves `Σ_k^1`

Section I.7 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 50 and 55.

* `TopComb.equivariant_theta_iff`: a map `θ : S^{n-1} → O(n)`, equivariant for the conjugation
  action on `O(n)`, is constant `1`, constant `-1`, the reflection `θ_x` in the line `ℝx`, or
  `-θ_x`, the reflection in the hyperplane orthogonal to `x`. Continuity is not needed.
* `TopComb.sigmaThetaOrthogonal`: the continuous map `x ↦ θ_x ∈ O(n)`.
* `TopComb.sigmaTheta_cases_distinct`: the four maps are distinct for `n ≥ 2`.
* `TopComb.SigmaSpace.nonempty_homeomorph_circle`,
  `TopComb.SigmaSpace.nonempty_homeomorph_two_circles`: `Σ_k^1` is a circle for odd `k` and
  `S⁰ × S¹`, two circles, for even `k`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The four equivariant maps -/

/-- For a unit vector `u` the reflection `v ↦ v - 2 (u · v) u` belongs to `O(n)`. -/
theorem exists_smul_eq_neg_sigmaTheta {u : E n} (hu : ‖u‖ = 1) :
    ∃ A : orthogonalGroup (Fin n) ℝ, ∀ v : E n, A • v = v - (2 * ⟪u, v⟫) • u := by
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq (n := n)
    ((ℝ ∙ u).reflection.trans (LinearIsometryEquiv.neg ℝ))
  refine ⟨A, fun v => (hA v).trans ?_⟩
  change -((ℝ ∙ u).reflection v) = _
  rw [reflection_eq_sigmaTheta hu, sigmaTheta, neg_sub]

/-- An orthogonal matrix commuting with the isotropy group of `x` is `±1` on `ℝx` and `±1` on the
orthogonal complement of `x`. -/
theorem eigen_of_commute_stabilizer {x : E n} (hx : ‖x‖ = 1) (B : orthogonalGroup (Fin n) ℝ)
    (hB : ∀ A : orthogonalGroup (Fin n) ℝ, A • x = x → ∀ v : E n, B • A • v = A • B • v) :
    (B • x = x ∨ B • x = -x) ∧
      ((∀ u : E n, ⟪x, u⟫ = 0 → B • u = u) ∨ ∀ u : E n, ⟪x, u⟫ = 0 → B • u = -u) := by
  have key {u : E n} (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫ = 0) :
      ∃ A : orthogonalGroup (Fin n) ℝ, A • x = x ∧ ∀ v : E n, A • v = v - (2 * ⟪u, v⟫) • u := by
    obtain ⟨A, hA⟩ := exists_smul_eq_neg_sigmaTheta hu
    refine ⟨A, ?_, hA⟩
    rw [hA, real_inner_comm, hxu, mul_zero, zero_smul, sub_zero]
  have sign {u : E n} {c : ℝ} (hu : ‖u‖ = 1) (h : B • u = c • u) : B • u = u ∨ B • u = -u := by
    have h₁ := congrArg norm h
    rw [norm_orthogonalGroup_smul, norm_smul, hu, mul_one, Real.norm_eq_abs] at h₁
    rcases (abs_eq zero_le_one).1 h₁.symm with rfl | rfl
    · exact .inl (h.trans (one_smul ℝ u))
    · exact .inr (h.trans (neg_one_smul ℝ u))
  have hB' (u : E n) (hxu : ⟪x, u⟫ = 0) : B • u = u ∨ B • u = -u := by
    rcases eq_or_ne u 0 with rfl | h₀
    · exact .inl (smul_zero B)
    have hu : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm h₀
    obtain ⟨A, hAx, hA⟩ := key hu (by rw [real_inner_smul_right, hxu, mul_zero])
    set v := ‖u‖⁻¹ • u with hv
    have h := hB A hAx v
    rw [hA, hA, real_inner_self_eq_norm_sq, hu] at h
    have h₁ : B • v = ⟪v, B • v⟫ • v := by
      have h₂ : v - (2 * (1 : ℝ) ^ 2) • v = -v := by module
      rw [h₂, smul_neg] at h
      generalize B • v = b at h ⊢
      have h₃ : (2 : ℝ) • b = (2 : ℝ) • (⟪v, b⟫ • v) := by
        rw [neg_eq_iff_eq_neg, neg_sub] at h
        rw [two_smul, smul_smul]
        nth_rewrite 1 [h]
        module
      exact smul_right_injective _ (two_ne_zero (α := ℝ)) h₃
    have hu' : u = ‖u‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h₀),
      one_smul]
    rw [hu', smul_comm B]
    rcases sign hu h₁ with h₂ | h₂
    · exact .inl (by rw [h₂])
    · exact .inr (by rw [h₂, smul_neg])
  refine ⟨?_, ?_⟩
  · refine sign (c := ⟪x, B • x⟫) hx ?_
    by_contra hne
    have hw : B • x - ⟪x, B • x⟫ • x ≠ 0 := sub_ne_zero.2 hne
    set w := B • x - ⟪x, B • x⟫ • x with hwdef
    have hxw : ⟪x, w⟫ = 0 := by
      rw [hwdef, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
      ring
    obtain ⟨A, hAx, hA⟩ := key (norm_smul_inv_norm hw : ‖‖w‖⁻¹ • w‖ = 1)
      (by rw [real_inner_smul_right, hxw, mul_zero])
    have h := hB A hAx x
    rw [hAx, hA, real_inner_smul_left] at h
    have hz : (2 * (‖w‖⁻¹ * ⟪w, B • x⟫)) • ‖w‖⁻¹ • w = 0 := by
      rw [eq_sub_iff_add_eq] at h
      exact (add_eq_left.1 h)
    have hwB : ⟪w, B • x⟫ = ‖w‖ ^ 2 := by
      have : B • x = w + ⟪x, B • x⟫ • x := (sub_add_cancel _ _).symm
      rw [this, inner_add_right, real_inner_smul_right, real_inner_comm x w, hxw,
        real_inner_self_eq_norm_sq, mul_zero, add_zero]
    have hw' := norm_ne_zero_iff.2 hw
    rw [hwB, smul_smul, smul_eq_zero] at hz
    rcases hz with hz | hz
    · field_simp at hz
      norm_num at hz
    · exact hw hz
  · by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hcon
    have h₁ := (hB' u hu).resolve_left hu'
    have h₂ := (hB' v hv).resolve_right hv'
    rcases hB' (u + v) (by rw [inner_add_right, hu, hv, add_zero]) with h | h
    · rw [smul_add, h₁, h₂] at h
      exact hu' (h₁.trans (add_right_cancel h))
    · rw [smul_add, h₁, h₂, neg_add] at h
      exact hv' (h₂.trans (add_left_cancel h))

/-- `O(n)` acts transitively on the unit sphere of `ℝⁿ`. -/
theorem exists_smul_eq_of_norm_eq_one {x y : E n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ g : orthogonalGroup (Fin n) ℝ, g • x = y := by
  rcases n with _ | m
  · rw [Subsingleton.elim x 0, norm_zero] at hx
    exact absurd hx zero_ne_one
  · exact exists_orthogonalGroup_smul_eq_of_norm hx hy

theorem smul_eq_add_smul (B : orthogonalGroup (Fin n) ℝ) (x v : E n) :
    B • v = ⟪x, v⟫ • B • x + B • (v - ⟪x, v⟫ • x) := by
  rw [← smul_comm B, ← smul_add, add_sub_cancel]

/-- An orthogonal matrix commuting with the isotropy group of `x` is one of the four matrices
`1`, `-1`, `-θ_x`, `θ_x`. -/
theorem cases_of_commute_stabilizer {x : E n} (hx : ‖x‖ = 1) (B : orthogonalGroup (Fin n) ℝ)
    (hB : ∀ A : orthogonalGroup (Fin n) ℝ, A • x = x → ∀ v : E n, B • A • v = A • B • v) :
    (∀ v : E n, B • v = v) ∨ (∀ v : E n, B • v = -v) ∨ (∀ v : E n, B • v = -sigmaTheta x v) ∨
      ∀ v : E n, B • v = sigmaTheta x v := by
  have perp (v : E n) : ⟪x, v - ⟪x, v⟫ • x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  obtain ⟨h₁, h₂⟩ := eigen_of_commute_stabilizer hx B hB
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine .inl fun v => ?_
    rw [smul_eq_add_smul B x v, h₁, h₂ _ (perp v)]
    module
  · refine .inr (.inr (.inr fun v => ?_))
    rw [smul_eq_add_smul B x v, h₁, h₂ _ (perp v), sigmaTheta]
    module
  · refine .inr (.inr (.inl fun v => ?_))
    rw [smul_eq_add_smul B x v, h₁, h₂ _ (perp v), sigmaTheta]
    module
  · refine .inr (.inl fun v => ?_)
    rw [smul_eq_add_smul B x v, h₁, h₂ _ (perp v)]
    module

/-- **The equivariant maps `θ : S^{n-1} → O(n)`** (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7, p. 50), where `O(n)` acts on itself by conjugation: `θ_{gx} = g θ_x g⁻¹` for
all `g` and `x` if and only if `θ` is one of the four maps `1`, `-1`, `x ↦` the reflection in the
hyperplane orthogonal to `x`, and `x ↦` the reflection in the line `ℝx`. -/
theorem equivariant_theta_iff (θ : UnitSph n → orthogonalGroup (Fin n) ℝ) :
    (∀ (g : orthogonalGroup (Fin n) ℝ) (x y : UnitSph n), (y : E n) = g • (x : E n) →
        θ y = g * θ x * g⁻¹) ↔
      (∀ (x : UnitSph n) (v : E n), θ x • v = v) ∨
      (∀ (x : UnitSph n) (v : E n), θ x • v = -v) ∨
      (∀ (x : UnitSph n) (v : E n), θ x • v = -sigmaTheta (x : E n) v) ∨
      ∀ (x : UnitSph n) (v : E n), θ x • v = sigmaTheta (x : E n) v := by
  constructor
  · intro hθ
    rcases isEmpty_or_nonempty (UnitSph n) with h | ⟨⟨x⟩⟩
    · exact .inl fun x => h.elim x
    have hx := x.norm_coe
    have move (y : UnitSph n) : ∃ g : orthogonalGroup (Fin n) ℝ,
        g • (x : E n) = y ∧ ∀ v : E n, θ y • v = g • θ x • g⁻¹ • v := by
      obtain ⟨g, hg⟩ := exists_smul_eq_of_norm_eq_one hx y.norm_coe
      refine ⟨g, hg, fun v => ?_⟩
      rw [hθ g x y hg.symm, mul_smul, mul_smul]
    have hc := cases_of_commute_stabilizer hx (θ x) fun A hA v => by
      have h := hθ A x x hA.symm
      rw [eq_mul_inv_iff_mul_eq] at h
      rw [← mul_smul, ← mul_smul, h]
    rcases hc with h | h | h | h
    · refine .inl fun y v => ?_
      obtain ⟨g, -, hy⟩ := move y
      rw [hy, h, smul_inv_smul]
    · refine .inr (.inl fun y v => ?_)
      obtain ⟨g, -, hy⟩ := move y
      rw [hy, h, smul_neg, smul_inv_smul]
    · refine .inr (.inr (.inl fun y v => ?_))
      obtain ⟨g, hg, hy⟩ := move y
      rw [hy, h, smul_neg, smul_sigmaTheta, smul_inv_smul, hg]
    · refine .inr (.inr (.inr fun y v => ?_))
      obtain ⟨g, hg, hy⟩ := move y
      rw [hy, h, smul_sigmaTheta, smul_inv_smul, hg]
  · intro h g x y hy
    refine inv_mul_eq_one.1 (orthogonalGroup_eq_one_of_smul fun v => ?_)
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
    rcases h with h | h | h | h
    · rw [h, h, smul_inv_smul]
    · rw [h, h, smul_neg, smul_inv_smul]
    · rw [h, h, smul_neg, smul_sigmaTheta, smul_inv_smul, hy]
    · rw [h, h, smul_sigmaTheta, smul_inv_smul, hy]

/-- **The matrix of the reflection `θ_x`** in the line `ℝx`. -/
def sigmaThetaOrthogonal (x : UnitSph n) : orthogonalGroup (Fin n) ℝ :=
  (exists_orthogonalGroup_smul_eq (n := n) (ℝ ∙ (x : E n)).reflection).choose

theorem sigmaThetaOrthogonal_smul (x : UnitSph n) (v : E n) :
    sigmaThetaOrthogonal x • v = sigmaTheta (x : E n) v :=
  ((exists_orthogonalGroup_smul_eq (n := n) (ℝ ∙ (x : E n)).reflection).choose_spec v).trans
    (reflection_eq_sigmaTheta x.norm_coe v)

/-- A map into `O(n)` is continuous if its values on every vector are. -/
theorem continuous_orthogonalGroup_of_forall_smul {Z : Type*} [TopologicalSpace Z]
    (A : Z → orthogonalGroup (Fin n) ℝ) (hA : ∀ v : E n, Continuous fun z => A z • v) :
    Continuous A := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  have hc := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
    (hA (EuclideanSpace.single j 1))
  refine hc.congr fun z => ?_
  change ((A z : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Pi.single j 1 : Fin n → ℝ)) i = _
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

/-- The map `x ↦ θ_x`, `S^{n-1} → O(n)`, is continuous. -/
theorem continuous_sigmaThetaOrthogonal :
    Continuous (sigmaThetaOrthogonal : UnitSph n → orthogonalGroup (Fin n) ℝ) :=
  continuous_orthogonalGroup_of_forall_smul _ fun v => by
    simp only [sigmaThetaOrthogonal_smul, sigmaTheta]
    fun_prop

/-- **The four maps are distinct for `n ≥ 2`**: at every point `x` of `S^{n-1}` the linear maps `1`,
`-1`, `-θ_x` and `θ_x` differ. -/
theorem sigmaTheta_cases_distinct (hn : 2 ≤ n) (x : UnitSph n) :
    (∃ v : E n, v ≠ -v) ∧ (∃ v : E n, v ≠ sigmaTheta (x : E n) v) ∧
      (∃ v : E n, v ≠ -sigmaTheta (x : E n) v) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hx := x.norm_coe
  have hx₀ : (x : E n) ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hneg {v : E n} (h : v ≠ 0) : v ≠ -v := fun h' => h (by
    have h₂ : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 2 [h']; exact add_neg_cancel v
    exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero)
  obtain ⟨u, hu, hxu⟩ : ∃ u : E n, u ≠ 0 ∧ ⟪(x : E n), u⟫ = 0 := by
    have h : 0 < Module.finrank ℝ (ℝ ∙ (x : E n))ᗮ := by
      have h₁ := (ℝ ∙ (x : E n)).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hx₀, finrank_euclideanSpace_fin] at h₁
      omega
    have : Nontrivial (ℝ ∙ (x : E n))ᗮ := Module.finrank_pos_iff.1 h
    obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ (x : E n))ᗮ)
    exact ⟨u, fun h => hu (Subtype.ext h), Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2⟩
  refine ⟨⟨x, hneg hx₀⟩, ⟨u, ?_⟩, ⟨x, ?_⟩⟩
  · rw [sigmaTheta, hxu, mul_zero, zero_smul, zero_sub]
    exact hneg hu
  · rw [sigmaTheta_self hx]
    exact hneg hx₀

/-! ### The curves `Σ_k^1` -/

/-- `θ_x(y) = y` in dimension one. -/
theorem sigmaTheta_of_dim_one {x : E 1} (hx : ‖x‖ = 1) (y : E 1) : sigmaTheta x y = y := by
  have h : x 0 * x 0 = 1 := by
    have h₁ : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at h₁
    linarith
  have hi : ⟪x, y⟫ = y 0 * x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    rfl
  ext i
  obtain rfl := Subsingleton.elim i 0
  change 2 * ⟪x, y⟫ * x 0 - y 0 = y 0
  rw [hi]
  linear_combination 2 * y 0 * h

/-- The homeomorphism `φ` of `S⁰ × S⁰` exchanges the factors, so `φ² = 1`. -/
theorem sigmaPhi_one_sq : sigmaPhi 1 ^ (2 : ℤ) = 1 := by
  refine Homeomorph.ext fun a => ?_
  change sigmaPhi 1 (sigmaPhi 1 a) = a
  refine SigmaTorus.ext ?_ ?_
  · rw [sigmaPhi_fst, sigmaPhi_snd, sigmaPhi_fst, sigmaTheta_of_dim_one a.norm_fst,
      sigmaTheta_of_dim_one a.norm_snd]
  · rw [sigmaPhi_snd, sigmaPhi_fst, sigmaTheta_of_dim_one a.norm_fst]

namespace SigmaSpace

theorem nonempty_homeomorph_of_zpow_eq {k l : ℤ} (h : sigmaPhi n ^ k = sigmaPhi n ^ l) :
    Nonempty (SigmaSpace n k ≃ₜ SigmaSpace n l) := by
  have h' : sigmaGlue n k = sigmaGlue n l := by
    funext a
    rw [sigmaGlue, sigmaGlue, h]
  change Nonempty (AdjunctionSpace (sigmaTorus n) (sigmaGlue n k) ≃ₜ
    AdjunctionSpace (sigmaTorus n) (sigmaGlue n l))
  rw [h']
  exact ⟨.refl _⟩

/-- A real number and a vector of `ℝ¹` as a complex number. -/
theorem norm_sq_dim_one (v : E 1) : ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

/-- The vector of `ℝ¹` with the coordinate `t`. -/
def lineVec (t : ℝ) : E 1 := WithLp.toLp 2 fun _ => t

theorem continuous_lineVec : Continuous lineVec := by
  unfold lineVec
  fun_prop

theorem lineVec_apply (v : E 1) : lineVec (v 0) = v := by
  ext i
  obtain rfl := Subsingleton.elim i 0
  rfl

/-- The point `t + s i` of the unit circle. -/
def circleMk (t s : ℝ) (h : t ^ 2 + s ^ 2 = 1) : Circle :=
  ⟨⟨t, s⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one])⟩

theorem continuous_circleMk {Z : Type*} [TopologicalSpace Z] {t s : Z → ℝ} (ht : Continuous t)
    (hs : Continuous s) (h : ∀ z, t z ^ 2 + s z ^ 2 = 1) :
    Continuous fun z => circleMk (t z) (s z) (h z) :=
  (Complex.equivRealProdCLM.symm.continuous.comp (ht.prodMk hs)).subtype_mk _

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := z.normSq_coe
  rw [Complex.normSq_apply] at h
  linarith

/-- **`Σ_k^1` is a circle for odd `k`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 55). -/
theorem nonempty_homeomorph_circle {k : ℤ} (hk : Odd k) : Nonempty (SigmaSpace 1 k ≃ₜ Circle) := by
  obtain ⟨m, rfl⟩ := hk
  have h : sigmaPhi 1 ^ (2 * m + 1) = sigmaPhi 1 ^ (1 : ℤ) := by
    rw [_root_.zpow_add, _root_.zpow_mul, sigmaPhi_one_sq, _root_.one_zpow, one_mul]
  obtain ⟨e⟩ := nonempty_homeomorph_of_zpow_eq h
  have h₁ (p : RoundSphere 1) : p.val.1 0 ^ 2 + p.val.2 0 ^ 2 = 1 := by
    rw [← norm_sq_dim_one, ← norm_sq_dim_one]
    exact p.val_mem
  have h₂ (z : Circle) : ‖lineVec (z : ℂ).re‖ ^ 2 + ‖lineVec (z : ℂ).im‖ ^ 2 = 1 := by
    rw [norm_sq_dim_one, norm_sq_dim_one]
    exact re_sq_add_im_sq z
  let f : RoundSphere 1 ≃ₜ Circle :=
    { toFun := fun p => circleMk (p.val.1 0) (p.val.2 0) (h₁ p)
      invFun := fun z => RoundSphere.mk (lineVec (z : ℂ).re) (lineVec (z : ℂ).im) (h₂ z)
      left_inv := fun p => RoundSphere.val_injective (Prod.ext (lineVec_apply _) (lineVec_apply _))
      right_inv := fun z => rfl
      continuous_toFun := continuous_circleMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
          (continuous_fst.comp continuous_subtype_val))
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
          (continuous_snd.comp continuous_subtype_val)) h₁
      continuous_invFun := RoundSphere.continuous_mk
        (continuous_lineVec.comp (Complex.continuous_re.comp continuous_subtype_val))
        (continuous_lineVec.comp (Complex.continuous_im.comp continuous_subtype_val)) h₂ }
  exact ⟨(e.trans oneEquiv.toHomeomorph).trans f⟩

/-- **`Σ_k^1 = S⁰ × S¹` for even `k`**, the union of two disjoint circles (Bredon, *Introduction to
Compact Transformation Groups*, Section I.7, p. 55). -/
theorem nonempty_homeomorph_two_circles {k : ℤ} (hk : Even k) :
    Nonempty (SigmaSpace 1 k ≃ₜ UnitSph 1 × Circle) ∧ Nat.card (UnitSph 1) = 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hk
    have h : sigmaPhi 1 ^ (m + m) = sigmaPhi 1 ^ (0 : ℤ) := by
      rw [← two_mul, _root_.zpow_mul, sigmaPhi_one_sq, _root_.one_zpow, _root_.zpow_zero]
    obtain ⟨e⟩ := nonempty_homeomorph_of_zpow_eq h
    have h₁ (p : SphereProd 1) : p.val.2.1 ^ 2 + p.val.2.2 0 ^ 2 = 1 := by
      rw [← norm_sq_dim_one]
      exact p.val_mem.2
    have h₂ (z : Circle) : (z : ℂ).re ^ 2 + ‖lineVec (z : ℂ).im‖ ^ 2 = 1 := by
      rw [norm_sq_dim_one]
      exact re_sq_add_im_sq z
    let f : SphereProd 1 ≃ₜ UnitSph 1 × Circle :=
      { toFun := fun p => (⟨p.val.1, mem_sphere_zero_iff_norm.2 p.val_mem.1⟩,
          circleMk p.val.2.1 (p.val.2.2 0) (h₁ p))
        invFun := fun z => SphereProd.mk z.1 (z.2 : ℂ).re (lineVec (z.2 : ℂ).im) z.1.norm_coe
          (h₂ z.2)
        left_inv := fun p => SphereProd.val_injective
          (Prod.ext rfl (Prod.ext rfl (lineVec_apply _)))
        right_inv := fun z => rfl
        continuous_toFun := ((continuous_fst.comp SphereProd.continuous_val).subtype_mk _).prodMk
          (continuous_circleMk
            (continuous_fst.comp (continuous_snd.comp SphereProd.continuous_val))
            ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
              (continuous_snd.comp (continuous_snd.comp SphereProd.continuous_val))) h₁)
        continuous_invFun := SphereProd.continuous_mk
          (continuous_subtype_val.comp continuous_fst)
          (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
          (continuous_lineVec.comp (Complex.continuous_im.comp
            (continuous_subtype_val.comp continuous_snd)))
          (fun z : UnitSph 1 × Circle => z.1.norm_coe)
          fun z => h₂ z.2 }
    exact ⟨(e.trans zeroEquiv.toHomeomorph).trans f⟩
  · have hv (t : ℝ) (ht : t ^ 2 = 1) : ‖lineVec t‖ = 1 := by
      have h := norm_sq_dim_one (lineVec t)
      rw [show (lineVec t) 0 = t from rfl, ht] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    let a : UnitSph 1 := ⟨lineVec 1, mem_sphere_zero_iff_norm.2 (hv 1 (by norm_num))⟩
    let b : UnitSph 1 := ⟨lineVec (-1), mem_sphere_zero_iff_norm.2 (hv (-1) (by norm_num))⟩
    rw [Nat.card_eq_two_iff]
    refine ⟨a, b, fun h => ?_, eq_univ_of_forall fun x => ?_⟩
    · have h₁ : (1 : ℝ) = -1 := congrArg (fun x : UnitSph 1 => (x : E 1) 0) h
      norm_num at h₁
    · have h := norm_sq_dim_one (x : E 1)
      rw [x.norm_coe, one_pow] at h
      rcases sq_eq_one_iff.1 h.symm with h | h
      · exact .inl (Subtype.ext ((lineVec_apply _).symm.trans (congrArg lineVec h)))
      · exact .inr (Subtype.ext ((lineVec_apply _).symm.trans (congrArg lineVec h)))

end SigmaSpace

end TopComb
