module

public import TopComb.Smooth.WhitneyFunctional
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Lifting diffeomorphisms of `ℝ₊ × E` to equivariant diffeomorphisms

G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.5.5 (p. 325). Let
`f = (f₀, f₁)` be a diffeomorphism of `ℝ₊ × E` fixing the boundary pointwise, `f(0, y) = (0, y)`.
On `V × E` (`V` a real inner product space) put
`ψ(x, y) = (f₀(‖x‖², y)^{1/2} x / ‖x‖, f₁(‖x‖², y))`
(`TopComb.Whitney.liftMap`). Then `ψ` is a diffeomorphism, equivariant for every group acting on
`V` by linear isometries, and covers `f`: `θ ψ = f θ` for `θ(x, y) = (‖x‖², y)`.

Diffeomorphisms of `ℝ₊ × E` are `TopComb.Whitney.HalfDiffeo`: functions on `ℝ × E` preserving
`ℝ₊ × E`, inverse to each other there, both smooth on `ℝ₊ × E` in the sense of Section VI.5.

The smoothness of `ψ` follows the book: by Hadamard's lemma `f₀(x, y) = x c(x, y)` with `c`
smooth, so that `ψ(x, y) = (c(‖x‖², y)^{1/2} x, f₁(‖x‖², y))`, and `c > 0` on `ℝ₊ × E`; at the
boundary this uses `c(0, y) c'(0, y) = 1` for the corresponding function `c'` of `f⁻¹`. The
inverse of `ψ` is the same construction applied to `f⁻¹`.

* `TopComb.Whitney.contDiff_liftMap`, `TopComb.Whitney.normSqMap_liftMap`,
  `TopComb.Whitney.liftMap_smul`, `TopComb.Whitney.liftMap_symm_liftMap`.
* `TopComb.Whitney.liftDiffeomorph`: `ψ` as a diffeomorphism of `V × E`.
* `TopComb.Whitney.theorem_liftMap`: Theorem VI.5.5.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace TopComb.Whitney

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Diffeomorphisms of `ℝ₊ × E`** in the sense of Bredon, Section VI.5: functions on `ℝ × E` that
preserve `ℝ₊ × E`, are inverse to each other there, and are smooth on `ℝ₊ × E` (the values off
`ℝ₊ × E` play no role). -/
structure HalfDiffeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the map -/
  toFun : ℝ × E → ℝ × E
  /-- its inverse -/
  invFun : ℝ × E → ℝ × E
  mapsTo_toFun : ∀ p : ℝ × E, 0 ≤ p.1 → 0 ≤ (toFun p).1
  mapsTo_invFun : ∀ p : ℝ × E, 0 ≤ p.1 → 0 ≤ (invFun p).1
  left_inv : ∀ p : ℝ × E, 0 ≤ p.1 → invFun (toFun p) = p
  right_inv : ∀ p : ℝ × E, 0 ≤ p.1 → toFun (invFun p) = p
  smooth_toFun : SmoothHalf toFun
  smooth_invFun : SmoothHalf invFun

/-- The inverse diffeomorphism. -/
def HalfDiffeo.symm (f : HalfDiffeo E) : HalfDiffeo E where
  toFun := f.invFun
  invFun := f.toFun
  mapsTo_toFun := f.mapsTo_invFun
  mapsTo_invFun := f.mapsTo_toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  smooth_toFun := f.smooth_invFun
  smooth_invFun := f.smooth_toFun

/-- `f` fixes the boundary `0 × E` pointwise. -/
def HalfDiffeo.FixesBoundary (f : HalfDiffeo E) : Prop := ∀ y : E, f.toFun (0, y) = (0, y)

theorem HalfDiffeo.FixesBoundary.symm {f : HalfDiffeo E} (hf : f.FixesBoundary) :
    f.symm.FixesBoundary := fun y => by
  change f.invFun (0, y) = (0, y)
  conv_lhs => rw [← hf y]
  exact f.left_inv (0, y) le_rfl

/-- **The lift** `ψ(x, y) = (f₀(‖x‖², y)^{1/2} x / ‖x‖, f₁(‖x‖², y))`. -/
def liftMap (f : ℝ × E → ℝ × E) (q : V × E) : V × E :=
  (√(f (normSqMap q)).1 • ‖q.1‖⁻¹ • q.1, (f (normSqMap q)).2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **`ψ` covers `f`**: `θ ψ = f θ`. -/
theorem normSqMap_liftMap {f : ℝ × E → ℝ × E}
    (hfH : ∀ p : ℝ × E, 0 ≤ p.1 → 0 ≤ (f p).1) (hf0 : ∀ y : E, f (0, y) = (0, y)) (q : V × E) :
    normSqMap (liftMap f q) = f (normSqMap q) := by
  obtain ⟨x, y⟩ := q
  have h0 := hfH (normSqMap (x, y)) (normSqMap_nonneg _)
  by_cases hx : x = 0
  · subst hx
    simp [liftMap, normSqMap, hf0 y]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine Prod.ext ?_ rfl
    simp only [liftMap, normSqMap, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by simpa [normSqMap] using h0)]
    field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **`ψ` is equivariant** for every group acting on `V` by linear isometries. -/
theorem liftMap_smul {G : Type*} [Group G] [MulAction G V] [SMulCommClass ℝ G V]
    (hnorm : ∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) (f : ℝ × E → ℝ × E) (g : G) (q : V × E) :
    liftMap f (g • q) = g • liftMap f q := by
  obtain ⟨x, y⟩ := q
  simp only [liftMap, normSqMap, firstFactor_smul_def, hnorm]
  rw [smul_comm ‖x‖⁻¹ g x, smul_comm (√(f (‖x‖ ^ 2, y)).1) g]

/-- **The lift of the inverse is the inverse of the lift.** -/
theorem liftMap_symm_liftMap (f : HalfDiffeo E) (hf : f.FixesBoundary) (q : V × E) :
    liftMap f.invFun (liftMap f.toFun q) = q := by
  have hcov := normSqMap_liftMap f.mapsTo_toFun hf q
  obtain ⟨x, y⟩ := q
  have hθ : f.invFun (normSqMap (liftMap f.toFun (x, y))) = normSqMap (x, y) := by
    rw [hcov, f.left_inv _ (normSqMap_nonneg _)]
  simp only [liftMap] at hθ ⊢
  rw [hθ]
  refine Prod.ext ?_ rfl
  simp only [normSqMap]
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    -- `f₀(‖x‖², y) > 0`
    have hpos : 0 < (f.toFun (‖x‖ ^ 2, y)).1 := by
      rcases (f.mapsTo_toFun (‖x‖ ^ 2, y) (sq_nonneg _)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 : f.toFun (‖x‖ ^ 2, y) = (0, (f.toFun (‖x‖ ^ 2, y)).2) := Prod.ext h.symm rfl
        have h2 := f.left_inv (‖x‖ ^ 2, y) (sq_nonneg _)
        rw [h1, show f.invFun (0, (f.toFun (‖x‖ ^ 2, y)).2) = (0, (f.toFun (‖x‖ ^ 2, y)).2)
          from hf.symm _] at h2
        have := congrArg Prod.fst h2
        simp only at this
        exact hx' (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
    have hs : √(f.toFun (‖x‖ ^ 2, y)).1 ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    simp only [norm_smul, Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg x), smul_smul]
    set a := √(f.toFun (‖x‖ ^ 2, y)).1
    have ha : 0 < a := Real.sqrt_pos.2 hpos
    have hcoef : ‖x‖ * ((|a * ‖x‖⁻¹| * ‖x‖)⁻¹ * (a * ‖x‖⁻¹)) = 1 := by
      rw [abs_of_nonneg (by positivity)]
      field_simp
    rw [hcoef, one_smul]

/-! ### Smoothness of the lift -/

section Smooth

variable [FiniteDimensional ℝ E]

/-- The Hadamard quotient `c` of `f₀`: `f₀(x, y) = x c(x, y)` on `ℝ₊ × E` for a smooth
extension of `f`. -/
theorem exists_quot_of_fixesBoundary (f : HalfDiffeo E) (hf : f.FixesBoundary) :
    ∃ F : ℝ × E → ℝ × E, ContDiff ℝ ∞ F ∧ (∀ p : ℝ × E, 0 ≤ p.1 → f.toFun p = F p) ∧
      ∃ c : ℝ × E → ℝ, ContDiff ℝ ∞ c ∧ ∀ p : ℝ × E, (F p).1 = p.1 * c p := by
  obtain ⟨F, hF, hfF⟩ := smoothHalf_iff_exists_contDiff.1 f.smooth_toFun
  have hF0 : ContDiff ℝ ∞ fun p => (F p).1 := contDiff_fst.comp hF
  refine ⟨F, hF, hfF, hadamardQuot fun p => (F p).1, contDiff_hadamardQuot hF0, fun p => ?_⟩
  rw [hadamardQuot_spec hF0 p]
  have : (F (0, p.2)).1 = 0 := by rw [← hfF _ le_rfl, hf]
  rw [this, zero_add, smul_eq_mul]

/-- **The quotient `c` is positive on `ℝ₊ × E`.** -/
theorem quot_pos (f : HalfDiffeo E) (hf : f.FixesBoundary) {F : ℝ × E → ℝ × E}
    (hfF : ∀ p : ℝ × E, 0 ≤ p.1 → f.toFun p = F p) {c : ℝ × E → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcF : ∀ p : ℝ × E, (F p).1 = p.1 * c p) (hF : ContDiff ℝ ∞ F) (p : ℝ × E) (hp : 0 ≤ p.1) :
    0 < c p := by
  obtain ⟨F', hF', hfF', c', hc', hcF'⟩ := exists_quot_of_fixesBoundary f.symm hf.symm
  obtain ⟨t, y⟩ := p
  -- `c(t, y) c'(F(t, y)) = 1` for `t ≥ 0`
  have hprod : ∀ t : ℝ, 0 ≤ t → c (t, y) * c' (F (t, y)) = 1 := by
    have hcont : Continuous fun t : ℝ => c (t, y) * c' (F (t, y)) :=
      (hc.continuous.comp (continuous_id.prodMk continuous_const)).mul
        (hc'.continuous.comp (hF.continuous.comp (continuous_id.prodMk continuous_const)))
    have hIoi : Ioi (0 : ℝ) ⊆ {t | c (t, y) * c' (F (t, y)) = 1} := by
      intro t (ht : 0 < t)
      have h1 : f.invFun (f.toFun (t, y)) = (t, y) := f.left_inv _ ht.le
      have hFH : 0 ≤ (F (t, y)).1 := by rw [← hfF _ ht.le]; exact f.mapsTo_toFun _ ht.le
      have h2 : (F' (F (t, y))).1 = t := by
        rw [← hfF _ ht.le]
        rw [← hfF' _ (by rw [hfF _ ht.le]; exact hFH)]
        exact congrArg Prod.fst h1
      rw [hcF', hcF] at h2
      have : t * (c (t, y) * c' (F (t, y))) = t * 1 := by
        rw [mul_one, ← mul_assoc]; exact h2
      exact mul_left_cancel₀ ht.ne' this
    have hcl := (isClosed_eq hcont continuous_const).closure_subset_iff.2 hIoi
    rw [closure_Ioi] at hcl
    exact fun t ht => hcl ht
  -- `c(t, y) > 0` for `t > 0`
  have hpos : ∀ t : ℝ, 0 < t → 0 < c (t, y) := by
    intro t ht
    have h1 := f.mapsTo_toFun (t, y) ht.le
    rw [hfF _ ht.le, hcF] at h1
    have h2 : c (t, y) ≠ 0 := by
      intro h; have := hprod t ht.le; rw [h, zero_mul] at this; exact zero_ne_one this
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (by simpa using h1) ht) h2.symm
  rcases hp.lt_or_eq with ht | ht
  · exact hpos t ht
  · subst ht
    have hcont : Continuous fun t : ℝ => c (t, y) :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    have hge : 0 ≤ c (0, y) := by
      have hcl := (isClosed_le continuous_const hcont).closure_subset_iff.2
        (show Ioi (0 : ℝ) ⊆ {t | 0 ≤ c (t, y)} from fun t ht => (hpos t ht).le)
      rw [closure_Ioi] at hcl
      exact hcl (le_refl (0 : ℝ))
    refine lt_of_le_of_ne hge fun h => ?_
    have := hprod 0 le_rfl
    rw [← h, zero_mul] at this
    exact zero_ne_one this

/-- **The lift is smooth.** -/
theorem contDiff_liftMap (f : HalfDiffeo E) (hf : f.FixesBoundary) :
    ContDiff ℝ ∞ (liftMap (V := V) f.toFun) := by
  obtain ⟨F, hF, hfF, c, hc, hcF⟩ := exists_quot_of_fixesBoundary f hf
  have hcpos := quot_pos f hf hfF hc hcF hF
  have heq : liftMap (V := V) f.toFun =
      fun q => (√(c (normSqMap q)) • q.1, (F (normSqMap q)).2) := by
    funext q
    obtain ⟨x, y⟩ := q
    simp only [liftMap]
    rw [hfF _ (normSqMap_nonneg _)]
    refine Prod.ext ?_ rfl
    simp only
    rw [hcF]
    by_cases hx : x = 0
    · subst hx; simp
    · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      simp only [normSqMap, smul_smul]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      congr 1
      field_simp
  rw [heq]
  have hθ : ContDiff ℝ ∞ (normSqMap (V := V) (E := E)) := contDiff_normSqMap
  refine ContDiff.prodMk ?_ (contDiff_snd.comp (hF.comp hθ))
  exact ((hc.comp hθ).sqrt fun q => (hcpos _ (normSqMap_nonneg q)).ne').smul contDiff_fst

/-- **`ψ` as a diffeomorphism of `V × E`.** -/
def liftDiffeomorph (f : HalfDiffeo E) (hf : f.FixesBoundary) :
    (V × E) ≃ₘ^∞⟮𝓘(ℝ, V × E), 𝓘(ℝ, V × E)⟯ (V × E) where
  toFun := liftMap f.toFun
  invFun := liftMap f.invFun
  left_inv := liftMap_symm_liftMap f hf
  right_inv := liftMap_symm_liftMap f.symm hf.symm
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_liftMap f hf)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_liftMap f.symm hf.symm)

theorem coe_liftDiffeomorph (f : HalfDiffeo E) (hf : f.FixesBoundary) :
    ⇑(liftDiffeomorph (V := V) f hf) = liftMap f.toFun :=
  rfl

/-- **Theorem VI.5.5**, Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.5.5
(p. 325): for a diffeomorphism `f` of `ℝ₊ × E` fixing the boundary, the map
`ψ(x, y) = (f₀(‖x‖², y)^{1/2} x / ‖x‖, f₁(‖x‖², y))` of `V × E` is a diffeomorphism, equivariant
for every group acting on `V` by linear isometries, covering `f` (`θ ψ = f θ`). -/
theorem theorem_liftMap (f : HalfDiffeo E) (hf : f.FixesBoundary) :
    ∃ Ψ : (V × E) ≃ₘ^∞⟮𝓘(ℝ, V × E), 𝓘(ℝ, V × E)⟯ (V × E), ⇑Ψ = liftMap f.toFun ∧
      (∀ q, normSqMap (Ψ q) = f.toFun (normSqMap q)) ∧
      ∀ (G : Type) [Group G] [MulAction G V] [SMulCommClass ℝ G V],
        (∀ (g : G) (x : V), ‖g • x‖ = ‖x‖) → ∀ (g : G) (q : V × E), Ψ (g • q) = g • Ψ q :=
  ⟨liftDiffeomorph f hf, rfl, normSqMap_liftMap f.mapsTo_toFun hf,
    fun _ _ _ _ hnorm g q => liftMap_smul hnorm f.toFun g q⟩

end Smooth

end TopComb.Whitney
