module

public import TopComb.IndexClasses.Series
public import TopComb.Cohomology.Projective.Segre
public import TopComb.BaseBordism.SmoothIdempotents
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

/-!
# Complex projective spaces as retracts of open sets of operators

A line `L` of `V = ℂ^{m+1}` corresponds to the orthogonal projection onto `L`. The set of these
projections is a smooth retract of an open set of the space of the endomorphisms of `V`
(`TopComb.IndexClasses.exists_isSmoothRetraction_lines`). With `e = ρ(a)`, `ρ` a retraction onto the
idempotents, the retraction is `a ↦ ee^* / tr(ee^*)`.
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.IndexClasses

variable {m : ℕ}

/-- The operators of `ℂᵐ`. -/
abbrev Op (m : ℕ) : Type := ComplexEuclidean m →L[ℂ] ComplexEuclidean m

/-- The orthogonal projections onto lines. -/
def lineProj (m : ℕ) : C(ComplexLines m, Op m) :=
  ⟨fun L ↦ L.submodule.starProjection, continuous_line_starProjection m⟩

theorem isIdempotentElem_lineProj (L : ComplexLines m) : IsIdempotentElem (lineProj m L) :=
  Submodule.isIdempotentElem_starProjection _

theorem lineProj_apply_apply (L : ComplexLines m) (v : ComplexEuclidean m) :
    lineProj m L (lineProj m L v) = lineProj m L v :=
  congrArg (fun T : Op m ↦ T v) (isIdempotentElem_lineProj L)

theorem star_lineProj (L : ComplexLines m) : star (lineProj m L) = lineProj m L :=
  (isSelfAdjoint_starProjection L.submodule).star_eq

theorem injective_lineProj : Injective (lineProj m) := fun L L' h ↦ by
  refine Projectivization.submodule_injective ?_
  rw [← Submodule.range_starProjection L.submodule, ← Submodule.range_starProjection L'.submodule]
  exact congrArg (fun T : Op m ↦
    (T : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range) h

/-- The projection onto the line of a unit vector. -/
theorem lineProj_mk {u : ComplexEuclidean m} (hu : ‖u‖ = 1) (h : u ≠ 0) (v : ComplexEuclidean m) :
    lineProj m (.mk ℂ u h) v = ⟪u, v⟫_ℂ • u := by
  change (Projectivization.mk ℂ u h).submodule.starProjection v = _
  simp only [Projectivization.submodule_mk]
  exact Submodule.starProjection_unit_singleton ℂ hu v

/-- A line contains a unit vector. -/
theorem exists_unit (L : ComplexLines m) : ∃ (u : ComplexEuclidean m) (h : u ≠ 0),
    ‖u‖ = 1 ∧ L = .mk ℂ u h := by
  induction L using Projectivization.ind with
  | h v hv =>
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 h)) hv, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h]
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨‖v‖, by rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h), one_smul]⟩

/-- The trace of an operator. -/
def tr (m : ℕ) : Op m →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.trace ℂ (ComplexEuclidean m) ∘ₗ ContinuousLinearMap.coeLM ℂ)

theorem tr_idempotent {e : Op m} (he : IsIdempotentElem e) :
    tr m e = finrank ℂ (e : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range :=
  LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _
    (congrArg (ContinuousLinearMap.coeLM ℂ (R := ℂ) (M := ComplexEuclidean m)
      (N₃ := ComplexEuclidean m)) he))

/-- The range of a line projection is a line. -/
theorem finrank_range_lineProj (L : ComplexLines m) :
    finrank ℂ (lineProj m L : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range = 1 := by
  rw [show (lineProj m L : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range = L.submodule from
    Submodule.range_starProjection _]
  exact L.finrank_submodule

/-- The operator `ee^*` of a projection onto a line. -/
theorem exists_mul_star {e : Op m}
    (h : finrank ℂ (e : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range = 1) :
    ∃ L, tr m (e * star e) ≠ 0 ∧ (tr m (e * star e))⁻¹ • (e * star e) = lineProj m L := by
  obtain ⟨u₀, hu₀, hspan⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨u, hu, hu₁, hL⟩ := exists_unit (.mk ℂ (u₀ : ComplexEuclidean m)
    fun h ↦ hu₀ (Subtype.ext h))
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hL
  have hinner : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₁]
    simp
  let w := star e u
  have hmul (x) : e x = ⟪w, x⟫_ℂ • u := by
    obtain ⟨c, hc⟩ := hspan ⟨e x, x, rfl⟩
    have h₁ : e x = (c * b) • u := by
      rw [mul_smul, hb]
      exact (congrArg Subtype.val hc).symm
    rw [show ⟪w, x⟫_ℂ = ⟪u, e x⟫_ℂ from ContinuousLinearMap.adjoint_inner_left e x u, h₁,
      inner_smul_right, hinner, mul_one]
  have hstar : e * star e = ⟪w, w⟫_ℂ • lineProj m (.mk ℂ u hu) := by
    ext1 x
    change e (star e x) = ⟪w, w⟫_ℂ • lineProj m (.mk ℂ u hu) x
    rw [hmul, lineProj_mk hu₁, show ⟪w, star e x⟫_ℂ = ⟪e w, x⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_right e w x, hmul w, inner_smul_left, inner_conj_symm,
      smul_smul]
  have hw : w ≠ 0 := by
    intro hw
    refine hu₀ (Subtype.ext ?_)
    obtain ⟨y, hy⟩ := u₀.2
    rw [← hy, ZeroMemClass.coe_zero]
    refine (hmul y).trans ?_
    rw [hw, inner_zero_left, zero_smul]
  have htr : tr m (e * star e) = ⟪w, w⟫_ℂ := by
    rw [hstar, map_smul, tr_idempotent (isIdempotentElem_lineProj _), finrank_range_lineProj,
      Nat.cast_one, smul_eq_mul, mul_one]
  have hne : ⟪w, w⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hw
  exact ⟨_, htr ▸ hne, by rw [htr, hstar, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩

/-- **The projective space is a smooth retract** of an open set of operators. -/
theorem exists_isSmoothRetraction_lines (m : ℕ) : ∃ (O : Set (Op m)) (r : Op m → Op m)
    (g : C(O, ComplexLines m)), IsSmoothRetraction O r (lineProj m) g := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_retraction_idempotents (A := Op m)
  let G : Set (Op m) := {a | (IsIdempotentElem (ρ a) ∧ ContDiffAt ℝ ∞ ρ a) ∧
    ‖tr m (ρ a) - 1‖ < 1}
  let r (a : Op m) : Op m := (tr m (ρ a * star (ρ a)))⁻¹ • (ρ a * star (ρ a))
  have hG (a) (ha : a ∈ G) :
      finrank ℂ (ρ a : ComplexEuclidean m →ₗ[ℂ] ComplexEuclidean m).range = 1 := by
    have h := ha.2
    rw [tr_idempotent ha.1.1, ← Int.cast_natCast (R := ℂ), ← Int.cast_one (R := ℂ),
      ← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one (R := ℝ),
      Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h
    exact Int.natCast_inj.1 h
  have hex (a : interior G) : ∃ L, tr m (ρ a * star (ρ a)) ≠ 0 ∧ r a = lineProj m L :=
    exists_mul_star (hG a (interior_subset a.2))
  choose g hg₀ hg using hex
  have hmem (L) : lineProj m L ∈ interior G := by
    have hL := isIdempotentElem_lineProj L
    have hc : ContinuousAt (fun a ↦ ‖tr m (ρ a) - 1‖) (lineProj m L) :=
      (((tr m).continuous.continuousAt.comp (h₂ _ hL).self_of_nhds.2.continuousAt).sub
        continuousAt_const).norm
    refine mem_interior_iff_mem_nhds.2 ((h₂ _ hL).and (hc.eventually_lt continuousAt_const ?_))
    rw [h₁ _ hL, tr_idempotent hL, finrank_range_lineProj, Nat.cast_one, sub_self, norm_zero]
    exact one_pos
  have hemb : IsClosedEmbedding (lineProj m) :=
    (lineProj m).continuous.isClosedEmbedding injective_lineProj
  have hsmooth : ContDiffOn ℝ ∞ r (interior G) := fun a ha ↦ by
    have hρ := (interior_subset ha).1.2
    have hs : ContDiffAt ℝ ∞ (fun a ↦ ρ a * star (ρ a)) a :=
      hρ.mul ((starL' ℝ (A := Op m)).contDiff.contDiffAt.comp a hρ)
    have ht : ContDiffAt ℝ ∞ (fun a ↦ tr m (ρ a * star (ρ a))) a :=
      ((tr m).restrictScalars ℝ).contDiff.contDiffAt.comp a hs
    exact ((ht.inv (hg₀ ⟨a, ha⟩)).smul hs).contDiffWithinAt
  refine ⟨interior G, r, ⟨g, hemb.isInducing.continuous_iff.2 ?_⟩, isOpen_interior, hsmooth, hmem,
    fun x ↦ (hg x).symm, fun L ↦ injective_lineProj ?_⟩
  · exact hsmooth.continuousOn.domRestrict.congr hg
  · refine (hg _).symm.trans ?_
    have h : ρ (lineProj m L) * star (ρ (lineProj m L)) = lineProj m L := by
      rw [h₁ _ (isIdempotentElem_lineProj L), star_lineProj, (isIdempotentElem_lineProj L).eq]
    change (tr m _)⁻¹ • _ = _
    rw [h, tr_idempotent (isIdempotentElem_lineProj L), finrank_range_lineProj, Nat.cast_one,
      inv_one, one_smul]

section Derivative

variable {O : Set (Op m)} {r : Op m → Op m} {g : C(O, ComplexLines m)}
  (H : IsSmoothRetraction O r (lineProj m) g) (L : ComplexLines m)
include H

/-- The derivative of the retraction has self-adjoint values. -/
theorem star_fderiv (A : Op m) :
    star (fderiv ℝ r (lineProj m L) A) = fderiv ℝ r (lineProj m L) A := by
  have h := ((H.contDiffAt (H.mem L)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (starL' ℝ (A := Op m)).hasFDerivAt.comp _ h
  have h₂ := h.congr_of_eventuallyEq (f₁ := starL' ℝ (A := Op m) ∘ r) (by
    filter_upwards [H.isOpen.mem_nhds (H.mem L)] with x hx
    change star (r x) = r x
    rw [← H.apply_eq ⟨x, hx⟩, star_lineProj])
  exact congrArg (fun T : Op m →L[ℝ] Op m ↦ T A) (h₁.unique h₂)

/-- The derivative of the retraction has values in the tangent space. -/
theorem fderiv_mul_add_mul (A : Op m) :
    lineProj m L * fderiv ℝ r (lineProj m L) A + fderiv ℝ r (lineProj m L) A * lineProj m L =
      fderiv ℝ r (lineProj m L) A := by
  have h := ((H.contDiffAt (H.mem L)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := h.mul' h
  have h₂ := h.congr_of_eventuallyEq (f₁ := fun x ↦ r x * r x) (by
    filter_upwards [H.isOpen.mem_nhds (H.mem L)] with x hx
    rw [← H.apply_eq ⟨x, hx⟩, (isIdempotentElem_lineProj _).eq])
  have h₃ := congrArg (fun T : Op m →L[ℝ] Op m ↦ T A) (h₁.unique h₂)
  rw [H.retr_coe] at h₃
  exact h₃

/-- **The derivative of the retraction is the identity on the tangent space.** -/
theorem fderiv_eq_self {A : Op m} (h₁ : star A = A)
    (h₂ : lineProj m L * A + A * lineProj m L = A) : fderiv ℝ r (lineProj m L) A = A := by
  obtain ⟨u, hu, hu₁, rfl⟩ := exists_unit L
  set P := lineProj m (.mk ℂ u hu) with hP
  let v := A u
  have hPu : P u = u := by
    rw [hP, lineProj_mk hu₁, inner_self_eq_norm_sq_to_K, hu₁]
    simp
  have hsum (x) : P (A x) + A (P x) = A x := congrArg (fun T : Op m ↦ T x) h₂
  have huv : ⟪u, v⟫_ℂ = 0 := by
    have h : P (A u) = 0 := by
      have := hsum u
      rwa [hPu, add_eq_right] at this
    rw [hP, lineProj_mk hu₁, smul_eq_zero] at h
    exact h.resolve_right hu
  have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.1 huv
  have hA (x) : A x = ⟪v, x⟫_ℂ • u + ⟪u, x⟫_ℂ • v := by
    have h : ⟪u, A x⟫_ℂ = ⟪v, x⟫_ℂ := by
      nth_rw 1 [← h₁]
      exact ContinuousLinearMap.adjoint_inner_right A u x
    nth_rw 1 [← hsum x]
    rw [hP, lineProj_mk hu₁, lineProj_mk hu₁, h, map_smul]
  let B : Op m := (innerSL ℂ v).smulRight v
  let γ (t : ℝ) : Op m := (1 + t ^ 2 * ‖v‖ ^ 2)⁻¹ • (P + t • A + t ^ 2 • B)
  have hnorm (t : ℝ) : ‖u + (t : ℂ) • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, huv, mul_zero, map_zero, hu₁, norm_smul,
      Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hpos (t : ℝ) : 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
  have hne (t : ℝ) : u + (t : ℂ) • v ≠ 0 := fun h ↦ by
    have := hnorm t
    rw [h, norm_zero] at this
    nlinarith [hpos t]
  have hγ (t : ℝ) : γ t = lineProj m (.mk ℂ (u + (t : ℂ) • v) (hne t)) := by
    ext1 x
    have h : lineProj m (.mk ℂ (u + (t : ℂ) • v) (hne t)) x =
        (⟪u + (t : ℂ) • v, x⟫_ℂ / ((‖u + (t : ℂ) • v‖ ^ 2 : ℝ) : ℂ)) • (u + (t : ℂ) • v) := by
      change (Projectivization.mk ℂ _ _).submodule.starProjection x = _
      simp only [Projectivization.submodule_mk]
      exact Submodule.starProjection_singleton ℂ x
    rw [h, hnorm]
    change (1 + t ^ 2 * ‖v‖ ^ 2)⁻¹ • (P x + t • A x + t ^ 2 • ⟪v, x⟫_ℂ • v) = _
    rw [hP, lineProj_mk hu₁, hA, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    module
  have hB : (0 : ℝ) • B = 0 := zero_smul ℝ B
  have h₀ : γ 0 = P := by
    change (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2)⁻¹ • (P + (0 : ℝ) • A + (0 : ℝ) ^ 2 • B) = P
    rw [zero_pow two_ne_zero, hB, zero_mul, add_zero, inv_one, zero_smul ℝ A, add_zero, add_zero,
      one_smul]
  have hd : HasDerivAt γ A 0 := by
    have e₀ := (hasDerivAt_id (0 : ℝ)).pow 2
    have e₁ := ((e₀.mul_const (‖v‖ ^ 2)).const_add 1).inv (hpos 0).ne'
    have e₂ := (((hasDerivAt_id (0 : ℝ)).smul_const A).const_add P).add (e₀.smul_const B)
    refine (e₁.smul e₂).congr_deriv ?_
    have hA₀ : (0 : ℝ) • A = 0 := zero_smul ℝ A
    have hA₁ : (1 : ℝ) • A = A := one_smul ℝ A
    have hP₁ : (0 : ℝ) • P = 0 := zero_smul ℝ P
    simp [hB, hA₀, hA₁, hP₁]
  have h := ((H.contDiffAt (H.mem (.mk ℂ u hu))).differentiableAt (by simp)).hasFDerivAt
  have h₃ : HasDerivAt (r ∘ γ) (fderiv ℝ r P A) 0 := by
    refine HasFDerivAt.comp_hasDerivAt 0 ?_ hd
    rw [h₀]
    exact h
  have h₄ : r ∘ γ = γ := funext fun t ↦ ?_
  · rw [h₄] at h₃
    exact h₃.unique hd
  change r (γ t) = γ t
  rw [hγ, H.retr_coe]

end Derivative

end TopComb.IndexClasses
