module

public import TopComb.MassAssignments.WedgeFunctions
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.EReal.Basic

/-!
# Regions between parallel hyperplanes as wedges

Let `A` be a Euclidean space. The affine hyperplane `A × {1}` of `A ⊕ ℝ` corresponds to an open half
sphere of `S(A ⊕ ℝ)` under the central projection. A two-dimensional subspace `U` of `A ⊕ ℝ` that
contains the line `0 ⊕ ℝ` is spanned by this line and a vector `(e, 0)`, and the wedges of
`S(A ⊕ ℝ)` for `U` correspond to the regions `{x | a ≤ ⟪x, e⟫ ≤ b}` between two hyperplanes with the
same normal `e` and to their complements.

* `TopComb.MassAssignments.slab e a b`: the closed region `{x | a ≤ ⟪x, e⟫ ≤ b}` for `a b : EReal`;
  it is a half space if one of `a`, `b` is infinite. `TopComb.MassAssignments.openSlab e a b` is
  the region with strict inequalities;
* `TopComb.MassAssignments.exists_endpoints`: the function `t √(1 + ξ ^ 2) + c ξ + s` of `ξ ∈ ℝ`,
  with `(t, c, s) ≠ 0`, has one sign in an open interval and the other sign outside of the closed
  interval;
* `TopComb.MassAssignments.exists_slab_of_wedgeFun`: the statement on wedges and regions between
  parallel hyperplanes.

This is the correspondence of the spherical and the affine case in Section 9 of P. V. M. Blagojević,
M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025), 41–104, arXiv:2303.01085.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped RealInnerProductSpace

namespace TopComb.MassAssignments

section Slab

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- The closed region `{x | a ≤ ⟪x, e⟫ ≤ b}` between two hyperplanes with the normal `e`. If `a` or
`b` is infinite, it is a half space or the whole space. -/
def slab (e : A) (a b : EReal) : Set A := {x | a ≤ (⟪x, e⟫ : ℝ) ∧ ((⟪x, e⟫ : ℝ) : EReal) ≤ b}

/-- The open region `{x | a < ⟪x, e⟫ < b}` between two hyperplanes with the normal `e`. -/
def openSlab (e : A) (a b : EReal) : Set A := {x | a < (⟪x, e⟫ : ℝ) ∧ ((⟪x, e⟫ : ℝ) : EReal) < b}

theorem mem_slab {e : A} {a b : EReal} {x : A} :
    x ∈ slab e a b ↔ a ≤ (⟪x, e⟫ : ℝ) ∧ ((⟪x, e⟫ : ℝ) : EReal) ≤ b := Iff.rfl

theorem mem_openSlab {e : A} {a b : EReal} {x : A} :
    x ∈ openSlab e a b ↔ a < (⟪x, e⟫ : ℝ) ∧ ((⟪x, e⟫ : ℝ) : EReal) < b := Iff.rfl

theorem slab_coe (e : A) (a b : ℝ) : slab e a b = {x | a ≤ ⟪x, e⟫ ∧ ⟪x, e⟫ ≤ b} := by
  ext x
  simp [mem_slab]

theorem openSlab_subset_slab (e : A) (a b : EReal) : openSlab e a b ⊆ slab e a b :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- A point of the closed region that is not in the open region lies on one of the hyperplanes. -/
theorem eq_or_eq_of_mem_slab {e : A} {a b : EReal} {x : A} (h : x ∈ slab e a b)
    (h' : x ∉ openSlab e a b) : ((⟪x, e⟫ : ℝ) : EReal) = a ∨ ((⟪x, e⟫ : ℝ) : EReal) = b := by
  by_contra h1
  push Not at h1
  exact h' ⟨lt_of_le_of_ne h.1 h1.1.symm, lt_of_le_of_ne h.2 h1.2⟩

end Slab

/-! ### The functions on the line -/

/-- A closed convex subset of the line that is not empty is given by its endpoints. -/
theorem exists_endpoints_of_isClosed {S : Set ℝ} (hS : IsClosed S) (hc : S.OrdConnected)
    (hne : S.Nonempty) : ∃ a b : EReal, a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
      ∀ ξ : ℝ, ξ ∈ S ↔ a ≤ ξ ∧ (ξ : EReal) ≤ b := by
  obtain ⟨ξ₀, h₀⟩ := hne
  have ha : ∃ a : EReal, a ≤ ξ₀ ∧ ∀ ξ : ℝ, ξ ≤ ξ₀ → (ξ ∈ S ↔ a ≤ ξ) := by
    by_cases hb : BddBelow S
    · refine ⟨(sInf S : ℝ), EReal.coe_le_coe_iff.2 (csInf_le hb h₀), fun ξ hξ => ?_⟩
      rw [EReal.coe_le_coe_iff]
      exact ⟨fun h => csInf_le hb h, fun h => hc.out (hS.csInf_mem ⟨ξ₀, h₀⟩ hb) h₀ ⟨h, hξ⟩⟩
    · refine ⟨⊥, bot_le, fun ξ hξ => ⟨fun _ => bot_le, fun _ => ?_⟩⟩
      obtain ⟨y, hy, hyξ⟩ := not_bddBelow_iff.1 hb ξ
      exact hc.out hy h₀ ⟨hyξ.le, hξ⟩
  have hb : ∃ b : EReal, ξ₀ ≤ b ∧ ∀ ξ : ℝ, ξ₀ ≤ ξ → (ξ ∈ S ↔ (ξ : EReal) ≤ b) := by
    by_cases hb : BddAbove S
    · refine ⟨(sSup S : ℝ), EReal.coe_le_coe_iff.2 (le_csSup hb h₀), fun ξ hξ => ?_⟩
      rw [EReal.coe_le_coe_iff]
      exact ⟨fun h => le_csSup hb h, fun h => hc.out h₀ (hS.csSup_mem ⟨ξ₀, h₀⟩ hb) ⟨hξ, h⟩⟩
    · refine ⟨⊤, le_top, fun ξ hξ => ⟨fun _ => le_top, fun _ => ?_⟩⟩
      obtain ⟨y, hy, hyξ⟩ := not_bddAbove_iff.1 hb ξ
      exact hc.out h₀ hy ⟨hξ, hyξ.le⟩
  obtain ⟨a, ha₀, ha⟩ := ha
  obtain ⟨b, hb₀, hb⟩ := hb
  refine ⟨a, b, ha₀.trans hb₀, fun h => ?_, fun h => ?_, fun ξ => ?_⟩
  · exact EReal.coe_ne_top ξ₀ (top_le_iff.1 (h ▸ ha₀))
  · exact EReal.coe_ne_bot ξ₀ (le_bot_iff.1 (h ▸ hb₀))
  · rcases le_total ξ ξ₀ with h | h
    · rw [ha ξ h]
      exact ⟨fun h' => ⟨h', (EReal.coe_le_coe_iff.2 h).trans hb₀⟩, fun h' => h'.1⟩
    · rw [hb ξ h]
      exact ⟨fun h' => ⟨ha₀.trans (EReal.coe_le_coe_iff.2 h), h'⟩, fun h' => h'.2⟩

/-- A convex continuous function on the line with finitely many zeros is negative in an open
interval and positive outside of the closed interval. -/
theorem exists_endpoints_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hc : Continuous g)
    (hf : {ξ | g ξ = 0}.Finite) : ∃ a b : EReal, a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
      (∀ ξ : ℝ, a < ξ → (ξ : EReal) < b → g ξ < 0) ∧
        ∀ ξ : ℝ, ¬ (a ≤ ξ ∧ (ξ : EReal) ≤ b) → 0 < g ξ := by
  rcases Set.eq_empty_or_nonempty {ξ | g ξ ≤ 0} with h | h
  · refine ⟨(0 : ℝ), (0 : ℝ), le_rfl, EReal.coe_ne_top _, EReal.coe_ne_bot _,
      fun ξ h1 h2 => absurd (h1.trans h2) (lt_irrefl _), fun ξ _ => ?_⟩
    by_contra h1
    exact (h ▸ (not_lt.1 h1 : ξ ∈ {ξ | g ξ ≤ 0}) : ξ ∈ (∅ : Set ℝ))
  have h1 : Convex ℝ {ξ | g ξ ≤ 0} := by simpa using hg.convex_le 0
  obtain ⟨a, b, hab, ha, hb, hS⟩ := exists_endpoints_of_isClosed
    (isClosed_le hc continuous_const) h1.ordConnected h
  refine ⟨a, b, hab, ha, hb, fun ξ h2 h3 => ?_, fun ξ h2 => ?_⟩
  · -- Two points of the interval on the two sides of `ξ` where the function is negative.
    have h4 (l u : EReal) (hl : a ≤ l) (hlu : l < u) (hu : u ≤ b) :
        ∃ y : ℝ, l < y ∧ (y : EReal) < u ∧ g y < 0 := by
      obtain ⟨y₁, hy₁, hy₁'⟩ := EReal.lt_iff_exists_real_btwn.1 hlu
      obtain ⟨y₂, hy₂, hy₂'⟩ := EReal.lt_iff_exists_real_btwn.1 hy₁'
      have h5 := (Ioo_infinite (EReal.coe_lt_coe_iff.1 hy₂)).sdiff hf
      obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := h5.nonempty
      have h6 : l < y := hy₁.trans (EReal.coe_lt_coe_iff.2 hy)
      have h7 : (y : EReal) < u := (EReal.coe_lt_coe_iff.2 hy').trans hy₂'
      exact ⟨y, h6, h7, lt_of_le_of_ne ((hS y).2 ⟨hl.trans h6.le, h7.le.trans hu⟩) hy0⟩
    obtain ⟨y, -, hy, hy0⟩ := h4 a ξ le_rfl h2 h3.le
    obtain ⟨z, hz, -, hz0⟩ := h4 ξ b h2.le h3 le_rfl
    have hyξ := EReal.coe_lt_coe_iff.1 hy
    have hzξ := EReal.coe_lt_coe_iff.1 hz
    have h5 : ξ ∈ segment ℝ y z := by
      rw [segment_eq_Icc (hyξ.trans hzξ).le]
      exact ⟨hyξ.le, hzξ.le⟩
    exact (hg.le_on_segment (mem_univ _) (mem_univ _) h5).trans_lt (max_lt hy0 hz0)
  · by_contra h3
    exact h2 ((hS ξ).1 (not_lt.1 h3))

theorem convexOn_sqrt_one_add_sq : ConvexOn ℝ univ fun ξ : ℝ => √(ξ ^ 2 + 1) := by
  have h (ξ : ℝ) : √(ξ ^ 2 + 1) = ‖(WithLp.toLp 2 (ξ, 1) : WithLp 2 (ℝ × ℝ))‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [h]
  have h1 : (WithLp.toLp 2 (a • x + b • y, 1) : WithLp 2 (ℝ × ℝ)) =
      a • WithLp.toLp 2 (x, 1) + b • WithLp.toLp 2 (y, 1) := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change (1 : ℝ) = a * 1 + b * 1
    rw [mul_one, mul_one, hab]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rfl

/-- If `(t, c, s) ≠ 0`, then `t √(ξ ^ 2 + 1) + c ξ + s` has finitely many zeros. -/
theorem finite_setOf_sqrt_eq_zero {t c s : ℝ} (h : ¬ (t = 0 ∧ c = 0 ∧ s = 0)) :
    {ξ : ℝ | t * √(ξ ^ 2 + 1) + c * ξ + s = 0}.Finite := by
  let p : Polynomial ℝ := Polynomial.C (t ^ 2 - c ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (-2 * c * s) * Polynomial.X + Polynomial.C (t ^ 2 - s ^ 2)
  have hp : p ≠ 0 := fun h0 => by
    have h1 (ξ : ℝ) : (t ^ 2 - c ^ 2) * ξ ^ 2 + -2 * c * s * ξ + (t ^ 2 - s ^ 2) = 0 := by
      have := congrArg (Polynomial.eval ξ) h0
      simpa [p] using this
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 (-1)
    have h5 : t ^ 2 = s ^ 2 := by linarith
    have h6 : t ^ 2 = c ^ 2 := by linarith
    have h7 : c * s = 0 := by linarith
    have h8 : t ^ 2 * t ^ 2 = 0 := by
      calc t ^ 2 * t ^ 2 = (c * s) ^ 2 := by rw [mul_pow, ← h5, ← h6]
        _ = 0 := by rw [h7]; ring
    have h9 : t = 0 := by simpa using h8
    refine h ⟨h9, ?_, ?_⟩
    · rw [h9] at h6
      simpa using h6.symm
    · rw [h9] at h5
      simpa using h5.symm
  refine (p.roots.toFinset.finite_toSet).subset fun ξ hξ => ?_
  have h1 : t * √(ξ ^ 2 + 1) = -(c * ξ + s) := by
    have : t * √(ξ ^ 2 + 1) + c * ξ + s = 0 := hξ
    linarith
  have h2 : t ^ 2 * (ξ ^ 2 + 1) = (c * ξ + s) ^ 2 := by
    have h3 := congrArg (· ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ ξ ^ 2 + 1 by positivity)] at h3
    linarith
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linarith

/-- If `(t, c, s) ≠ 0`, then `t √(ξ ^ 2 + 1) + c ξ + s` has one sign for all `ξ` in an open interval
and the other sign outside of the closed interval. The endpoints can be infinite. -/
theorem exists_endpoints {t c s : ℝ} (h : ¬ (t = 0 ∧ c = 0 ∧ s = 0)) :
    ∃ a b : EReal, a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ ∃ σ : ℤˣ,
      (∀ ξ : ℝ, a < ξ → (ξ : EReal) < b →
        0 < ((σ : ℤ) : ℝ) * (t * √(ξ ^ 2 + 1) + c * ξ + s)) ∧
      ∀ ξ : ℝ, ¬ (a ≤ ξ ∧ (ξ : EReal) ≤ b) →
        ((σ : ℤ) : ℝ) * (t * √(ξ ^ 2 + 1) + c * ξ + s) < 0 := by
  -- The case `t ≥ 0`, where the function is convex.
  have key (t c s : ℝ) (ht : 0 ≤ t) (h : ¬ (t = 0 ∧ c = 0 ∧ s = 0)) :
      ∃ a b : EReal, a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧
        (∀ ξ : ℝ, a < ξ → (ξ : EReal) < b → t * √(ξ ^ 2 + 1) + c * ξ + s < 0) ∧
          ∀ ξ : ℝ, ¬ (a ≤ ξ ∧ (ξ : EReal) ≤ b) → 0 < t * √(ξ ^ 2 + 1) + c * ξ + s := by
    refine exists_endpoints_of_convexOn ?_ (by fun_prop) (finite_setOf_sqrt_eq_zero h)
    have h1 := (convexOn_sqrt_one_add_sq.smul ht).add
      ((LinearMap.mulLeft ℝ c).convexOn convex_univ)
    exact h1.add_const s
  rcases le_total 0 t with ht | ht
  · obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := key t c s ht h
    refine ⟨a, b, hab, ha, hb, -1, fun ξ h3 h4 => ?_, fun ξ h3 => ?_⟩
    · have := h1 ξ h3 h4
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
    · have := h2 ξ h3
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
  · obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := key (-t) (-c) (-s) (neg_nonneg.2 ht) (by simpa using h)
    refine ⟨a, b, hab, ha, hb, 1, fun ξ h3 h4 => ?_, fun ξ h3 => ?_⟩
    · have := h1 ξ h3 h4
      rw [Units.val_one, Int.cast_one, one_mul]
      linarith
    · have := h2 ξ h3
      rw [Units.val_one, Int.cast_one, one_mul]
      linarith

/-! ### Wedges and regions between parallel hyperplanes -/

variable {A : Type*} [NormedAddCommGroup A]

/-- The point `(x, 1)` of `A ⊕ ℝ`. -/
def affinePoint (x : A) : WithLp 2 (A × ℝ) := WithLp.toLp 2 (x, 1)

theorem continuous_affinePoint : Continuous (affinePoint : A → WithLp 2 (A × ℝ)) :=
  (WithLp.prod_continuous_toLp 2 A ℝ).comp (continuous_id.prodMk continuous_const)

variable (A) in
theorem toLp_zero_one_ne_zero : (WithLp.toLp 2 (0, 1) : WithLp 2 (A × ℝ)) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun a : WithLp 2 (A × ℝ) => a.snd) h)

variable [InnerProductSpace ℝ A]

variable (A) in
/-- The line `0 ⊕ ℝ` in `A ⊕ ℝ`. -/
def verticalLine : Submodule ℝ (WithLp 2 (A × ℝ)) := ℝ ∙ WithLp.toLp 2 (0, 1)

variable (A) in
theorem finrank_verticalLine : finrank ℝ (verticalLine A) = 1 :=
  finrank_span_singleton (toLp_zero_one_ne_zero A)

variable [FiniteDimensional ℝ A]

variable (A) in
theorem finrank_withLp_prod_real : finrank ℝ (WithLp 2 (A × ℝ)) = finrank ℝ A + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (A × ℝ)).finrank_eq, Module.finrank_prod, finrank_self]

/-- A two-dimensional subspace of `A ⊕ ℝ` that contains the line `0 ⊕ ℝ` is spanned by this line and
`(e, 0)` for a unit vector `e`. -/
theorem exists_unit_vector {U : Submodule ℝ (WithLp 2 (A × ℝ))} (hU : verticalLine A ≤ U)
    (h2 : finrank ℝ U = 2) : ∃ e : A, ‖e‖ = 1 ∧
      ∀ z, z ∈ U ↔ ∃ c s : ℝ, z = WithLp.toLp 2 (c • e, s) := by
  have h01 : (WithLp.toLp 2 (0, 1) : WithLp 2 (A × ℝ)) ∈ U :=
    hU (Submodule.mem_span_singleton_self _)
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ U, u ∉ verticalLine A := by
    by_contra h
    push Not at h
    have := Submodule.finrank_mono (show U ≤ verticalLine A from h)
    rw [h2, finrank_verticalLine] at this
    omega
  have ha : u.fst ≠ 0 := fun h => hu' (Submodule.mem_span_singleton.2 ⟨u.snd, by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change u.snd • (0 : A) = u.fst
      rw [h, smul_zero]
    · exact mul_one _⟩)
  have he : ‖(‖u.fst‖⁻¹ • u.fst : A)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  set e : A := ‖u.fst‖⁻¹ • u.fst with hedef
  have hmem (c s : ℝ) : (WithLp.toLp 2 (c • e, s) : WithLp 2 (A × ℝ)) ∈ U := by
    have h3 : (WithLp.toLp 2 (c • e, s) : WithLp 2 (A × ℝ)) = (c * ‖u.fst‖⁻¹) • u +
        (s - c * ‖u.fst‖⁻¹ * u.snd) • WithLp.toLp 2 (0, 1) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change c • e = (c * ‖u.fst‖⁻¹) • u.fst + (s - c * ‖u.fst‖⁻¹ * u.snd) • (0 : A)
        rw [smul_zero, add_zero, hedef, smul_smul]
      · change s = c * ‖u.fst‖⁻¹ * u.snd + (s - c * ‖u.fst‖⁻¹ * u.snd) * 1
        ring
    rw [h3]
    exact U.add_mem (U.smul_mem _ hu) (U.smul_mem _ h01)
  refine ⟨e, he, fun z => ⟨fun hz => ?_, fun ⟨c, s, hz⟩ => hz ▸ hmem c s⟩⟩
  have h3 : LinearIndependent ℝ ![(WithLp.toLp 2 (e, 0) : WithLp 2 (A × ℝ)),
      WithLp.toLp 2 (0, 1)] := by
    refine LinearIndependent.pair_iff.2 fun c s hcs => ?_
    have h4 : c • e + s • (0 : A) = 0 := congrArg (fun a : WithLp 2 (A × ℝ) => a.fst) hcs
    have h5 : c * 0 + s * 1 = 0 := congrArg (fun a : WithLp 2 (A × ℝ) => a.snd) hcs
    rw [smul_zero, add_zero] at h4
    have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
    exact ⟨(smul_eq_zero.1 h4).resolve_right he0, by linarith⟩
  have h4 : Submodule.span ℝ {(WithLp.toLp 2 (e, 0) : WithLp 2 (A × ℝ)),
      WithLp.toLp 2 (0, 1)} = U := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ (rfl | rfl)
      · simpa using hmem 1 0
      · exact h01
    · have h5 := finrank_span_eq_card h3
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, Fintype.card_fin] at h5
      rw [h5, h2]
  rw [← h4, Submodule.mem_span_pair] at hz
  obtain ⟨c, s, rfl⟩ := hz
  refine ⟨c, s, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · change c • e + s • (0 : A) = c • e
    rw [smul_zero, add_zero]
  · change c * 0 + s * 1 = s
    ring

/-- **Wedges and parallel hyperplanes.** Let `U` be a two-dimensional subspace of `A ⊕ ℝ` that
contains the line `0 ⊕ ℝ`, and let `v ≠ 0` be a vector of `ℝ ⊕ U`. There are a unit vector `e` of
`A` and `a ≤ b` such that, up to a common sign, the function of the wedge of `U` and `v` is positive
at `(x, 1)` for every `x` in the open region `a < ⟪x, e⟫ < b` and negative for every `x` outside of
the closed region. -/
theorem exists_slab_of_wedgeFun {U : Submodule ℝ (WithLp 2 (A × ℝ))} (hU : verticalLine A ≤ U)
    (h2 : finrank ℝ U = 2) {v : WithLp 2 (ℝ × WithLp 2 (A × ℝ))} (hv : v.snd ∈ U) (hv0 : v ≠ 0) :
    ∃ e : A, ‖e‖ = 1 ∧ ∃ a b : EReal, a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥ ∧ ∃ σ : ℤˣ,
      (∀ x ∈ openSlab e a b, 0 < ((σ : ℤ) : ℝ) * wedgeFun U v (affinePoint x)) ∧
        ∀ x ∉ slab e a b, ((σ : ℤ) : ℝ) * wedgeFun U v (affinePoint x) < 0 := by
  obtain ⟨e, he, hUe⟩ := exists_unit_vector hU h2
  obtain ⟨c, s, hcs⟩ := (hUe _).1 hv
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- The projection onto `U` and the value of the function.
  have hP (x : A) : U.starProjection (affinePoint x) = WithLp.toLp 2 (⟪x, e⟫ • e, 1) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hUe _).2 ⟨_, _, rfl⟩)
      fun y hy => ?_
    obtain ⟨c', s', rfl⟩ := (hUe y).1 hy
    rw [WithLp.prod_inner_apply]
    change ⟪x - ⟪x, e⟫ • e, c' • e⟫ + ⟪(1 : ℝ) - 1, s'⟫ = 0
    rw [sub_self, inner_zero_left, add_zero, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, hee, mul_one, sub_self, mul_zero]
  have hnorm (ξ : ℝ) : ‖(WithLp.toLp 2 (ξ • e, 1) : WithLp 2 (A × ℝ))‖ = √(ξ ^ 2 + 1) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [norm_smul, he]
  have hw (x : A) : wedgeFun U v (affinePoint x) =
      v.fst * √(⟪x, e⟫ ^ 2 + 1) + c * ⟪x, e⟫ + s := by
    rw [wedgeFun, hP, hnorm, hcs, WithLp.prod_inner_apply]
    change _ + (⟪x, c • e⟫ + ⟪(1 : ℝ), s⟫) = _
    rw [real_inner_smul_right, add_assoc]
    simp
  have h0 : ¬ (v.fst = 0 ∧ c = 0 ∧ s = 0) := fun ⟨h3, h4, h5⟩ => by
    refine hv0 (WithLp.ofLp_injective 2 (Prod.ext h3 ?_))
    change v.snd = 0
    rw [hcs, h4, h5, zero_smul]
    rfl
  obtain ⟨a, b, hab, ha, hb, σ, h3, h4⟩ := exists_endpoints h0
  refine ⟨e, he, a, b, hab, ha, hb, σ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hw]
    exact h3 _ hx.1 hx.2
  · rw [hw]
    exact h4 _ hx

end TopComb.MassAssignments
