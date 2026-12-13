module

public import ZeroMeanRoots.Defs
public import TopComb.Volovikov.Representation
public import TopComb.Index.Conn
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Theorem 1.1: zeros of `⟨a, γ⟩` on one interval of length `d/(d+1)`

Theorem 1.1 of arXiv:2503.19729 for linear actions (`theorem_1_1`): let `p` be a prime, `T` a
linear map of `ℝ^{2d}` with `T^p = 1` whose only fixed point is `0`, and `γ : S¹ → ℝ^{2d}`
continuous with `γ(t + 1/p) = T γ(t)`. Then `0` is a convex combination of `d + 1` points of the
image of `γ`, and there is a closed interval of `S¹` of length `d/(d+1)` on which every
`f_a = ⟨a, γ⟩` has a zero. `theorem_1_1_of_finrank` is the same statement for any real inner
product space of dimension `2d`.

The proof composes the configuration space and the test map of the paper into one map: on the
unit sphere `S^{2d+1}` of `ℂ^{d+1}` (`CSphere`), `2d`-connected (`isNConnected_cSphere`),
`F(w) = Σ_i |w_i|² γ(arg w_i / 2π)` (`testMap`) is continuous (the `i`-th term tends to `0` as
`w_i → 0`) and equivariant for the diagonal action of `ℤ/p` by `e^{2πik/p}` (`testMap_smul`).
Volovikov's theorem for linear representations without fixed vectors
(`TopComb.exists_eq_zero_of_representation`) gives a zero of `F`, that is, `0 = Σ_i λ_i γ(t_i)`
with `λ_i = |w_i|² ≥ 0`, `Σ λ_i = 1`. Any `d + 1` points of `S¹` lie in a closed interval of
length `d/(d+1)` (`exists_arc_of_fin`, from a gap of length at least `1/(d+1)` between
consecutive points), every `f_a` takes a value `≥ 0` and a value `≤ 0` at the points `t_i`, and
the intermediate value theorem gives a zero in that interval.
-/

noncomputable section

namespace ZeroMeanRoots

open Real Set

/-! ### Arcs of the circle -/

/-- Every point of `S¹` has a representative in `[0, 1)`. -/
theorem exists_rep_Ico_S1 (x : S1) : ∃ s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ (s : S1) = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, AddCircle.coe_fract r⟩

/-- Any `d + 1` points of `S¹` lie in a closed arc of length `d/(d+1)`. -/
theorem exists_arc_of_fin (d : ℕ) (x : Fin (d + 1) → S1) :
    ∃ a₀ : ℝ, ∀ i, x i ∈ arc a₀ (d / (d + 1)) := by
  choose s hs hsx using fun i => exists_rep_Ico_S1 (x i)
  set σ := Tuple.sort s
  set u : Fin (d + 1) → ℝ := s ∘ σ with hu_def
  have hu : Monotone u := Tuple.monotone_sort s
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hkey : (d : ℝ) / (d + 1) = 1 - 1 / (d + 1) := by field_simp; ring
  have hu01 : ∀ j, 0 ≤ u j ∧ u j < 1 := fun j => hs (σ j)
  have hxu : ∀ j, x (σ j) = (u j : S1) := fun j => (hsx (σ j)).symm
  by_cases h : ∃ k : ℕ, ∃ hk : k + 1 < d + 1,
      u ⟨k, by omega⟩ + 1 / (d + 1) ≤ u ⟨k + 1, hk⟩
  · obtain ⟨k, hk, hgap⟩ := h
    refine ⟨u ⟨k + 1, hk⟩, fun i => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, σ j = i := σ.surjective i
    rw [hxu j]
    have h0 := hu01 ⟨k, by omega⟩
    by_cases hj : k + 1 ≤ j.val
    · refine ⟨u j, ⟨hu (Fin.mk_le_mk.2 hj), ?_⟩, rfl⟩
      have := hu01 j
      rw [hkey]
      linarith
    · refine ⟨u j + 1, ⟨?_, ?_⟩, by simp⟩
      · have := hu01 j
        have := hu01 ⟨k + 1, hk⟩
        linarith
      · have : u j ≤ u ⟨k, by omega⟩ := hu (Fin.mk_le_mk.2 (by omega))
        rw [hkey]
        linarith
  · push Not at h
    have hind : ∀ k (hk : k < d + 1), u ⟨k, hk⟩ ≤ u 0 + k / (d + 1) := by
      intro k
      induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := h k hk
        push_cast
        rw [add_div]
        linarith
    refine ⟨u 0, fun i => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, σ j = i := σ.surjective i
    rw [hxu j]
    refine ⟨u j, ⟨hu (Fin.zero_le j), ?_⟩, rfl⟩
    have := hind j.val j.isLt
    have hj : (j.val : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have : (j.val : ℝ) / (d + 1) ≤ d / (d + 1) := div_le_div_of_nonneg_right hj hd.le
    linarith

/-- The intermediate value theorem on a closed arc: a continuous function that changes sign on
`arc a ℓ` has a zero there. -/
theorem exists_zero_of_changesSign_arc_S1 {f : S1 → ℝ} (hf : Continuous f) {a ℓ : ℝ}
    (h : ChangesSign f (arc a ℓ)) : ∃ t ∈ arc a ℓ, f t = 0 := by
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨u, hu, rfl⟩, h1, h2⟩ := h
  have hc : Continuous fun r : ℝ => f r := hf.comp continuous_quotient_mk'
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hc.continuousOn
    (show (0 : ℝ) ∈ uIcc (f s) (f u) from Set.mem_uIcc.2 (Or.inr ⟨h2, h1⟩))
  exact ⟨r, ⟨r, uIcc_subset_Icc hs hu hr, rfl⟩, hr0⟩

/-- If `0` is a convex combination of points `γ i`, every linear functional takes a value `≥ 0`
and a value `≤ 0` at these points. -/
theorem exists_inner_nonneg_nonpos_of_zero_mem_convexHull {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {y : ι → E} (h : (0 : E) ∈ convexHull ℝ (range y)) (a : E) :
    (∃ i, 0 ≤ inner ℝ a (y i)) ∧ ∃ j, inner ℝ a (y j) ≤ 0 := by
  have key : ∀ b : E, ∃ i, 0 ≤ inner ℝ b (y i) := by
    intro b
    by_contra hb
    push Not at hb
    have hsub : convexHull ℝ (range y) ⊆ {v | inner ℝ b v < 0} :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hb i)
        (convex_halfSpace_lt (innerₛₗ ℝ b).isLinear 0)
    have := hsub h
    simp at this
  refine ⟨key a, ?_⟩
  obtain ⟨j, hj⟩ := key (-a)
  exact ⟨j, by rw [inner_neg_left] at hj; linarith⟩

/-- If `0` is a convex combination of `γ(x₀), …, γ(x_d)`, then there is a closed arc of length
`d/(d+1)` on which every `⟨a, γ⟩` has a zero. -/
theorem exists_arc_of_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (γ : C(S1, E)) {x : Fin (d + 1) → S1}
    (hx : (0 : E) ∈ convexHull ℝ (range (γ ∘ x))) :
    ∃ a₀ : ℝ, ∀ a : E, ∃ t ∈ arc a₀ (d / (d + 1)), inner ℝ a (γ t) = 0 := by
  obtain ⟨a₀, ha₀⟩ := exists_arc_of_fin d x
  refine ⟨a₀, fun a => exists_zero_of_changesSign_arc_S1 (by fun_prop) ?_⟩
  obtain ⟨⟨i, hi⟩, j, hj⟩ := exists_inner_nonneg_nonpos_of_zero_mem_convexHull hx a
  exact ⟨x i, ha₀ i, x j, ha₀ j, hi, hj⟩

/-! ### The sphere `S^{2d+1} ⊆ ℂ^{d+1}` with the diagonal action of `ℤ/p` -/

/-- The unit sphere `S^{2d+1}` of `ℂ^{d+1}`. -/
abbrev CSphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1

/-- `ℂ^ι` is a real vector space of dimension `2|ι|`. -/
theorem finrank_real_euclideanSpace_complex (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [(WithLp.linearEquiv 2 ℝ (ι → ℂ)).finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- The sphere `S^{2d+1} ⊆ ℂ^{d+1}` is `2d`-connected. -/
theorem isNConnected_cSphere (d : ℕ) : TopologicalSpace.IsNConnected (2 * d) (CSphere d) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (d + 1))) = 2 * d + 1 + 1 := by
    rw [finrank_real_euclideanSpace_complex, Fintype.card_fin]
    ring
  let L := ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin (d + 1)))).reindex
    (finCongr hfin)).repr
  let h : CSphere d ≃ₜ TopComb.Examples.Sphere (2 * d + 1) :=
    L.toHomeomorph.subtype fun w => by simp [L.norm_map]
  exact TopComb.connGE_natCast_iff.1 (TopComb.ConnGE.of_homotopyEquiv h.toHomotopyEquiv
    (TopComb.connGE_natCast_iff.2 (TopComb.connectedBelow_succ_iff_isNConnected.1
      (TopComb.ConnectedCover.sphere_connectivity (2 * d)))))

/-- `e^{2πik/p}` for `k ∈ ℤ/p`. -/
def cSphereRoot (p : ℕ) [NeZero p] (g : Multiplicative (ZMod p)) : ℂ :=
  (ZMod.toCircle (Multiplicative.toAdd g) : ℂ)

@[simp] theorem norm_cSphereRoot (p : ℕ) [NeZero p] (g : Multiplicative (ZMod p)) :
    ‖cSphereRoot p g‖ = 1 :=
  Circle.norm_coe _

theorem cSphereRoot_one (p : ℕ) [NeZero p] : cSphereRoot p 1 = 1 := by
  simp [cSphereRoot]

theorem cSphereRoot_mul (p : ℕ) [NeZero p] (g h : Multiplicative (ZMod p)) :
    cSphereRoot p (g * h) = cSphereRoot p g * cSphereRoot p h := by
  simp [cSphereRoot, AddChar.map_add_eq_mul]

theorem cSphereRoot_ne_zero (p : ℕ) [NeZero p] (g : Multiplicative (ZMod p)) :
    cSphereRoot p g ≠ 0 := by
  intro h
  simpa [h] using norm_cSphereRoot p g

/-- The diagonal action of `ℤ/p` on `S^{2d+1} ⊆ ℂ^{d+1}`: `k` acts by `e^{2πik/p}`. -/
@[instance_reducible] def cSphereAction (p d : ℕ) [NeZero p] :
    MulAction (Multiplicative (ZMod p)) (CSphere d) where
  smul g w := ⟨cSphereRoot p g • (w : EuclideanSpace ℂ (Fin (d + 1))), by
    simp [norm_smul]⟩
  one_smul w := Subtype.ext <| by
    change cSphereRoot p 1 • (w : EuclideanSpace ℂ (Fin (d + 1))) = w
    simp [cSphereRoot_one]
  mul_smul g h w := Subtype.ext <| by
    change cSphereRoot p (g * h) • (w : EuclideanSpace ℂ (Fin (d + 1))) =
      cSphereRoot p g • cSphereRoot p h • (w : EuclideanSpace ℂ (Fin (d + 1)))
    rw [smul_smul, cSphereRoot_mul]

theorem continuousConstSMul_cSphereAction (p d : ℕ) [NeZero p] :
    @ContinuousConstSMul (Multiplicative (ZMod p)) (CSphere d) _
      (cSphereAction p d).toSMul := by
  let := cSphereAction p d
  refine ⟨fun g => ?_⟩
  change Continuous fun w : CSphere d =>
    (⟨cSphereRoot p g • (w : EuclideanSpace ℂ (Fin (d + 1))), _⟩ : CSphere d)
  exact ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _

/-! ### The test map `F(w) = Σ_i |w_i|² γ(arg w_i / 2π)` -/

/-- The point `arg z / 2π` of `S¹ = ℝ/ℤ`. -/
def circleArg (z : ℂ) : S1 :=
  AddCircle.equivAddCircle (2 * π) 1 (by positivity) one_ne_zero (Complex.arg z : Real.Angle)

theorem continuousAt_circleArg {z : ℂ} (hz : z ≠ 0) : ContinuousAt circleArg z :=
  (AddCircle.homeomorphAddCircle (2 * π) 1 (by positivity) one_ne_zero).continuous.continuousAt.comp
    (Complex.continuousAt_arg_coe_angle hz)

theorem circleArg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    circleArg (z * w) = circleArg z + circleArg w := by
  unfold circleArg
  rw [Complex.arg_mul_coe_angle hz hw]
  exact map_add (AddCircle.equivAddCircle (2 * π) 1 _ _) _ _

theorem circleArg_circleExp (x : ℝ) :
    circleArg (Circle.exp x : ℂ) = ((x / (2 * π) : ℝ) : S1) := by
  have h : (Complex.arg (Circle.exp x : ℂ) : Real.Angle) = (x : Real.Angle) := by
    simpa using Real.Angle.arg_toCircle (x : Real.Angle)
  unfold circleArg
  rw [h]
  change ((x * ((2 * π)⁻¹ * 1) : ℝ) : S1) = _
  congr 1
  field_simp

theorem circleArg_cSphereRoot (p : ℕ) [NeZero p] (g : Multiplicative (ZMod p)) :
    circleArg (cSphereRoot p g) =
      (((Multiplicative.toAdd g).val / p : ℝ) : S1) := by
  rw [cSphereRoot, ZMod.toCircle_eq_circleExp, circleArg_circleExp]
  congr 1
  field_simp

/-- The test map `F(w) = Σ_i |w_i|² γ(arg w_i / 2π)` on `ℂ^{d+1}`. -/
def testMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (γ : S1 → E)
    (w : EuclideanSpace ℂ (Fin (d + 1))) : E :=
  ∑ i, (‖w i‖ ^ 2) • γ (circleArg (w i))

theorem continuous_testMap_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : C(S1, E)) : Continuous fun z : ℂ => (‖z‖ ^ 2) • γ (circleArg z) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hb : ∀ y : ℂ, ‖(‖y‖ ^ 2) • γ (circleArg y)‖ ≤ ‖y‖ ^ 2 * ‖γ‖ := fun y => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (γ.norm_coe_le_norm _) (by positivity)
    have ht : Filter.Tendsto (fun y : ℂ => ‖y‖ ^ 2 * ‖γ‖) (nhds 0) (nhds 0) := by
      have : Continuous fun y : ℂ => ‖y‖ ^ 2 * ‖γ‖ := by fun_prop
      simpa using this.tendsto 0
    rw [ContinuousAt, show (‖(0 : ℂ)‖ ^ 2) • γ (circleArg 0) = 0 by simp]
    exact squeeze_zero_norm hb ht
  · exact ((continuous_norm.pow 2).continuousAt).smul
      (γ.continuous.continuousAt.comp (continuousAt_circleArg hz))

theorem continuous_testMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (γ : C(S1, E)) : Continuous (testMap (d := d) γ) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_testMap_term γ).comp (PiLp.continuous_apply 2 _ i)

/-- Iterating the equivariance `γ(t + 1/p) = T γ(t)`. -/
theorem apply_add_nat_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    {T : E →L[ℝ] E} {γ : S1 → E} (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) (k : ℕ)
    (t : S1) : γ (t + ((k / p : ℝ) : S1)) = (T ^ k) (γ t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : ((((k + 1 : ℕ) : ℝ) / p : ℝ) : S1) = ((k / p : ℝ) : S1) + ((1 / p : ℝ) : S1) := by
      rw [← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    rw [this, ← add_assoc, hγ, ih, pow_succ', mul_apply_eq_comp]

/-- The representation `k ↦ T^k` of `ℤ/p`, for `T^p = 1`. -/
def zmodRep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} [NeZero p]
    (T : E →L[ℝ] E) (hT : T ^ p = 1) : Representation ℝ (Multiplicative (ZMod p)) E where
  toFun g := ((T ^ (Multiplicative.toAdd g).val : E →L[ℝ] E) : E →ₗ[ℝ] E)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp only [toAdd_mul, ZMod.val_add, mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
    rw [← pow_eq_pow_mod _ hT, pow_add, mul_apply_eq_comp]

theorem zmodRep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} [NeZero p]
    (T : E →L[ℝ] E) (hT : T ^ p = 1) (g : Multiplicative (ZMod p)) (v : E) :
    zmodRep T hT g v = (T ^ (Multiplicative.toAdd g).val) v :=
  rfl

theorem testMap_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p d : ℕ} [NeZero p]
    {T : E →L[ℝ] E} {γ : S1 → E} (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t))
    (g : Multiplicative (ZMod p)) (w : EuclideanSpace ℂ (Fin (d + 1))) :
    testMap γ (cSphereRoot p g • w) = (T ^ (Multiplicative.toAdd g).val) (testMap γ w) := by
  unfold testMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, map_smul, norm_mul, norm_cSphereRoot, one_mul]
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  · rw [circleArg_mul (cSphereRoot_ne_zero p g) h, circleArg_cSphereRoot, add_comm _ (circleArg _),
      apply_add_nat_div hγ]

/-- **Theorem 1.1**, convex hull form, for a finite-dimensional real inner product space of
dimension `2d`. -/
theorem exists_zero_mem_convexHull_of_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p d : ℕ} [hp : Fact p.Prime]
    (hE : Module.finrank ℝ E = 2 * d) (T : E →L[ℝ] E) (hT : T ^ p = 1)
    (hfix : ∀ v, T v = v → v = 0) (γ : C(S1, E))
    (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) :
    ∃ x : Fin (d + 1) → S1, (0 : E) ∈ convexHull ℝ (range (γ ∘ x)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let := cSphereAction p d
  have := continuousConstSMul_cSphereAction p d
  obtain ⟨w, hw⟩ := TopComb.exists_eq_zero_of_representation (p := p)
    (G := Multiplicative (ZMod p)) (fun g h => mul_comm g h)
    (fun g => by
      apply Multiplicative.toAdd.injective
      simp)
    (zmodRep T hT)
    (fun v hv => hfix v (by simpa [zmodRep_apply, ZMod.val_one] using hv (Multiplicative.ofAdd 1)))
    ((isNConnected_cSphere d).mono (by omega))
    (Φ := fun w : CSphere d => testMap γ (w : EuclideanSpace ℂ (Fin (d + 1))))
    ((continuous_testMap γ).comp continuous_subtype_val)
    (fun g w => testMap_smul hγ g (w : EuclideanSpace ℂ (Fin (d + 1))))
  refine ⟨fun i => circleArg ((w : EuclideanSpace ℂ (Fin (d + 1))) i), ?_⟩
  have hsum : ∑ i, ‖(w : EuclideanSpace ℂ (Fin (d + 1))) i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.1 w.2, one_pow]
  rw [← hw]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity) hsum
    fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩

/-- **Theorem 1.1** of arXiv:2503.19729 for linear actions, for a finite-dimensional real inner
product space `E` of dimension `2d` in place of `ℝ^{2d}`. -/
theorem theorem_1_1_of_finrank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p d : ℕ} [Fact p.Prime] (hE : Module.finrank ℝ E = 2 * d)
    (T : E →L[ℝ] E) (hT : T ^ p = 1) (hfix : ∀ v, T v = v → v = 0) (γ : C(S1, E))
    (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) :
    (∃ a₀ : ℝ, ∀ a : E, ∃ t ∈ arc a₀ (d / (d + 1)), inner ℝ a (γ t) = 0) ∧
      ∃ x : Fin (d + 1) → S1, (0 : E) ∈ convexHull ℝ (range (γ ∘ x)) := by
  obtain ⟨x, hx⟩ := exists_zero_mem_convexHull_of_finrank hE T hT hfix γ hγ
  exact ⟨exists_arc_of_zero_mem_convexHull γ hx, x, hx⟩

/-- **Theorem 1.1** of arXiv:2503.19729, for linear actions. Let `p` be a prime, `T` a linear
map of `ℝ^{2d}` with `T^p = 1` whose only fixed point is `0` (a linear action of `ℤ/p` whose only
fixed point is `0`), and `γ : S¹ → ℝ^{2d}` continuous with `γ(t + 1/p) = T γ(t)`. Then there is a
closed interval of `S¹` of length `d/(d+1)` on which every `f_a = ⟨a, γ⟩` has a zero, and `0` is a
convex combination of `d + 1` points of the image of `γ`. -/
theorem theorem_1_1 {p d : ℕ} [Fact p.Prime] (T : V (2 * d) →L[ℝ] V (2 * d)) (hT : T ^ p = 1)
    (hfix : ∀ v, T v = v → v = 0) (γ : C(S1, V (2 * d)))
    (hγ : ∀ t, γ (t + ((1 / p : ℝ) : S1)) = T (γ t)) :
    (∃ a₀ : ℝ, ∀ a : V (2 * d), ∃ t ∈ arc a₀ (d / (d + 1)), inner ℝ a (γ t) = 0) ∧
      ∃ x : Fin (d + 1) → S1, (0 : V (2 * d)) ∈ convexHull ℝ (range (γ ∘ x)) :=
  theorem_1_1_of_finrank finrank_euclideanSpace_fin T hT hfix γ hγ

end ZeroMeanRoots
