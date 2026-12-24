module

public import TopComb.TransformationGroups.EquivariantJoinMapsCircleFinite
public import TopComb.TransformationGroups.EquivariantJoinMapsRefinement

@[expose] public section

/-!
# Circle actions on manifolds with finite homotopy groups of even degree

Let the circle group act smoothly on the connected manifold `M`, let the groups `π_{2j}(M)` be
finite for `1 ≤ j ≤ n - 1`, and let `x` and `y` be fixed points. We show that the element
`Θ_x - Θ_y` of `R(S¹) = ℤ[t, t⁻¹]` is divisible by `(1 - t)^{ω(n-1)}`, where `ω(j) = 2[j/2] + 2`.
This is the first half of Theorem VI.11.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (p. 366).

The points are joined over the sphere `S(n)` for the action `(c, z) ↦ cᵠ z` with a suitable `q ≥ 1`.
The representations at `x` and `y` for this action are obtained from `Θ_x` and `Θ_y` by the
substitution `t ↦ t^q`, and Lemma VI.11.7 gives the divisibility by `(1 - t)ⁿ`. For odd `n` one more
factor is a consequence of the invariance under `t ↦ t⁻¹`.

* `TopComb.ActionThrough φ M`: the space `M` with the action `(g, z) ↦ φ(g) z`;
* `TopComb.traceHom_tangentDifference_actionThrough`: the characters for this action;
* `TopComb.invert_tangentDifference`: the invariance of `Θ_x - Θ_y` for the circle group;
* `TopComb.one_sub_pow_dvd_of_finite`: the theorem.
-/

noncomputable section

open Set Topology Function unitInterval
open scoped Manifold ContDiff LaurentPolynomial

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle Algebra

/-! ### Laurent polynomials and characters -/

section Laurent

open LaurentPolynomial

theorem KTheory.eval₂_substPow (q : ℕ) (u : ℂˣ) (f : ℤ[T;T⁻¹]) :
    (substPow q f).eval₂ (Int.castRingHom ℂ) u = f.eval₂ (Int.castRingHom ℂ) (u ^ q) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | C_mul_T n a =>
    have h : substPow q (C a * T n) = C a * T (q * n) := by
      rw [substPow, LaurentPolynomial.eval₂_C_mul_T]
      refine congrArg₂ (· * ·)
        ((eq_intCast _ a).trans (eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a).symm) ?_
      cases n with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, T_pow, mul_comm]
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, Units.inv_mk, T_pow]
        congr 1
        rw [Int.negSucc_eq]
        push_cast
        ring
    rw [h, LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, zpow_mul,
      zpow_natCast]

theorem KTheory.eval₂_invert_circle (z : Circle) (f : ℤ[T;T⁻¹]) :
    (invert f).eval₂ (Int.castRingHom ℂ) (Circle.toUnits z) =
      star (f.eval₂ (Int.castRingHom ℂ) (Circle.toUnits z)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, star_add]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, star_mul', ← map_zpow, ← map_zpow]
    refine congrArg₂ (· * ·) (star_intCast a).symm ?_
    change ((z ^ (-n) : Circle) : ℂ) = (starRingEnd ℂ) ((z ^ n : Circle) : ℂ)
    rw [zpow_neg, Circle.coe_inv_eq_conj]

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- **A Laurent polynomial is determined by its values on the unit circle.** -/
theorem KTheory.eq_of_traceHom_laurentRep (hχ : Surjective χ) {f f' : ℤ[T;T⁻¹]}
    (h : ∀ g : G, traceHom g (laurentRep χ f) = traceHom g (laurentRep χ f')) : f = f' := by
  rw [← sub_eq_zero]
  obtain ⟨N, r, hr⟩ := LaurentPolynomial.exists_T_pow (f - f')
  have hi : (univ : Set Circle).Infinite := by
    have : Infinite Circle := Circle.argEquiv.infinite_iff.2
      (Set.infinite_coe_iff.2 (Set.Ioc_infinite (neg_lt_self Real.pi_pos)))
    exact Set.infinite_univ
  have h1 : r.map (Int.castRingHom ℂ) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hi.image Circle.coe_injective.injOn).mono ?_)
    rintro _ ⟨z, -, rfl⟩
    obtain ⟨g, rfl⟩ := hχ z
    have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits (χ g))) hr
    have h4 := h g
    rw [traceHom_laurentRep, traceHom_laurentRep] at h4
    rw [map_mul, map_sub, h4, sub_self, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h2
    exact (Polynomial.eval_map _ _).trans h2
  have h3 : r = 0 := (Polynomial.map_eq_zero_iff (RingHom.injective_int _)).1 h1
  rw [h3, map_zero] at hr
  have h4 : (T N * T (-N) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  linear_combination (f' - f) * h4 - T (-N) * hr

end Laurent

/-! ### The action through an endomorphism of the group -/

section Through

variable {G : Type*} [Group G]

/-- The space `M` with the action `(g, z) ↦ φ(g) z` of `G`. -/
def ActionThrough (_ : G →* G) (M : Type*) : Type _ := M

variable (φ : G →* G) {M : Type*}

instance [TopologicalSpace M] : TopologicalSpace (ActionThrough φ M) :=
  inferInstanceAs (TopologicalSpace M)

instance {H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] :
    ChartedSpace H (ActionThrough φ M) := inferInstanceAs (ChartedSpace H M)

instance {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (IM : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] :
    IsManifold IM ∞ (ActionThrough φ M) := inferInstanceAs (IsManifold IM ∞ M)

instance [MulAction G M] : MulAction G (ActionThrough φ M) := .compHom M φ

theorem contMDiffSMul_actionThrough {EG HG E H : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] [ContMDiffSMul J IM ∞ G M]
    (hφ : ContMDiff J J ∞ φ) : ContMDiffSMul J IM ∞ G (ActionThrough φ M) where
  contMDiff_smul := by
    have h := (ContMDiffSMul.contMDiff_smul («I» := J) (I' := IM) (n := ∞) (G := G) (M := M)).comp
      (hφ.prodMap (contMDiff_id («I» := IM) (M := M)))
    exact h

end Through

/-! ### The tangent representations -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

/-- The character of `Θ_x`: the trace of the differential of `z ↦ g z` at `x`. -/
theorem trace_tangentRep (g : G) :
    LinearMap.trace ℝ (tangentRep J IM hx).PointFiber ((tangentRep J IM hx).pointFiberRep g) =
      LinearMap.trace ℝ EM (show EM →L[ℝ] EM from mfderiv IM IM (fun z : M => g • z) x).toLinearMap
      :=
  congrArg (LinearMap.trace ℝ EM) (LinearMap.ext fun v => tangentRepEquiv_smul J IM hx g v)

/-- The character of `Θ_x - Θ_y` in terms of the differentials of the translations. -/
theorem traceHom_tangentDifference (g : G) :
    traceHom g (tangentDifference J IM hx hy) =
      (LinearMap.trace ℝ EM
        (show EM →L[ℝ] EM from mfderiv IM IM (fun z : M => g • z) x).toLinearMap : ℂ) -
      (LinearMap.trace ℝ EM
        (show EM →L[ℝ] EM from mfderiv IM IM (fun z : M => g • z) y).toLinearMap : ℂ) := by
  rw [tangentDifference, map_sub, traceHom_complexRep, traceHom_complexRep, trace_tangentRep,
    trace_tangentRep]

/-- The character of `Θ_x - Θ_y` for the action `(g, z) ↦ φ(g) z` is the composition of `φ` and the
character of `Θ_x - Θ_y`. -/
theorem traceHom_tangentDifference_actionThrough (φ : G →* G)
    [ContMDiffSMul J IM ∞ G (ActionThrough φ M)] (g : G) :
    traceHom g (tangentDifference J IM (M := ActionThrough φ M) (x := x) (y := y)
      (fun g => hx (φ g)) (fun g => hy (φ g))) =
      traceHom (φ g) (tangentDifference J IM hx hy) :=
  (traceHom_tangentDifference J IM (M := ActionThrough φ M) (x := x) (y := y)
    (fun g => hx (φ g)) (fun g => hy (φ g)) g).trans
      (traceHom_tangentDifference J IM hx hy (φ g)).symm

variable {χ : G →ₜ* Circle} [FiniteDimensional ℝ EG] [J.Boundaryless] [CompactSpace G]
  [IsTopologicalGroup G]

omit [FiniteDimensional ℝ EG] [J.Boundaryless] in
/-- The element `Θ_x - Θ_y` of `R(S¹) = ℤ[t, t⁻¹]` is invariant under `t ↦ t⁻¹`. -/
theorem invert_tangentDifference (hχ : Bijective χ) :
    LaurentPolynomial.invert ((circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy)) =
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  refine eq_of_traceHom_laurentRep χ hχ.2 fun g => ?_
  rw [traceHom_laurentRep, eval₂_invert_circle, ← traceHom_laurentRep]
  have h : laurentRep χ ((circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy)) =
      tangentDifference J IM hx hy := (circleRepEquiv χ hχ).apply_symm_apply _
  rw [h, star_traceHom_tangentDifference]

/-- **Divisibility by `(1 - t)ⁿ` for finite homotopy groups.** Let `G` be isomorphic to the circle
group by `χ`, let `x` and `y` be fixed points of a smooth action on a connected manifold `M`, and
let `π_{2j}(M)` be finite for `1 ≤ j < n`. Then `(1 - t)ⁿ` divides `Θ_x - Θ_y` in `R(G) = ℤ[t, t⁻¹]`
(G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 365). -/
theorem one_sub_pow_dvd_of_finite_aux [PathConnectedSpace M] (hχ : Bijective χ) {n : ℕ}
    (hn : 1 ≤ n) (hM : ∀ j, 1 ≤ j → j < n → Finite (HomotopyGroup (Fin (2 * j)) M x)) :
    (1 - LaurentPolynomial.T 1) ^ n ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul («I» := J) (I' := IM) ∞
  have : T2Space G := .of_injective_continuous hχ.1 χ.continuous
  -- the action of the unit complex numbers
  have hb : Bijective (unitCharacter χ) := ⟨injective_unitCharacter hχ.1,
    surjective_unitOfCircle.comp hχ.2⟩
  let e := MulEquiv.ofBijective (unitCharacter χ) hb
  let e' := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_unitCharacter χ)
  have hw : Continuous (e.symm : UnitC →* G) := e'.symm.continuous
  let _ : MulAction UnitC M := .compHom M (e.symm : UnitC →* G)
  have : ContinuousSMul UnitC M := ⟨(hw.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨q, hq, F, hF, h0, h1⟩ := exists_joinedOverSphere_pow_of_finite (M := M) (x := x) (y := y)
    (fun c => hx _) (fun c => hy _) hn hM
  -- the action through the power map
  have hmul : ∀ g h : G, (g * h) ^ q = g ^ q * h ^ q := fun g h => hχ.1 (by
    rw [map_pow, map_mul, map_mul, map_pow, map_pow, mul_pow])
  let φ : G →* G := { toFun := fun g => g ^ q, map_one' := one_pow q, map_mul' := hmul }
  have : ContMDiffSMul J IM ∞ G (ActionThrough φ M) :=
    contMDiffSMul_actionThrough φ J IM (contMDiff_pow q)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let _ : MulAction G (CSphere (n + 1)) := .compHom _ (unitCharacter χ)
  have : ContinuousSMul G (CSphere (n + 1)) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  let D := tangentDifference J IM (M := ActionThrough φ M) (x := x) (y := y)
    (fun g => hx (φ g)) (fun g => hy (φ g))
  have hD : pointPullback ℂ G (CSphere (n + 1)) D = 0 :=
    pointPullback_tangentDifference_eq_zero_of_joinedOverSphere J χ IM (M := ActionThrough φ M)
      _ _ (fun _ _ => rfl) ⟨F, fun g v t => (hF (unitCharacter χ g) v t).trans (by
        change e.symm (e g ^ q) • F (v, t) = g ^ q • F (v, t)
        rw [← map_pow, e.symm_apply_apply]), h0, h1⟩
  have h2 : (1 - LaurentPolynomial.T 1) ^ (n + 1) ∣ (circleRepEquiv χ hχ).symm D := by
    rwa [← pointPullback_circleRepEquiv_eq_zero_iff χ (k := n) (fun _ _ => rfl) J hχ,
      AddEquiv.apply_symm_apply]
  refine one_sub_T_pow_dvd_of_substPow hq ?_
  convert h2 using 1
  refine eq_of_traceHom_laurentRep χ hχ.2 fun g => ?_
  have h3 : ∀ a, laurentRep χ ((circleRepEquiv χ hχ).symm a) = a :=
    (circleRepEquiv χ hχ).apply_symm_apply
  rw [h3, traceHom_tangentDifference_actionThrough, traceHom_laurentRep, eval₂_substPow, ← map_pow,
    ← map_pow, ← traceHom_laurentRep, h3]
  rfl

/-- **Theorem VI.11.8, first half.** Let `G` be isomorphic to the circle group by `χ`, let `x` and
`y` be fixed points of a smooth action on a connected manifold `M`, and let `π_i(M)` be finite for
all even `i` with `2 ≤ i ≤ 2n - 2`. Then `(1 - t)^{ω(n-1)}` divides `Θ_x - Θ_y` in
`R(G) = ℤ[t, t⁻¹]`, where `ω(j) = 2[j/2] + 2` and `t` is the representation `χ` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Theorem VI.11.8 (p. 366)). -/
theorem one_sub_pow_dvd_of_finite [PathConnectedSpace M] (hχ : Bijective χ) (n : ℕ)
    (hM : ∀ j, 1 ≤ j → j < n → Finite (HomotopyGroup (Fin (2 * j)) M x)) :
    (1 - LaurentPolynomial.T 1) ^ (2 * ((n - 1) / 2) + 2) ∣
      (circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy) := by
  have h := one_sub_pow_dvd_of_finite_aux J IM hx hy hχ (n := n - 1 + 1) (by omega)
    fun j h1 h2 => hM j h1 (by omega)
  rcases Nat.even_or_odd (n - 1 + 1) with hn | hn
  · refine (pow_dvd_pow _ ?_).trans h
    obtain ⟨m, hm⟩ := hn
    omega
  · refine (pow_dvd_pow _ ?_).trans
      (one_sub_T_pow_succ_dvd hn (invert_tangentDifference J IM hx hy hχ) h)
    omega

end Tangent

end TopComb
