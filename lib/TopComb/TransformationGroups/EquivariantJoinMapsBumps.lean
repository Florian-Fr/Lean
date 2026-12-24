module

public import TopComb.TransformationGroups.EquivariantJoinMapsBall

@[expose] public section

/-!
# Equivariant maps with a prescribed norm element as class

Let the finite group `G` act freely on the unit sphere of `ℂⁿ`, `n ≥ 1`, through an injective
homomorphism `u : G → S¹`, and let `x` be a fixed point of an action of `G` on `M`.

`TopComb.exists_equivariant_norm`: for each `a ∈ π_{2n}(M, x)` there is an equivariant map
`ℂⁿ → M`, constant with value `x` outside the unit ball and near the origin, whose class is
`∏_{g ∈ G} g a`. The map is the union of the translates of a representative of `a` with support in a
small ball. This is the change of an equivariant map on the interior of a free orbit of cells in the
obstruction theory for G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.10.2 (p. 355).
-/

noncomputable section

open Metric Set Topology unitInterval WithLp

namespace TopComb

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {x : M} {n : ℕ}

instance nontrivial_fin_two_mul (n : ℕ) : Nontrivial (Fin (2 * (n + 1))) :=
  Fin.nontrivial_iff_two_le.2 (by omega)

omit [MulAction G M] [ContinuousConstSMul G M] in
/-- Each class has a representative with support in a small ball around a point `b` with first
coordinate `r > 0` and other coordinates `0`; the ball is so small that its images under given
rotations lie in the half space `Re v₀ ≤ c`, and it lies itself in the half space `Re v₀ > c`. -/
theorem exists_small_support [Finite G] (u : G →* UnitC) (hu : Function.Injective u)
    (a : HomotopyGroup (Fin (2 * (n + 1))) M x) :
    ∃ (l : C(EuclideanSpace ℂ (Fin (n + 1)), M)) (hl : NullOutside x l) (c δ : ℝ),
      (complexCoord (n + 1)).cls l hl = a ∧ -1 ≤ c ∧ c ≤ 1 ∧ 0 < δ ∧
      (∀ v, ‖v‖ ≤ δ → l v = x) ∧ (∀ v, (v 0).re ≤ c → l v = x) ∧
      ∀ g, g ≠ 1 → ∀ v, c ≤ (((u g : UnitC) : ℂ) * v 0).re → l v = x := by
  set κ := complexCoord (n + 1)
  obtain ⟨l₀, hl₀, rfl⟩ := κ.exists_cls_eq a
  obtain ⟨R, hR, hκ⟩ := κ.exists_norm_le
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  -- the real parts of the rotations are bounded away from `1`
  obtain ⟨d, hd0, hd1, hd⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ g, g ≠ 1 → ((u g : UnitC) : ℂ).re ≤ 1 - d := by
    have h1 : ∀ g, g ≠ 1 → 0 < 1 - ((u g : UnitC) : ℂ).re := fun g hg => by
      have h2 : ‖((u g : UnitC) : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 (u g).2
      refine sub_pos.2 (lt_of_le_of_ne ((Complex.re_le_norm _).trans h2.le) fun h => hg (hu ?_))
      rw [map_one]
      refine Subtype.ext ?_
      have h3 : ((u g : UnitC) : ℂ).im = 0 := by
        have h4 := Complex.sq_norm_sub_sq_re ((u g : UnitC) : ℂ)
        rw [h2, h] at h4
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact Complex.ext h h3
    classical
    obtain ⟨g₀, hg₀⟩ := Finite.exists_min fun g : G =>
      if g = 1 then (1 : ℝ) else 1 - ((u g : UnitC) : ℂ).re
    refine ⟨if g₀ = 1 then (1 : ℝ) else 1 - ((u g₀ : UnitC) : ℂ).re, ?_, ?_, fun g hg => ?_⟩
    · split_ifs with h
      · exact one_pos
      · exact h1 _ h
    · exact (hg₀ 1).trans_eq (ite_eq_left rfl)
    · have h2 := (hg₀ g).trans_eq (ite_eq_right hg)
      linarith
  have hd6 : 0 < d / 6 := by linarith
  set j : Fin (2 * (n + 1)) := finProdFinEquiv (0, 0)
  set j' : Fin (2 * (n + 1)) := finProdFinEquiv (1, 0)
  have hjj : j' ≠ j := fun h => by simpa using finProdFinEquiv.injective h
  let e : Fin (2 * (n + 1)) → ℝ := Pi.single j 1
  have he : ‖e‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hA0 : Continuous fun p : I × EuclideanSpace ℂ (Fin (n + 1)) =>
      κ.equiv.symm ((1 - (p.1 : ℝ) * (1 - d / 6))⁻¹ •
        (R • κ.equiv p.2 - ((p.1 : ℝ) / 2) • e)) := by
    have h1 : Continuous fun p : I × EuclideanSpace ℂ (Fin (n + 1)) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × EuclideanSpace ℂ (Fin (n + 1)) => κ.equiv p.2 :=
      κ.equiv.continuous.comp continuous_snd
    refine κ.equiv.symm.continuous.comp (Continuous.smul (Continuous.inv₀
      (continuous_const.sub (h1.mul continuous_const)) fun p => ?_) (by fun_prop))
    refine ne_of_gt (show 0 < 1 - (p.1 : ℝ) * (1 - d / 6) from ?_)
    nlinarith [p.1.2.1, p.1.2.2]
  let A : C(I × EuclideanSpace ℂ (Fin (n + 1)), EuclideanSpace ℂ (Fin (n + 1))) :=
    ⟨fun p => κ.equiv.symm ((1 - (p.1 : ℝ) * (1 - d / 6))⁻¹ •
      (R • κ.equiv p.2 - ((p.1 : ℝ) / 2) • e)), hA0⟩
  have hA : ∀ (t : I) v, A (t, v) = κ.equiv.symm ((1 - (t : ℝ) * (1 - d / 6))⁻¹ •
      (R • κ.equiv v - ((t : ℝ) / 2) • e)) := fun _ _ => rfl
  -- the value is `x` if the vector `R κ v - (t / 2) e` has norm at least `1 - t (1 - d / 6)`
  have hx : ∀ (t : I) v, 1 - (t : ℝ) * (1 - d / 6) ≤ ‖R • κ.equiv v - ((t : ℝ) / 2) • e‖ →
      l₀ (A (t, v)) = x := fun t v h => by
    have h2 : 0 < 1 - (t : ℝ) * (1 - d / 6) := by nlinarith [t.2.1, t.2.2]
    refine hl₀ _ ?_
    rw [hA]
    refine κ.one_le_norm_symm ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2]
    exact (one_le_inv_mul₀ h2).2 h
  have hR1 : ∀ v, ‖R • κ.equiv v‖ = R * ‖κ.equiv v‖ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
  have hn : ∀ (t : I) v, ‖R • κ.equiv v‖ - (t : ℝ) / 2 ≤
      ‖R • κ.equiv v - ((t : ℝ) / 2) • e‖ := fun t v => by
    have h := norm_sub_norm_le (R • κ.equiv v) (((t : ℝ) / 2) • e)
    rwa [norm_smul ((t : ℝ) / 2), he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [t.2.1])] at h
  have hA1 : ∀ (t : I) v, 1 ≤ ‖v‖ → l₀ (A (t, v)) = x := fun t v hv => by
    refine hx t v (le_trans ?_ (hn t v))
    rw [hR1]
    nlinarith [hκ v, t.2.1, t.2.2]
  let l : C(EuclideanSpace ℂ (Fin (n + 1)), M) := l₀.comp (A.comp ⟨fun v => (1, v), by fun_prop⟩)
  have hl : NullOutside x l := fun v hv => hA1 1 v hv
  have hz : ∀ v, d / 6 ≤ ‖R • κ.equiv v - ((1 : ℝ) / 2) • e‖ → l v = x := fun v h => by
    refine hx 1 v ?_
    rw [Icc.coe_one]
    linarith
  -- the coordinates
  have hc : ∀ v i, |(R • κ.equiv v - ((1 : ℝ) / 2) • e) i| ≤
      ‖R • κ.equiv v - ((1 : ℝ) / 2) • e‖ := fun v i =>
    norm_le_pi_norm (R • κ.equiv v - ((1 : ℝ) / 2) • e) i
  have hre : ∀ v, (R • κ.equiv v - ((1 : ℝ) / 2) • e) j = R * (v 0).re - 1 / 2 := fun v => by
    change R * κ.equiv v j - 1 / 2 * e j = _
    rw [complexCoord_re, show e j = 1 from Pi.single_eq_same _ _, mul_one]
  have him : ∀ v, (R • κ.equiv v - ((1 : ℝ) / 2) • e) j' = R * (v 0).im := fun v => by
    change R * κ.equiv v j' - 1 / 2 * e j' = _
    rw [complexCoord_im, show e j' = 0 from Pi.single_eq_of_ne hjj _, mul_zero, sub_zero]
  have hcR : (1 / 2 - d / 6) / R ≤ 1 := (div_le_one hR0).2 (by linarith)
  have hcR' : 0 ≤ (1 / 2 - d / 6) / R := div_nonneg (by linarith) hR0.le
  refine ⟨l, hl, (1 / 2 - d / 6) / R, 1 / (4 * R), ?_, by linarith, hcR, by positivity,
    fun v hv => hz v ?_, fun v hv => hz v ?_, fun g hg v hv => hz v ?_⟩
  · refine (κ.cls_eq_of_nullHomotopic hl₀ hl ?_).symm
    refine (hl₀.nullHomotopic_scale hR (l₁ := l₀.comp ⟨fun v => R • v, by fun_prop⟩)
      fun _ => rfl).trans (nullHomotopic_comp l₀ A hA1 (fun v => ?_) fun v => rfl)
    rw [hA, Icc.coe_zero, zero_mul, sub_zero, inv_one, one_smul, zero_div, zero_smul, sub_zero,
      ← map_smul, κ.equiv.symm_apply_apply]
    rfl
  · have h2 := norm_sub_norm_le (((1 : ℝ) / 2) • e) (R • κ.equiv v)
    rw [norm_smul, he, norm_sub_rev, hR1] at h2
    have h3 : R * ‖κ.equiv v‖ ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left ((κ.norm_le v).trans hv) hR0.le).trans_eq ?_
      field_simp
    norm_num at h2
    linarith
  · refine le_trans ?_ (hc v j)
    rw [hre]
    have h2 : (v 0).re * R ≤ 1 / 2 - d / 6 := (le_div_iff₀ hR0).1 hv
    exact le_abs.2 (.inr (by linarith))
  · by_contra! h
    have h1 := abs_lt.1 ((hc v j).trans_lt h)
    have h2 := abs_lt.1 ((hc v j').trans_lt h)
    rw [hre] at h1
    rw [him] at h2
    have h3 : 1 / 2 - d / 6 ≤ (((u g : UnitC) : ℂ) * v 0).re * R := (div_le_iff₀ hR0).1 hv
    rw [Complex.mul_re] at h3
    have h4 := hd g hg
    have h5 := abs_le.1 ((Complex.abs_im_le_norm ((u g : UnitC) : ℂ)).trans_eq
      (mem_sphere_zero_iff_norm.1 (u g).2))
    generalize ((u g : UnitC) : ℂ).re = p at *
    generalize ((u g : UnitC) : ℂ).im = q at *
    have h6 : p * (R * (v 0).re) ≤ (1 - d) * (R * (v 0).re) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h7 : (1 - d) * (R * (v 0).re) ≤ (1 - d) * (1 / 2 + d / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h8 : -(q * (R * (v 0).im)) ≤ d / 6 := by
      have h9 : |q * (R * (v 0).im)| ≤ 1 * (d / 6) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 h5) (abs_le.2 ⟨h2.1.le, h2.2.le⟩) (abs_nonneg _) zero_le_one
      linarith [neg_abs_le (q * (R * (v 0).im))]
    nlinarith

/-- **Equivariant maps with a norm element as class.** Let the finite group `G` act on `ℂⁿ`,
`n ≥ 1`, through an injective homomorphism `u : G → S¹`, and let `x` be a fixed point of the action
of `G` on `M`. For each `a ∈ π_{2n}(M, x)` there is an equivariant map `ℂⁿ → M`, constant with value
`x` outside the unit ball and near the origin, whose class is `∏_{g ∈ G} g a`. -/
theorem exists_equivariant_norm [Fintype G] (u : G →* UnitC) (hu : Function.Injective u)
    (hx : ∀ g : G, g • x = x) (a : HomotopyGroup (Fin (2 * (n + 1))) M x) :
    ∃ (l : C(EuclideanSpace ℂ (Fin (n + 1)), M)) (hl : NullOutside x l),
      (complexCoord (n + 1)).cls l hl = ∏ g, smulHom _ hx g a ∧
      (∀ g v, l (((u g : UnitC) : ℂ) • v) = g • l v) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖v‖ ≤ δ → l v = x := by
  classical
  obtain ⟨l, hl, c, δ, rfl, hc, hc', hδ, h1, h2, h3⟩ := exists_small_support u hu a
  set κ := complexCoord (n + 1)
  have hinv : ∀ g h (v : EuclideanSpace ℂ (Fin (n + 1))),
      ((u g⁻¹ : UnitC) : ℂ) • ((u h : UnitC) : ℂ) • v = ((u (g⁻¹ * h) : UnitC) : ℂ) • v :=
    fun g h v => by rw [map_mul, Metric.unitSphere.coe_mul, mul_smul]
  have hnorm : ∀ g (v : EuclideanSpace ℂ (Fin (n + 1))), ‖((u g : UnitC) : ℂ) • v‖ = ‖v‖ :=
    fun g v => by rw [norm_smul, mem_sphere_zero_iff_norm.1 (u g).2, one_mul]
  -- the union of the translates with indices in `s`
  have key : ∀ s : Finset G, ∃ (U : C(EuclideanSpace ℂ (Fin (n + 1)), M)) (hU : NullOutside x U),
      κ.cls U hU = ∏ g ∈ s, smulHom _ hx g (κ.cls l hl) ∧
      (∀ v, (∀ g ∈ s, l (((u g⁻¹ : UnitC) : ℂ) • v) = x) → U v = x) ∧
      ∀ v, ∀ g ∈ s, l (((u g⁻¹ : UnitC) : ℂ) • v) ≠ x →
        U v = g • l (((u g⁻¹ : UnitC) : ℂ) • v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨.const _ x, fun _ _ => rfl, by rw [Finset.prod_empty]; exact κ.cls_const _,
        fun _ _ => rfl, fun v g hg => absurd hg (Finset.notMem_empty g)⟩
    | insert g s hg ih =>
      obtain ⟨U, hU, h4, h5, h6⟩ := ih
      let w : EuclideanSpace ℂ (Fin (n + 1)) → ℝ := fun v => (((u g⁻¹ : UnitC) : ℂ) * v 0).re
      have hw : Continuous w := by
        have h7 : Continuous fun v : EuclideanSpace ℂ (Fin (n + 1)) => v 0 :=
          PiLp.continuous_apply 2 _ 0
        fun_prop
      -- the two pieces are constant on the hyperplane
      have h7 : ∀ v, w v ≤ c → l (((u g⁻¹ : UnitC) : ℂ) • v) = x := fun v hv => h2 _ hv
      have h8 : ∀ v, c ≤ w v → U v = x := fun v hv => h5 v fun h hh => by
        refine h3 (g⁻¹ * h) (fun h9 => hg (inv_mul_eq_one.1 h9 ▸ hh)) _ ?_
        have h9 : ((u (g⁻¹ * h) : UnitC) : ℂ) * (((u h⁻¹ : UnitC) : ℂ) • v) 0 =
            ((u g⁻¹ : UnitC) : ℂ) * v 0 := by
          change _ * (((u h⁻¹ : UnitC) : ℂ) * v 0) = _
          rw [← mul_assoc, ← Metric.unitSphere.coe_mul, ← map_mul, mul_assoc, mul_inv_cancel,
            mul_one]
        rwa [h9]
      let W : C(EuclideanSpace ℂ (Fin (n + 1)), M) :=
        ⟨fun v => if c ≤ w v then g • l (((u g⁻¹ : UnitC) : ℂ) • v) else U v, by
          refine Continuous.if_le ?_ U.continuous continuous_const hw fun v hv => ?_
          · exact (l.continuous.comp (by fun_prop)).const_smul g
          · rw [h7 v hv.ge, h8 v hv.le, hx]⟩
      have hW1 : ∀ v, c ≤ w v → W v = g • l (((u g⁻¹ : UnitC) : ℂ) • v) :=
        fun v hv => ite_eq_left hv
      have hW2 : ∀ v, w v ≤ c → W v = U v := fun v hv => by
        rcases hv.eq_or_lt with h9 | h9
        · rw [hW1 v h9.ge, h7 v h9.le, h8 v h9.ge, hx]
        · exact ite_eq_right (not_le.2 h9)
      have hW : NullOutside x W := fun v hv => by
        rcases le_total c (w v) with h9 | h9
        · rw [hW1 v h9, hl _ (hv.trans_eq (hnorm _ v).symm), hx]
        · rw [hW2 v h9, hU v hv]
      refine ⟨W, hW, ?_, fun v hv => ?_, fun v h hh hv => ?_⟩
      · let r : C(EuclideanSpace ℂ (Fin (n + 1)), EuclideanSpace ℂ (Fin (n + 1))) :=
          ⟨fun v => ((u g : UnitC) : ℂ) • v, by fun_prop⟩
        have hr : ∀ v, w (r v) = (v 0).re := fun v => by
          change (((u g⁻¹ : UnitC) : ℂ) * (((u g : UnitC) : ℂ) * v 0)).re = _
          rw [← mul_assoc, ← Metric.unitSphere.coe_mul, ← map_mul, inv_mul_cancel, map_one,
            Metric.unitSphere.coe_one, one_mul]
        have hr' : ∀ v, ((u g⁻¹ : UnitC) : ℂ) • r v = v := fun v => by
          refine (hinv g g v).trans ?_
          rw [inv_mul_cancel, map_one, Metric.unitSphere.coe_one, one_smul]
        have hnull : ∀ {l' : C(EuclideanSpace ℂ (Fin (n + 1)), M)}, NullOutside x l' →
            NullOutside x (l'.comp r) := fun h v hv => h _ (hv.trans_eq (hnorm g v).symm)
        let gl : C(EuclideanSpace ℂ (Fin (n + 1)), M) :=
          ⟨fun v => g • l v, l.continuous.const_smul g⟩
        have hgl : NullOutside x gl := fun v hv => (congrArg (g • ·) (hl v hv)).trans (hx g)
        rw [Finset.prod_insert hg, ← h4,
          κ.cls_eq_of_nullHomotopic hW (hnull hW) (hW.nullHomotopic_rotate (u g) fun _ => rfl),
          κ.cls_eq_of_nullHomotopic hU (hnull hU) (hU.nullHomotopic_rotate (u g) fun _ => rfl)]
        have e : ∀ v, κ.equiv v (finProdFinEquiv (0, 0)) = w (r v) := fun v => by
          rw [hr, complexCoord_re]
        refine (κ.cls_union (hnull hW) (hnull hU) hgl (finProdFinEquiv (0, 0)) hc hc'
          (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_).trans ?_
        · exact hW2 _ ((e v).symm.trans_le hv)
        · refine (hW1 _ (hv.trans_eq (e v))).trans ?_
          rw [hr']
          rfl
        · exact h8 _ (hv.trans_eq (e v))
        · refine (congrArg (g • ·) (h2 v ?_)).trans (hx g)
          rwa [complexCoord_re] at hv
        · rw [κ.mapHom_cls ⟨fun z => g • z, continuous_const_smul g⟩ (hx g) hl hgl fun _ => rfl]
          rfl
      · rcases le_total c (w v) with h9 | h9
        · rw [hW1 v h9, hv g (Finset.mem_insert_self _ _), hx]
        · rw [hW2 v h9, h5 v fun h hh => hv h (Finset.mem_insert_of_mem hh)]
      · rcases Finset.mem_insert.1 hh with rfl | hh
        · exact hW1 v (le_of_not_ge fun h9 => hv (h7 v h9))
        · have h9 := h6 v h hh hv
          rcases le_total c (w v) with h10 | h10
          · refine absurd ((h8 v h10).symm.trans h9) fun h11 => hv ?_
            exact smul_left_cancel h ((h11.symm).trans (hx h).symm)
          · rw [hW2 v h10, h9]
  obtain ⟨U, hU, h4, h5, h6⟩ := key Finset.univ
  refine ⟨U, hU, h4, fun g v => ?_, δ, hδ, fun v hv => h5 v fun g _ => h1 _ ?_⟩
  · have h7 : ∀ h, ((u (g * h)⁻¹ : UnitC) : ℂ) • ((u g : UnitC) : ℂ) • v =
        ((u h⁻¹ : UnitC) : ℂ) • v := fun h => by
      rw [hinv, mul_inv_rev, inv_mul_cancel_right]
    by_cases h8 : ∃ h, l (((u h⁻¹ : UnitC) : ℂ) • v) ≠ x
    · obtain ⟨h, hh⟩ := h8
      rw [h6 v h (Finset.mem_univ _) hh, h6 _ (g * h) (Finset.mem_univ _) (by rwa [h7]), h7,
        mul_smul]
    · push Not at h8
      rw [h5 v fun h _ => h8 h, hx, h5 _ fun h _ => ?_]
      have h9 := h7 (g⁻¹ * h)
      rw [mul_inv_cancel_left] at h9
      rw [h9, h8]
  · rwa [hnorm]

end TopComb
