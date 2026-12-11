module

public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# Cones on standard ball pairs (A4 for ball pairs)

The cone on a standard `(q, n)` ball pair from a cone-injective apex is a standard `(q+1, n+1)`
ball pair (`TopComb.IsStdBallPair.isStdBallPair_coneSet`, the content of `ConeStdBallPairStmt`).

## Route

* The model is the **half cross-polytope** `HB = crossBall (q+1) ∩ {x₀ ≥ 0}`. It is the cone from
  the vertex `e₀` on the equatorial disc `crossBall (q+1) ∩ {x₀ = 0} = 0 × crossBall q`.
* `HB` is a standard ball pair: it is the gauge body, centred at `½ e₀`, of an explicit PL gauge
  (a maximum of linear functionals), so `TopComb.exists_plGaugeChart` identifies it with
  `crossBall (q+1)`, preserving coordinate subspaces.
* `exists_plEquiv_coneSet_of_model` cones the standard chart of `(B, D)` from the equatorial
  disc onto `coneSet a B`. A cone point lies in the subcone `coneSet a D` exactly when the model
  cone point lies in `coordSub`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb

variable {q : ℕ}

/-! ### The half cross-polytope -/

/-- The half cross-polytope `crossBall (q+1) ∩ {x₀ ≥ 0}`. -/
def halfCrossBall (q : ℕ) : Set (Fin (q + 1) → ℝ) :=
  crossBall (q + 1) ∩ {x | 0 ≤ x 0}

/-- The equatorial disc `crossBall (q+1) ∩ {x₀ = 0}`. -/
def equatorDisc (q : ℕ) : Set (Fin (q + 1) → ℝ) :=
  crossBall (q + 1) ∩ {x | x 0 = 0}

/-- The pole `e₀`. -/
abbrev pole (q : ℕ) : Fin (q + 1) → ℝ := Pi.single 0 1

theorem image_consZero_crossBall : consZero q '' crossBall q = equatorDisc q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by rw [mem_crossBall, l1Norm_consZero]; exact hx, consZero_apply_zero x⟩
  · rintro ⟨hy, hy0⟩
    refine ⟨dropZero q y, ?_, consZero_dropZero hy0⟩
    rw [mem_crossBall, ← l1Norm_consZero, consZero_dropZero hy0]
    exact hy

/-- The equatorial disc is the model ball one dimension down, through `x ↦ (0, x)`. -/
def plEquivEquatorDisc (q : ℕ) : PLEquiv (crossBall q) (equatorDisc q) :=
  PLEquiv.ofInverse (consZero q) (dropZero q)
    (isPLOn_continuousAffineMap (consZero q).toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (dropZero q).toContinuousAffineMap _)
    (fun x hx => image_consZero_crossBall ▸ mem_image_of_mem _ hx)
    (fun y hy => by
      rw [← image_consZero_crossBall] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rwa [dropZero_consZero])
    (fun x _ => dropZero_consZero x)
    (fun y hy => consZero_dropZero hy.2)

theorem plEquivEquatorDisc_apply (x : crossBall q) :
    ((plEquivEquatorDisc q).toHomeomorph x : Fin (q + 1) → ℝ) = consZero q x :=
  rfl

/-- The half cross-polytope is the cone from `e₀` on the equatorial disc. -/
theorem halfCrossBall_eq_cone :
    halfCrossBall q = {z | ∃ y ∈ equatorDisc q, ∃ t ∈ Icc (0 : ℝ) 1,
      z = pole q + t • (y - pole q)} := by
  ext x
  constructor
  · rintro ⟨hx, hx0⟩
    have hx0 : 0 ≤ x 0 := hx0
    have hxl : |x 0| + ∑ i : Fin q, |x i.succ| ≤ 1 := by rw [← l1Norm_succ]; exact hx
    rw [abs_of_nonneg hx0] at hxl
    have hsum0 : 0 ≤ ∑ i : Fin q, |x i.succ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases h1 : x 0 = 1
    · refine ⟨0, ⟨by simp [mem_crossBall, l1Norm_zero], rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hrest : ∀ i : Fin q, x i.succ = 0 := by
        have hsum : ∑ i : Fin q, |x i.succ| = 0 := by linarith
        intro i
        exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hsum i
          (Finset.mem_univ i))
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [h1]
      · simp [hrest i, Fin.succ_ne_zero]
    · set t := 1 - x 0 with ht
      have ht0 : 0 < t := by
        have : x 0 ≤ 1 := by linarith
        rw [ht]
        exact sub_pos.2 (lt_of_le_of_ne this h1)
      set y := t⁻¹ • (x - x 0 • pole q) with hy
      have hy0 : y 0 = 0 := by simp [hy]
      have hysucc : ∀ i : Fin q, y i.succ = t⁻¹ * x i.succ := fun i => by
        simp [hy, Fin.succ_ne_zero]
      refine ⟨y, ⟨?_, hy0⟩, t, ⟨ht0.le, by rw [ht]; linarith⟩, ?_⟩
      · rw [mem_crossBall, l1Norm_succ, hy0, abs_zero, zero_add]
        simp only [hysucc, abs_mul, abs_of_pos (inv_pos.2 ht0)]
        rw [← Finset.mul_sum, inv_mul_le_iff₀ ht0, mul_one, ht]
        linarith
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hy0, pole,
            Pi.single_eq_same]
          rw [ht]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hysucc, pole,
            Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
          field_simp
          ring
  · rintro ⟨y, ⟨hy, hy0⟩, t, ⟨ht0, ht1⟩, rfl⟩
    have hy0 : y 0 = 0 := hy0
    have hyl : ∑ i : Fin q, |y i.succ| ≤ 1 := by
      have := mem_crossBall.1 hy
      rwa [l1Norm_succ, hy0, abs_zero, zero_add] at this
    refine ⟨?_, ?_⟩
    · rw [mem_crossBall, l1Norm_succ]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hy0, pole,
        Pi.single_eq_same, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
        sub_zero, zero_sub, mul_neg, mul_one]
      simp only [zero_add, abs_mul, abs_of_nonneg ht0]
      rw [← Finset.mul_sum, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + -t)]
      nlinarith
    · show 0 ≤ (pole q + t • (y - pole q)) 0
      simp [pole, hy0]
      linarith

/-! ### The half cross-polytope is a standard ball pair -/

/-- The gauge of `halfCrossBall q − ½ e₀`: `max (−2 x₀) (max_s (∑ ±xᵢ) / (1 − s₀/2))`. -/
def halfGauge (x : Fin (q + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Option (Fin (q + 1) → Bool))).sup' Finset.univ_nonempty fun j =>
    match j with
    | none => -2 * x 0
    | some s => (1 - (if s 0 then (1 : ℝ) else -1) / 2)⁻¹ * signLinear s x

/-- The functionals whose maximum is `halfGauge`. -/
def halfGaugeFun : Option (Fin (q + 1) → Bool) → (Fin (q + 1) → ℝ) →ᴬ[ℝ] ℝ
  | none => ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ)
      0).toContinuousAffineMap
  | some s => ((1 - (if s 0 then (1 : ℝ) else -1) / 2)⁻¹ • signLinear s).toContinuousAffineMap

theorem halfGauge_eq (x : Fin (q + 1) → ℝ) :
    halfGauge x = (Finset.univ : Finset (Option (Fin (q + 1) → Bool))).sup'
      Finset.univ_nonempty fun j => halfGaugeFun j x := by
  unfold halfGauge
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  rcases j with _ | s
  · simp [halfGaugeFun]
  · rfl

theorem signCoef_pos (s : Fin (q + 1) → Bool) : 0 < 1 - (if s 0 then (1 : ℝ) else -1) / 2 := by
  split_ifs <;> norm_num

theorem isPLOn_halfGauge : TauCeti.IsPLOn (halfGauge (q := q)) univ := by
  have h := isPiecewiseAffineOn_supAffine (E := Fin (q + 1) → ℝ) Finset.univ
    Finset.univ_nonempty halfGaugeFun
  exact h.isPLOn.congr fun x _ => halfGauge_eq x

theorem halfGauge_smul (t : ℝ) (x : Fin (q + 1) → ℝ) (ht : 0 ≤ t) :
    halfGauge (t • x) = t * halfGauge x := by
  have hlin : ∀ j, halfGaugeFun j (t • x) = t * halfGaugeFun j x := fun j => by
    rcases j with _ | s <;> simp [halfGaugeFun]
  rw [halfGauge_eq, halfGauge_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
  · rw [hlin j]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => halfGaugeFun j x)
      (Finset.mem_univ j)) ht
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun j => halfGaugeFun j x
    rw [hj, ← hlin j]
    exact Finset.le_sup' (fun j => halfGaugeFun j (t • x)) (Finset.mem_univ j)

theorem signLinear_le_l1Norm (s : Fin q → Bool) (x : Fin q → ℝ) : signLinear s x ≤ l1Norm x := by
  rw [l1Norm_eq_sup']
  exact Finset.le_sup' (fun ε => signLinear ε x) (Finset.mem_univ s)

theorem halfGauge_pos (x : Fin (q + 1) → ℝ) (hx : x ≠ 0) : 0 < halfGauge x := by
  have hl : 0 < l1Norm x := lt_of_le_of_ne (l1Norm_nonneg x)
    (Ne.symm (mt l1Norm_eq_zero_iff.1 hx))
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (q + 1) → Bool))
    fun ε => signLinear ε x
  rw [← l1Norm_eq_sup'] at hs
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun j => match j with
    | none => -2 * x 0
    | some s => (1 - (if s 0 then (1 : ℝ) else -1) / 2)⁻¹ * signLinear s x)
    (Finset.mem_univ (some s)))
  simp only
  rw [← hs]
  exact mul_pos (inv_pos.2 (signCoef_pos s)) hl

/-- The centre `½ e₀` of the half cross-polytope. -/
abbrev halfCentre (q : ℕ) : Fin (q + 1) → ℝ := (1 / 2 : ℝ) • pole q

theorem halfGauge_le_one_iff (x : Fin (q + 1) → ℝ) :
    halfGauge x ≤ 1 ↔ x + halfCentre q ∈ halfCrossBall q := by
  rw [halfGauge, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [crossBall_eq_setOf_forall]
      intro s
      have := h (some s)
      simp only at this
      rw [inv_mul_le_iff₀ (signCoef_pos s), mul_one] at this
      rw [signFunctional_apply]
      have hlin : signLinear s (x + halfCentre q) = signLinear s x +
          (if s 0 then (1 : ℝ) else -1) / 2 := by
        rw [map_add]
        congr 1
        simp only [signLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, halfCentre, pole, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
        simp
        split_ifs <;> norm_num
      have hs : signLinear s (x + halfCentre q) = ∑ i, (if s i then (1 : ℝ) else -1) *
          (x + halfCentre q) i := rfl
      rw [← hs, hlin]
      linarith
    · have := h none
      simp only at this
      show 0 ≤ (x + halfCentre q) 0
      simp [halfCentre, pole]
      linarith
  · rintro ⟨hc, h0⟩ j
    rcases j with _ | s
    · have h0 : 0 ≤ (x + halfCentre q) 0 := h0
      simp [halfCentre, pole] at h0
      simp only
      linarith
    · simp only
      rw [inv_mul_le_iff₀ (signCoef_pos s), mul_one]
      rw [crossBall_eq_setOf_forall] at hc
      have := hc s
      rw [signFunctional_apply] at this
      have hlin : signLinear s (x + halfCentre q) = signLinear s x +
          (if s 0 then (1 : ℝ) else -1) / 2 := by
        rw [map_add]
        congr 1
        simp only [signLinear, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, halfCentre, pole, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
        simp
        split_ifs <;> norm_num
      have hs : signLinear s (x + halfCentre q) = ∑ i, (if s i then (1 : ℝ) else -1) *
          (x + halfCentre q) i := rfl
      rw [← hs, hlin] at this
      linarith

/-- **The half cross-polytope pair is standard**: a PL homeomorphism `crossBall (q+1) ≅ halfCrossBall q`
preserving every coordinate subspace `coordSub (q+1) (n+1)`. -/
theorem exists_plEquiv_crossBall_half (q : ℕ) :
    ∃ e : PLEquiv (crossBall (q + 1)) (halfCrossBall q),
      ∀ n, e.MapsPair (coordSub (q + 1) (n + 1)) (coordSub (q + 1) (n + 1)) := by
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', -, hTL⟩ := exists_plGaugeChart
    (isPLOn_l1Norm (q := q + 1) univ) isPLOn_halfGauge
    (fun t x ht => by rw [l1Norm_smul, abs_of_nonneg ht])
    (fun t x ht => halfGauge_smul t x ht)
    (fun x hx => lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (mt l1Norm_eq_zero_iff.1 hx)))
    halfGauge_pos
  set c := halfCentre q
  have hcL : ∀ n, c ∈ coordSub (q + 1) (n + 1) := fun n =>
    smul_mem_coordSub _ (single_mem_coordSub (by simp) 1)
  have htr : ∀ (v : Fin (q + 1) → ℝ) (s : Set (Fin (q + 1) → ℝ)),
      TauCeti.IsPLOn (fun x : Fin (q + 1) → ℝ => x + v) s := fun v s =>
    isPLOn_continuousAffineMap ((ContinuousLinearMap.id ℝ _).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ v) s
  refine ⟨PLEquiv.ofInverse (fun x => T x + c) (fun z => T' (z - c))
    ((htr c univ).comp hT fun _ _ => mem_univ _)
    (hT'.comp ((htr (-c) _).congr fun z _ => sub_eq_add_neg z c) fun z hz => by
      show halfGauge (z - c) ≤ 1
      rw [halfGauge_le_one_iff, sub_add_cancel]
      exact hz)
    (fun x hx => by
      have := hTm hx
      show T x + c ∈ halfCrossBall q
      exact (halfGauge_le_one_iff _).1 this)
    (fun z hz => hT'm (show halfGauge (z - c) ≤ 1 by
      rw [halfGauge_le_one_iff, sub_add_cancel]; exact hz))
    (fun x hx => by simp only [add_sub_cancel_right]; exact hT'T hx)
    (fun z hz => by
      simp only
      rw [hTT' (show halfGauge (z - c) ≤ 1 by rw [halfGauge_le_one_iff, sub_add_cancel]; exact hz),
        sub_add_cancel]), fun n x => ?_⟩
  show T x + c ∈ coordSub (q + 1) (n + 1) ↔ (x : Fin (q + 1) → ℝ) ∈ coordSub (q + 1) (n + 1)
  rw [← hTL (n + 1) x x.2]
  constructor
  · intro h
    have := sub_mem_coordSub h (hcL n)
    rwa [add_sub_cancel_right] at this
  · intro h
    exact add_mem_coordSub h (hcL n)

/-! ### Cones on standard ball pairs -/

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A4 for ball pairs** (`ConeStdBallPairStmt`): the cone on a standard `(q, n)` ball pair
from a cone-injective apex is a standard `(q+1, n+1)` ball pair. -/
theorem IsStdBallPair.isStdBallPair_coneSet {n : ℕ} {B D : Set E} (h : IsStdBallPair q n B D)
    {a : E} (ha : IsConeInjective a B) :
    IsStdBallPair (q + 1) (n + 1) (coneSet a B) (coneSet a D) := by
  obtain ⟨hnq, hDB, e, he⟩ := h
  let g := (plEquivEquatorDisc q).symm.trans e
  have hg : ∀ y (hy : y ∈ equatorDisc q),
      ((g.toHomeomorph ⟨y, hy⟩ : E) ∈ D ↔ y ∈ coordSub (q + 1) (n + 1)) := fun y hy => by
    show (e.toHomeomorph ((plEquivEquatorDisc q).toHomeomorph.symm ⟨y, hy⟩) : E) ∈ D ↔ _
    rw [he]
    set x := (plEquivEquatorDisc q).toHomeomorph.symm ⟨y, hy⟩
    have hx : consZero q x = y := by
      have := (plEquivEquatorDisc q).toHomeomorph.apply_symm_apply ⟨y, hy⟩
      rw [← plEquivEquatorDisc_apply]
      exact congrArg Subtype.val this
    rw [← hx, consZero_mem_coordSub_iff]
  have hBd : IsCompact (equatorDisc q) := by
    rw [← image_consZero_crossBall]
    exact (isCompact_crossBall q).image (consZero q).continuous
  have hHBcell : IsConvexCell (halfCrossBall q) := by
    have : halfCrossBall q = crossBall (q + 1) ∩ {x | (-(ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (q + 1) => ℝ) 0)).toContinuousAffineMap x ≤ 0} := by
      ext x
      simp [halfCrossBall]
    rw [this]
    exact (isCell_crossBall _).inter (isConvexPolyhedron_setOf_le _)
  have hhPL : TauCeti.IsPLOn (fun z : Fin (q + 1) → ℝ => -z 0) univ :=
    (isPLOn_continuousAffineMap (-(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (q + 1) => ℝ) 0)).toContinuousAffineMap univ).congr fun z _ => by simp
  obtain ⟨Φ, hΦ⟩ := exists_plEquiv_coneSet_of_model (D := halfCrossBall q) (b := pole q)
    halfCrossBall_eq_cone hHBcell.isCompactPolyhedron hBd hhPL
    (fun y hy t _ => by
      have hy0 : y 0 = 0 := hy.2
      simp [pole, hy0]) g ha
  obtain ⟨eH, heH⟩ := exists_plEquiv_crossBall_half q
  -- `D` is nonempty
  have hD0 : (e.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : E) ∈ D :=
    (he _).2 zero_mem_coordSub
  refine ⟨Nat.succ_le_succ hnq, ?_, eH.trans Φ, fun x => ?_⟩
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    exact ⟨y, hDB hy, t, ht, rfl⟩
  show (Φ.toHomeomorph (eH.toHomeomorph x) : E) ∈ coneSet a D ↔ _
  rw [← heH n x]
  set z := eH.toHomeomorph x
  obtain ⟨y, hy, t, ht, hzy⟩ := halfCrossBall_eq_cone.subset z.2
  have hz : pole q + t • (y - pole q) ∈ halfCrossBall q := hzy ▸ z.2
  have hzz : z = ⟨_, hz⟩ := Subtype.ext hzy
  rw [hzz, hΦ y hy t ht hz]
  have hcoord : pole q + t • (y - pole q) ∈ coordSub (q + 1) (n + 1) ↔
      t = 0 ∨ y ∈ coordSub (q + 1) (n + 1) := by
    have hi : ∀ i : Fin (q + 1), n + 1 ≤ (i : ℕ) → (pole q + t • (y - pole q)) i = t * y i :=
      fun i hi => by
        have : i ≠ 0 := fun h => by subst h; simp at hi
        simp [pole, this]
    constructor
    · intro h
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr fun i hi' => by
          have := h i hi'
          rw [hi i hi'] at this
          exact (mul_eq_zero.1 this).resolve_left ht0
    · rintro (rfl | h) i hi'
      · rw [hi i hi', zero_mul]
      · rw [hi i hi', h i hi', mul_zero]
  rw [hcoord, ← hg y hy]
  constructor
  · rintro ⟨d, hd, s, hs, hEq⟩
    rcases ha _ (g.toHomeomorph ⟨y, hy⟩).2 _ (hDB hd) t ht s hs hEq with ⟨h0, -⟩ | ⟨-, hgd⟩
    · exact Or.inl h0
    · exact Or.inr (hgd ▸ hd)
  · rintro (rfl | hgD)
    · exact ⟨_, hD0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨_, hgD, t, ht, rfl⟩

end Cone

end TopComb
