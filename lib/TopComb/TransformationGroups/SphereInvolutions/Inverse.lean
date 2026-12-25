module

public import TopComb.TransformationGroups.SphereInvolutions.Mirror
public import TopComb.TransformationGroups.SphereInvolutions.ZeroCriterion

/-!
# Inverses

The connected sum of an object and its opposite is the restriction of a smooth involution of the
disc (Bredon, *Introduction to Compact Transformation Groups*, p. 339). For a long involution `t`
the disc is parametrized by chords `(v, s) ↦ (h(v) s, 2 a(v) h(v) v)`, `|s| ≤ 1`, and the involution
of the disc is `(v, s) ↦ (t v, s)`.

* `TopComb.chord`: the parametrization by chords;
* `TopComb.SphereInvolution.extendsOverDisc_double`: the double of a long involution extends over
  the disc;
* `TopComb.SphereInvolution.IsSum.lEquivalent_linear_of_neg`: `A # (-A)` represents zero.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n k : ℕ}

/-- The last `n` coordinates of a vector of `ℝⁿ⁺¹`. -/
def tailVec (y : Euc (n + 1)) : Euc n := WithLp.toLp 2 fun i => y i.succ

theorem contDiff_tailVec : ContDiff ℝ ∞ (tailVec (n := n)) :=
  contDiff_euclidean.2 fun i => (EuclideanSpace.proj i.succ : Euc (n + 1) →L[ℝ] ℝ).contDiff

theorem norm_sq_eq_tailVec (y : Euc (n + 1)) : ‖y‖ ^ 2 = y 0 ^ 2 + ‖tailVec y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

theorem euc_ext {y z : Euc (n + 1)} (h₀ : y 0 = z 0) (h : tailVec y = tailVec z) : y = z := by
  ext i
  refine Fin.cases h₀ (fun i => ?_) i
  exact congrArg (fun v : Euc n => v i) h

/-- Half of the length of the chord with parameter `v`. -/
def chordHeight (v : Euc n) : ℝ := (1 + 2 * ‖v‖ ^ 2)⁻¹

theorem chordHeight_pos (v : Euc n) : 0 < chordHeight v := by
  rw [chordHeight]
  positivity

/-- **The parametrization by chords** `(v, s) ↦ (h(v) s, 2 a(v) h(v) v)`, `a(v)² = 1 + |v|²`. -/
def chord (n : ℕ) (p : Euc n × ℝ) : Euc (n + 1) :=
  WithLp.toLp 2 (Fin.cons (chordHeight p.1 * p.2) fun i =>
    2 * √(1 + ‖p.1‖ ^ 2) * chordHeight p.1 * p.1 i)

theorem chord_zero (p : Euc n × ℝ) : chord n p 0 = chordHeight p.1 * p.2 := rfl

theorem tailVec_chord (p : Euc n × ℝ) :
    tailVec (chord n p) = (2 * √(1 + ‖p.1‖ ^ 2) * chordHeight p.1) • p.1 := rfl

theorem norm_tailVec_chord (p : Euc n × ℝ) :
    ‖tailVec (chord n p)‖ ^ 2 = 1 - chordHeight p.1 ^ 2 := by
  have h1 : (0 : ℝ) < 1 + 2 * ‖p.1‖ ^ 2 := by positivity
  rw [tailVec_chord, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), chordHeight]
  field_simp
  ring

theorem norm_chord_sq (p : Euc n × ℝ) :
    ‖chord n p‖ ^ 2 = 1 + chordHeight p.1 ^ 2 * (p.2 ^ 2 - 1) := by
  rw [norm_sq_eq_tailVec, norm_tailVec_chord, chord_zero]
  ring

theorem contDiff_chord : ContDiff ℝ ∞ (chord n) := by
  have h1 : ContDiff ℝ ∞ fun p : Euc n × ℝ => ‖p.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun p : Euc n × ℝ => chordHeight p.1 :=
    (contDiff_const.add (contDiff_const.mul h1)).inv fun p => by positivity
  refine contDiff_euclidean.2 fun i => ?_
  refine Fin.cases (h2.mul contDiff_snd) (fun i => ?_) i
  exact ((contDiff_const.mul ((contDiff_const.add h1).sqrt fun p => by positivity)).mul h2).mul
    ((EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff.comp contDiff_fst)

/-- The height of the sphere over a point of the ball. -/
def hemiHeight (y : Euc (n + 1)) : ℝ := √(1 - ‖tailVec y‖ ^ 2)

/-- The inverse of the parametrization by chords. -/
def chordInv (n : ℕ) (y : Euc (n + 1)) : Euc n × ℝ :=
  ((√(2 * hemiHeight y * (1 + hemiHeight y)))⁻¹ • tailVec y, y 0 / hemiHeight y)

theorem chordInv_chord (p : Euc n × ℝ) : chordInv n (chord n p) = p := by
  have hh := chordHeight_pos p.1
  have h1 : hemiHeight (chord n p) = chordHeight p.1 := by
    rw [hemiHeight, norm_tailVec_chord, sub_sub_cancel, Real.sqrt_sq hh.le]
  have h2 : √(2 * chordHeight p.1 * (1 + chordHeight p.1)) =
      2 * √(1 + ‖p.1‖ ^ 2) * chordHeight p.1 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h3 : √(1 + ‖p.1‖ ^ 2) * √(1 + ‖p.1‖ ^ 2) = 1 + ‖p.1‖ ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have h4 : chordHeight p.1 * (1 + 2 * ‖p.1‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination -4 * chordHeight p.1 ^ 2 * h3 - 2 * chordHeight p.1 * h4
  refine Prod.ext ?_ ?_
  · change (√(2 * hemiHeight (chord n p) * (1 + hemiHeight (chord n p))))⁻¹ • _ = p.1
    rw [h1, h2, tailVec_chord]
    exact inv_smul_smul₀ (by positivity) _
  · change chord n p 0 / hemiHeight (chord n p) = p.2
    rw [h1, chord_zero, mul_div_cancel_left₀ _ hh.ne']

theorem capHeight_pos {y : Euc (n + 1)} (hy : ‖tailVec y‖ < 1) : 0 < hemiHeight y :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg (tailVec y)])

theorem chord_chordInv {y : Euc (n + 1)} (hy : ‖tailVec y‖ < 1) : chord n (chordInv n y) = y := by
  have hq := capHeight_pos hy
  set q := hemiHeight y with hqdef
  have hq2 : ‖tailVec y‖ ^ 2 = 1 - q ^ 2 := by
    rw [hqdef, hemiHeight, Real.sq_sqrt (by nlinarith [norm_nonneg (tailVec y)])]
    ring
  set c := √(2 * q * (1 + q)) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * q * (1 + q) := Real.sq_sqrt (by positivity)
  have h1 : ‖c⁻¹ • tailVec y‖ ^ 2 = (1 - q) / (2 * q) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hc2, hq2]
    field_simp
    ring
  have h2 : chordHeight (c⁻¹ • tailVec y) = q := by
    rw [chordHeight, h1]
    field_simp
    ring
  have h3 : 2 * √(1 + ‖c⁻¹ • tailVec y‖ ^ 2) * q = c := by
    rw [hc, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have h4 := Real.mul_self_sqrt (show 0 ≤ 1 + ‖c⁻¹ • tailVec y‖ ^ 2 by positivity)
    have h5 : ‖c⁻¹ • tailVec y‖ ^ 2 * (2 * q) = 1 - q := by rw [h1]; field_simp
    linear_combination -4 * q ^ 2 * h4 - 2 * q * h5
  refine euc_ext ?_ ?_
  · change chordHeight (c⁻¹ • tailVec y) * (y 0 / q) = y 0
    rw [h2, mul_div_cancel₀ _ hq.ne']
  · rw [tailVec_chord]
    change (2 * √(1 + ‖c⁻¹ • tailVec y‖ ^ 2) * chordHeight (c⁻¹ • tailVec y)) • c⁻¹ • tailVec y = _
    rw [h2, h3, smul_inv_smul₀ hc0.ne']

theorem isLocalDiffeomorph_chord :
    IsLocalDiffeomorph 𝓘(ℝ, Euc n × ℝ) (𝓡 (n + 1)) ∞ (chord n) := fun p =>
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toFun := chord n
      invFun := chordInv n
      source := univ
      target := {y | ‖tailVec y‖ < 1}
      map_source' := fun p _ => by
        have h1 := norm_tailVec_chord p
        have h2 := chordHeight_pos p.1
        exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by rw [h1]; nlinarith)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => chordInv_chord p
      right_inv' := fun _ hy => chord_chordInv hy
      open_source := isOpen_univ
      open_target := isOpen_lt contDiff_tailVec.continuous.norm continuous_const
      contMDiffOn_toFun := contDiff_chord.contMDiff.contMDiffOn
      contMDiffOn_invFun := fun y hy => by
        have hq := capHeight_pos hy
        have h1 : ContDiffAt ℝ ∞ (hemiHeight (n := n)) y :=
          (contDiffAt_const.sub ((contDiff_tailVec.norm_sq ℝ).contDiffAt)).sqrt
            (Real.sqrt_pos.1 hq).ne'
        have h2 : ContDiffAt ℝ ∞ (fun y : Euc (n + 1) =>
            (√(2 * hemiHeight y * (1 + hemiHeight y)))⁻¹) y :=
          (((contDiffAt_const.mul h1).mul (contDiffAt_const.add h1)).sqrt (by positivity)).inv
            (by positivity)
        exact ((h2.smul contDiff_tailVec.contDiffAt).prodMk
          ((EuclideanSpace.proj 0 : Euc (n + 1) →L[ℝ] ℝ).contDiff.contDiffAt.div h1
            hq.ne')).contMDiffAt.contMDiffWithinAt }) (mem_univ p) fun _ _ => rfl

/-! ### The involution of the disc -/

/-- The norm of the parameter of the ball. -/
theorem norm_ballParam_sq (v : Euc n) :
    ‖ballParam 0 1 v‖ ^ 2 = ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2)⁻¹ := by
  rw [ballParam_apply 0 one_pos, zero_add, one_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt (by positivity), mul_comm]

/-- The lower end of the chord with parameter `v`. -/
theorem coe_innerChart (v : Euc n) : (innerChart n v : Euc (n + 1)) = chord n (v, -1) := by
  have h1 : (0 : ℝ) < 1 + 2 * ‖v‖ ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  refine euc_ext ?_ ?_
  · change (‖ballParam 0 1 v‖ ^ 2 - 1) * (‖ballParam 0 1 v‖ ^ 2 + 1)⁻¹ = chordHeight v * -1
    rw [norm_ballParam_sq, chordHeight]
    field_simp
    ring
  · ext i
    change 2 * ballParam 0 1 v i * (‖ballParam 0 1 v‖ ^ 2 + 1)⁻¹ =
      2 * √(1 + ‖v‖ ^ 2) * chordHeight v * v i
    have h3 : ballParam 0 1 v i = (√(1 + ‖v‖ ^ 2))⁻¹ * v i := by
      rw [ballParam_apply 0 one_pos, zero_add, one_smul]
      rfl
    have h4 : (√(1 + ‖v‖ ^ 2))⁻¹ * (1 + ‖v‖ ^ 2) = √(1 + ‖v‖ ^ 2) :=
      (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 h2).ne').2 (Real.mul_self_sqrt h2.le).symm
    have h5 : (‖v‖ ^ 2 * (1 + ‖v‖ ^ 2)⁻¹ + 1)⁻¹ = (1 + ‖v‖ ^ 2) * (1 + 2 * ‖v‖ ^ 2)⁻¹ := by
      field_simp
      ring
    rw [h3, norm_ballParam_sq, chordHeight, h5]
    linear_combination 2 * v i * (1 + 2 * ‖v‖ ^ 2)⁻¹ * h4

/-- The upper end of a chord. -/
theorem coe_outerChart (v : Euc n) :
    (outerChart n v : Euc (n + 1)) = chord n (reflectFirst n v, 1) := by
  have h1 : (outerChart n v : Euc (n + 1)) = rot n (innerChart n v) := rfl
  have h2 := coe_innerChart v
  have h3 : chordHeight (reflectFirst n v) = chordHeight v := by
    rw [chordHeight, norm_reflectFirst, chordHeight]
  refine euc_ext ?_ ?_
  · rw [h1, coe_rot_zero, h2, chord_zero, chord_zero, h3]
    ring
  · ext i
    change (outerChart n v : Euc (n + 1)) i.succ = 2 * √(1 + ‖reflectFirst n v‖ ^ 2) *
      chordHeight (reflectFirst n v) * reflectFirst n v i
    rw [h1, coe_rot_succ, h2, h3, norm_reflectFirst, reflectFirst_apply]
    change (if (i : ℕ) = 0 then -(2 * √(1 + ‖v‖ ^ 2) * chordHeight v * v i) else
      2 * √(1 + ‖v‖ ^ 2) * chordHeight v * v i) = _
    split_ifs <;> ring

theorem chord_linInvolution (v : Euc n) (s : ℝ) :
    chord n (linInvolution n k v, s) = linInvolution (n + 1) (k + 1) (chord n (v, s)) := by
  have h1 : chordHeight (linInvolution n k v) = chordHeight v := by
    rw [chordHeight, LinearIsometryEquiv.norm_map, chordHeight]
  ext i
  rw [linInvolution_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [ite_eq_left (by simp), chord_zero, chord_zero, h1]
  · change 2 * √(1 + ‖linInvolution n k v‖ ^ 2) * chordHeight (linInvolution n k v) *
      linInvolution n k v i = if (i : ℕ) + 1 < k + 1 then
        2 * √(1 + ‖v‖ ^ 2) * chordHeight v * v i else -(2 * √(1 + ‖v‖ ^ 2) * chordHeight v * v i)
    rw [h1, LinearIsometryEquiv.norm_map, linInvolution_apply]
    simp only [add_lt_add_iff_right]
    split_ifs <;> ring

theorem isClosed_chord_image :
    IsClosed (chord n '' (closedBall 0 1 ×ˢ univ)) := by
  have h1 : chord n '' (closedBall 0 1 ×ˢ univ) =
      tailVec ⁻¹' ((fun v => tailVec (chord n (v, 0))) '' closedBall 0 1) := by
    ext y
    constructor
    · rintro ⟨⟨v, s⟩, ⟨hv, -⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, h⟩
      refine ⟨(v, y 0 / chordHeight v), ⟨hv, mem_univ _⟩, euc_ext ?_ h⟩
      rw [chord_zero, mul_div_cancel₀ _ (chordHeight_pos v).ne']
  rw [h1]
  exact ((isCompact_closedBall _ _).image (contDiff_tailVec.continuous.comp
    (contDiff_chord.continuous.comp (Continuous.prodMk_left 0)))).isClosed.preimage
      contDiff_tailVec.continuous

theorem injective_chord : Function.Injective (chord n) :=
  Function.LeftInverse.injective chordInv_chord

namespace SphereInvolution

variable [NeZero k] {hk0 : k ≠ 0} {hk : k ≤ n}

theorem outerChart_notMem (v : Euc n) : outerChart n v ∉ innerChart n '' closedBall 0 1 := by
  rintro ⟨w, -, h⟩
  exact rot_stereo_notMem (norm_ballParam_lt v)
    ⟨_, mem_closedBall_zero_iff.2 (norm_ballParam_lt w).le, h⟩

/-- **The double of a long involution** `t`: the insertions of `t` and of its mirror image into the
two hemispheres. -/
def double (hk0 : k ≠ 0) (hk : k ≤ n) (t : LongInvolution n k) : SphereInvolution n k :=
  ins hk0 hk (ins hk0 hk (linear hk0 hk) (innerChart n) (isPositiveChart_innerChart hk0 hk) t)
    (outerChart n) ((isPositiveChart_innerChart hk0 hk).ins (isPositiveChart_outerChart hk0 hk)
      outerChart_notMem) (t.mirror hk)

/-- **The double extends over the disc.** -/
theorem extendsOverDisc_double (t : LongInvolution n k) : (double hk0 hk t).ExtendsOverDisc := by
  have hi := isPositiveChart_innerChart (n := n) hk0 hk
  have ho := hi.ins (t := t) (hk0 := hk0) (hk := hk) (isPositiveChart_outerChart hk0 hk)
    outerChart_notMem
  let L := linInvolution (n + 1) (k + 1)
  let T := graft (chord n) (chord n ∘ Prod.map t id) L
  have hT : ∀ v s, T (chord n (v, s)) = chord n (t v, s) := fun v s => graft_apply injective_chord _
  have hL : ∀ p ∉ closedBall (0 : Euc n) 1 ×ˢ (univ : Set ℝ),
      (chord n ∘ Prod.map t id) p = L (chord n p) := fun p hp => by
    change chord n (t p.1, p.2) = _
    rw [t.eq_lin_of_notMem fun h => hp ⟨h, mem_univ _⟩, chord_linInvolution]
  have hTs : ContDiff ℝ ∞ T := (contMDiff_graft injective_chord isLocalDiffeomorph_chord hL
    isClosed_chord_image (contDiff_chord.comp (t.contMDiff.contDiff.prodMap contDiff_id)).contMDiff
    fun _ _ => L.contDiff.contMDiff.contMDiffAt).contDiff
  have hcase : ∀ y, (∃ v s, chord n (v, s) = y) ∨ T y = L y := fun y =>
    (mem_range_or_notMem_image y (chord n) _).imp (fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩)
      fun h => graft_of_notMem_image injective_chord hL h
  have hball : ∀ v s, chord n (v, s) ∈ closedBall (0 : Euc (n + 1)) 1 ↔ s ^ 2 ≤ 1 := fun v s => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_chord_sq]
    have := pow_pos (chordHeight_pos v) 2
    constructor <;> intro h <;> nlinarith
  refine ⟨T, hTs.contDiffOn, fun y hy => ?_, fun y _ => ?_, fun x => ?_⟩
  · rcases hcase y with ⟨v, s, rfl⟩ | h
    · rw [hT, hball]
      exact (hball v s).1 hy
    · rw [h, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 hy
  · refine graft_involutive (t := Prod.map t id) injective_chord
      (fun p => Prod.ext (t.involutive _) rfl) linInvolution_linInvolution hL
        (fun z hz h => hz ?_) y
    obtain ⟨⟨v, s⟩, ⟨hv, hs⟩, h⟩ := h
    refine ⟨(linInvolution n k v, s), ⟨?_, hs⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 hv
    · rw [chord_linInvolution, h]
      exact linInvolution_linInvolution z
  -- The restriction to the sphere.
  · by_cases hx : ∃ v s, chord n (v, s) = x
    · obtain ⟨v, s, h⟩ := hx
      have h1 : s ^ 2 = 1 := by
        have h2 := norm_chord_sq (n := n) (v, s)
        rw [h, mem_sphere_zero_iff_norm.1 x.2] at h2
        have := pow_pos (chordHeight_pos v) 2
        have h3 : chordHeight v ^ 2 * (s ^ 2 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 h3).resolve_left this.ne']
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (one_pow 2).symm) with rfl | rfl
      · have h4 : x = outerChart n (reflectFirst n v) := Subtype.ext (by
          rw [coe_outerChart, reflectFirst_reflectFirst, h])
        rw [← h, hT, h4, double, ins_apply ho, coe_outerChart]
        change _ = chord n (reflectFirst n (reflectFirst n (t (reflectFirst n (reflectFirst n v)))),
          1)
        rw [reflectFirst_reflectFirst, reflectFirst_reflectFirst]
      · have h4 : x = innerChart n v := Subtype.ext (by rw [coe_innerChart, h])
        have h5 : innerChart n v ∉ outerChart n '' closedBall 0 1 := fun ⟨w, hw, h⟩ =>
          stereo_notMem (norm_ballParam_lt v)
            ⟨_, mem_closedBall_zero_iff.2 (norm_ballParam_lt w).le, h⟩
        rw [← h, hT, h4, double, ins_of_notMem ho h5, ins_apply hi, coe_innerChart]
    · have h1 : x ∉ outerChart n '' closedBall 0 1 := fun ⟨w, _, h⟩ => hx ⟨_, _, by
        rw [← h, coe_outerChart]⟩
      have h2 : x ∉ innerChart n '' closedBall 0 1 := fun ⟨w, _, h⟩ => hx ⟨_, _, by
        rw [← h, coe_innerChart]⟩
      rw [(hcase x).resolve_left hx, double, ins_of_notMem ho h1, ins_of_notMem hi h2]
      rfl

/-- **The sum of an object and its opposite represents zero** (Bredon, *Introduction to Compact
Transformation Groups*, p. 339). -/
theorem IsSum.lEquivalent_linear_of_neg [NeZero n] (hk' : k < n) {A C : SphereInvolution n k}
    (h : IsSum hk0 hk A A.neg C) : C.LEquivalent (linear hk0 hk) := by
  obtain ⟨t, ht⟩ := exists_equivalent_cpt hk0 hk hk' A
  have hi := isPositiveChart_innerChart (n := n) hk0 hk
  have h1 : IsSum hk0 hk (ins hk0 hk (linear hk0 hk) (innerChart n) hi t)
      (cpt hk0 hk (t.mirror hk)) (double hk0 hk t) := ⟨_, _, _, .refl _, .refl _⟩
  have h2 := h.equivalent hk' h1
    (ht.trans (ins_equivalent_chart hk' (.refl _) (isPositiveChart_stereo hk0 hk) hi))
    (ht.neg.trans (neg_cpt_equivalent hk' t))
  exact h2.lEquivalent.trans ((extendsOverDisc_double t).lEquivalent_linear hk0 hk')

end SphereInvolution

end TopComb
