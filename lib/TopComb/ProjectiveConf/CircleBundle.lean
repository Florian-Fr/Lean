module

public import TopComb.ProjectiveConf.Flag
public import TopComb.Cohomology.ThomLine
public import TauCeti.Topology.VectorBundle.IdempotentRange

@[expose] public section

/-!
# The circle bundle over the orthogonal pairs of lines

Over `Fl n`, the ordered pairs of orthogonal lines `(ℓ₁, ℓ₂)` in `ℝⁿ⁺¹`, the line `ℓ₁ ⊗ ℓ₂` in
`ℝ^{(n+1)²}` (`ProjectiveConf.Mat n`) is the range of the rank-one projection `projFl n z`,
`X ↦ ⟨u₁ ⊗ u₂, X⟩ u₁ ⊗ u₂` for unit vectors `uᵢ ∈ ℓᵢ`. This file builds:

* `ProjectiveConf.CircleBundle n`: the unit circle bundle `Ŝ = {(z, α, X) : X ∈ ℓ₁ ⊗ ℓ₂,
  α² + ‖X‖² = 1}` of `ε ⊕ (ℓ₁ ⊗ ℓ₂)`, a compact Hausdorff space with the free involution
  `(z, α, X) ↦ (z, −α, −X)`;
* `ProjectiveConf.ProjBundle n`: its quotient, the projective bundle `P(ε ⊕ ℓ₁ ⊗ ℓ₂)`, modelled
  without a quotient as `{(z, a, Y) : Y ∈ ℓ₁ ⊗ ℓ₂, ‖Y‖² = a (1 − a)}` (the line through `(α, X)`
  is recorded by `a = α²` and `Y = α X`);
* `ProjectiveConf.circleQuot n`: the quotient map `(z, α, X) ↦ (z, α², α X)`, a principal
  `ℤˣ`-cover (`ProjectiveConf.isQuotientCoveringMap_circleQuot`), with class
  `ProjectiveConf.tClass n = w₁`.
-/

noncomputable section
open Set Topology Metric
open scoped RealInnerProductSpace

namespace TopComb

namespace ProjectiveConf

open Examples Height Height.DoubleCover
open TopComb.Postnikov (pull)

/-! ### The tensor line `ℓ₁ ⊗ ℓ₂` -/

/-- `ℝ^{(n+1)²} = ℝⁿ⁺¹ ⊗ ℝⁿ⁺¹`. -/
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))

/-- The tensor `u ⊗ v`. -/
def tens {n : ℕ} (u v : Vec n) : Mat n := WithLp.toLp 2 (fun ij => u ij.1 * v ij.2)

@[simp] theorem tens_apply {n : ℕ} (u v : Vec n) (ij : Fin (n + 1) × Fin (n + 1)) :
    tens u v ij = u ij.1 * v ij.2 := rfl

theorem inner_tens {n : ℕ} (u v u' v' : Vec n) :
    ⟪tens u v, tens u' v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫ := by
  simp only [PiLp.inner_apply, tens_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem tens_neg_left {n : ℕ} (u v : Vec n) : tens (-u) v = -tens u v := by
  ext ij; simp

theorem tens_neg_right {n : ℕ} (u v : Vec n) : tens u (-v) = -tens u v := by
  ext ij; simp

theorem continuous_tens {n : ℕ} : Continuous fun p : Vec n × Vec n => tens p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij => ?_)
  exact ((continuous_apply ij.1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
    ((continuous_apply ij.2).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

theorem inner_tens_self_sphere {n : ℕ} (a : Sphere n × Sphere n) :
    ⟪tens (a.1 : Vec n) a.2, tens (a.1 : Vec n) a.2⟫ = 1 := by
  rw [inner_tens, inner_self_sphere, inner_self_sphere, one_mul]

theorem tens_ne_zero {n : ℕ} (a : Sphere n × Sphere n) : tens (a.1 : Vec n) a.2 ≠ 0 := by
  intro h
  have := inner_tens_self_sphere a
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

/-- The rank-one projection onto `ℝ (u ⊗ v)`. -/
def projOf {n : ℕ} (e : Mat n) : Mat n →L[ℝ] Mat n := (innerSL ℝ e).smulRight e

theorem projOf_apply {n : ℕ} (e X : Mat n) : projOf e X = ⟪e, X⟫ • e := rfl

theorem continuous_projOf {n : ℕ} : Continuous (projOf (n := n)) :=
  ((ContinuousLinearMap.smulRightL ℝ (Mat n) (Mat n)).continuous.comp
    (innerSL ℝ (E := Mat n)).continuous).clm_apply continuous_id

theorem projOf_neg {n : ℕ} (e : Mat n) : projOf (-e) = projOf e := by
  ext X : 1
  simp [projOf_apply, inner_neg_left]

/-- The projection on representatives. -/
def projRep (n : ℕ) : C(Sphere n × Sphere n, Mat n →L[ℝ] Mat n) :=
  ⟨fun a => projOf (tens (a.1 : Vec n) a.2),
    continuous_projOf.comp (continuous_tens.comp (continuous_subtype_val.prodMap
      continuous_subtype_val))⟩

theorem projRep_factors (n : ℕ) : Function.FactorsThrough (projRep n) (proj₂ n) := by
  intro a b h
  obtain ⟨h1 | h1, h2 | h2⟩ := (proj₂_eq_iff a b).mp h <;>
    simp [projRep, h1, h2, tens_neg_left, tens_neg_right, projOf_neg]

/-- The rank-one projection onto `ℓ₁ ⊗ ℓ₂`, for all pairs of lines. -/
def projLines (n : ℕ) : C(RP n × RP n, Mat n →L[ℝ] Mat n) :=
  (isOpenQuotientMap_proj₂ n).isQuotientMap.lift (projRep n) (projRep_factors n)

theorem projLines_proj₂ {n : ℕ} (a : Sphere n × Sphere n) :
    projLines n (proj₂ n a) = projOf (tens (a.1 : Vec n) a.2) :=
  DFunLike.congr_fun ((isOpenQuotientMap_proj₂ n).isQuotientMap.lift_comp (projRep n)
    (projRep_factors n)) a

/-- The rank-one projection onto `ℓ₁ ⊗ ℓ₂` over `Fl n`. -/
def projFl (n : ℕ) (z : Fl n) : Mat n →L[ℝ] Mat n := projLines n z.1

theorem continuous_projFl (n : ℕ) : Continuous (projFl n) :=
  (projLines n).continuous.comp continuous_subtype_val

/-- Every pair of lines has unit representatives. -/
theorem exists_rep {n : ℕ} (z : RP n × RP n) : ∃ a : Sphere n × Sphere n, proj₂ n a = z :=
  (isOpenQuotientMap_proj₂ n).surjective z

theorem projOf_idem {n : ℕ} (a : Sphere n × Sphere n) (X : Mat n) :
    projOf (tens (a.1 : Vec n) a.2) (projOf (tens (a.1 : Vec n) a.2) X) =
      projOf (tens (a.1 : Vec n) a.2) X := by
  simp only [projOf_apply, inner_smul_right, inner_tens_self_sphere, mul_one]

theorem isIdempotentElem_projFl {n : ℕ} (z : Fl n) : IsIdempotentElem (projFl n z) := by
  obtain ⟨a, ha⟩ := exists_rep z.1
  ext X : 1
  change projFl n z (projFl n z X) = projFl n z X
  simp only [projFl, ← ha, projLines_proj₂, projOf_idem]

/-- A vector of `ℓ₁ ⊗ ℓ₂` is a multiple of `u₁ ⊗ u₂`. -/
theorem eq_smul_of_projFl {n : ℕ} {z : Fl n} {a : Sphere n × Sphere n} (ha : proj₂ n a = z.1)
    {X : Mat n} (hX : projFl n z X = X) :
    X = ⟪tens (a.1 : Vec n) a.2, X⟫ • tens (a.1 : Vec n) a.2 := by
  rw [← hX]
  simp only [projFl, ← ha, projLines_proj₂, projOf_apply, inner_smul_right,
    inner_tens_self_sphere, mul_one]

theorem norm_tens_sphere {n : ℕ} (a : Sphere n × Sphere n) : ‖tens (a.1 : Vec n) a.2‖ = 1 := by
  have h := inner_tens_self_sphere a
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (tens (a.1 : Vec n) a.2)]

/-! ### The circle bundle and the projective bundle -/

/-- The unit circle bundle of `ε ⊕ (ℓ₁ ⊗ ℓ₂)` over `Fl n`. -/
abbrev CircleBundle (n : ℕ) :=
  {s : Fl n × ℝ × Mat n // projFl n s.1 s.2.2 = s.2.2 ∧ s.2.1 ^ 2 + ‖s.2.2‖ ^ 2 = 1}

/-- The projective bundle `P(ε ⊕ ℓ₁ ⊗ ℓ₂)` over `Fl n`: the line through `(α, X)` is recorded as
`(α², α X)`. -/
abbrev ProjBundle (n : ℕ) :=
  {w : Fl n × ℝ × Mat n // projFl n w.1 w.2.2 = w.2.2 ∧ ‖w.2.2‖ ^ 2 = w.2.1 * (1 - w.2.1)}

theorem isClosed_circleBundle (n : ℕ) :
    IsClosed {s : Fl n × ℝ × Mat n | projFl n s.1 s.2.2 = s.2.2 ∧ s.2.1 ^ 2 + ‖s.2.2‖ ^ 2 = 1} :=
  (isClosed_eq (((continuous_projFl n).comp continuous_fst).clm_apply
      (continuous_snd.comp continuous_snd)) (continuous_snd.comp continuous_snd)).inter
    (isClosed_eq (by fun_prop) continuous_const)

instance (n : ℕ) : CompactSpace (CircleBundle n) := by
  refine isCompact_iff_compactSpace.mp ((isCompact_univ.prod ((isCompact_Icc (a := (-1 : ℝ))
    (b := 1)).prod (isCompact_closedBall (0 : Mat n) 1))).of_isClosed_subset
    (isClosed_circleBundle n) ?_)
  rintro ⟨z, α, X⟩ ⟨-, h⟩
  have hα : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖X‖]
  have hX : ‖X‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg α]
  refine ⟨mem_univ _, ⟨?_, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (α + 1)]
  · nlinarith [sq_nonneg (α - 1)]
  · rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg X]

/-- The involution `(z, α, X) ↦ (z, −α, −X)`. -/
def circleNeg (n : ℕ) (s : CircleBundle n) : CircleBundle n :=
  ⟨(s.1.1, -s.1.2.1, -s.1.2.2), by simpa [map_neg] using s.2⟩

theorem circleNeg_involutive (n : ℕ) : Function.Involutive (circleNeg n) := fun s => by
  simp [circleNeg]

theorem continuous_circleNeg (n : ℕ) : Continuous (circleNeg n) := by
  unfold circleNeg; fun_prop

theorem circleNeg_ne (n : ℕ) (s : CircleBundle n) : circleNeg n s ≠ s := by
  intro h
  have h1 : -s.1.2.1 = s.1.2.1 := congrArg (fun s : CircleBundle n => s.1.2.1) h
  have h2 : -s.1.2.2 = s.1.2.2 := congrArg (fun s : CircleBundle n => s.1.2.2) h
  have hα : s.1.2.1 = 0 := by linarith
  have hX : s.1.2.2 = 0 := by
    have := congrArg (· + s.1.2.2) h2
    simp only [neg_add_cancel] at this
    rw [← two_smul ℝ s.1.2.2] at this
    exact (smul_eq_zero.mp this.symm).resolve_left two_ne_zero
  have := s.2.2
  rw [hα, hX] at this
  simp at this

instance (n : ℕ) : MulAction ℤˣ (CircleBundle n) := Z2.ofInvolution _ (circleNeg_involutive n)

theorem circle_neg_one_smul {n : ℕ} (s : CircleBundle n) : (-1 : ℤˣ) • s = circleNeg n s :=
  Z2.ofInvolution_neg_one_smul (circleNeg_involutive n) s

instance (n : ℕ) : ContinuousConstSMul ℤˣ (CircleBundle n) :=
  Z2.continuousConstSMul_ofInvolution (circleNeg_involutive n) (continuous_circleNeg n)

instance (n : ℕ) : IsCancelSMul ℤˣ (CircleBundle n) :=
  Z2.isCancelSMul_ofInvolution (circleNeg_involutive n) (circleNeg_ne n)

/-- The quotient map `(z, α, X) ↦ (z, α², α X)`. -/
def circleQuot (n : ℕ) : C(CircleBundle n, ProjBundle n) :=
  ⟨fun s => ⟨(s.1.1, s.1.2.1 ^ 2, s.1.2.1 • s.1.2.2), by
      refine ⟨by rw [map_smul, s.2.1], ?_⟩
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := s.2.2
      linear_combination s.1.2.1 ^ 2 * this⟩, by fun_prop⟩

/-- A vector of `ℓ₁ ⊗ ℓ₂` of norm one exists. -/
theorem exists_unit {n : ℕ} (z : Fl n) : ∃ X : Mat n, projFl n z X = X ∧ ‖X‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_rep z.1
  refine ⟨tens (a.1 : Vec n) a.2, ?_, norm_tens_sphere a⟩
  simp only [projFl, ← ha, projLines_proj₂, projOf_apply, inner_tens_self_sphere, one_smul]

theorem circleQuot_surjective (n : ℕ) : Function.Surjective (circleQuot n) := by
  rintro ⟨⟨z, a, Y⟩, hY, hn⟩
  have ha0 : 0 ≤ a * (1 - a) := hn ▸ sq_nonneg _
  have ha : 0 ≤ a := by nlinarith [sq_nonneg a]
  by_cases h0 : a = 0
  · subst h0
    obtain ⟨X, hX, hX1⟩ := exists_unit z
    have hY0 : Y = 0 := by
      have : ‖Y‖ ^ 2 = 0 := by simpa using hn
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    refine ⟨⟨(z, 0, X), hX, by rw [hX1]; norm_num⟩, ?_⟩
    simp [circleQuot, hY0]
  · have hpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm h0))
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    refine ⟨⟨(z, Real.sqrt a, (Real.sqrt a)⁻¹ • Y), by rw [map_smul, hY], ?_⟩, ?_⟩
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn, inv_pow, hsq]
      field_simp
      ring
    · simp only [circleQuot, ContinuousMap.coe_mk, hsq, smul_smul, mul_inv_cancel₀ hpos.ne',
        one_smul]

theorem circleQuot_eq_iff {n : ℕ} (s s' : CircleBundle n) :
    circleQuot n s = circleQuot n s' ↔ s = s' ∨ s = circleNeg n s' := by
  constructor
  · intro h
    have hz : s.1.1 = s'.1.1 := congrArg (fun w : ProjBundle n => w.1.1) h
    have ha : s.1.2.1 ^ 2 = s'.1.2.1 ^ 2 := congrArg (fun w : ProjBundle n => w.1.2.1) h
    have hY : s.1.2.1 • s.1.2.2 = s'.1.2.1 • s'.1.2.2 :=
      congrArg (fun w : ProjBundle n => w.1.2.2) h
    obtain ⟨⟨z, α, X⟩, hX, hn⟩ := s
    obtain ⟨⟨z', α', X'⟩, hX', hn'⟩ := s'
    simp only at hz ha hY hX hX' hn hn'
    subst hz
    by_cases h0 : α = 0
    · have h0' : α' = 0 := by
        rw [h0, zero_pow two_ne_zero] at ha; exact (pow_eq_zero_iff two_ne_zero).mp ha.symm
      subst h0 h0'
      obtain ⟨a, haz⟩ := exists_rep z.1
      have n1 : ‖X‖ = 1 := by nlinarith [norm_nonneg X]
      have n2 : ‖X'‖ = 1 := by nlinarith [norm_nonneg X']
      have e1 := eq_smul_of_projFl haz hX
      have e2 := eq_smul_of_projFl haz hX'
      have c1 := congrArg norm e1
      have c2 := congrArg norm e2
      rw [norm_smul, norm_tens_sphere, mul_one, Real.norm_eq_abs, n1] at c1
      rw [norm_smul, norm_tens_sphere, mul_one, Real.norm_eq_abs, n2] at c2
      rcases abs_eq_abs.mp (c1.symm.trans c2) with h | h
      · left
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
        change X = X'
        rw [e1, e2, h]
      · right
        refine Subtype.ext (Prod.ext rfl (Prod.ext (by simp [circleNeg]) ?_))
        change X = -X'
        rw [e1, e2, h, neg_smul]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hα | hα
      · subst hα
        left
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
        exact smul_right_injective (Mat n) h0 hY
      · subst hα
        right
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
        change X = -X'
        have h0' : α' ≠ 0 := fun h => h0 (by rw [h, neg_zero])
        apply smul_right_injective (Mat n) h0'
        simp only [smul_neg]
        rw [← hY, neg_smul, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · simp [circleQuot, circleNeg]

/-- The quotient map of the circle bundle onto the projective bundle is a principal `ℤˣ`-cover. -/
theorem isQuotientCoveringMap_circleQuot (n : ℕ) : IsQuotientCoveringMap (circleQuot n) ℤˣ :=
  Geometry.principal_of_involution (circleQuot n) ⟨circleNeg n, continuous_circleNeg n⟩
    (circleNeg_involutive n) (circleNeg_ne n) (circleQuot_surjective n) circleQuot_eq_iff

/-- The class `t = w₁ ∈ H¹(P(ε ⊕ ℓ₁ ⊗ ℓ₂); 𝔽₂)` of the circle bundle. -/
def tClass (n : ℕ) : H (ProjBundle n) 1 := w₁ (isQuotientCoveringMap_circleQuot n)

/-- The projection of the projective bundle to `Fl n`. -/
def projB (n : ℕ) : C(ProjBundle n, Fl n) := ⟨fun w => w.1.1, by fun_prop⟩

/-- Where `α ≠ 0`. -/
def UQ (n : ℕ) : Set (ProjBundle n) := {w | w.1.2.1 ≠ 0}

/-- Where `a ≠ 1`, that is `X ≠ 0`. -/
def VQ (n : ℕ) : Set (ProjBundle n) := {w | w.1.2.1 ≠ 1}

theorem isOpen_UQ (n : ℕ) : IsOpen (UQ n) := isOpen_ne_fun (by fun_prop) continuous_const

theorem isOpen_VQ (n : ℕ) : IsOpen (VQ n) := isOpen_ne_fun (by fun_prop) continuous_const

/-! ### The relation `t ⌣ (t + π^*(x₁ + x₂)) = 0` -/

/-- The three covers `Ŝ → P̂`, `Sⁿ → ℝPⁿ`, `Sⁿ → ℝPⁿ`. -/
abbrev TriE (n : ℕ) : Fin 3 → Type := Fin.cases (CircleBundle n) (fun _ => Sphere n)

/-- The bases of the three covers. -/
abbrev TriB (n : ℕ) : Fin 3 → Type := Fin.cases (ProjBundle n) (fun _ => RP n)

@[reducible] def triTopE (n : ℕ) : ∀ i, TopologicalSpace (TriE n i) :=
  Fin.cases (motive := fun i => TopologicalSpace (TriE n i))
    (inferInstanceAs (TopologicalSpace (CircleBundle n)))
    (fun _ => inferInstanceAs (TopologicalSpace (Sphere n)))

@[reducible] def triTopB (n : ℕ) : ∀ i, TopologicalSpace (TriB n i) :=
  Fin.cases (motive := fun i => TopologicalSpace (TriB n i))
    (inferInstanceAs (TopologicalSpace (ProjBundle n)))
    (fun _ => inferInstanceAs (TopologicalSpace (RP n)))

@[reducible] def triAct (n : ℕ) : ∀ i, MulAction ℤˣ (TriE n i) :=
  Fin.cases (motive := fun i => MulAction ℤˣ (TriE n i))
    (inferInstanceAs (MulAction ℤˣ (CircleBundle n)))
    (fun _ => inferInstanceAs (MulAction ℤˣ (Sphere n)))

attribute [local instance] triTopE triTopB triAct

/-- The three covering maps. -/
def triP (n : ℕ) : ∀ i, C(TriE n i, TriB n i) :=
  Fin.cases (motive := fun i => C(TriE n i, TriB n i)) (circleQuot n) (fun _ => projection n)

theorem triP_cover (n : ℕ) : ∀ i, IsQuotientCoveringMap (triP n i) ℤˣ :=
  Fin.cases (motive := fun i => IsQuotientCoveringMap (triP n i) ℤˣ)
    (isQuotientCoveringMap_circleQuot n) (fun _ => isQuotientCoveringMap_projection n)

/-- `w ↦ (w, ℓ₁, ℓ₂)`. -/
def triMap (n : ℕ) : C(ProjBundle n, ∀ i, TriB n i) :=
  ⟨fun w => Fin.cons (α := TriB n) w (fun j : Fin 2 => ![(projB n w).1.1, (projB n w).1.2] j),
    continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_id
      · change Continuous fun w : ProjBundle n => (![(projB n w).1.1, (projB n w).1.2] j : RP n)
        refine Fin.cases ?_ (fun j' => ?_) j
        · exact continuous_fst.comp (continuous_subtype_val.comp (projB n).continuous)
        · obtain rfl : j' = 0 := Subsingleton.elim _ _
          exact continuous_snd.comp (continuous_subtype_val.comp (projB n).continuous)⟩

/-- The three components of a point of `Ŝ × Sⁿ × Sⁿ`. -/
private def tri0 {n : ℕ} (y : ∀ i, TriE n i) : CircleBundle n := y 0

/-- The second component. -/
private def tri1 {n : ℕ} (y : ∀ i, TriE n i) : Sphere n := y (Fin.succ 0)

/-- The third component. -/
private def tri2 {n : ℕ} (y : ∀ i, TriE n i) : Sphere n := y (Fin.succ 1)

private theorem continuous_tri0 (n : ℕ) : Continuous (tri0 (n := n)) := continuous_apply 0
private theorem continuous_tri1 (n : ℕ) : Continuous (tri1 (n := n)) := continuous_apply _
private theorem continuous_tri2 (n : ℕ) : Continuous (tri2 (n := n)) := continuous_apply _

private theorem tri0_flip0 {n : ℕ} (y : ∀ i, TriE n i) :
    tri0 (Function.update y 0 ((-1 : ℤˣ) • y 0)) = circleNeg n (tri0 y) := by
  unfold tri0; rw [Function.update_self]; exact circle_neg_one_smul (n := n) (y 0)

private theorem tri1_flip0 {n : ℕ} (y : ∀ i, TriE n i) :
    tri1 (Function.update y 0 ((-1 : ℤˣ) • y 0)) = tri1 y := by
  unfold tri1; rw [Function.update_of_ne (Fin.succ_ne_zero 0)]

private theorem tri2_flip0 {n : ℕ} (y : ∀ i, TriE n i) :
    tri2 (Function.update y 0 ((-1 : ℤˣ) • y 0)) = tri2 y := by
  unfold tri2; rw [Function.update_of_ne (Fin.succ_ne_zero 1)]

private theorem tri0_flip1 {n : ℕ} (y : ∀ i, TriE n i) :
    tri0 (Function.update y (Fin.succ 0) ((-1 : ℤˣ) • y (Fin.succ 0))) = tri0 y := by
  unfold tri0; rw [Function.update_of_ne (Fin.succ_ne_zero 0).symm]

private theorem tri1_flip1 {n : ℕ} (y : ∀ i, TriE n i) :
    tri1 (Function.update y (Fin.succ 0) ((-1 : ℤˣ) • y (Fin.succ 0))) = -tri1 y := by
  unfold tri1; rw [Function.update_self]; exact TauCeti.Sphere.neg_one_smul (y (Fin.succ 0))

private theorem tri2_flip1 {n : ℕ} (y : ∀ i, TriE n i) :
    tri2 (Function.update y (Fin.succ 0) ((-1 : ℤˣ) • y (Fin.succ 0))) = tri2 y := by
  unfold tri2; rw [Function.update_of_ne (by decide)]

private theorem tri0_flip2 {n : ℕ} (y : ∀ i, TriE n i) :
    tri0 (Function.update y (Fin.succ 1) ((-1 : ℤˣ) • y (Fin.succ 1))) = tri0 y := by
  unfold tri0; rw [Function.update_of_ne (Fin.succ_ne_zero 1).symm]

private theorem tri1_flip2 {n : ℕ} (y : ∀ i, TriE n i) :
    tri1 (Function.update y (Fin.succ 1) ((-1 : ℤˣ) • y (Fin.succ 1))) = tri1 y := by
  unfold tri1; rw [Function.update_of_ne (by decide)]

private theorem tri2_flip2 {n : ℕ} (y : ∀ i, TriE n i) :
    tri2 (Function.update y (Fin.succ 1) ((-1 : ℤˣ) • y (Fin.succ 1))) = -tri2 y := by
  unfold tri2; rw [Function.update_self]; exact TauCeti.Sphere.neg_one_smul (y (Fin.succ 1))

/-- A statement about the three indices. -/
private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P (Fin.succ 0))
    (h2 : P (Fin.succ 1)) : ∀ i, P i := by
  intro i; fin_cases i
  exacts [h0, h1, h2]

/-- The sheet function `⟨u₁ ⊗ u₂, X⟩` of `t + π^*(x₁ + x₂)`. -/
private def triSheet {n : ℕ} (y : ∀ i, TriE n i) : ℝ :=
  ⟪tens ((tri1 y : Sphere n) : Vec n) ((tri2 y : Sphere n) : Vec n), (tri0 y).1.2.2⟫

private theorem continuous_triSheet (n : ℕ) : Continuous (triSheet (n := n)) := by
  unfold triSheet
  exact (continuous_tens.comp ((continuous_subtype_val.comp (continuous_tri1 n)).prodMk
    (continuous_subtype_val.comp (continuous_tri2 n)))).inner
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp (continuous_tri0 n))

theorem pull_triMap_charClass (n : ℕ) :
    pull (triMap n) R 1 (charClass (triP_cover n) Finset.univ) =
      tClass n + pull (projB n) R 1 (flClass n) := by
  rw [charClass, map_sum, Fin.sum_univ_three]
  simp only [← Postnikov.pull_comp]
  have h0 : pull ((ContinuousMap.eval (0 : Fin 3)).comp (triMap n)) R 1
      (w₁ (triP_cover n 0)) = tClass n := Postnikov.pull_id (tClass n)
  rw [h0, add_assoc]
  congr 1
  simp only [flClass, xClass, map_add, ← Postnikov.pull_comp]
  rfl

/-- The sheet function `α` of `t` restricted to `{α ≠ 0}`. -/
theorem pull_tClass_UQ (n : ℕ) : pull (ContinuousMap.subtypeVal (UQ n)) R 1 (tClass n) = 0 := by
  let V : Set (∀ i, TriB n i) := {b | (b 0 : ProjBundle n).1.2.1 ≠ 0}
  have hV := res_charClass_eq_zero (triP_cover n) {0}
    (fun y => (tri0 y).1.2.1)
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp (continuous_tri0 n))
    (fun y => fin3_cases (P := fun i => (tri0 (Function.update y i ((-1 : ℤˣ) • y i))).1.2.1 =
        (if i ∈ ({0} : Finset (Fin 3)) then -1 else 1) * (tri0 y).1.2.1)
      (by rw [tri0_flip0]; simp [circleNeg])
      (by rw [tri0_flip1]; simp)
      (by rw [tri0_flip2]; simp))
    V (fun y hy h0 => by
      have hy' : ((circleQuot n (tri0 y)) : ProjBundle n).1.2.1 ≠ 0 := hy
      simp [circleQuot, h0] at hy')
  have hcharge : pull (triMap n) R 1 (charClass (triP_cover n) {0}) = tClass n := by
    rw [charClass, Finset.sum_singleton, ← Postnikov.pull_comp]
    exact Postnikov.pull_id _
  let ψ : C(UQ n, V) := ⟨fun w => ⟨triMap n w.1, w.2⟩, by fun_prop⟩
  have hcomp : (triMap n).comp (ContinuousMap.subtypeVal (UQ n)) =
      (ContinuousMap.subtypeVal V).comp ψ := rfl
  rw [← hcharge, ← Postnikov.pull_comp, hcomp, Postnikov.pull_comp]
  change pull ψ R 1 (res V _) = 0
  rw [hV, map_zero]

/-- On `{X ≠ 0}`, `t = π^*(x₁ + x₂)`: the sheet function `⟨u₁ ⊗ u₂, X⟫` changes sign under each of
the three generators. -/
theorem pull_tClass_add_VQ (n : ℕ) :
    pull (ContinuousMap.subtypeVal (VQ n)) R 1 (tClass n + pull (projB n) R 1 (flClass n)) = 0 := by
  let V : Set (∀ i, TriB n i) := {b | (b 0 : ProjBundle n).1.2.1 ≠ 1 ∧
    (b (Fin.succ 0) : RP n) = (b 0 : ProjBundle n).1.1.1.1 ∧
    (b (Fin.succ 1) : RP n) = (b 0 : ProjBundle n).1.1.1.2}
  have hV := res_charClass_eq_zero (triP_cover n) Finset.univ triSheet (continuous_triSheet n)
    (fun y => fin3_cases (P := fun i => triSheet (Function.update y i ((-1 : ℤˣ) • y i)) =
        (if i ∈ (Finset.univ : Finset (Fin 3)) then -1 else 1) * triSheet y)
      (by unfold triSheet; rw [tri0_flip0, tri1_flip0, tri2_flip0]; simp [circleNeg])
      (by unfold triSheet; rw [tri0_flip1, tri1_flip1, tri2_flip1]; simp [tens_neg_left])
      (by unfold triSheet; rw [tri0_flip2, tri1_flip2, tri2_flip2]; simp [tens_neg_right]))
    V (fun y hy h0 => by
      obtain ⟨h1, h2, h3⟩ := hy
      change (circleQuot n (tri0 y)).1.2.1 ≠ 1 at h1
      change projection n (tri1 y) = (circleQuot n (tri0 y)).1.1.1.1 at h2
      change projection n (tri2 y) = (circleQuot n (tri0 y)).1.1.1.2 at h3
      have hz : proj₂ n (tri1 y, tri2 y) = (tri0 y).1.1.1 := Prod.ext h2 h3
      have hX := eq_smul_of_projFl hz (tri0 y).2.1
      change triSheet y = 0 at h0
      unfold triSheet at h0
      rw [h0, zero_smul] at hX
      have hn := (tri0 y).2.2
      rw [hX, norm_zero] at hn
      apply h1
      simp only [circleQuot, ContinuousMap.coe_mk]
      nlinarith)
  let ψ : C(VQ n, V) := ⟨fun w => ⟨triMap n w.1, w.2, rfl, rfl⟩, by fun_prop⟩
  have hcomp : (triMap n).comp (ContinuousMap.subtypeVal (VQ n)) =
      (ContinuousMap.subtypeVal V).comp ψ := rfl
  rw [← pull_triMap_charClass, ← Postnikov.pull_comp, hcomp, Postnikov.pull_comp]
  change pull ψ R 1 (res V _) = 0
  rw [hV, map_zero]

end ProjectiveConf

end TopComb
