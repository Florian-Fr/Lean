module

public import TopComb.BrieskornFibres.RootPairs
public import TopComb.FramedManifolds.ProductPowers
public import TopComb.InvolutionSignature.RelativeCup

@[expose] public section

/-!
# The difference class of a Brieskorn fibre

Let `V` be the compact fibre of `f = x_u^p + x_v^q + ∑ zⱼ²` and `Q'`, `Q'' : V → ℝ^ι - 0` the two
maps of `TopComb.BrieskornFibres.lowMap` and `TopComb.BrieskornFibres.highMap`, which agree near
`∂V`. For a class `τ` of positive degree of `ℝ^ι - 0` the class `Q''^* τ - Q'^* τ` vanishes on the
open set `D` of the points near `∂V` and the points where the coordinates `u` and `v` of a deformed
`Q'(x)` and `Q''(x)` have a negative sum (`TopComb.BrieskornFibres.vanishSet`). So it comes from a
class `c` of the pair `(V, D)` (`TopComb.BrieskornFibres.exists_difference`).

`TopComb.BrieskornFibres.pairCup_difference_eq_zero`: the product of `c` and `g^* c` in the
cohomology of `(V, ∂V)` is zero for `g = (α, β) ∈ ℤ/p × ℤ/q`, unless `α` and `β` are the classes of
integers `A, B ∈ {-1, 0, 1}` with `|A - B| ≤ 1`: the sets `D` and `g⁻¹ D` cover `V`.
-/

noncomputable section

open Set Function Topology ContinuousMap TopComb.FramedManifolds TopComb.InvolutionSignature

open scoped unitInterval Real

namespace TopComb.BrieskornFibres

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The deformation of the punctured space -/

section Turn

variable (u v : ι)

/-- The vector with the coordinates `1` at `u` and `v`, and `0` elsewhere. -/
def pairVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => if i = u ∨ i = v then 1 else 0

/-- The number `|y_u - y_v| + ∑ |yᵢ|`, `i ≠ u, v`. -/
def offPair (y : EuclideanSpace ℝ ι) : ℝ :=
  |y u - y v| + ∑ i, if i = u ∨ i = v then 0 else |y i|

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_coord (i : ι) : Continuous fun y : EuclideanSpace ℝ ι => y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem continuous_offPair : Continuous (offPair u v) := by
  have h := continuous_coord (ι := ι)
  refine ((h u).sub (h v)).abs.add (continuous_finsetSum _ fun i _ => ?_)
  split_ifs
  · exact continuous_const
  · exact (h i).abs

variable {u v}

theorem offPair_nonneg (y : EuclideanSpace ℝ ι) : 0 ≤ offPair u v y :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)

theorem offPair_smul_pairVec (c : ℝ) : offPair u v (c • pairVec u v) = 0 := by
  have h (i : ι) : (c • pairVec u v) i = c * if i = u ∨ i = v then 1 else 0 := rfl
  rw [offPair, h, h]
  simp only [true_or, or_true, ite_true, sub_self, abs_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h' <;> simp [h, h']

omit [Fintype ι] in
theorem pairVec_ne_zero : pairVec u v ≠ 0 := fun h => by
  have h' : (if u = u ∨ u = v then (1 : ℝ) else 0) = 0 :=
    congrArg (fun y : EuclideanSpace ℝ ι => y u) h
  simp at h'

theorem turned_ne_zero (s : ℝ) {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    y - (s * offPair u v y) • pairVec u v ≠ 0 := fun h => by
  have h₁ := sub_eq_zero.1 h
  have h₂ : offPair u v y = 0 := by
    conv_lhs => rw [h₁]
    exact offPair_smul_pairVec _
  rw [h₂, mul_zero, zero_smul] at h₁
  exact hy h₁

variable (u v) in
/-- **The deformation** `y ↦ y - μ(y) (e_u + e_v)` of `ℝ^ι - 0`, where `μ` vanishes at the multiples
of `e_u + e_v`. -/
def turn : C(Punct ι, Punct ι) :=
  ⟨fun y => ⟨y.1 - (1 * offPair u v y.1) • pairVec u v, turned_ne_zero 1 y.2⟩, by
    have h : Continuous fun y : Punct ι => y.1 := continuous_subtype_val
    exact (h.sub ((continuous_const.mul ((continuous_offPair u v).comp h)).smul
      continuous_const)).subtype_mk _⟩

theorem homotopic_turn : (ContinuousMap.id (Punct ι)).Homotopic (turn u v) :=
  ⟨{  toFun := fun p => ⟨p.2.1 - ((p.1 : ℝ) * offPair u v p.2.1) • pairVec u v,
        turned_ne_zero _ p.2.2⟩
      continuous_toFun := by
        have h : Continuous fun p : I × Punct ι => p.2.1 :=
          continuous_subtype_val.comp continuous_snd
        have h' : Continuous fun p : I × Punct ι => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact (h.sub ((h'.mul ((continuous_offPair u v).comp h)).smul
          continuous_const)).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp)
      map_one_left := fun y => Subtype.ext (by simp [turn]) }⟩

variable (u v) in
/-- The sum of the coordinates `u` and `v`. -/
def pairSum (y : EuclideanSpace ℝ ι) : ℝ := y u + y v

/-- **The deformation makes the sum of the coordinates `u` and `v` negative** at the points where
they are not both positive. -/
theorem pairSum_turn_neg {y : Punct ι} (h : ¬ bothPos u v y.1) :
    pairSum u v (turn u v y).1 < 0 := by
  have h₁ (i : ι) (hi : i = u ∨ i = v) : (turn u v y).1 i = y.1 i - offPair u v y.1 := by
    change y.1 i - (1 * offPair u v y.1) * (if i = u ∨ i = v then 1 else 0) = _
    rw [ite_eq_left hi, mul_one, one_mul]
  rw [pairSum, h₁ u (.inl rfl), h₁ v (.inr rfl)]
  have h₂ : 0 ≤ ∑ i, if i = u ∨ i = v then 0 else |y.1 i| :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have h₃ : |y.1 u - y.1 v| ≤ offPair u v y.1 := le_add_of_nonneg_right h₂
  have h₄ := le_abs_self (y.1 u - y.1 v)
  have h₅ := neg_abs_le (y.1 u - y.1 v)
  by_cases h₆ : y.1 u = 0 ∧ y.1 v = 0
  · rw [h₆.1, h₆.2]
    have h₇ : 0 < ∑ i, if i = u ∨ i = v then 0 else |y.1 i| := by
      refine h₂.lt_of_ne' fun h₇ => y.2 (PiLp.ext fun i => ?_)
      have h₈ := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => by split_ifs <;> positivity).1 h₇ i (Finset.mem_univ i)
      by_cases hi : i = u ∨ i = v
      · rcases hi with rfl | rfl
        · exact h₆.1
        · exact h₆.2
      · rw [ite_eq_right hi] at h₈
        exact abs_eq_zero.1 h₈
    have h₈ : 0 < offPair u v y.1 := add_pos_of_nonneg_of_pos (abs_nonneg _) h₇
    linarith
  · by_cases hu : 0 < y.1 u
    · have hv : y.1 v ≤ 0 := not_lt.1 fun hv => h ⟨hu, hv⟩
      linarith
    · rcases (not_lt.1 hu).lt_or_eq with hu | hu
      · by_cases hv : 0 < y.1 v
        · linarith
        · linarith [not_lt.1 hv]
      · have hv : y.1 v ≠ 0 := fun hv => h₆ ⟨hu, hv⟩
        rcases lt_or_gt_of_ne hv with hv | hv <;> linarith

/-- **Maps to the points where `y_u` and `y_v` are not both positive** induce `0` in positive
degrees. -/
theorem absPull_eq_zero_of_not_bothPos {X : Type} [TopologicalSpace X] {f : C(X, Punct ι)}
    (h : ∀ x, ¬ bothPos u v (f x).1) {n : ℕ} (hn : 0 < n) (τ : AbsH ℝ (Punct ι) n) :
    absPull f n τ = 0 := by
  let w : Punct ι := ⟨-pairVec u v, neg_ne_zero.2 pairVec_ne_zero⟩
  have h₁ : f.Homotopic (ContinuousMap.const X w) := homotopic_of_segment fun x t h₂ => by
    have h₃ (i : ι) (hi : i = u ∨ i = v) : (1 - (t : ℝ)) * (f x).1 i = t := by
      have : (1 - (t : ℝ)) * (f x).1 i + t * -(if i = u ∨ i = v then 1 else 0) = 0 :=
        congrArg (fun y : EuclideanSpace ℝ ι => y i) h₂
      rw [ite_eq_left hi] at this
      linarith
    rcases t.2.1.eq_or_lt with h₄ | h₄
    · rw [← h₄] at h₂
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h₂
      exact (f x).2 h₂
    · have h₅ (i : ι) (hi : i = u ∨ i = v) : 0 < (f x).1 i :=
        pos_of_mul_pos_right (h₄.trans_eq (h₃ i hi).symm) (sub_nonneg.2 t.2.2)
      exact h x ⟨h₅ u (.inl rfl), h₅ v (.inr rfl)⟩
  rw [absPull_eq_of_homotopy h₁.some]
  exact absPull_const_eq_zero w hn τ

end Turn

/-! ### The set where the difference vanishes -/

variable {a : ι → ℕ} {u v : ι}

variable (u v) in
/-- **The open set `D`**: the points with `3 f(x) < d`, and the points where the coordinates `u`
and `v` of the deformed vectors `Q'(x)` and `Q''(x)` have a negative sum. -/
def vanishSet (ha : ∀ i, 2 ≤ a i) : Set (Fibre a) :=
  {x | 3 * (poly a x.val).re < lowerBound a ha} ∪
    {x | pairSum u v (turn u v (lowMap ha x)).1 < 0 ∧ pairSum u v (turn u v (highMap ha x)).1 < 0}

/-- The neighbourhood `3 f(x) < d` of the boundary. -/
def nearSet (ha : ∀ i, 2 ≤ a i) : Set (Fibre a) := {x | 3 * (poly a x.val).re < lowerBound a ha}

omit [DecidableEq ι] in
theorem isOpen_nearSet (ha : ∀ i, 2 ≤ a i) : IsOpen (nearSet (a := a) ha) :=
  isOpen_lt (continuous_const.mul
    (Complex.continuous_re.comp (continuous_poly.comp Fibre.continuous_val))) continuous_const

theorem nearSet_subset (ha : ∀ i, 2 ≤ a i) : nearSet ha ⊆ vanishSet (a := a) u v ha :=
  subset_union_left

theorem continuous_pairSum_turn {X : Type} [TopologicalSpace X] (f : C(X, Punct ι)) :
    Continuous fun x => pairSum u v (turn u v (f x)).1 := by
  have h : Continuous fun x => (turn u v (f x)).1 :=
    continuous_subtype_val.comp ((turn u v).continuous.comp f.continuous)
  exact ((continuous_coord u).comp h).add ((continuous_coord v).comp h)

theorem isOpen_vanishSet (ha : ∀ i, 2 ≤ a i) : IsOpen (vanishSet (a := a) u v ha) :=
  (isOpen_nearSet ha).union ((isOpen_lt (continuous_pairSum_turn _) continuous_const).inter
    (isOpen_lt (continuous_pairSum_turn _) continuous_const))

/-- **The complement of `D`**: there is a `φ` between `π` and `3π` for which the coordinates `u`
and `v` of `Q_φ(x)` are positive. -/
theorem exists_phase_of_notMem (ha : ∀ i, 2 ≤ a i) {x : Fibre a} (hx : x ∉ vanishSet u v ha) :
    ∃ φ, π ≤ φ ∧ φ ≤ 3 * π ∧ bothPos u v (sectorVec a φ x.val) := by
  by_cases h₁ : bothPos u v (lowMap ha x).1
  · obtain ⟨φ, h₂, h₃, h₄⟩ := exists_phase_lowMap ha x
    exact ⟨φ, h₂, h₃, h₄ ▸ h₁⟩
  · by_cases h₂ : bothPos u v (highMap ha x).1
    · exact ⟨3 * π, by linarith [Real.pi_pos], le_rfl, h₂⟩
    · exact absurd (Or.inr ⟨pairSum_turn_neg h₁, pairSum_turn_neg h₂⟩) hx

/-- **The difference class**: `Q''^* τ - Q'^* τ` comes from a class of the pair `(V, D)`. -/
theorem exists_difference (ha : ∀ i, 2 ≤ a i) (n : ℕ) (τ : AbsH ℝ (Punct ι) n) :
    ∃ c : PairH ℝ (Fibre a) (vanishSet u v ha) n,
      toAbs _ n c = absPull (highMap ha) n τ - absPull (lowMap ha) n τ := by
  refine (absPull_val_eq_zero_iff _ n _).1 ?_
  let j : C(vanishSet (a := a) u v ha, Fibre a) := ⟨Subtype.val, continuous_subtype_val⟩
  have h₁ (f : C(Fibre a, Punct ι)) : absPull f n τ = absPull ((turn u v).comp f) n τ := by
    rw [← absPull_absPull, ← absPull_eq_of_homotopy (homotopic_turn (u := u) (v := v)).some,
      absPull_id]
  have h₂ : (((turn u v).comp (highMap ha)).comp j).Homotopic
      (((turn u v).comp (lowMap ha)).comp j) := homotopic_of_segment fun x t h => by
    rcases x.2 with hx | ⟨hx, hx'⟩
    · have h₃ : highMap ha x.1 = lowMap ha x.1 := (lowMap_eq_highMap ha hx).symm
      change (1 - (t : ℝ)) • (turn u v (highMap ha x.1)).1 +
        (t : ℝ) • (turn u v (lowMap ha x.1)).1 = 0 at h
      rw [h₃, ← add_smul, sub_add_cancel, one_smul] at h
      exact (turn u v (lowMap ha x.1)).2 h
    · have h₃ : (1 - (t : ℝ)) * pairSum u v (turn u v (highMap ha x.1)).1 +
          t * pairSum u v (turn u v (lowMap ha x.1)).1 = 0 := by
        have k (i : ι) : (1 - (t : ℝ)) * (turn u v (highMap ha x.1)).1 i +
            t * (turn u v (lowMap ha x.1)).1 i = 0 :=
          congrArg (fun y : EuclideanSpace ℝ ι => y i) h
        have := k u
        have := k v
        rw [pairSum, pairSum]
        linarith
      rcases t.2.1.eq_or_lt with h₄ | h₄
      · rw [← h₄] at h₃
        linarith
      · have := mul_neg_of_pos_of_neg h₄ hx
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) hx'.le
        linarith
  rw [map_sub, sub_eq_zero, h₁ (highMap ha), h₁ (lowMap ha)]
  exact (absPull_absPull j _ n τ).trans ((LinearMap.congr_fun
    (absPull_eq_of_homotopy h₂.some n) τ).trans (absPull_absPull j _ n τ).symm)

end TopComb.BrieskornFibres
