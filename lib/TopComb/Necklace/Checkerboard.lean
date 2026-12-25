module

public import TopComb.Necklace.Alternating
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Checkerboard bisections of colored cubes

N. Alon and D. B. West, *The Borsuk–Ulam theorem and bisection of necklaces*, Proc. Amer. Math. Soc.
98 (1986), 623–628, Section 5: cut all axes of the cube `[0, 1]^d` at the same points
`0 = t 0 ≤ t 1 ≤ … ≤ t (r + 1) = 1` and color the resulting boxes like a checkerboard, that is, by
the parity of the sum of the indices (`evenCells`, `oddCells`).

* `exists_checkerboard_bisection` (Theorem 5.1): for odd `d` and `k` colors, there are `k` cuts such
  that the two parts of the checkerboard have equal measure of every color. The colors can be any
  finite measures for which the hyperplanes orthogonal to an axis are null sets.
* `exists_coloring_forall_le_cuts` (Theorem 5.1): the number `k` is best possible for `d ≥ 1`.
* `exists_set_forall_ne` (Theorem 5.2): for even `d ≥ 2` no number of cuts suffices for all
  colorings with two colors. The example is a chain of small cubes along the diagonal.

The first statement is the Borsuk–Ulam theorem for the integrals of the products of the sign
functions `stepSign` of the coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology Filter

namespace TopComb.Necklace

open TopComb.Examples
open HobbyRice (cuts continuous_cuts cuts_zero cuts_last cuts_monotone sign sign_eq_one_or_neg_one)

variable {d k r : ℕ}

/-! ### The checkerboard -/

/-- The boxes of the checkerboard with even sum of indices. -/
def evenCells (d : ℕ) (t : Fin (r + 2) → ℝ) : Set (Fin d → ℝ) :=
  {y | ∃ i : Fin d → Fin (r + 1), Even (∑ l, (i l).val) ∧
    ∀ l, y l ∈ Ioc (t (i l).castSucc) (t (i l).succ)}

/-- The boxes of the checkerboard with odd sum of indices. -/
def oddCells (d : ℕ) (t : Fin (r + 2) → ℝ) : Set (Fin d → ℝ) :=
  {y | ∃ i : Fin d → Fin (r + 1), Odd (∑ l, (i l).val) ∧
    ∀ l, y l ∈ Ioc (t (i l).castSucc) (t (i l).succ)}

/-- The half-open unit cube. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := {y | ∀ l, y l ∈ Ioc (0 : ℝ) 1}

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have : unitCube d = ⋂ l, (fun y : Fin d → ℝ => y l) ⁻¹' Ioc 0 1 := by
    ext y; simp [unitCube]
  rw [this]
  exact MeasurableSet.iInter fun l => measurable_pi_apply l measurableSet_Ioc

private theorem measurableSet_cells (t : Fin (r + 2) → ℝ) (P : ℕ → Prop) :
    MeasurableSet {y : Fin d → ℝ | ∃ i : Fin d → Fin (r + 1), P (∑ l, (i l).val) ∧
      ∀ l, y l ∈ Ioc (t (i l).castSucc) (t (i l).succ)} := by
  have : {y : Fin d → ℝ | ∃ i : Fin d → Fin (r + 1), P (∑ l, (i l).val) ∧
      ∀ l, y l ∈ Ioc (t (i l).castSucc) (t (i l).succ)} =
      ⋃ i : Fin d → Fin (r + 1), ⋃ _ : P (∑ l, (i l).val),
        ⋂ l, (fun y : Fin d → ℝ => y l) ⁻¹' Ioc (t (i l).castSucc) (t (i l).succ) := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun l => measurable_pi_apply l measurableSet_Ioc

theorem measurableSet_evenCells (t : Fin (r + 2) → ℝ) : MeasurableSet (evenCells d t) :=
  measurableSet_cells t Even

theorem measurableSet_oddCells (t : Fin (r + 2) → ℝ) : MeasurableSet (oddCells d t) :=
  measurableSet_cells t Odd

/-- A point of `(0, 1]` lies in a piece of a cut sequence. -/
theorem IsCutSeq.exists_mem_Ioc {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    ∃ i : Fin (r + 1), u ∈ Ioc (t i.castSucc) (t i.succ) := by
  classical
  let F : Finset (Fin (r + 1)) := Finset.univ.filter fun i => t i.castSucc < u
  have hF : F.Nonempty := ⟨0, by simp [F, ht.2.1, hu.1]⟩
  refine ⟨F.max' hF, (Finset.mem_filter.1 (F.max'_mem hF)).2, ?_⟩
  by_contra! hlt
  rcases Fin.eq_castSucc_or_eq_last (F.max' hF).succ with ⟨j, hj⟩ | hj
  · have h1 : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hj]; exact hlt⟩
    have h2 := F.le_max' j h1
    have h3 := congrArg Fin.val hj
    rw [Fin.le_def] at h2
    simp at h3
    omega
  · rw [hj, ht.2.2] at hlt
    exact absurd hu.2 (not_le.2 hlt)

/-- The pieces of a cut sequence are disjoint. -/
theorem IsCutSeq.eq_of_mem_Ioc {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) {u : ℝ} {i j : Fin (r + 1)}
    (hi : u ∈ Ioc (t i.castSucc) (t i.succ)) (hj : u ∈ Ioc (t j.castSucc) (t j.succ)) : i = j := by
  by_contra hne
  have key : ∀ i j : Fin (r + 1), i < j → t i.succ ≤ t j.castSucc := fun i j h =>
    ht.1 (by rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.2 hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.2 hi.1)

theorem evenCells_union_oddCells {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) :
    evenCells d t ∪ oddCells d t = unitCube d := by
  ext y
  constructor
  · have h01 (j : Fin (r + 2)) : 0 ≤ t j ∧ t j ≤ 1 :=
      ⟨by rw [← ht.2.1]; exact ht.1 (Fin.zero_le _), by rw [← ht.2.2]; exact ht.1 (Fin.le_last _)⟩
    rintro (⟨i, -, h⟩ | ⟨i, -, h⟩) l <;>
      exact ⟨(h01 _).1.trans_lt (h l).1, (h l).2.trans (h01 _).2⟩
  · intro hy
    choose i hi using fun l => ht.exists_mem_Ioc (hy l)
    exact (Nat.even_or_odd (∑ l, (i l).val)).imp (fun h => ⟨i, h, hi⟩) fun h => ⟨i, h, hi⟩

theorem disjoint_evenCells_oddCells {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) :
    Disjoint (evenCells d t) (oddCells d t) := by
  rw [disjoint_left]
  rintro y ⟨i, hi, h⟩ ⟨j, hj, h'⟩
  rw [show i = j from funext fun l => ht.eq_of_mem_Ioc (h l) (h' l)] at hi
  exact Nat.not_even_iff_odd.2 hj hi

/-! ### The sign functions -/

/-- The unit step at `u`. -/
def unitStep (u v : ℝ) : ℝ := if u ≤ v then 1 else 0

/-- The sign of the piece that contains `u`, for the cuts and signs given by a point of the sphere.
-/
def stepSign (x : Sphere k) (u : ℝ) : ℝ := ∑ i, signedIncr (unitStep u) i x

theorem stepSign_neg (x : Sphere k) (u : ℝ) : stepSign (-x) u = -stepSign x u := by
  simp only [stepSign, signedIncr_neg, Finset.sum_neg_distrib]

theorem sum_mul_unitStep {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) (a : Fin (r + 1) → ℝ) {u : ℝ}
    {i : Fin (r + 1)} (hi : u ∈ Ioc (t i.castSucc) (t i.succ)) :
    ∑ j, a j * (unitStep u (t j.succ) - unitStep u (t j.castSucc)) = a i := by
  rw [Finset.sum_eq_single i]
  · simp [unitStep, hi.2, not_le.2 hi.1]
  · intro j _ hj
    have h1 : ¬ (u ∈ Ioc (t j.castSucc) (t j.succ)) := fun h => hj (ht.eq_of_mem_Ioc h hi)
    have h2 : t j.castSucc ≤ t j.succ := ht.1 (Fin.castSucc_le_succ j)
    unfold unitStep
    by_cases h3 : u ≤ t j.castSucc
    · simp [h3, h3.trans h2]
    · have h4 : ¬ u ≤ t j.succ := fun h => h1 ⟨not_le.1 h3, h⟩
      simp [h3, h4]
  · simp

theorem isCutSeq_cuts (x : Sphere k) : IsCutSeq (cuts x) :=
  ⟨cuts_monotone x, cuts_zero x, cuts_last x⟩

theorem abs_stepSign_le (x : Sphere k) {u : ℝ} (hu : u ∈ Ioc 0 1) : |stepSign x u| ≤ 1 := by
  obtain ⟨i, hi⟩ := (isCutSeq_cuts x).exists_mem_Ioc hu
  have : stepSign x u = sign x i := by
    unfold stepSign
    simp only [signedIncr_eq]
    exact sum_mul_unitStep (isCutSeq_cuts x) _ hi
  rw [this]
  rcases sign_eq_one_or_neg_one x i with h | h <;> simp [h]

theorem measurable_stepSign (x : Sphere k) : Measurable (stepSign x) := by
  unfold stepSign
  simp only [signedIncr_eq]
  have h (v : ℝ) : Measurable fun u => unitStep u v :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact Finset.measurable_sum _ fun i _ => ((h _).sub (h _)).const_mul _

/-- The sign at `u` is locally constant in the cuts and signs, unless there is a cut at `u`. -/
theorem continuousAt_stepSign (x : Sphere k) {u : ℝ} (hu : ∀ i, cuts x i ≠ u) :
    ContinuousAt (fun x => stepSign x u) x := by
  have hstep (i : Fin (k + 2)) : ∀ᶠ x' in 𝓝 x, unitStep u (cuts x' i) = unitStep u (cuts x i) := by
    have hc : Tendsto (fun x' : Sphere k => cuts x' i) (𝓝 x) (𝓝 (cuts x i)) :=
      (continuous_cuts i).tendsto x
    unfold unitStep
    rcases lt_or_gt_of_ne (hu i) with h | h
    · filter_upwards [hc.eventually_lt_const h] with x' hx'
      simp [not_le.2 hx', not_le.2 h]
    · filter_upwards [hc.eventually_const_lt h] with x' hx'
      simp [hx'.le, h.le]
  unfold stepSign
  refine tendsto_finsetSum _ fun i _ => ?_
  have hpiece : ∀ᶠ x' in 𝓝 x, incrPiece (unitStep u) i x' = incrPiece (unitStep u) i x := by
    filter_upwards [hstep i.succ, hstep i.castSucc] with x' h1 h2
    simp only [incrPiece, h1, h2]
  have hcoord : Tendsto (fun x' : Sphere k => x'.val i) (𝓝 x) (𝓝 (x.val i)) :=
    ((PiLp.continuous_apply _ _ i).comp continuous_subtype_val).tendsto x
  refine tendsto_const_nhds.congr' (f₁ := fun _ => signedIncr (unitStep u) i x) ?_
  rcases lt_trichotomy (x.val i) 0 with h | h | h
  · filter_upwards [hpiece, hcoord.eventually_lt_const h] with x' h1 h2
    simp [signedIncr, h1, not_le.2 h2, not_le.2 h]
  · have h0 := incrPiece_zero_of_coord_zero (unitStep u) h
    filter_upwards [hpiece] with x' h1
    simp [signedIncr, h1, h0]
  · filter_upwards [hpiece, hcoord.eventually_const_lt h] with x' h1 h2
    simp [signedIncr, h1, h2.le, h.le]

/-! ### Odd dimensions -/

/-- **Checkerboard bisections in odd dimensions** (N. Alon and D. B. West (1986), Theorem 5.1). Let
`d` be odd and let `μ 0, …, μ (k - 1)` be finite measures on `ℝ^d` for which the hyperplanes
orthogonal to the axes are null sets, for instance the volumes of the colors of a measurable
coloring of the cube. There are cuts `0 = t 0 ≤ … ≤ t (k + 1) = 1`, `k` of them in `[0, 1]`, such
that the even and the odd boxes of the checkerboard with these cuts on every axis have the same
measure for every `μ j`. -/
theorem exists_checkerboard_bisection (hd : Odd d) (μ : Fin k → Measure (Fin d → ℝ))
    [∀ j, IsFiniteMeasure (μ j)] (hμ : ∀ j l c, μ j {y | y l = c} = 0) :
    ∃ t : Fin (k + 2) → ℝ, IsCutSeq t ∧ ∀ j, μ j (evenCells d t) = μ j (oddCells d t) := by
  let G (x : Sphere k) (y : Fin d → ℝ) : ℝ := ∏ l, stepSign x (y l)
  let F (x : Sphere k) (j : Fin k) : ℝ := ∫ y in unitCube d, G x y ∂μ j
  have hGm (x) : Measurable (G x) :=
    Finset.measurable_prod _ fun l _ => (measurable_stepSign x).comp (measurable_pi_apply l)
  have hF : Continuous F := by
    refine continuous_pi fun j => continuous_iff_continuousAt.2 fun x => ?_
    refine continuousAt_of_dominated (bound := fun _ => 1) (.of_forall fun x' =>
      (hGm x').aestronglyMeasurable) (.of_forall fun x' => ?_) (integrable_const _) ?_
    · refine (ae_restrict_mem (measurableSet_unitCube d)).mono fun y hy => ?_
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => abs_stepSign_le x' (hy l)
    · have h1 : ∀ᵐ y ∂(μ j).restrict (unitCube d), ∀ l i, cuts x i ≠ y l := by
        refine ae_restrict_of_ae (ae_all_iff.2 fun l => ae_all_iff.2 fun i => ?_)
        rw [ae_iff]
        convert hμ j l (cuts x i) using 2
        ext y
        simp [eq_comm]
      exact h1.mono fun y hy => tendsto_finsetProd _ fun l _ => continuousAt_stepSign x (hy l)
  have hodd (x) : F (-x) = -F x := by
    funext j
    change ∫ y in unitCube d, G (-x) y ∂μ j = -∫ y in unitCube d, G x y ∂μ j
    rw [← integral_neg]
    congr 1
    funext y
    simp only [G, stepSign_neg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
      hd.neg_one_pow, neg_one_mul]
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd le_rfl hF hodd
  obtain ⟨t, ht, hsum⟩ :=
    exists_alternating_of_signed (cuts x) (isCutSeq_cuts x) (sign x) (sign_eq_one_or_neg_one x)
  -- the sign function is alternating for the cuts `t`
  have hstep {u : ℝ} {i : Fin (k + 1)} (hi : u ∈ Ioc (t i.castSucc) (t i.succ)) :
      stepSign x u = sign x 0 * (-1) ^ i.val := by
    unfold stepSign
    simp only [signedIncr_eq]
    rw [hsum, sum_mul_unitStep ht _ hi]
  have hG {y : Fin d → ℝ} {i : Fin d → Fin (k + 1)}
      (hi : ∀ l, y l ∈ Ioc (t (i l).castSucc) (t (i l).succ)) :
      G x y = sign x 0 ^ d * (-1) ^ (∑ l, (i l).val) := by
    simp only [G]
    rw [Finset.prod_congr rfl fun l _ => hstep (hi l), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  refine ⟨t, ht, fun j => ?_⟩
  have h0 : ∫ y in unitCube d, G x y ∂μ j = 0 := congrFun hx j
  have h1 : ∫ y in unitCube d, G x y ∂μ j =
      sign x 0 ^ d * ((μ j).real (evenCells d t) - (μ j).real (oddCells d t)) := by
    have he : ∫ y in evenCells d t, G x y ∂μ j = (μ j).real (evenCells d t) * sign x 0 ^ d := by
      rw [setIntegral_congr_fun (g := fun _ => sign x 0 ^ d) (measurableSet_evenCells t),
        setIntegral_const, smul_eq_mul]
      rintro y ⟨i, hi, hy⟩
      simp only [hG hy, hi.neg_one_pow, mul_one]
    have ho : ∫ y in oddCells d t, G x y ∂μ j = (μ j).real (oddCells d t) * -sign x 0 ^ d := by
      rw [setIntegral_congr_fun (g := fun _ => -sign x 0 ^ d) (measurableSet_oddCells t),
        setIntegral_const, smul_eq_mul]
      rintro y ⟨i, hi, hy⟩
      simp only [hG hy, hi.neg_one_pow, mul_neg_one]
    have hint : IntegrableOn (G x) (unitCube d) (μ j) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (hGm x).aestronglyMeasurable ?_
      refine (ae_restrict_mem (measurableSet_unitCube d)).mono fun y hy => ?_
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => abs_stepSign_le x (hy l)
    rw [← evenCells_union_oddCells ht] at hint ⊢
    rw [setIntegral_union (disjoint_evenCells_oddCells ht) (measurableSet_oddCells t)
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right), he, ho]
    ring
  have h2 : sign x 0 ^ d ≠ 0 :=
    pow_ne_zero _ (by rcases sign_eq_one_or_neg_one x 0 with h | h <;> rw [h] <;> norm_num)
  rw [h1, mul_eq_zero, or_iff_right h2, sub_eq_zero] at h0
  exact (measureReal_eq_measureReal_iff).1 h0

/-! ### The bound in odd dimensions is best possible -/

/-- If there is no cut inside `[a, b]`, then the interval lies in one piece. -/
theorem IsCutSeq.exists_Ioc_subset {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (h : ∀ p, t p ∉ Ioo a b) :
    ∃ i : Fin (r + 1), Ioc a b ⊆ Ioc (t i.castSucc) (t i.succ) := by
  obtain ⟨i, hi⟩ := ht.exists_mem_Ioc (u := b) ⟨ha.trans_lt hab, hb⟩
  exact ⟨i, Ioc_subset_Ioc (not_lt.1 fun h' => h i.castSucc ⟨h', hi.1⟩) hi.2⟩

/-- The cube with the same interval `(a, b]` on every axis. -/
def diagonalCube (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) := {y | ∀ l, y l ∈ Ioc a b}

theorem diagonalCube_eq_pi (d : ℕ) (a b : ℝ) :
    diagonalCube d a b = Set.pi univ fun _ => Ioc a b := by
  ext y; simp [diagonalCube]

theorem measurableSet_diagonalCube (d : ℕ) (a b : ℝ) : MeasurableSet (diagonalCube d a b) := by
  rw [diagonalCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_diagonalCube (d : ℕ) (a b : ℝ) :
    volume (diagonalCube d a b) = ENNReal.ofReal (b - a) ^ d := by
  rw [diagonalCube_eq_pi, volume_pi_pi]
  simp

/-- A diagonal cube without cuts lies in a box on the diagonal, whose sum of indices is a multiple
of `d`. -/
theorem IsCutSeq.exists_diagonalCube_subset {t : Fin (r + 2) → ℝ} (ht : IsCutSeq t) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h : ∀ p, t p ∉ Ioo a b) :
    diagonalCube d a b ⊆ evenCells d t ∨ ¬ Even d ∧ diagonalCube d a b ⊆ oddCells d t := by
  obtain ⟨i, hi⟩ := ht.exists_Ioc_subset ha hab hb h
  have hsum : ∑ _l : Fin d, i.val = d * i.val := by simp
  rcases Nat.even_or_odd (d * i.val) with h1 | h1
  · exact Or.inl fun y hy => ⟨fun _ => i, by rwa [hsum], fun l => hi (hy l)⟩
  · exact Or.inr ⟨Nat.not_even_iff_odd.2 (Nat.odd_mul.1 h1).1,
      fun y hy => ⟨fun _ => i, by rwa [hsum], fun l => hi (hy l)⟩⟩

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have : unitCube d = diagonalCube d 0 1 := rfl
  rw [this, volume_diagonalCube]
  simp

/-- **The number of cuts in odd dimensions is best possible** (N. Alon and D. B. West (1986),
Theorem 5.1). For `d ≥ 1` and `k ≥ 1` there is a partition of the cube into `k` measurable colors
such that every checkerboard whose parts have equal volume of every color has at least `k` cuts.
Colors `0, …, k - 2` are small cubes on the diagonal, and the last color is the rest. -/
theorem exists_coloring_forall_le_cuts (hd : d ≠ 0) (k : ℕ) :
    ∃ A : Fin (k + 1) → Set (Fin d → ℝ), (∀ j, MeasurableSet (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ⋃ j, A j = unitCube d ∧
      ∀ (r : ℕ) (t : Fin (r + 2) → ℝ), IsCutSeq t →
        (∀ j, volume (A j ∩ evenCells d t) = volume (A j ∩ oddCells d t)) → k + 1 ≤ r := by
  classical
  -- the side of the small cubes
  let ε : ℝ := 1 / (2 * d * (k + 1))
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hε : 0 < ε := by positivity
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hd)
  have hkε : d * (k * ε) < 1 / 2 := by
    have : d * (k * ε) = k / (k + 1) * (1 / 2) := by simp only [ε]; field_simp
    rw [this]
    have : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have hkε1 : k * ε < 1 / 2 := lt_of_le_of_lt
    (le_mul_of_one_le_left (by positivity) hd1) hkε
  let Q (i : ℕ) : Set (Fin d → ℝ) := diagonalCube d (i * ε) ((i + 1) * ε)
  have hle {i j : ℕ} (h : i < j) : ((i : ℝ) + 1) * ε ≤ j * ε := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this hε.le
  have hQdisj {i j : ℕ} (h : i < j) : Disjoint (Q i) (Q j) := disjoint_left.2 fun y h1 h2 => by
    have l : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    exact absurd ((h1 l).2.trans (hle h)) (not_le.2 (h2 l).1)
  have hQsub (i : Fin k) : Q i ⊆ unitCube d := fun y hy l =>
    ⟨lt_of_le_of_lt (by positivity) (hy l).1, (hy l).2.trans ((hle i.isLt).trans (by linarith))⟩
  have hQm (i : ℕ) : MeasurableSet (Q i) := measurableSet_diagonalCube _ _ _
  let R : Set (Fin d → ℝ) := unitCube d \ ⋃ i : Fin k, Q i
  have hRm : MeasurableSet R :=
    (measurableSet_unitCube d).diff (MeasurableSet.iUnion fun i => hQm i)
  let A : Fin (k + 1) → Set (Fin d → ℝ) := Fin.snoc (fun i : Fin k => Q i) R
  have hAcast (i : Fin k) : A i.castSucc = Q i := by simp [A]
  have hAlast : A (Fin.last k) = R := by simp [A]
  have hRdisj (i : Fin k) : Disjoint (Q i) R :=
    disjoint_left.2 fun y h1 h2 => h2.2 (mem_iUnion.2 ⟨i, h1⟩)
  refine ⟨A, fun j => ?_, fun i j => ?_, ?_, fun r t ht hbis => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · rwa [hAlast]
    · rw [hAcast]; exact hQm i
  · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i <;> revert h <;>
      refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
    · exact absurd rfl h
    · rw [hAlast, hAcast]; exact (hRdisj j).symm
    · rw [hAlast, hAcast]; exact hRdisj i
    · rw [hAcast, hAcast]
      rcases lt_trichotomy i j with h1 | rfl | h1
      · exact hQdisj h1
      · exact absurd rfl h
      · exact (hQdisj h1).symm
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      revert hj
      refine Fin.lastCases (fun h => ?_) (fun i h => ?_) j
      · rw [hAlast] at h; exact h.1
      · rw [hAcast] at h; exact hQsub i h
    · intro hy
      by_cases h : ∃ i : Fin k, y ∈ Q i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i.castSucc, by rwa [hAcast]⟩
      · exact ⟨Fin.last k, by rw [hAlast]; exact ⟨hy, fun h' => h (mem_iUnion.1 h')⟩⟩
  -- there is a cut inside of each of `k + 1` disjoint intervals
  · let b (j : Fin (k + 1)) : ℝ := if j.val < k then (j + 1) * ε else 1
    have hdisj := disjoint_evenCells_oddCells (d := d) ht
    have hcut (j : Fin (k + 1)) : ∃ p, t p ∈ Ioo (j * ε) (b j) := by
      by_contra! hno
      by_cases hj : j.val < k
      · -- a small cube
        simp only [b, hj, ite_true] at hno
        have hb := hbis (Fin.castSucc ⟨j.val, hj⟩)
        rw [hAcast] at hb
        have hpos : volume (Q j.val) ≠ 0 := by
          simp only [Q, volume_diagonalCube]
          refine pow_ne_zero _ (ENNReal.ofReal_pos.2 ?_).ne'
          linarith
        have hle1 : ((j.val : ℝ) + 1) * ε ≤ 1 := (hle hj).trans (by linarith)
        rcases ht.exists_diagonalCube_subset (d := d) (by positivity)
          (by linarith : (j.val : ℝ) * ε < (j.val + 1) * ε) hle1 hno with h | ⟨-, h⟩
        · rw [inter_eq_left.2 h, (hdisj.mono_left h).inter_eq, measure_empty] at hb
          exact hpos hb
        · rw [inter_eq_left.2 h, (hdisj.symm.mono_left h).inter_eq, measure_empty] at hb
          exact hpos hb.symm
      · -- the large cube
        have hjk : j.val = k := by omega
        simp only [b, hj, ite_false] at hno
        rw [hjk] at hno
        have hb := hbis (Fin.last k)
        rw [hAlast] at hb
        let L : Set (Fin d → ℝ) := diagonalCube d (k * ε) 1
        have hLR : L ⊆ R := by
          refine fun y hy => ⟨fun l => ⟨lt_of_le_of_lt (by positivity) (hy l).1, (hy l).2⟩, ?_⟩
          rw [mem_iUnion]
          rintro ⟨i, hi⟩
          have l : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
          exact absurd ((hi l).2.trans (hle i.isLt)) (not_le.2 (hy l).1)
        have hL : 1 / 2 < (volume L).toReal := by
          rw [volume_diagonalCube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
          have := one_add_mul_le_pow (a := -(k * ε)) (by linarith) d
          rw [← sub_eq_add_neg] at this
          linarith
        -- the two parts have together volume at most one
        have hsum : volume (R ∩ evenCells d t) + volume (R ∩ oddCells d t) ≤ 1 := by
          rw [← measure_union (hdisj.mono inter_subset_right inter_subset_right)
            (hRm.inter (measurableSet_oddCells t)), ← volume_unitCube d]
          exact measure_mono (union_subset (inter_subset_left.trans sdiff_subset)
            (inter_subset_left.trans sdiff_subset))
        have hhalf {P : Set (Fin d → ℝ)} (hP : L ⊆ P)
            (hP2 : volume (R ∩ P) + volume (R ∩ P) ≤ 1) : False := by
          have h1 : volume L ≤ volume (R ∩ P) := measure_mono (subset_inter hLR hP)
          have h2 : volume L + volume L ≤ 1 := (add_le_add h1 h1).trans hP2
          have h3 := ENNReal.toReal_mono ENNReal.one_ne_top h2
          have h4 : volume L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h2)
          rw [ENNReal.toReal_add h4 h4, ENNReal.toReal_one] at h3
          linarith
        rcases ht.exists_diagonalCube_subset (d := d) (by positivity)
          (by linarith : (k : ℝ) * ε < 1) le_rfl hno with h | ⟨-, h⟩
        · exact hhalf h (by rwa [← hb] at hsum)
        · exact hhalf h (by rwa [hb] at hsum)
    choose p hp using hcut
    have hb1 (j : Fin (k + 1)) : b j ≤ 1 := by
      simp only [b]
      split_ifs with h
      · exact (hle h).trans (by linarith)
      · exact le_rfl
    have hp0 (j) : p j ≠ 0 := fun h => by
      have := (hp j).1
      rw [h, ht.2.1] at this
      exact absurd this (not_lt.2 (by positivity))
    have hpl (j) : p j ≠ Fin.last (r + 1) := fun h => by
      have := (hp j).2
      rw [h, ht.2.2] at this
      exact absurd this (not_lt.2 (hb1 j))
    have hinj : Function.Injective p := by
      have key : ∀ i j : Fin (k + 1), i < j → p i ≠ p j := fun i j h he => by
        have h1 := (hp i).2
        have h2 := (hp j).1
        rw [he] at h1
        simp only [b, (show i.val < k by have := Fin.lt_def.1 h; omega), ite_true] at h1
        linarith [hle (Fin.lt_def.1 h)]
      intro i j he
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key i j h he
      · exact key j i h he.symm
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k + 1))))
      (t := (Finset.univ.erase 0).erase (Fin.last (r + 1))) p
      (fun j _ => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hpl j, Finset.mem_erase.2
        ⟨hp0 j, Finset.mem_univ _⟩⟩)) hinj.injOn
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨(Fin.last_pos).ne', Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at h1
    omega

/-! ### Even dimensions -/

/-- **There is no bound in even dimensions** (N. Alon and D. B. West (1986), Theorem 5.2). For even
`d ≥ 2` and every `n` there is a measurable subset `A` of the cube such that no checkerboard with at
most `n` cuts has parts with equal volume of `A`. Hence the coloring of the cube by `A` and its
complement has no bisection of size at most `n`. The set `A` consists of `2 n + 1` cubes along the
diagonal; at least `n + 1` of them are not cut, and these lie in even boxes. -/
theorem exists_set_forall_ne (hd : Even d) (hd0 : d ≠ 0) (n : ℕ) :
    ∃ A : Set (Fin d → ℝ), MeasurableSet A ∧ A ⊆ unitCube d ∧
      ∀ (r : ℕ) (t : Fin (r + 2) → ℝ), r ≤ n → IsCutSeq t →
        volume (A ∩ evenCells d t) ≠ volume (A ∩ oddCells d t) := by
  classical
  let M : ℕ := 2 * n + 1
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.succ_pos _)
  let Q (i : ℕ) : Set (Fin d → ℝ) := diagonalCube d (i / M) ((i + 1) / M)
  have hQm (i : ℕ) : MeasurableSet (Q i) := measurableSet_diagonalCube _ _ _
  have hle {i j : ℕ} (h : i < j) : ((i : ℝ) + 1) / M ≤ j / M := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact div_le_div_of_nonneg_right this hM.le
  have hle1 (i : Fin M) : ((i.val : ℝ) + 1) / M ≤ 1 := (hle i.isLt).trans_eq (div_self hM.ne')
  have hlt (i : ℕ) : (i : ℝ) / M < (i + 1) / M := div_lt_div_of_pos_right (by linarith) hM
  have hQdisj {i j : ℕ} (h : i ≠ j) : Disjoint (Q i) (Q j) := by
    have key : ∀ i j : ℕ, i < j → Disjoint (Q i) (Q j) := fun i j h =>
      disjoint_left.2 fun y h1 h2 => by
        have l : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
        exact absurd ((h1 l).2.trans (hle h)) (not_le.2 (h2 l).1)
    rcases lt_or_gt_of_ne h with h | h
    · exact key i j h
    · exact (key j i h).symm
  let v : ENNReal := ENNReal.ofReal (1 / M) ^ d
  have hv (i : ℕ) : volume (Q i) = v := by
    simp only [Q, volume_diagonalCube, v]
    congr 2
    field_simp
    ring
  have hv0 : v ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvt : v ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hunion (S : Finset (Fin M)) : volume (⋃ i ∈ S, Q i) = S.card * v := by
    rw [measure_biUnion_finset (fun i _ j _ h => hQdisj (Fin.val_injective.ne h)) fun i _ => hQm i,
      Finset.sum_congr rfl fun (i : Fin M) _ => hv i, Finset.sum_const, nsmul_eq_mul]
  let A : Set (Fin d → ℝ) := ⋃ i : Fin M, Q i
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun i => hQm i
  have hAv : volume A = M * v := by
    have := hunion Finset.univ
    simpa using this
  refine ⟨A, hAm, iUnion_subset fun i y hy l =>
    ⟨lt_of_le_of_lt (by positivity) (hy l).1, (hy l).2.trans (hle1 i)⟩, fun r t hr ht heq => ?_⟩
  -- the cubes with a cut
  let S : Finset (Fin M) :=
    Finset.univ.filter fun i => ∃ p, t p ∈ Ioo ((i.val : ℝ) / M) ((i + 1) / M)
  have hS : S.card ≤ r := by
    choose! p hp using fun (i : Fin M) (hi : i ∈ S) => (Finset.mem_filter.1 hi).2
    have h1 := Finset.card_le_card_of_injOn (s := S)
      (t := (Finset.univ.erase 0).erase (Fin.last (r + 1))) p
      (fun i hi => ?_) fun i hi j hj he => ?_
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨(Fin.last_pos).ne', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    · have h2 := hp i hi
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_erase.2
        ⟨fun h => ?_, Finset.mem_univ _⟩⟩)
      · rw [h, ht.2.2] at h2
        exact absurd h2.2 (not_lt.2 (hle1 i))
      · rw [h, ht.2.1] at h2
        exact absurd h2.1 (not_lt.2 (by positivity))
    · have h2 := hp i hi
      have h3 := hp j hj
      rw [he] at h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [h2.2, h3.1, hle (Fin.lt_def.1 h)]
      · linarith [h2.1, h3.2, hle (Fin.lt_def.1 h)]
  have hsub : (⋃ i ∈ Sᶜ, Q i) ⊆ A ∩ evenCells d t := by
    refine iUnion₂_subset fun i hi => subset_inter (subset_iUnion (fun i : Fin M => Q i) i) ?_
    have hno : ∀ p, t p ∉ Ioo ((i.val : ℝ) / M) ((i + 1) / M) := by
      simpa [S] using hi
    rcases ht.exists_diagonalCube_subset (d := d) (by positivity) (hlt i) (hle1 i) hno with h | h
    · exact h
    · exact absurd hd h.1
  have h1 : ((n + 1 : ℕ) : ENNReal) * v ≤ volume (A ∩ evenCells d t) := by
    refine le_trans ?_ (measure_mono hsub)
    rw [hunion, Finset.card_compl, Fintype.card_fin]
    gcongr
    omega
  have h2 : volume (A ∩ evenCells d t) + volume (A ∩ oddCells d t) ≤ M * v := by
    rw [← hAv, ← measure_union ((disjoint_evenCells_oddCells ht).mono inter_subset_right
      inter_subset_right) (hAm.inter (measurableSet_oddCells t))]
    exact measure_mono (union_subset inter_subset_left inter_subset_left)
  rw [← heq] at h2
  have h3 := (add_le_add h1 h1).trans h2
  rw [← add_mul, ENNReal.mul_le_mul_iff_left hv0 hvt] at h3
  have h4 : n + 1 + (n + 1) ≤ M := by exact_mod_cast h3
  omega

end TopComb.Necklace
