module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Figiel–Lindenstrauss–Milman inequality

Let `P` be a polytope in `ℝ ^ n` with `f₀` vertices and `f_{n - 1}` facets that contains the ball of
radius `r` and is contained in the ball of radius `R` around the origin. Then
`n ^ 2 ≤ 4 (R / r) ^ 2 log (2 f₀) log (2 f_{n - 1})`.

## Main results

* `card_signVec_inner_ge_le`: Hoeffding's bound for the number of sign vectors in a half-space.
* `sq_card_le_log_card_mul_log_card`: the inequality for a polytope given as the convex hull of a
  finite set and as an intersection of half-spaces.
* `polytopeFacets_ncard_le`: an intersection of `m` half-spaces has at most `m` facets.
* `sq_card_le_log_vertices_mul_log_facets`: the inequality for vertices and facets.
* `card_mul_sq_le_log_card`: at least `exp (n (r / R) ^ 2 / 2)` points are needed for a polytope
  between the two balls.

The proof is a counting argument with sign vectors: a sign vector `ε` has `⟪ε, ε⟫ = n`, and this is
at most the product of the largest inner product of `ε` with a vertex and the largest inner product
with a vertex of the polar polytope.

## References

* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* T. Milo, *On the Figiel–Lindenstrauss–Milman inequality*, arXiv:2504.13571.
-/

@[expose] public section

open Finset Real Set
open scoped InnerProductSpace

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- The vector with coordinates `1` and `-1` given by `ε`. -/
noncomputable def signVec (ε : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => if ε i then 1 else -1

theorem inner_signVec (v : EuclideanSpace ℝ ι) (ε : ι → Bool) :
    ⟪v, signVec ε⟫_ℝ = ∑ i, v i * (if ε i then 1 else -1) := by
  simp [signVec, PiLp.inner_apply]

theorem inner_signVec_self (ε : ι → Bool) : ⟪signVec ε, signVec ε⟫_ℝ = Fintype.card ι := by
  rw [inner_signVec]
  calc _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
        simp only [signVec]
        split_ifs <;> norm_num
    _ = _ := by simp

/-- **Hoeffding's bound** for sign vectors: at most `2 ^ n exp (-s ^ 2 / (2 R ^ 2))` sign vectors
have inner product at least `s` with a vector of norm at most `R`. -/
theorem card_signVec_inner_ge_le [DecidableEq ι] {v : EuclideanSpace ℝ ι} {R s : ℝ}
    (hR : 0 < R) (hv : ‖v‖ ≤ R) (hs : 0 ≤ s) :
    (({ε : ι → Bool | s ≤ ⟪v, signVec ε⟫_ℝ} : Finset (ι → Bool)).card : ℝ) ≤
      2 ^ Fintype.card ι * exp (-(s ^ 2 / (2 * R ^ 2))) := by
  classical
  set l : ℝ := s / R ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 : ∑ ε : ι → Bool, exp (l * ⟪v, signVec ε⟫_ℝ) = ∏ i, (2 * cosh (l * v i)) := by
    have h2 : ∀ i, 2 * cosh (l * v i) =
        ∑ b ∈ (univ : Finset Bool), exp (l * (v i * if b then 1 else -1)) := fun i => by
      rw [Fintype.sum_bool, cosh_eq]
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      ring
    simp only [h2]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [inner_signVec, Finset.mul_sum, exp_sum]
  have h3 : ∏ i, (2 * cosh (l * v i)) ≤ 2 ^ Fintype.card ι * exp (l ^ 2 * R ^ 2 / 2) := by
    calc ∏ i, (2 * cosh (l * v i)) ≤ ∏ i, (2 * exp ((l * v i) ^ 2 / 2)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
            mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) zero_le_two
      _ = 2 ^ Fintype.card ι * exp (l ^ 2 * ‖v‖ ^ 2 / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← exp_sum,
            EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
          congr 2
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by gcongr
  have h4 : ((univ.filter fun ε : ι → Bool => s ≤ ⟪v, signVec ε⟫_ℝ).card : ℝ) * exp (l * s) ≤
      ∑ ε : ι → Bool, exp (l * ⟪v, signVec ε⟫_ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun ε hε => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (exp_pos _).le)
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hε).2 hl0)
  have h5 := (h4.trans (h1.le.trans h3))
  rw [← le_div_iff₀ (exp_pos _), mul_div_assoc, ← exp_sub] at h5
  refine h5.trans (le_of_eq ?_)
  congr 2
  rw [hl]
  field_simp
  ring

/-- A sign vector that has small inner products with the vectors of two finite sets. -/
theorem exists_signVec_inner_lt {V F : Finset (EuclideanSpace ℝ ι)} {R ρ s t : ℝ} (hR : 0 < R)
    (hρ : 0 < ρ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hV : ∀ v ∈ V, ‖v‖ ≤ R) (hF : ∀ y ∈ F, ‖y‖ ≤ ρ)
    (h : V.card * exp (-(s ^ 2 / (2 * R ^ 2))) + F.card * exp (-(t ^ 2 / (2 * ρ ^ 2))) < 1) :
    ∃ ε : ι → Bool, (∀ v ∈ V, ⟪v, signVec ε⟫_ℝ < s) ∧ ∀ y ∈ F, ⟪y, signVec ε⟫_ℝ < t := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (univ : Finset (ι → Bool)) ⊆
      (V.biUnion fun v => univ.filter fun ε => s ≤ ⟪v, signVec ε⟫_ℝ) ∪
        F.biUnion fun y => univ.filter fun ε => t ≤ ⟪y, signVec ε⟫_ℝ := fun ε _ => by
    by_cases h2 : ∀ v ∈ V, ⟪v, signVec ε⟫_ℝ < s
    · obtain ⟨y, hy, h3⟩ := hcon ε h2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, by simpa using h3⟩)
    · push Not at h2
      obtain ⟨v, hv, h3⟩ := h2
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v, hv, by simpa using h3⟩)
  have h2 : ((univ : Finset (ι → Bool)).card : ℝ) ≤
      ∑ v ∈ V, ((univ.filter fun ε : ι → Bool => s ≤ ⟪v, signVec ε⟫_ℝ).card : ℝ) +
        ∑ y ∈ F, ((univ.filter fun ε : ι → Bool => t ≤ ⟪y, signVec ε⟫_ℝ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have h3 := h2.trans (add_le_add
    (Finset.sum_le_sum fun v hv => card_signVec_inner_ge_le hR (hV v hv) hs)
    (Finset.sum_le_sum fun y hy => card_signVec_inner_ge_le hρ (hF y hy) ht))
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool] at h3
  push_cast at h3
  have h4 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h5 := mul_lt_mul_of_pos_left h h4
  linarith

/-- The inner product with a point of a convex hull. -/
theorem inner_lt_of_mem_convexHull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Set E} {x z : E} {s : ℝ} (hx : x ∈ convexHull ℝ V) (h : ∀ v ∈ V, ⟪v, z⟫_ℝ < s) :
    ⟪x, z⟫_ℝ < s := by
  have h1 : Convex ℝ {y : E | ⟪y, z⟫_ℝ < s} := by
    refine convex_halfSpace_lt (f := fun y => ⟪y, z⟫_ℝ) ⟨fun a b => ?_, fun c a => ?_⟩ s
    · exact inner_add_left _ _ _
    · exact real_inner_smul_left _ _ _
  exact convexHull_min (fun v hv => h v hv) h1 hx

/-- **Few vertices far from the sphere**: the convex hull of a finite set `V` in `ℝ ^ n` that
contains the ball of radius `r` and is contained in the ball of radius `R` has at least `exp (n (r /
R) ^ 2 / 2)` elements. This is Theorem 4.3 of arXiv:2504.13571, with a constant. -/
theorem card_mul_sq_le_log_card {V : Finset (EuclideanSpace ℝ ι)} {r R : ℝ} (hr : 0 < r)
    (hrV : Metric.closedBall 0 r ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)))
    (hVR : (V : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 R) :
    (Fintype.card ι : ℝ) * (r / R) ^ 2 / 2 ≤ log V.card := by
  have hVne : V.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨0, hrV (Metric.mem_closedBall_self hr.le)⟩
  have hVc : (0 : ℝ) < V.card := Nat.cast_pos.2 hVne.card_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_div]
    exact log_nonneg (Nat.one_le_cast.2 hVne.card_pos)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hV : ∀ v ∈ V, ‖v‖ ≤ R := fun v hv => by simpa using hVR hv
  by_contra hcon
  rw [not_le] at hcon
  -- the point of the small ball in the direction of a sign vector
  set n : ℝ := (Fintype.card ι : ℝ)
  have hpt : ∀ ε : ι → Bool, (r / √n) • signVec ε ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) :=
    fun ε => hrV (by
      have h1 : ‖signVec ε‖ = √n := by
        rw [show n = ⟪signVec ε, signVec ε⟫_ℝ from (inner_signVec_self ε).symm,
          real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
      rw [mem_closedBall_zero_iff, norm_smul, h1, norm_div, norm_of_nonneg hr.le,
        norm_of_nonneg (sqrt_nonneg _), div_mul_cancel₀ _ (sqrt_pos.2 hn).ne'])
  have hR : 0 < R := by
    rcases lt_or_ge 0 R with h | h
    · exact h
    have h1 : ∀ v ∈ V, ⟪v, signVec fun _ : ι => true⟫_ℝ < r * √n := fun v hv => by
      have : v = 0 := norm_le_zero_iff.1 ((hV v hv).trans h)
      rw [this, inner_zero_left]
      positivity
    have h2 := inner_lt_of_mem_convexHull (hpt fun _ => true) h1
    rw [real_inner_smul_left, inner_signVec_self, div_mul_eq_mul_div, mul_div_assoc,
      div_sqrt] at h2
    exact absurd h2 (lt_irrefl _)
  obtain ⟨ε, hε, -⟩ := exists_signVec_inner_lt (V := V) (F := ∅) (s := r * √n) (t := 0) hR one_pos
    (by positivity) le_rfl hV (by simp) (by
      rw [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, mul_pow, sq_sqrt hn.le]
      calc (V.card : ℝ) * exp (-(r ^ 2 * n / (2 * R ^ 2)))
          = exp (log V.card - n * (r / R) ^ 2 / 2) := by
            rw [sub_eq_add_neg, exp_add, exp_log hVc]
            congr 3
            field_simp
        _ < 1 := exp_lt_one_iff.2 (by linarith))
  have h2 := inner_lt_of_mem_convexHull (hpt ε) hε
  rw [real_inner_smul_left, inner_signVec_self, div_mul_eq_mul_div, mul_div_assoc, div_sqrt] at h2
  exact lt_irrefl _ h2

/-- **The Figiel–Lindenstrauss–Milman inequality** (Theorem 1.1 of arXiv:2504.13571, with an
explicit constant) for a polytope in `ℝ ^ n` that is the convex hull of a finite set `V` and the
intersection of the half-spaces `⟪y, x⟫ ≤ 1` for `y` in a finite set `F`. -/
theorem sq_card_le_log_card_mul_log_card {V F : Finset (EuclideanSpace ℝ ι)} {r R : ℝ} (hr : 0 < r)
    (hVF : convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) = {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1})
    (hrV : Metric.closedBall 0 r ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)))
    (hVR : (V : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 R) :
    (Fintype.card ι : ℝ) ^ 2 ≤ 4 * (R / r) ^ 2 * log (2 * V.card) * log (2 * F.card) := by
  have hVne : V.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨0, hrV (Metric.mem_closedBall_self hr.le)⟩
  have hVc : (1 : ℝ) ≤ V.card := Nat.one_le_cast.2 hVne.card_pos
  have hlV : 0 < log (2 * V.card) := log_pos (by linarith)
  have hlF : 0 ≤ log (2 * F.card) := by
    rcases F.eq_empty_or_nonempty with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ F.card := Nat.one_le_cast.2 h.card_pos
      exact log_nonneg (by linarith)
  by_contra hcon
  rw [not_le] at hcon
  set n : ℝ := (Fintype.card ι : ℝ) with hn'
  have hn : 0 < n := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h] at hcon
    have : 0 ≤ 4 * (R / r) ^ 2 * log (2 * V.card) * log (2 * F.card) := by positivity
    linarith
  have hV : ∀ v ∈ V, ‖v‖ ≤ R := fun v hv => by simpa using hVR hv
  have hF : ∀ y ∈ F, ‖y‖ ≤ r⁻¹ := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h0
    · rw [norm_zero]
      positivity
    have h1 : (r / ‖y‖) • y ∈ {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1} := hVF ▸ hrV (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_div, norm_norm, norm_of_nonneg hr.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)])
    have h2 := h1 y hy
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)] at h2
    rwa [← one_div, le_div_iff₀ hr, mul_comm]
  have hR : 0 < R := by
    have h1 := card_mul_sq_le_log_card hr hrV hVR
    by_contra h
    obtain ⟨v, hv⟩ := hVne
    have hR0 : R = 0 := le_antisymm (not_lt.1 h) ((norm_nonneg v).trans (hV v hv))
    have h2 : convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) ⊆ {0} := convexHull_min (fun w hw => by
      have := hV w hw
      rw [hR0] at this
      exact norm_le_zero_iff.1 this) (convex_singleton 0)
    have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hn)
    have h3 : signVec (fun _ : ι => true) ≠ 0 := fun h3 => by
      have h4 := inner_signVec_self (fun _ : ι => true)
      rw [h3, inner_zero_left] at h4
      exact hn.ne h4
    have h4 : (r / ‖signVec fun _ : ι => true‖) • signVec (fun _ : ι => true) ∈
        ({0} : Set (EuclideanSpace ℝ ι)) := h2 (hrV (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_div, norm_norm, norm_of_nonneg hr.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h3)]))
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact (div_pos hr (norm_pos_iff.2 h3)).ne' h5
    · exact h3 h5
  set s : ℝ := R * √(2 * log (2 * V.card)) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 2 * R ^ 2 * log (2 * V.card) := by
    rw [hs, mul_pow, sq_sqrt (by positivity)]
    ring
  obtain ⟨ε, h1, h2⟩ := exists_signVec_inner_lt (V := V) (F := F) (s := s) (t := n / s) hR
    (inv_pos.2 hr) hs0.le (by positivity) hV hF (by
      have h3 : (V.card : ℝ) * exp (-(s ^ 2 / (2 * R ^ 2))) = 1 / 2 := by
        rw [hs2, mul_div_cancel_left₀ _ (by positivity), exp_neg, exp_log (by linarith)]
        field_simp
      have h4 : (F.card : ℝ) * exp (-((n / s) ^ 2 / (2 * r⁻¹ ^ 2))) < 1 / 2 := by
        rcases F.eq_empty_or_nonempty with h | h
        · simp [h]
        have h5 : (0 : ℝ) < F.card := Nat.cast_pos.2 h.card_pos
        have h6 : log (2 * F.card) < (n / s) ^ 2 / (2 * r⁻¹ ^ 2) := by
          rw [div_pow, hs2, inv_pow]
          rw [show n ^ 2 / (2 * R ^ 2 * log (2 * V.card)) / (2 * (r ^ 2)⁻¹) =
            n ^ 2 / (4 * (R / r) ^ 2 * log (2 * V.card)) by field_simp; ring]
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have h7 : exp (-((n / s) ^ 2 / (2 * r⁻¹ ^ 2))) < (2 * F.card : ℝ)⁻¹ := by
          rw [← exp_log (show (0 : ℝ) < 2 * F.card by positivity), ← exp_neg]
          exact exp_lt_exp.2 (neg_lt_neg h6)
        calc _ < (F.card : ℝ) * (2 * F.card : ℝ)⁻¹ := mul_lt_mul_of_pos_left h7 h5
          _ = 1 / 2 := by field_simp
      linarith)
  have hx : (n / s)⁻¹ • signVec ε ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ ι)) := by
    rw [hVF]
    intro y hy
    rw [real_inner_smul_right, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (h2 y hy).le
  have h3 := inner_lt_of_mem_convexHull hx h1
  rw [real_inner_smul_left, inner_signVec_self, ← hn', inv_div, div_mul_cancel₀ _ hn.ne'] at h3
  exact lt_irrefl _ h3

section Facets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The facets of a polytope: its maximal proper exposed faces. -/
def polytopeFacets (P : Set E) : Set (Set E) :=
  {A | IsExposed ℝ P A ∧ A.Nonempty ∧ A ≠ P ∧ ∀ B, IsExposed ℝ P B → B ≠ P → A ⊆ B → A = B}

/-- An exposed face of the convex hull of `V` is contained in a convex set that contains its points
in `V`. -/
theorem IsExposed.subset_of_inter_subset {V : Finset E} {A B : Set E}
    (hA : IsExposed ℝ (convexHull ℝ (V : Set E)) A) (hB : Convex ℝ B)
    (h : A ∩ V ⊆ B) : A ⊆ B := by
  classical
  intro x hx
  obtain ⟨l, hl⟩ := hA ⟨x, hx⟩
  have hxA := hx
  rw [hl] at hx
  obtain ⟨hxV, hmax⟩ := hx
  have hxV' := hxV
  rw [Finset.mem_convexHull'] at hxV
  obtain ⟨w, hw0, hw1, hwx⟩ := hxV
  have h1 : ∑ v ∈ V, w v * (l x - l v) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [sub_eq_zero]
    conv_lhs => rw [← hwx, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h2 : ∀ v ∈ V, 0 ≤ w v * (l x - l v) := fun v hv =>
    mul_nonneg (hw0 v hv) (sub_nonneg.2 (hmax v (subset_convexHull ℝ _ hv)))
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1
  have h4 : ∀ v ∈ V.filter fun v => w v ≠ 0, v ∈ B := fun v hv => by
    obtain ⟨hvV, hv0⟩ := Finset.mem_filter.1 hv
    refine h ⟨?_, hvV⟩
    rw [hl]
    have h5 := (mul_eq_zero.1 (h3 v hvV)).resolve_left hv0
    exact ⟨subset_convexHull ℝ _ hvV, fun y hy => (hmax y hy).trans (sub_nonpos.1 h5.le)⟩
  have h5 : ∑ v ∈ V.filter (fun v => w v ≠ 0), w v • v = x := by
    rw [← hwx, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h6
    · rfl
    · rw [not_not.1 h6, zero_smul]
  rw [← h5]
  refine hB.sum_mem (fun v hv => hw0 v (Finset.mem_filter.1 hv).1) ?_ h4
  rw [← hw1, Finset.sum_filter_ne_zero]

/-- A polytope has finitely many facets. -/
theorem finite_polytopeFacets (V : Finset E) :
    (polytopeFacets (convexHull ℝ (V : Set E))).Finite := by
  classical
  refine Set.Finite.of_finite_image (f := fun A => A ∩ (V : Set E)) ?_ ?_
  · refine (V.finite_toSet.finite_subsets).subset ?_
    rintro _ ⟨A, -, rfl⟩
    exact Set.inter_subset_right
  · intro A hA B hB hAB
    have hAc := hA.1.convex (convex_convexHull ℝ _)
    have hBc := hB.1.convex (convex_convexHull ℝ _)
    have h1 : A ∩ (V : Set E) = B ∩ (V : Set E) := hAB
    exact Set.Subset.antisymm
      (IsExposed.subset_of_inter_subset hA.1 hBc (h1 ▸ Set.inter_subset_left))
      (IsExposed.subset_of_inter_subset hB.1 hAc (h1 ▸ Set.inter_subset_left))

/-- An intersection of half-spaces `⟪y, x⟫ ≤ 1`, `y ∈ F`, has at most as many facets as `F` has
elements. -/
theorem polytopeFacets_ncard_le {P : Set E} {F : Finset E} (hP : P = {x | ∀ y ∈ F, ⟪y, x⟫_ℝ ≤ 1}) :
    (polytopeFacets P).Finite ∧ (polytopeFacets P).ncard ≤ F.card := by
  classical
  have hconv : Convex ℝ P := by
    have h1 : P = ⋂ y ∈ F, {x : E | ⟪y, x⟫_ℝ ≤ 1} := by
      rw [hP]
      ext x
      simp
    rw [h1]
    exact convex_iInter₂ fun y _ => convex_halfSpace_le (f := fun x => ⟪y, x⟫_ℝ)
      ⟨fun a b => inner_add_right _ _ _, fun c a => real_inner_smul_right _ _ _⟩ 1
  have hsub : polytopeFacets P ⊆ (F.image fun y => {x ∈ P | ⟪y, x⟫_ℝ = 1} : Finset (Set E)) := by
    rintro A ⟨hA, hne, hAP, hmax⟩
    have hAc := hA.convex hconv
    -- some half-space touches `P` in all points of `A`
    have h1 : ∃ y ∈ F, ∀ x ∈ A, ⟪y, x⟫_ℝ = 1 := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ S : Finset E, S ⊆ F → ∃ x ∈ A, ∀ y ∈ S, ⟪y, x⟫_ℝ < 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨x, hx⟩ := hne
          exact ⟨x, hx, by simp⟩
        | insert y S _ ih =>
          intro hS
          obtain ⟨x, hx, hxS⟩ := ih ((Finset.subset_insert y S).trans hS)
          have hyF := hS (Finset.mem_insert_self y S)
          obtain ⟨x', hx', hy⟩ := hcon y hyF
          have hle : ∀ z ∈ A, ∀ w ∈ F, ⟪w, z⟫_ℝ ≤ 1 := fun z hz w hw => by
            have h3 := hA.subset hz
            rw [hP] at h3
            exact h3 w hw
          refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x', hAc hx hx' (by norm_num) (by norm_num)
            (by norm_num), fun w hw => ?_⟩
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          rcases Finset.mem_insert.1 hw with rfl | hw
          · have h3 := lt_of_le_of_ne (hle x' hx' w hyF) hy
            linarith [hle x hx w hyF]
          · linarith [hle x' hx' w (hS (Finset.mem_insert_of_mem hw)), hxS w hw]
      obtain ⟨x, hx, hxF⟩ := h2 F (Finset.Subset.refl F)
      have hnhds : P ∈ nhds x := by
        have h3 : ∀ᶠ z in nhds x, ∀ y ∈ F, ⟪y, z⟫_ℝ < 1 := by
          refine (Filter.eventually_all_finset F).2 fun y hy => ?_
          have h4 : Continuous fun z => ⟪y, z⟫_ℝ := by fun_prop
          exact (h4.tendsto x).eventually (gt_mem_nhds (hxF y hy))
        refine h3.mono fun z hz => ?_
        rw [hP]
        exact fun y hy => (hz y hy).le
      obtain ⟨l, hl⟩ := hA ⟨x, hx⟩
      rw [hl] at hx
      have hmaxl : IsLocalMax l x := Filter.eventually_of_mem hnhds hx.2
      have hl0 : l = 0 := by
        have h3 := hmaxl.fderiv_eq_zero
        rwa [l.fderiv] at h3
      refine hAP (hl.trans (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, fun w _ => ?_⟩⟩))
      simp [hl0]
    obtain ⟨y, hy, hyA⟩ := h1
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨y, hy, (hmax {x ∈ P | ⟪y, x⟫_ℝ = 1} (fun _ => ⟨innerSL ℝ y, ?_⟩) (fun h => ?_)
      fun x hx => ⟨hA.subset hx, hyA x hx⟩).symm⟩
    · obtain ⟨x₀, hx₀⟩ := hne
      ext x
      constructor
      · rintro ⟨hx, hx1⟩
        refine ⟨hx, fun z hz => ?_⟩
        rw [innerSL_apply_apply, innerSL_apply_apply, hx1]
        rw [hP] at hz
        exact hz y hy
      · rintro ⟨hx, hx1⟩
        have h2 := hx1 x₀ (hA.subset hx₀)
        rw [innerSL_apply_apply, innerSL_apply_apply, hyA x₀ hx₀] at h2
        refine ⟨hx, le_antisymm ?_ h2⟩
        rw [hP] at hx
        exact hx y hy
    · have h2 : (0 : E) ∈ P := by
        rw [hP]
        intro w _
        rw [inner_zero_right]
        exact zero_le_one
      rw [← h] at h2
      have h3 := h2.2
      rw [inner_zero_right] at h3
      exact zero_ne_one h3
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

/-- An extreme point of the polar polytope is determined by the points of `V` on its hyperplane. -/
theorem eq_zero_of_mem_extremePoints_polar {V : Finset E} {y z : E}
    (hy : y ∈ {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ)
    (hz : ∀ v ∈ V, ⟪y, v⟫_ℝ = 1 → ⟪z, v⟫_ℝ = 0) : z = 0 := by
  classical
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, ⟪y, v⟫_ℝ + δ * |⟪z, v⟫_ℝ| ≤ 1 := by
    have h1 : ∀ v ∈ V, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ⟪y, v⟫_ℝ + δ * |⟪z, v⟫_ℝ| ≤ 1 := by
      intro v hv
      rcases (hy.1 v hv).eq_or_lt with h | h
      · rw [hz v hv h, h, abs_zero]
        simp
      · have h2 : Continuous fun δ : ℝ => ⟪y, v⟫_ℝ + δ * |⟪z, v⟫_ℝ| := by fun_prop
        have h3 := h2.tendsto 0
        rw [zero_mul, add_zero] at h3
        exact ((h3.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds).mono
          fun _ => le_of_lt
    obtain ⟨δ, h2, h3⟩ := (((Filter.eventually_all_finset V).2 h1).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  have h1 : y + δ • z ∈ {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1} := fun v hv => by
    rw [inner_add_left, real_inner_smul_left]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le) _).trans (hδV v hv)
  have h2 : y - δ • z ∈ {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1} := fun v hv => by
    rw [inner_sub_left, real_inner_smul_left, sub_eq_add_neg, ← mul_neg]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_abs _) hδ.le) _).trans (hδV v hv)
  have h3 := (mem_extremePoints.1 hy).2 _ h1 _ h2
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h4 : δ • z = 0 := by simpa using h3.1
  exact (smul_eq_zero.1 h4).resolve_left hδ.ne'

variable [FiniteDimensional ℝ E]

/-- The polar of a polytope with the origin in the interior has at most as many extreme points as
the polytope has facets. -/
theorem extremePoints_polar_ncard_le [Nontrivial E] {V : Finset E} {r : ℝ} (hr : 0 < r)
    (hrV : Metric.closedBall 0 r ⊆ convexHull ℝ (V : Set E)) :
    ({y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ).Finite ∧
      ({y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ).ncard ≤
        (polytopeFacets (convexHull ℝ (V : Set E))).ncard := by
  set P := convexHull ℝ (V : Set E) with hP
  set Q := {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1} with hQ
  have h0P : (0 : E) ∈ P := hrV (Metric.mem_closedBall_self hr.le)
  have hle : ∀ y ∈ Q, ∀ x ∈ P, ⟪y, x⟫_ℝ ≤ 1 := fun y hy x hx => by
    have h1 : Convex ℝ {x : E | ⟪y, x⟫_ℝ ≤ 1} :=
      convex_halfSpace_le (f := fun x => ⟪y, x⟫_ℝ) ⟨fun a b => inner_add_right _ _ _,
        fun c a => real_inner_smul_right _ _ _⟩ 1
    exact convexHull_min (fun v hv => hy v hv) h1 hx
  let A : E → Set E := fun y => {x ∈ P | ⟪y, x⟫_ℝ = 1}
  have hinj : Set.InjOn A (Q.extremePoints ℝ) := fun y hy z _ hyz => by
    have h1 : z - y = 0 := eq_zero_of_mem_extremePoints_polar hy fun v hv h2 => by
      have h3 : v ∈ A z := hyz ▸ (⟨subset_convexHull ℝ _ hv, h2⟩ : v ∈ A y)
      rw [inner_sub_left, h2, h3.2, sub_self]
    exact (sub_eq_zero.1 h1).symm
  have hmaps : Set.MapsTo A (Q.extremePoints ℝ) (polytopeFacets P) := by
    intro y hy
    have hne : (A y).Nonempty := by
      by_contra hne
      obtain ⟨z, hz⟩ := exists_ne (0 : E)
      exact hz (eq_zero_of_mem_extremePoints_polar hy fun v hv h2 =>
        absurd ⟨v, subset_convexHull ℝ _ hv, h2⟩ hne)
    refine ⟨fun _ => ⟨innerSL ℝ y, ?_⟩, hne, fun h => ?_, fun B hB hBP hAB => ?_⟩
    · obtain ⟨x₀, hx₀, hx₀1⟩ := hne
      ext x
      constructor
      · rintro ⟨hx, hx1⟩
        exact ⟨hx, fun z hz => by
          rw [innerSL_apply_apply, innerSL_apply_apply, hx1]
          exact hle y hy.1 z hz⟩
      · rintro ⟨hx, hx1⟩
        have h2 := hx1 x₀ hx₀
        rw [innerSL_apply_apply, innerSL_apply_apply, hx₀1] at h2
        exact ⟨hx, le_antisymm (hle y hy.1 x hx) h2⟩
    · have h2 : (0 : E) ∈ A y := h ▸ h0P
      have h3 := h2.2
      rw [inner_zero_right] at h3
      exact zero_ne_one h3
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨l, hl⟩ := hB ⟨x₀, hAB hx₀⟩
      have hx₀B := hAB hx₀
      rw [hl] at hx₀B
      have hM : 0 < l x₀ := by
        rcases (hx₀B.2 0 h0P).eq_or_lt with h2 | h2
        · exfalso
          rw [map_zero] at h2
          have h3 : ∀ x ∈ Metric.closedBall (0 : E) r, l x = 0 := fun x hx => by
            have h4 := hx₀B.2 x (hrV hx)
            have h5 := hx₀B.2 (-x) (hrV (by simpa using hx))
            rw [map_neg] at h5
            linarith
          have h4 : ∀ x, l x = 0 := fun x => by
            rcases eq_or_ne x 0 with rfl | hx
            · exact map_zero l
            have h5 := h3 ((r / ‖x‖) • x) (by
              rw [mem_closedBall_zero_iff, norm_smul, norm_div, norm_norm, norm_of_nonneg hr.le,
                div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)])
            rw [map_smul, smul_eq_zero] at h5
            exact h5.resolve_left (div_pos hr (norm_pos_iff.2 hx)).ne'
          refine hBP (hl.trans (Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, fun z _ => ?_⟩⟩))
          rw [h4, h4]
        · rwa [map_zero] at h2
      set z : E := (l x₀)⁻¹ • (InnerProductSpace.toDual ℝ E).symm l with hz
      have hzx : ∀ x, ⟪z, x⟫_ℝ = l x / l x₀ := fun x => by
        rw [hz, real_inner_smul_left, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
      have hzB : ∀ x ∈ B, ⟪z, x⟫_ℝ = 1 := fun x hx => by
        rw [hl] at hx
        rw [hzx, le_antisymm (hx₀B.2 x hx.1) (hx.2 x₀ hx₀B.1), div_self hM.ne']
      have h1 : z - y = 0 := eq_zero_of_mem_extremePoints_polar hy fun v hv h2 => by
        rw [inner_sub_left, h2, hzB v (hAB ⟨subset_convexHull ℝ _ hv, h2⟩), sub_self]
      refine Set.Subset.antisymm hAB fun x hx => ?_
      refine ⟨hB.subset hx, ?_⟩
      rw [← sub_eq_zero.1 h1]
      exact hzB x hx
  exact ⟨Set.Finite.of_finite_image ((finite_polytopeFacets V).subset hmaps.image_subset) hinj,
    Set.ncard_le_ncard_of_injOn A hmaps hinj (finite_polytopeFacets V)⟩

/-- A polytope with the origin in the interior is the intersection of the half-spaces given by the
extreme points of its polar. -/
theorem convexHull_eq_of_extremePoints_polar {V : Finset E} {r : ℝ} (hr : 0 < r)
    (hrV : Metric.closedBall 0 r ⊆ convexHull ℝ (V : Set E)) :
    convexHull ℝ (V : Set E) =
      {x | ∀ y ∈ {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ, ⟪y, x⟫_ℝ ≤ 1} := by
  set Q := {y : E | ∀ v ∈ V, ⟪y, v⟫_ℝ ≤ 1} with hQ
  have hhalf : ∀ x : E, Convex ℝ {y : E | ⟪y, x⟫_ℝ ≤ 1} := fun x =>
    convex_halfSpace_le (f := fun y => ⟪y, x⟫_ℝ) ⟨fun a b => inner_add_left _ _ _,
      fun c a => real_inner_smul_left _ _ _⟩ 1
  have hhalfc : ∀ x : E, IsClosed {y : E | ⟪y, x⟫_ℝ ≤ 1} := fun x =>
    isClosed_le (by fun_prop) continuous_const
  have hQi : Q = ⋂ v ∈ V, {y : E | ⟪y, v⟫_ℝ ≤ 1} := by
    ext y
    simp [hQ]
  have hQc : IsClosed Q := by
    rw [hQi]
    exact isClosed_biInter fun v _ => hhalfc v
  have hQconv : Convex ℝ Q := by
    rw [hQi]
    exact convex_iInter₂ fun v _ => hhalf v
  have hle : ∀ y ∈ Q, ∀ x ∈ convexHull ℝ (V : Set E), ⟪y, x⟫_ℝ ≤ 1 := fun y hy x hx => by
    have h1 : Convex ℝ {x : E | ⟪y, x⟫_ℝ ≤ 1} :=
      convex_halfSpace_le (f := fun x => ⟪y, x⟫_ℝ) ⟨fun a b => inner_add_right _ _ _,
        fun c a => real_inner_smul_right _ _ _⟩ 1
    exact convexHull_min (fun v hv => hy v hv) h1 hx
  have hQb : Q ⊆ Metric.closedBall 0 r⁻¹ := fun y hy => by
    rw [mem_closedBall_zero_iff]
    rcases eq_or_ne y 0 with rfl | h0
    · rw [norm_zero]
      positivity
    have h1 := hle y hy ((r / ‖y‖) • y) (hrV (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_div, norm_norm, norm_of_nonneg hr.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]))
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)] at h1
    rwa [← one_div, le_div_iff₀ hr, mul_comm]
  have hQk : IsCompact Q := (isCompact_closedBall 0 r⁻¹).of_isClosed_subset hQc hQb
  refine Set.Subset.antisymm (fun x hx y hy => hle y hy.1 x hx) fun x hx => ?_
  have h1 : Q ⊆ {y : E | ⟪y, x⟫_ℝ ≤ 1} := by
    rw [← closure_convexHull_extremePoints hQk hQconv]
    exact closure_minimal (convexHull_min (fun y hy => hx y hy) (hhalf x)) (hhalfc x)
  by_contra hnot
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (V : Set E))
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed hnot
  have hu0 : 0 < u := by
    simpa using hu 0 (hrV (Metric.mem_closedBall_self hr.le))
  have h2 : ∀ x, ⟪u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f, x⟫_ℝ = f x / u := fun x => by
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, inv_mul_eq_div]
  have h3 : u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f ∈ Q := fun v hv => by
    rw [h2, div_le_one hu0]
    exact (hu v (subset_convexHull ℝ _ hv)).le
  have h4 : ⟪u⁻¹ • (InnerProductSpace.toDual ℝ E).symm f, x⟫_ℝ ≤ 1 := h1 h3
  rw [h2, div_le_one hu0] at h4
  exact absurd hux (not_lt.2 h4)

end Facets

/-- **The Figiel–Lindenstrauss–Milman inequality** (Theorem 1.1 of arXiv:2504.13571, with an
explicit constant): a polytope `P` in `ℝ ^ n` that contains the ball of radius `r` around the origin
and is contained in the ball of radius `R` satisfies `n ^ 2 ≤ 4 (R / r) ^ 2 log (2 f₀) log (2 f_{n -
1})` for the numbers `f₀` of vertices and `f_{n - 1}` of facets. -/
theorem sq_card_le_log_vertices_mul_log_facets {V : Finset (EuclideanSpace ℝ ι)}
    {P : Set (EuclideanSpace ℝ ι)} (hP : P = convexHull ℝ (V : Set (EuclideanSpace ℝ ι))) {r R : ℝ}
    (hr : 0 < r) (hrP : Metric.closedBall 0 r ⊆ P) (hPR : P ⊆ Metric.closedBall 0 R) :
    (Fintype.card ι : ℝ) ^ 2 ≤ 4 * (R / r) ^ 2 * log (2 * (P.extremePoints ℝ).ncard) *
      log (2 * (polytopeFacets P).ncard) := by
  classical
  have hlog : ∀ n : ℕ, 0 ≤ log (2 * n) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h
      exact log_nonneg (by linarith)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (hlog _)) (hlog _)
  have hextV : P.extremePoints ℝ ⊆ V := by
    rw [hP]
    exact extremePoints_convexHull_subset
  have hfin : (P.extremePoints ℝ).Finite := V.finite_toSet.subset hextV
  have hPk : IsCompact P := hP ▸ V.finite_toSet.isCompact_convexHull ℝ
  have hPV : P = convexHull ℝ ((hfin.toFinset : Finset (EuclideanSpace ℝ ι)) :
      Set (EuclideanSpace ℝ ι)) := by
    rw [hfin.coe_toFinset]
    conv_lhs => rw [← closure_convexHull_extremePoints hPk (hP ▸ convex_convexHull ℝ _)]
    exact (hfin.isCompact_convexHull ℝ).isClosed.closure_eq
  set W := hfin.toFinset
  obtain ⟨h1, h2⟩ := extremePoints_polar_ncard_le hr (hPV ▸ hrP)
  have h3 := sq_card_le_log_card_mul_log_card (V := W) (F := h1.toFinset) hr (by
    rw [convexHull_eq_of_extremePoints_polar hr (hPV ▸ hrP)]
    simp only [Set.Finite.mem_toFinset]) (hPV ▸ hrP) ((subset_convexHull ℝ _).trans (hPV ▸ hPR))
  rw [← hPV] at h2
  rw [← Set.ncard_eq_toFinset_card _ h1, ← Set.ncard_eq_toFinset_card _ hfin] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hlog _)))
  rcases Nat.eq_zero_or_pos ({y : EuclideanSpace ℝ ι | ∀ v ∈ W, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ).ncard
    with h4 | h4
  · rw [h4]
    simpa using hlog _
  · have h5 : (0 : ℝ) < ({y : EuclideanSpace ℝ ι | ∀ v ∈ W, ⟪y, v⟫_ℝ ≤ 1}.extremePoints ℝ).ncard :=
      Nat.cast_pos.2 h4
    exact log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) zero_le_two)

end TopComb
