module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Tactic.Linarith
import TopComb.Convex.WeakSeparation
import TopComb.ConvexPosition.ArcSystems

/-!
# Disjoint convex sets in convex position

A family of convex sets is in convex position if no set of the family is contained in the convex
hull of the union of the other sets. For every `k` every sufficiently large family of pairwise
disjoint convex sets in the plane such that no set is contained in the convex hull of the union of
two others contains `k` sets in convex position. The sets need not be bounded or closed.

For the proof let `I i j` be the set of the directions in which some point of the `i`-th set lies
beyond the whole `j`-th set. As the sets are disjoint, this is an arc of the circle. A set is not
contained in the convex hull of the others if and only if the arcs `I i j` for the other sets `j`
have a common point, and the hypothesis says that any two of them intersect. The claim follows from
the statement on arcs in `TopComb.ConvexPosition.IsArcSystem.exists_common_points`.

Since the sets are arbitrary convex sets, directions are taken from an ultrapower of the circle:
disjoint convex sets need not be strictly separated by a line, but they are strictly separated in
the direction of a suitable sequence of directions, for almost all of its members.

## Main results

* `TopComb.ConvexPosition.exists_convexSets_convexPosition`: **the theorem of Bisztriczky and
  G. Fejes Tóth**.
* `TopComb.ConvexPosition.exists_convexSets_not_convexPosition`: parallel segments, which show that
  disjointness alone does not suffice.

## References

* T. Bisztriczky, G. Fejes Tóth, *A generalization of the Erdős–Szekeres convex `n`-gon theorem*,
  J. Reine Angew. Math. 395 (1989), 167–170.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

public section

noncomputable section

open Finset Filter Real

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Directions -/

/-- The scalar product of `z` and the unit vector with the angle `θ`. -/
private def form (θ : ℝ) (z : ℝ²) : ℝ := cos θ * z 0 + sin θ * z 1

private theorem form_sub (θ : ℝ) (y z : ℝ²) : form θ (y - z) = form θ y - form θ z := by
  simp only [form, PiLp.sub_apply]
  ring

private theorem form_add_angle (θ ε : ℝ) (z : ℝ²) :
    form (θ + ε) z = cos ε * form θ z + sin ε * (cos θ * z 1 - sin θ * z 0) := by
  simp only [form, cos_add, sin_add]
  ring

private theorem sin_mul_form (α β γ : ℝ) (z : ℝ²) :
    sin (β - α) * form γ z = sin (β - γ) * form α z + sin (γ - α) * form β z := by
  simp only [form, sin_sub]
  ring

/-- The angles between two angles with difference less than `π`. -/
private theorem form_pos_of_lt_pi {α β γ : ℝ} {z : ℝ²} (h : β - α < π) (hα : 0 < form α z)
    (hβ : 0 < form β z) (h1 : α ≤ γ) (h2 : γ ≤ β) : 0 < form γ z := by
  rcases h1.eq_or_lt with rfl | h1
  · exact hα
  have h3 := sin_mul_form α β γ z
  have h4 : 0 < sin (β - α) := sin_pos_of_pos_of_lt_pi (by linarith) h
  have h5 : 0 ≤ sin (β - γ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h6 : 0 < sin (γ - α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine pos_of_mul_pos_right (a := sin (β - α)) ?_ h4.le
  rw [h3]
  exact add_pos_of_nonneg_of_pos (mul_nonneg h5 hα.le) (mul_pos h6 hβ)

/-- The angles outside two angles with difference at least `π`. -/
private theorem form_pos_of_pi_le {α β γ : ℝ} {z : ℝ²} (h : π ≤ β - α) (hα : 0 < form α z)
    (hβ : 0 < form β z) (hα0 : 0 ≤ α) (hβ0 : β < 2 * π) (hγ0 : 0 ≤ γ) (hγ1 : γ < 2 * π)
    (h1 : γ ≤ α ∨ β ≤ γ) : 0 < form γ z := by
  have hneg {x : ℝ} (hx : π < x) (hx' : x < 2 * π) : sin x < 0 := by
    have h2 := sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at h2
    linarith
  rcases h.eq_or_lt with h | h
  · have h2 := form_add_angle α π z
    rw [show α + π = β by linarith, cos_pi, sin_pi] at h2
    linarith
  have h3 := sin_mul_form α β γ z
  have h4 : sin (β - α) < 0 := hneg h (by linarith)
  suffices h5 : sin (β - γ) * form α z + sin (γ - α) * form β z < 0 by
    rw [← h3] at h5
    exact pos_of_mul_neg_right h5 h4.le
  rcases h1 with h1 | h1
  · have h5 : sin (β - γ) < 0 := hneg (by linarith) (by linarith)
    have h6 : 0 ≤ sin (α - γ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← neg_sub α γ, sin_neg]
    nlinarith [mul_neg_of_neg_of_pos h5 hα, mul_nonneg h6 hβ.le]
  · have h5 : sin (γ - α) < 0 := hneg (by linarith) (by linarith)
    have h6 : 0 ≤ sin (γ - β) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← neg_sub γ β, sin_neg]
    nlinarith [mul_neg_of_neg_of_pos h5 hβ, mul_nonneg h6 hα.le]

/-- The angles in `[0, 2 π)`. -/
private abbrev Angle : Type := Set.Ico (0 : ℝ) (2 * π)

private instance : OrderBot Angle where
  bot := ⟨0, le_rfl, two_pi_pos⟩
  bot_le θ := θ.2.1

/-- Directions: elements of an ultrapower of the set of the angles. -/
private abbrev Dir : Type := Germ (hyperfilter ℕ : Filter ℕ) Angle

/-- The vector `z` points in the direction `ω`: the scalar products are positive. -/
private def Pos (ω : Dir) (z : ℝ²) : Prop := ω.LiftPred fun θ : Angle => 0 < form θ z

private theorem pos_coe {f : ℕ → Angle} {z : ℝ²} :
    Pos (f : Dir) z ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 < form (f n) z := Iff.rfl

private theorem not_pos_zero (ω : Dir) : ¬ Pos ω 0 := by
  induction ω using Germ.inductionOn with
  | h f =>
    rw [pos_coe]
    intro h
    obtain ⟨n, hn⟩ := h.exists
    simp [form] at hn

private theorem not_pos_neg {ω : Dir} {y z : ℝ²} (h : Pos ω (y - z)) : ¬ Pos ω (z - y) := by
  induction ω using Germ.inductionOn with
  | h f =>
    rw [pos_coe] at h ⊢
    intro h'
    obtain ⟨n, h1, h2⟩ := (h.and h').exists
    rw [form_sub] at h1 h2
    linarith

private theorem convex_pos (ω : Dir) (a : ℝ²) : Convex ℝ {c | Pos ω (a - c)} := by
  induction ω using Germ.inductionOn with
  | h f =>
    intro x hx y hy r s hr hs hrs
    simp only [Set.mem_ofPred_eq, pos_coe] at hx hy ⊢
    filter_upwards [hx, hy] with n h1 h2
    have h3 : form (f n) (a - (r • x + s • y)) =
        r * form (f n) (a - x) + s * form (f n) (a - y) := by
      simp only [form, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain rfl : r = 1 - s := by linarith
      ring
    rw [h3]
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_add] at hrs
      rw [hrs]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hr h1) (mul_nonneg hs h2.le)

/-- Of two points one lies at least as far as the other in a given direction. -/
private theorem pos_trans_total (ω : Dir) (a b : ℝ²) :
    (∀ c, Pos ω (b - c) → Pos ω (a - c)) ∨ ∀ c, Pos ω (a - c) → Pos ω (b - c) := by
  induction ω using Germ.inductionOn with
  | h f =>
    simp only [pos_coe]
    by_cases h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), form (f n) b ≤ form (f n) a
    · left
      intro c hc
      filter_upwards [h, hc] with n h1 h2
      rw [form_sub] at h2 ⊢
      linarith
    · right
      intro c hc
      filter_upwards [Ultrafilter.eventually_not.2 h, hc] with n h1 h2
      rw [form_sub] at h2 ⊢
      linarith

/-- The two kinds of arcs between two directions. -/
private theorem pos_arcs (α β : Dir) :
    (∀ z γ, Pos α z → Pos β z → α ≤ γ → γ ≤ β → Pos γ z) ∨
      ∀ z γ, Pos α z → Pos β z → γ ≤ α ∨ β ≤ γ → Pos γ z := by
  induction α using Germ.inductionOn with
  | h f =>
    induction β using Germ.inductionOn with
    | h g =>
      by_cases h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (g n : ℝ) - f n < π
      · left
        intro z γ
        induction γ using Germ.inductionOn with
        | h e =>
          simp only [pos_coe, Germ.coe_le]
          intro h1 h2 h3 h4
          filter_upwards [h, h1, h2, h3, h4] with n h h1 h2 h3 h4
          exact form_pos_of_lt_pi h h1 h2 h3 h4
      · right
        intro z γ
        induction γ using Germ.inductionOn with
        | h e =>
          simp only [pos_coe, Germ.coe_le]
          intro h1 h2 h3
          have h3' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), e n ≤ f n ∨ g n ≤ e n := by
            rcases h3 with h3 | h3
            · filter_upwards [h3] with n h3 using Or.inl h3
            · filter_upwards [h3] with n h3 using Or.inr h3
          filter_upwards [Ultrafilter.eventually_not.2 h, h1, h2, h3'] with n h h1 h2 h3
          exact form_pos_of_pi_le (not_lt.1 h) h1 h2 (f n).2.1 (g n).2.2 (e n).2.1 (e n).2.2 h3

/-- Every sequence of angles defines a direction. -/
private theorem exists_dir (f : ℕ → ℝ) :
    ∃ ω : Dir, ∀ z, (∀ᶠ n in atTop, 0 < form (f n) z) → Pos ω z := by
  refine ⟨((fun n => ⟨toIcoMod two_pi_pos 0 (f n), toIcoMod_mem_Ico' _ _⟩ : ℕ → Angle) : Dir),
    fun z hz => ?_⟩
  rw [pos_coe]
  have h1 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  filter_upwards [h1 hz] with n hn
  have h2 : toIcoMod two_pi_pos 0 (f n) = f n - toIcoDiv two_pi_pos 0 (f n) * (2 * π) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  rw [h2]
  simpa only [form, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] using hn

/-- **Strict separation in an ultrapower.** A convex set that does not contain `0` lies strictly on
one side in some direction. -/
private theorem exists_forall_pos_dir {C : Set ℝ²} (hC : Convex ℝ C) (h0 : (0 : ℝ²) ∉ C) :
    ∃ ω : Dir, ∀ z ∈ C, Pos ω z := by
  obtain ⟨y, hy, h⟩ := TopComb.exists_ne_zero_forall_inner_sub_nonpos hC h0
  -- the angle of the normal vector
  obtain ⟨θ, r, hr, h1, h2⟩ : ∃ θ r : ℝ, 0 < r ∧ -y 0 = r * cos θ ∧ -y 1 = r * sin θ := by
    refine ⟨Complex.arg ⟨-y 0, -y 1⟩, ‖(⟨-y 0, -y 1⟩ : ℂ)‖, norm_pos_iff.2 fun h3 => hy ?_,
      (Complex.norm_mul_cos_arg ⟨-y 0, -y 1⟩).symm, (Complex.norm_mul_sin_arg ⟨-y 0, -y 1⟩).symm⟩
    rw [Complex.ext_iff] at h3
    ext i
    fin_cases i
    · simpa using h3.1
    · simpa using h3.2
  have hform : ∀ z ∈ C, 0 ≤ form θ z := fun z hz => by
    have h3 := h z hz
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two] at h3
    simp only [RCLike.inner_apply, conj_trivial] at h3
    have h4 : r * form θ z = -(y 0 * z 0 + y 1 * z 1) := by
      unfold form
      linear_combination -(z 0) * h1 - z 1 * h2
    exact nonneg_of_mul_nonneg_right (by rw [h4]; linarith) hr
  -- the points on the supporting line lie on one side of `0`
  set g : ℝ² → ℝ := fun z => cos θ * z 1 - sin θ * z 0 with hg
  have hz0 : ∀ z ∈ C, form θ z = 0 → g z ≠ 0 := fun z hz h3 h4 => h0 (by
    have h5 := cos_sq_add_sin_sq θ
    have h6 : z = 0 := by
      ext i
      fin_cases i
      · change z 0 = 0
        simp only [form, hg] at h3 h4
        linear_combination cos θ * h3 - sin θ * h4 - z 0 * h5
      · change z 1 = 0
        simp only [form, hg] at h3 h4
        linear_combination sin θ * h3 + cos θ * h4 - z 1 * h5
    rwa [h6] at hz)
  have hside : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ C, form θ z = 0 → 0 < σ * g z := by
    by_contra! hc
    obtain ⟨z, hz, hz1, hz2⟩ := hc 1 (Or.inl rfl)
    obtain ⟨w, hw, hw1, hw2⟩ := hc (-1) (Or.inr rfl)
    have hz3 : g z < 0 := lt_of_le_of_ne (by linarith) (hz0 z hz hz1)
    have hw3 : 0 < g w := lt_of_le_of_ne (by linarith) (hz0 w hw hw1).symm
    have hd : 0 < g w - g z := by linarith
    have hmem := hC hz hw (div_nonneg hw3.le hd.le) (div_nonneg (neg_nonneg.2 hz3.le) hd.le)
      (by field_simp; ring)
    refine hz0 _ hmem ?_ ?_
    · simp only [form, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz1 hw1 ⊢
      linear_combination (g w / (g w - g z)) * hz1 + (-g z / (g w - g z)) * hw1
    · have h5 (r s : ℝ) : g (r • z + s • w) = r * g z + s * g w := by
        simp only [hg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h5]
      field_simp
      ring
  obtain ⟨σ, hσ, hσg⟩ := hside
  obtain ⟨ω, hω⟩ := exists_dir fun n => θ + σ * (1 / ((n : ℝ) + 1))
  refine ⟨ω, fun z hz => hω z ?_⟩
  have hlim : Tendsto (fun n : ℕ => σ * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul σ
  rcases (hform z hz).eq_or_lt with h3 | h3
  · refine Eventually.of_forall fun n => ?_
    rw [form_add_angle, ← h3, mul_zero, zero_add]
    have h4 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h6 : 0 < sin (1 / ((n : ℝ) + 1)) :=
      sin_pos_of_pos_of_lt_pi h4 (by linarith [two_le_pi])
    have h7 := hσg z hz h3.symm
    rcases hσ with rfl | rfl
    · rw [one_mul] at h7 ⊢
      exact mul_pos h6 h7
    · rw [neg_one_mul, sin_neg]
      nlinarith
  · have hcont : Continuous fun ε => form (θ + ε) z := by
      unfold form
      fun_prop
    have h4 := (hcont.tendsto 0).comp hlim
    rw [add_zero] at h4
    exact h4.eventually_const_lt h3

/-- The directions in which some point of `A` lies beyond `B`. -/
private def arc (A B : Set ℝ²) : Set Dir := {ω | ∃ a ∈ A, ∀ b ∈ B, Pos ω (a - b)}

/-- The two parts of the claim that `arc A B` is an arc. -/
private theorem ordConnected_arc {A B : Set ℝ²} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (h : Disjoint A B) : (⊥ ∉ arc A B → (arc A B).OrdConnected) ∧
      (⊥ ∈ arc A B → ((arc A B)ᶜ).OrdConnected) := by
  obtain ⟨ω, hω⟩ := exists_forall_pos_dir (hA.sub hB) fun h0 => by
    obtain ⟨a, ha, b, hb, hab⟩ := h0
    rw [sub_eq_zero] at hab
    exact Set.disjoint_left.1 h ha (hab ▸ hb)
  have hω' {a b} (ha : a ∈ A) (hb : b ∈ B) : Pos ω (a - b) := hω _ (Set.sub_mem_sub ha hb)
  constructor
  · intro h0
    refine ⟨fun α hα β hβ γ hγ => ?_⟩
    obtain ⟨a, ha, haα⟩ := hα
    obtain ⟨a', ha', haβ⟩ := hβ
    rcases le_total γ ω with h1 | h1
    · rcases pos_arcs α ω with h2 | h2
      · exact ⟨a, ha, fun b hb => h2 _ _ (haα b hb) (hω' ha hb) hγ.1 h1⟩
      · exact (h0 ⟨a, ha, fun b hb => h2 _ _ (haα b hb) (hω' ha hb) (Or.inl bot_le)⟩).elim
    · rcases pos_arcs ω β with h2 | h2
      · exact ⟨a', ha', fun b hb => h2 _ _ (hω' ha' hb) (haβ b hb) h1 hγ.2⟩
      · exact (h0 ⟨a', ha', fun b hb => h2 _ _ (hω' ha' hb) (haβ b hb) (Or.inl bot_le)⟩).elim
  · rintro ⟨a₀, ha₀, h0⟩
    refine ⟨fun α hα β hβ γ hγ hγA => ?_⟩
    obtain ⟨a, ha, haγ⟩ := hγA
    rcases le_total ω α with h1 | h1
    · rcases pos_arcs ω γ with h2 | h2
      · exact hα ⟨a, ha, fun b hb => h2 _ _ (hω' ha hb) (haγ b hb) h1 hγ.1⟩
      · exact hβ ⟨a, ha, fun b hb => h2 _ _ (hω' ha hb) (haγ b hb) (Or.inr hγ.2)⟩
    rcases le_total β ω with h3 | h3
    · rcases pos_arcs γ ω with h2 | h2
      · exact hβ ⟨a, ha, fun b hb => h2 _ _ (haγ b hb) (hω' ha hb) hγ.2 h3⟩
      · exact hα ⟨a, ha, fun b hb => h2 _ _ (haγ b hb) (hω' ha hb) (Or.inl hγ.1)⟩
    · rcases pos_arcs ⊥ ω with h2 | h2
      · exact hα ⟨a₀, ha₀, fun b hb => h2 _ _ (h0 b hb) (hω' ha₀ hb) bot_le h1⟩
      · exact hβ ⟨a₀, ha₀, fun b hb => h2 _ _ (h0 b hb) (hω' ha₀ hb) (Or.inr h3)⟩

/-- **The theorem of Bisztriczky and G. Fejes Tóth** (*A generalization of the Erdős–Szekeres convex
`n`-gon theorem*, 1989). For every `k` there is a number `N` with the following property. Let `A i`
be at least `N` pairwise disjoint convex sets in the plane such that no set is contained in the
convex hull of the union of two others. Then there are `k` of them such that none is contained in
the convex hull of the union of the other `k - 1` sets. J. Matoušek, *Lectures on Discrete
Geometry*, Section 3.1. -/
theorem exists_convexSets_convexPosition (k : ℕ) : ∃ N : ℕ, ∀ (n : ℕ) (A : Fin n → Set ℝ²),
    N ≤ n → (∀ i, Convex ℝ (A i)) → (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → ¬ A i ⊆ convexHull ℝ (A j ∪ A l)) →
    ∃ S : Finset (Fin n), #S = k ∧ ∀ i ∈ S, ¬ A i ⊆ convexHull ℝ (⋃ j ∈ S, ⋃ _ : j ≠ i, A j) := by
  classical
  obtain ⟨N, hN⟩ := IsArcSystem.exists_common_points k
  refine ⟨max N 3, fun n A hn hA hdisj hgp => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  -- a set is not contained in the convex hull of one other set
  have hgp' (i j l : Fin n) (hj : j ≠ i) (hl : l ≠ i) : ¬ A i ⊆ convexHull ℝ (A j ∪ A l) := by
    rcases eq_or_ne j l with rfl | hjl
    · obtain ⟨m, hm⟩ : ∃ m, m ∉ ({i, j} : Finset (Fin n)) := by
        by_contra! hc
        have h1 := card_le_card (show (univ : Finset (Fin n)) ⊆ {i, j} from fun m _ => hc m)
        have h2 := card_le_two (a := i) (b := j)
        rw [card_univ, Fintype.card_fin] at h1
        omega
      simp only [mem_insert, mem_singleton, not_or] at hm
      intro h
      refine hgp i j m hj.symm (Ne.symm hm.1) (Ne.symm hm.2) (h.trans (convexHull_mono ?_))
      rw [Set.union_self]
      exact Set.subset_union_left
    · exact hgp i j l hj.symm hl.symm hjl
  have hsys : IsArcSystem fun i j => arc (A i) (A j) := by
    refine ⟨fun i j l hj hl => ?_, fun i j hj => (ordConnected_arc (hA i) (hA j) ?_).1,
      fun i j hj => (ordConnected_arc (hA i) (hA j) ?_).2, ?_⟩
    · obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 (hgp' i j l hj hl)
      obtain ⟨ω, hω⟩ := exists_forall_pos_dir
        ((convex_singleton a).sub (convex_convexHull ℝ (A j ∪ A l))) fun h0 => by
          obtain ⟨a', rfl, b, hb, hab⟩ := h0
          rw [sub_eq_zero] at hab
          exact ha' (hab ▸ hb)
      exact ⟨ω, ⟨a, ha, fun b hb => hω _ (Set.sub_mem_sub rfl (subset_convexHull ℝ _ (Or.inl hb)))⟩,
        ⟨a, ha, fun b hb => hω _ (Set.sub_mem_sub rfl (subset_convexHull ℝ _ (Or.inr hb)))⟩⟩
    · exact hdisj i j hj.symm
    · exact hdisj i j hj.symm
    · rintro i j - ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
      exact not_pos_neg (h1 b hb) (h2 a ha)
  obtain ⟨e, he, h⟩ := hN Dir n _ ((le_max_left _ _).trans hn) hsys
  refine ⟨univ.image e, by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin],
    fun m hm hsub => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hm
  obtain ⟨ω, hω⟩ := h i
  -- one point of the set lies beyond all other sets
  have key : ∀ T : Finset (Fin k), i ∉ T → ∃ a ∈ A (e i), ∀ j ∈ T, ∀ b ∈ A (e j),
      Pos ω (a - b) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have h1 : (A (e i)).Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j, j ≠ e i := by
          have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
          exact exists_ne _
        obtain ⟨a, ha, -⟩ := Set.not_subset.1 (hgp' (e i) j j hj hj)
        exact ⟨a, ha⟩
      obtain ⟨a, ha⟩ := h1
      exact ⟨a, ha, by simp⟩
    | insert j T _ ih =>
      intro hiT
      rw [mem_insert, not_or] at hiT
      obtain ⟨a, ha, h1⟩ := ih hiT.2
      obtain ⟨a', ha', h2⟩ := hω j (Ne.symm hiT.1)
      rcases pos_trans_total ω a a' with h3 | h3
      · refine ⟨a, ha, fun l hl b hb => ?_⟩
        rcases mem_insert.1 hl with rfl | hl
        exacts [h3 b (h2 b hb), h1 l hl b hb]
      · refine ⟨a', ha', fun l hl b hb => ?_⟩
        rcases mem_insert.1 hl with rfl | hl
        exacts [h2 b hb, h3 b (h1 l hl b hb)]
  obtain ⟨a, ha, h1⟩ := key (univ.erase i) (notMem_erase _ _)
  have h2 : (⋃ j ∈ univ.image e, ⋃ _ : j ≠ e i, A j) ⊆ {c | Pos ω (a - c)} := by
    simp only [Set.iUnion_subset_iff]
    intro j hj hji b hb
    obtain ⟨l, -, rfl⟩ := mem_image.1 hj
    exact h1 l (mem_erase.2 ⟨fun h0 => hji (h0 ▸ rfl), mem_univ _⟩) b hb
  have h3 : Pos ω (a - a) := convexHull_min h2 (convex_pos ω a) (hsub ha)
  rw [sub_self] at h3
  exact not_pos_zero ω h3

/-- **The hypothesis on two other sets is necessary.** For every `n` there are `n` pairwise disjoint
convex sets in the plane, for example parallel segments, such that no three of them are in convex
position. -/
theorem exists_convexSets_not_convexPosition (n : ℕ) : ∃ A : Fin n → Set ℝ²,
    (∀ i, Convex ℝ (A i)) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ S : Finset (Fin n), 3 ≤ #S → ∃ i ∈ S, A i ⊆ convexHull ℝ (⋃ j ∈ S, ⋃ _ : j ≠ i, A j) := by
  classical
  refine ⟨fun i => {z | z 0 = i ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}, fun i x hx y hy r s hr hs hrs => ?_,
    fun i j hij => ?_, fun S hS => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨h4, h5, h6⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h4]
      rw [← add_mul, hrs, one_mul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hr h2) (mul_nonneg hs h5)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  · rw [Set.disjoint_left]
    rintro z ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1] at h2
    exact hij (Fin.ext (by exact_mod_cast h2))
  · have h1 : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hm⟩ : ((S.erase (S.min' h1)).erase (S.max' h1)).Nonempty := by
      refine card_pos.1 ?_
      have h2 := pred_card_le_card_erase (s := S) (a := S.min' h1)
      have h3 := pred_card_le_card_erase (s := S.erase (S.min' h1)) (a := S.max' h1)
      omega
    obtain ⟨hm2, hm⟩ := mem_erase.1 hm
    obtain ⟨hm1, hmS⟩ := mem_erase.1 hm
    have h2 : S.min' h1 < m := lt_of_le_of_ne (S.min'_le m hmS) hm1.symm
    have h3 : m < S.max' h1 := lt_of_le_of_ne (S.le_max' m hmS) hm2
    set i := S.min' h1 with hi
    set j := S.max' h1 with hj
    have h2' : ((i : ℕ) : ℝ) < (m : ℕ) := by exact_mod_cast h2
    have h3' : ((m : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h3
    have hd : (0 : ℝ) < (j : ℕ) - (i : ℕ) := by linarith
    refine ⟨m, hmS, fun z hz => ?_⟩
    obtain ⟨h4, h5, h6⟩ := hz
    have hmem (l : Fin n) (hl : l ∈ S) (hlm : l ≠ m) : (!₂[((l : ℕ) : ℝ), z 1] : ℝ²) ∈
        convexHull ℝ (⋃ j ∈ S, ⋃ _ : j ≠ m, {z : ℝ² | z 0 = (j : ℕ) ∧ 0 ≤ z 1 ∧ z 1 ≤ 1}) := by
      refine subset_convexHull ℝ _ ?_
      simp only [Set.mem_iUnion]
      exact ⟨l, hl, hlm, by simp, by simpa using h5, by simpa using h6⟩
    have h7 : z = ((((j : ℕ) : ℝ) - (m : ℕ)) / ((j : ℕ) - (i : ℕ))) •
        (!₂[((i : ℕ) : ℝ), z 1] : ℝ²) +
        ((((m : ℕ) : ℝ) - (i : ℕ)) / ((j : ℕ) - (i : ℕ))) • (!₂[((j : ℕ) : ℝ), z 1] : ℝ²) := by
      ext l
      fin_cases l
      · simp [h4]
        field_simp
        ring
      · simp
        field_simp
        ring
    rw [h7]
    exact convex_convexHull ℝ _ (hmem i (S.min'_mem h1) h2.ne) (hmem j (S.max'_mem h1) h3.ne')
      (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) (by field_simp; ring)

end TopComb.ConvexPosition
