import SphericalRips.RipsScales
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sharp area bound for odd pyramids (Theorem `thm:cardinal`, `eq:angle`)

Manuscript, Section `sec:s2stat`, "An area bound", and Theorem `thm:cardinal`.
Let `X` be a positively stressed distinct support on `S²` with `q` sites at diameter `D`,
`a = -cos D`. The polar faces of `conv X`, triangulated from their centres and projected to the
sphere, give `4q - 4` spherical triangles partitioning `S²`; each has two legs of length
`arccos a` and apex angle `Δ`, and area
```
  E_a(Δ) = 2 arg (1 + ρ e^{iΔ}) = 2 arctan (ρ sin Δ / (1 + ρ cos Δ)),   ρ = (1-a)/(1+a).
```
This module proves the analytic core of the cardinality theorem:

* `angle_bounds` (`eq:angle`): the separation estimate (MW4) `-a ≤ y·z ≤ 4a²/(1-a) - 1` for
  the two tight neighbours `y, z` (`y·z = a² + (1-a²) cos Δ`) forces `2π/p ≤ Δ ≤ π - π/p`
  when `0 ≤ a ≤ a_p`;
* `triArea_ge`: `E_a(Δ) ≥ π/p` on that interval whenever `0 ≤ a ≤ a_p`, strictly unless
  `a = a_p` and `Δ` is an endpoint (`triArea_gt_of_lt`, `triArea_gt_of_mem_Ioo`), with equality
  at the endpoints for `a = a_p` (`triArea_endpoints`). (The manuscript proves this by
  concavity; here we use the equivalent elementary form `ρ sin(Δ - t) ≥ sin t`, `t = π/(2p)`.)
* `card_le_of_partition`: an arithmetic lemma. From bare partition data
  (`PolarAreaPartition a q`: `4q - 4` apex angles obeying (MW4) whose areas sum to `4π`) it
  derives `q ≤ p + 1`, and `q ≤ p` when `D < r_p`. The data are not tied to a configuration
  here; Theorem `thm:cardinal` for actual stressed supports is `card_le_of_stressedSet`
  (module `RipsCardinalEq`), given the named proposition `HasPolarPartition` that every
  positively stressed set on `S²` has such a partition. That proposition is the geometric step
  (the manuscript's own argument: facets, Euler's formula, tiling, solid angles; together with
  Katz's count of tight pairs and (MW4)); it follows from Katz's tiling lemma `KatzTiling`
  (`hasPolarPartition_of_katzTiling`, module `RipsAreaTiling`).
-/

noncomputable section

open Real Finset

namespace SphericalRips

/-- `ρ = (1-a)/(1+a)`. -/
def rho (a : ℝ) : ℝ := (1 - a) / (1 + a)

/-- The area of the spherical triangle with two legs `arccos a` and apex angle `Δ`. -/
def triArea (a Δ : ℝ) : ℝ := 2 * arctan (rho a * sin Δ / (1 + rho a * cos Δ))

variable {p : ℕ}

theorem pi_div_pos (hp3 : 2 < p) : 0 < π / p := by
  have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  positivity

/-- `ρ(a_p) · sin(3t) = sin t` for `t = π/(2p)`. -/
theorem rho_aP_mul_sin (hp3 : 2 < p) :
    rho (aP p) * sin (3 * (π / (2 * p))) = sin (π / (2 * p)) := by
  set t := π / (2 * p)
  have hc : cos (π / p) = 1 - 2 * sin t ^ 2 := by
    rw [← cos_two_mul_eq_one_sub]; congr 1; simp only [t]; field_simp
  have h0 := cos_pi_div_pos hp3
  rw [sin_three_mul]
  unfold rho aP
  rw [hc] at h0 ⊢
  field_simp
  ring

theorem rho_pos {a : ℝ} (ha0 : -1 < a) (ha1 : a < 1) : 0 < rho a := by
  unfold rho; apply div_pos <;> linarith

theorem rho_lt_one {a : ℝ} (ha0 : 0 < a) : rho a < 1 := by
  unfold rho; rw [div_lt_one (by linarith)]; linarith

theorem rho_le_one {a : ℝ} (ha0 : 0 ≤ a) : rho a ≤ 1 := by
  unfold rho; rw [div_le_one (by linarith)]; linarith

theorem rho_anti {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) : rho b ≤ rho a := by
  unfold rho; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem rho_strictAnti {a b : ℝ} (ha : -1 < a) (hab : a < b) : rho b < rho a := by
  unfold rho; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- `sin (Δ - t) ≥ sin (3t)` on `[4t, π - 2t]`, strictly in the interior. -/
theorem sin_sub_ge (hp3 : 2 < p) {Δ : ℝ} (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) :
    sin (3 * (π / (2 * p))) ≤ sin (Δ - π / (2 * p)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  set t := π / (2 * p)
  have ht0 : 0 < t := by simp only [t]; positivity
  have h3t : 3 * t ≤ π / 2 := by
    simp only [t]; rw [show 3 * (π / (2 * p)) = (3 / p) * (π / 2) by ring]
    apply mul_le_of_le_one_left (by positivity)
    rw [div_le_one (by linarith)]; exact hpR
  have e1 : 2 * π / p = 4 * t := by simp only [t]; field_simp; ring
  have e2 : π - π / p = π - 2 * t := by simp only [t]; field_simp
  rw [e1] at h1; rw [e2] at h2
  rcases le_total (Δ - t) (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
  · rw [← sin_pi_sub (Δ - t)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem sin_sub_gt (hp3 : 2 < p) {Δ : ℝ} (h1 : 2 * π / p < Δ) (h2 : Δ < π - π / p) :
    sin (3 * (π / (2 * p))) < sin (Δ - π / (2 * p)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  set t := π / (2 * p)
  have ht0 : 0 < t := by simp only [t]; positivity
  have e1 : 2 * π / p = 4 * t := by simp only [t]; field_simp; ring
  have e2 : π - π / p = π - 2 * t := by simp only [t]; field_simp
  rw [e1] at h1; rw [e2] at h2
  rcases le_total (Δ - t) (π / 2) with h | h
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
  · rw [← sin_pi_sub (Δ - t)]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- The reduction `E_a(Δ) ≥ 2t ⟺ ρ sin(Δ - t) ≥ sin t` (and its strict form). -/
theorem two_t_le_triArea_iff {a Δ t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t)
    (ht1 : t < π / 2) :
    (2 * t ≤ triArea a Δ ↔ sin t ≤ rho a * sin (Δ - t)) ∧
      (2 * t < triArea a Δ ↔ sin t < rho a * sin (Δ - t)) := by
  have hr0 := rho_pos (by linarith) ha1
  have hr1 := rho_lt_one ha0
  have hden : 0 < 1 + rho a * cos Δ := by nlinarith [neg_one_le_cos Δ]
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have htan : arctan (tan t) = t := arctan_tan (by linarith) ht1
  have hX : ∀ X : ℝ, X = rho a * sin Δ / (1 + rho a * cos Δ) →
      (tan t ≤ X ↔ sin t ≤ rho a * sin (Δ - t)) ∧ (tan t < X ↔ sin t < rho a * sin (Δ - t)) := by
    intro X hXe
    rw [tan_eq_sin_div_cos, hXe, div_le_div_iff₀ hct hden, div_lt_div_iff₀ hct hden, sin_sub]
    constructor <;> constructor <;> intro h <;> nlinarith
  unfold triArea
  obtain ⟨hle, hlt⟩ := hX _ rfl
  constructor
  · rw [← hle, ← arctan_le_arctan_iff (x := tan t), htan]
    constructor <;> intro h <;> linarith
  · rw [← hlt, ← arctan_lt_arctan_iff (x := tan t), htan]
    constructor <;> intro h <;> linarith

theorem t_lt_pi_div_two (hp3 : 2 < p) : π / (2 * p) < π / 2 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  apply div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)

theorem three_t_le (hp3 : 2 < p) : 3 * (π / (2 * p)) ≤ π / 2 := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [show 3 * (π / (2 * p)) = (3 / p) * (π / 2) by ring]
  apply mul_le_of_le_one_left (by positivity)
  rw [div_le_one (by linarith)]; exact hpR

/-- The sharp triangle-area bound: `E_a(Δ) ≥ π/p` for `0 < a ≤ a_p` and
`2π/p ≤ Δ ≤ π - π/p`. -/
theorem triArea_ge (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) : π / p ≤ triArea a Δ := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have ht0 : 0 < π / (2 * p) := by positivity
  have hap := aP_lt_half hp3
  have e : π / p = 2 * (π / (2 * p)) := by field_simp
  rw [e, ((two_t_le_triArea_iff ha0 (by linarith) ht0 (t_lt_pi_div_two hp3)).1)]
  have hs := sin_sub_ge hp3 h1 h2
  have hr := rho_anti (by linarith) ha
  have hs3 : 0 < sin (3 * (π / (2 * p))) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    have := three_t_le hp3; linarith [pi_pos]
  have hrp := rho_pos (a := aP p) (by linarith [aP_pos hp3]) (by linarith)
  rw [← rho_aP_mul_sin hp3]
  calc rho (aP p) * sin (3 * (π / (2 * p))) ≤ rho a * sin (3 * (π / (2 * p))) :=
        mul_le_mul_of_nonneg_right hr hs3.le
    _ ≤ rho a * sin (Δ - π / (2 * p)) :=
        mul_le_mul_of_nonneg_left hs (rho_pos (by linarith) (by linarith)).le

/-- Strictness below the critical parameter. -/
theorem triArea_gt_of_lt (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a < aP p)
    (h1 : 2 * π / p ≤ Δ) (h2 : Δ ≤ π - π / p) : π / p < triArea a Δ := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have ht0 : 0 < π / (2 * p) := by positivity
  have hap := aP_lt_half hp3
  have e : π / p = 2 * (π / (2 * p)) := by field_simp
  rw [e, ((two_t_le_triArea_iff ha0 (by linarith) ht0 (t_lt_pi_div_two hp3)).2)]
  have hs := sin_sub_ge hp3 h1 h2
  have hr := rho_strictAnti (by linarith) ha
  have hs3 : 0 < sin (3 * (π / (2 * p))) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    have := three_t_le hp3; linarith [pi_pos]
  rw [← rho_aP_mul_sin hp3]
  calc rho (aP p) * sin (3 * (π / (2 * p))) < rho a * sin (3 * (π / (2 * p))) :=
        mul_lt_mul_of_pos_right hr hs3
    _ ≤ rho a * sin (Δ - π / (2 * p)) :=
        mul_le_mul_of_nonneg_left hs (rho_pos (by linarith) (by linarith)).le

/-- Strictness in the interior of the angle interval. -/
theorem triArea_gt_of_mem_Ioo (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (h1 : 2 * π / p < Δ) (h2 : Δ < π - π / p) : π / p < triArea a Δ := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have ht0 : 0 < π / (2 * p) := by positivity
  have hap := aP_lt_half hp3
  have e : π / p = 2 * (π / (2 * p)) := by field_simp
  rw [e, ((two_t_le_triArea_iff ha0 (by linarith) ht0 (t_lt_pi_div_two hp3)).2)]
  have hs := sin_sub_gt hp3 h1 h2
  have hr := rho_anti (by linarith) ha
  have hs3 : 0 < sin (3 * (π / (2 * p))) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    have := three_t_le hp3; linarith [pi_pos]
  have hrp := rho_pos (a := aP p) (by linarith [aP_pos hp3]) (by linarith)
  rw [← rho_aP_mul_sin hp3]
  calc rho (aP p) * sin (3 * (π / (2 * p))) ≤ rho a * sin (3 * (π / (2 * p))) :=
        mul_le_mul_of_nonneg_right hr hs3.le
    _ < rho a * sin (Δ - π / (2 * p)) :=
        mul_lt_mul_of_pos_left hs (rho_pos (by linarith) (by linarith))

/-- Equality at the two endpoints for `a = a_p`. -/
theorem triArea_endpoints (hp3 : 2 < p) :
    triArea (aP p) (2 * π / p) = π / p ∧ triArea (aP p) (π - π / p) = π / p := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have ht0 : 0 < π / (2 * p) := by positivity
  have hap := aP_lt_half hp3
  have ha0 := aP_pos hp3
  have e : π / p = 2 * (π / (2 * p)) := by field_simp
  have H := two_t_le_triArea_iff (Δ := 2 * π / p) ha0 (by linarith) ht0 (t_lt_pi_div_two hp3)
  have H' := two_t_le_triArea_iff (Δ := π - π / p) ha0 (by linarith) ht0
    (t_lt_pi_div_two hp3)
  have s1 : sin (2 * π / p - π / (2 * p)) = sin (3 * (π / (2 * p))) := by
    congr 1; field_simp; ring
  have s2 : sin (π - π / p - π / (2 * p)) = sin (3 * (π / (2 * p))) := by
    rw [show π - π / p - π / (2 * p) = π - 3 * (π / (2 * p)) by field_simp; ring, sin_pi_sub]
  have r := rho_aP_mul_sin hp3
  have g1 : triArea (aP p) (2 * π / p) = 2 * (π / (2 * p)) := by
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      rw [H.2, s1, r] at hlt; exact lt_irrefl _ hlt
    · rw [H.1, s1, r]
  have g2 : triArea (aP p) (π - π / p) = 2 * (π / (2 * p)) := by
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      rw [H'.2, s2, r] at hlt; exact lt_irrefl _ hlt
    · rw [H'.1, s2, r]
  exact ⟨g1.trans e.symm, g2.trans e.symm⟩

/-- The apex-angle bounds `eq:angle` from the separation estimate (MW4):
if `y·z = a² + (1-a²) cos Δ` satisfies `-a ≤ y·z ≤ 4a²/(1-a) - 1` and `0 < a ≤ a_p`,
then `2π/p ≤ Δ ≤ π - π/p` (for `Δ ∈ [0, π]`). -/
theorem angle_bounds (hp3 : 2 < p) {a Δ : ℝ} (ha0 : 0 < a) (ha : a ≤ aP p) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ π) (hlo : -a ≤ a ^ 2 + (1 - a ^ 2) * cos Δ)
    (hhi : a ^ 2 + (1 - a ^ 2) * cos Δ ≤ 4 * a ^ 2 / (1 - a) - 1) :
    2 * π / p ≤ Δ ∧ Δ ≤ π - π / p := by
  have hap := aP_lt_half hp3
  have ha1 : a < 1 / 2 := by linarith
  have hc0 := cos_pi_div_pos hp3
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  -- `a/(1-a) ≤ cos(π/p)`
  have hb : a / (1 - a) ≤ cos (π / p) := by
    rw [div_le_iff₀ (by linarith)]
    have : aP p * (1 + cos (π / p)) = cos (π / p) := by unfold aP; field_simp
    nlinarith
  have hb0 : 0 ≤ a / (1 - a) := div_nonneg ha0.le (by linarith)
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hne : (1 : ℝ) - a ≠ 0 := (by linarith : (0 : ℝ) < 1 - a).ne'
  constructor
  · -- `cos Δ ≤ 2 (a/(1-a))² - 1 ≤ cos (2π/p)`
    have hcos : cos Δ ≤ 2 * (a / (1 - a)) ^ 2 - 1 := by
      have e : 4 * a ^ 2 / (1 - a) - 1 - a ^ 2 = (1 - a ^ 2) * (2 * (a / (1 - a)) ^ 2 - 1) := by
        field_simp; ring
      have : (1 - a ^ 2) * cos Δ ≤ (1 - a ^ 2) * (2 * (a / (1 - a)) ^ 2 - 1) := by linarith
      exact le_of_mul_le_mul_left this h1a
    have hsq : (a / (1 - a)) ^ 2 ≤ cos (π / p) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    have h2 : cos Δ ≤ cos (2 * π / p) := by
      rw [show 2 * π / p = 2 * (π / p) by ring, cos_two_mul]; linarith
    by_contra hlt; push Not at hlt
    have : cos (2 * π / p) < cos Δ :=
      cos_lt_cos_of_nonneg_of_le_pi hΔ0 (by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]) hlt
    linarith
  · -- `cos Δ ≥ -a/(1-a) ≥ -cos(π/p) = cos (π - π/p)`
    have hcos : -(a / (1 - a)) ≤ cos Δ := by
      have e : -a - a ^ 2 = (1 - a ^ 2) * (-(a / (1 - a))) := by field_simp; ring
      have : (1 - a ^ 2) * (-(a / (1 - a))) ≤ (1 - a ^ 2) * cos Δ := by linarith
      exact le_of_mul_le_mul_left this h1a
    have h2 : cos (π - π / p) ≤ cos Δ := by rw [cos_pi_sub]; linarith
    by_contra hlt; push Not at hlt
    have : cos Δ < cos (π - π / p) :=
      cos_lt_cos_of_nonneg_of_le_pi (by
        have : π / p ≤ π := div_le_self pi_pos.le (by linarith)
        linarith) hΔ1 hlt
    linarith

/-- Polar area partition data at pair parameter `a` with `q` sites: `4q - 4` apex angles
`Δ_k ∈ [0, π]` obeying the separation estimate (MW4) whose triangle areas `triArea a Δ_k` sum to
`4π`. This is bare arithmetic data, not tied to a configuration; it is the output of the
geometric step of Theorem `thm:cardinal` (Section `sec:s2stat`). For a
positively stressed set with `q` points these are the apex angles of the `4q - 4`
centre-triangulated polar face triangles (Katz's count of `2q - 2` tight pairs, the facets
`F_i` of `conv X`, Euler's formula, the tiling and the solid-angle formula, and (MW4)); that
every stressed set has such data is the named proposition `HasPolarPartition`
(module `RipsCardinalEq`), which follows from `KatzTiling` (`hasPolarPartition_of_katzTiling`). -/
structure PolarAreaPartition (a : ℝ) (q : ℕ) where
  Δ : Fin (4 * q - 4) → ℝ
  Δ_nonneg : ∀ k, 0 ≤ Δ k
  Δ_le_pi : ∀ k, Δ k ≤ π
  sep_lo : ∀ k, -a ≤ a ^ 2 + (1 - a ^ 2) * cos (Δ k)
  sep_hi : ∀ k, a ^ 2 + (1 - a ^ 2) * cos (Δ k) ≤ 4 * a ^ 2 / (1 - a) - 1
  area_sum : ∑ k, triArea a (Δ k) = 4 * π

/-- Arithmetic lemma for Theorem `thm:cardinal` (bound part): polar area partition data with
`q` sites at `a ≤ a_p` (diameter `D ≤ r_p`) force `q ≤ p + 1`, and `q ≤ p` when `a < a_p`.
The statement for actual stressed supports is `card_le_of_stressedSet` (`RipsCardinalEq`),
given `HasPolarPartition`. -/
theorem card_le_of_partition (hp3 : 2 < p) {a : ℝ} {q : ℕ} (ha0 : 0 < a) (ha : a ≤ aP p)
    (hq : 1 ≤ q) (P : PolarAreaPartition a q) :
    q ≤ p + 1 ∧ (a < aP p → 2 ≤ q → q ≤ p) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hbd : ∀ k, 2 * π / p ≤ P.Δ k ∧ P.Δ k ≤ π - π / p := fun k =>
    angle_bounds hp3 ha0 ha (P.Δ_nonneg k) (P.Δ_le_pi k) (P.sep_lo k) (P.sep_hi k)
  have hsum : ((4 * q - 4 : ℕ) : ℝ) * (π / p) ≤ 4 * π := by
    rw [← P.area_sum]
    have := sum_le_sum (s := univ) fun k _ => triArea_ge hp3 ha0 ha (hbd k).1 (hbd k).2
    simpa using this
  have hcast : ((4 * q - 4 : ℕ) : ℝ) = 4 * (q : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hsum
  refine ⟨?_, fun hlt hq2 => ?_⟩
  · have h : (4 * (q : ℝ) - 4) * π ≤ 4 * π * p := by
      rw [div_eq_mul_inv, ← mul_assoc, ← le_div_iff₀ (by positivity)] at hsum
      rwa [div_eq_mul_inv, inv_inv] at hsum
    have : (q : ℝ) ≤ p + 1 := by nlinarith [pi_pos]
    exact_mod_cast this
  · have hne : Nonempty (Fin (4 * q - 4)) := ⟨⟨0, by omega⟩⟩
    have hstrict : ((4 * q - 4 : ℕ) : ℝ) * (π / p) < 4 * π := by
      rw [← P.area_sum]
      have := sum_lt_sum_of_nonempty (s := univ) (univ_nonempty)
        fun k _ => triArea_gt_of_lt hp3 ha0 hlt (hbd k).1 (hbd k).2
      simpa using this
    rw [hcast] at hstrict
    have h : (4 * (q : ℝ) - 4) * π < 4 * π * p := by
      rw [div_eq_mul_inv, ← mul_assoc, ← lt_div_iff₀ (by positivity)] at hstrict
      rwa [div_eq_mul_inv, inv_inv] at hstrict
    have : (q : ℝ) < p + 1 := by nlinarith [pi_pos]
    have : q < p + 1 := by exact_mod_cast this
    omega

end SphericalRips
