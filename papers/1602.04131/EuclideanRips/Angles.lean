module

public import EuclideanRips.AnglesSector
public import EuclideanRips.AnglesCount
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Periodic

/-!
# A planar angular lemma

A closed polygon `P 0, …, P (m - 1)` in the plane around the origin, with no edge through the
origin, such that the ray from the origin through a vertex never meets an edge far from that
vertex and a generic ray from the origin meets an even number of edges, has at most four vertices
(`cycle_le_four`). This is the planar input to the analysis of the links of a `2`-dimensional
normal pseudomanifold among planar Rips complexes in Section 6 of arXiv:1602.04131.

The proof works in `ℂ`. The angles of the vertices are lifted to a real sequence `angleLift Q`
with steps in `(-π, π)` (`norm_mul_exp_angleLift`, `abs_angleLift_succ_sub_lt`); it is periodic up
to `2πw` for an integer winding number `w`. The sector lemma
`exists_mul_exp_mem_segment_iff` turns rays meeting edges into angles between lifts: a generic
ray meets a number of edges of the parity of `w`, so `w` is even, and `false_of_angleLift` rules
out `m ≥ 5`.
-/

@[expose] public section

noncomputable section

open Complex Set Real

namespace EuclideanRips

/-- A linear isometric equivalence preserves membership in segments. -/
theorem map_mem_segment_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {a b v : E} :
    e v ∈ segment ℝ (e a) (e b) ↔ v ∈ segment ℝ a b := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    exact ⟨p, q, hp, hq, hpq, e.injective (by simpa using h)⟩
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    exact ⟨p, q, hp, hq, hpq, by rw [← h]; simp⟩

/-- The lifted angles of a sequence of complex numbers: `arg (Q 0)` and then the steps
`arg (Q (i + 1) / Q i) ∈ (-π, π]`. -/
def angleLift (Q : ℕ → ℂ) : ℕ → ℝ
  | 0 => arg (Q 0)
  | i + 1 => angleLift Q i + arg (Q (i + 1) / Q i)

/-- The lifted angles are angles of the points: `Q i = ‖Q i‖ e^{i x_i}`. -/
theorem norm_mul_exp_angleLift {Q : ℕ → ℂ} (hQ : ∀ i, Q i ≠ 0) (i : ℕ) :
    (‖Q i‖ : ℂ) * exp (angleLift Q i * I) = Q i := by
  induction i with
  | zero => exact norm_mul_exp_arg_mul_I _
  | succ i ih =>
    have hn : ‖Q (i + 1)‖ = ‖Q i‖ * ‖Q (i + 1) / Q i‖ := by
      rw [norm_div]; field_simp [norm_ne_zero_iff.mpr (hQ i)]
    calc (‖Q (i + 1)‖ : ℂ) * exp (angleLift Q (i + 1) * I)
        = ((‖Q i‖ : ℂ) * exp (angleLift Q i * I)) *
          ((‖Q (i + 1) / Q i‖ : ℂ) * exp (arg (Q (i + 1) / Q i) * I)) := by
          rw [hn, angleLift]; push_cast; rw [add_mul, Complex.exp_add]; ring
      _ = Q (i + 1) := by rw [ih, norm_mul_exp_arg_mul_I]; field_simp [hQ i]

/-- No edge through `0`: consecutive points are not on opposite rays. -/
theorem arg_div_ne_pi {a b : ℂ} (h : (0 : ℂ) ∉ segment ℝ a b) : arg (b / a) ≠ π := by
  intro hπ
  have ha : a ≠ 0 := fun ha => h (ha ▸ left_mem_segment ℝ a b)
  obtain ⟨hre, him⟩ := arg_eq_pi_iff.mp hπ
  set c := (b / a).re
  have hb : b = (c : ℂ) * a := by
    have : b / a = c := Complex.ext (by simp [c]) (by simp [him])
    rw [← this]; field_simp
  apply h
  have hc : (1 : ℝ) - c ≠ 0 := by linarith
  refine ⟨-c / (1 - c), 1 / (1 - c), div_nonneg (by linarith) (by linarith),
    div_nonneg zero_le_one (by linarith), by field_simp; ring, ?_⟩
  rw [hb, Complex.real_smul, Complex.real_smul]
  have : (1 : ℂ) - c ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp
  ring

/-- Consecutive lifted angles differ by less than `π` when no step is a half-turn. -/
theorem abs_angleLift_succ_sub_lt {Q : ℕ → ℂ} (hQ : ∀ i, arg (Q (i + 1) / Q i) ≠ π) (i : ℕ) :
    |angleLift Q (i + 1) - angleLift Q i| < π := by
  rw [angleLift, add_sub_cancel_left, abs_lt]
  exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (hQ i)⟩

/-- The lifted angles of an `m`-periodic sequence are periodic up to `2πw` for an integer winding
number `w`. -/
theorem exists_angleLift_add {Q : ℕ → ℂ} (hQ : ∀ i, Q i ≠ 0) {m : ℕ}
    (hper : ∀ i, Q (i + m) = Q i) :
    ∃ w : ℤ, ∀ i, angleLift Q (i + m) = angleLift Q i + 2 * π * w := by
  have h0 : (‖Q 0‖ : ℂ) * exp (angleLift Q m * I) = ‖Q 0‖ * exp (angleLift Q 0 * I) := by
    have := norm_mul_exp_angleLift hQ m
    rw [norm_mul_exp_angleLift hQ 0]
    rwa [show Q m = Q 0 by simpa using hper 0] at this
  obtain ⟨w, hw⟩ := exists_int_of_polar_eq (norm_pos_iff.mpr (hQ 0)) (norm_pos_iff.mpr (hQ 0)) h0
  refine ⟨w, fun i => ?_⟩
  induction i with
  | zero => simpa using hw
  | succ i ih =>
    rw [show i + 1 + m = i + m + 1 by omega, angleLift, angleLift, ih, ← hper (i + 1),
      ← hper i, show i + 1 + m = i + m + 1 by omega]
    ring

open Classical in
/-- `cycle_le_four` in `ℂ`, for `m ≥ 5`. -/
theorem false_of_cycle_complex {m : ℕ} (hm : 5 ≤ m) (Q : ℕ → ℂ) (hper : ∀ i, Q (i + m) = Q i)
    (hseg : ∀ i, (0 : ℂ) ∉ segment ℝ (Q i) (Q (i + 1)))
    (hfar : ∀ i j, j % m ≠ (i + m - 1) % m → j % m ≠ i % m → j % m ≠ (i + 1) % m →
      j % m ≠ (i + 2) % m → ∀ s : ℝ, 0 < s → s • Q j ∉ segment ℝ (Q i) (Q (i + 1)))
    (hpar : ∃ Z : Finset ℂ, ∀ u : ℂ, u ≠ 0 → (∀ z ∈ Z, ∀ s : ℝ, 0 < s → z ≠ s • u) →
      (∀ i, ∀ s : ℝ, 0 < s → Q i ≠ s • u) →
      Even ((Finset.range m).filter
        fun i => ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ (Q i) (Q (i + 1))).card) : False := by
  have hQ0 : ∀ i, Q i ≠ 0 := fun i h0 => hseg i (h0 ▸ left_mem_segment ℝ (Q i) (Q (i + 1)))
  have hpos : ∀ i, 0 < ‖Q i‖ := fun i => norm_pos_iff.mpr (hQ0 i)
  set x := angleLift Q with hx_def
  have hx : ∀ i, (‖Q i‖ : ℂ) * exp (x i * I) = Q i := norm_mul_exp_angleLift hQ0
  have hstep : ∀ i, |x (i + 1) - x i| < π :=
    abs_angleLift_succ_sub_lt fun i => arg_div_ne_pi (hseg i)
  obtain ⟨w, hw⟩ := exists_angleLift_add hQ0 hper
  -- rays meeting edges, in terms of the lifted angles
  have hsector : ∀ i (γ : ℝ), (∃ s : ℝ, 0 < s ∧ (s : ℂ) * exp (γ * I) ∈
      segment ℝ (Q i) (Q (i + 1))) ↔ ∃ k : ℤ, γ + 2 * π * k ∈ uIcc (x i) (x (i + 1)) := by
    intro i γ
    rw [← exists_mul_exp_mem_segment_iff (hstep i) (hpos i) (hpos (i + 1)), hx, hx]
  -- the far condition on lifted angles
  have hfar' : ∀ i j, j % m ≠ (i + m - 1) % m → j % m ≠ i % m → j % m ≠ (i + 1) % m →
      j % m ≠ (i + 2) % m → ∀ k : ℤ, x j + 2 * π * k ∉ uIcc (x i) (x (i + 1)) := by
    intro i j h₁ h₂ h₃ h₄ k hk
    obtain ⟨s, hs, hmem⟩ := (hsector i (x j)).mpr ⟨k, hk⟩
    refine hfar i j h₁ h₂ h₃ h₄ (s / ‖Q j‖) (div_pos hs (hpos j)) ?_
    convert hmem using 1
    have hn := (hpos j).ne'
    have hxj := hx j
    set r := ‖Q j‖
    have hn' : (r : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.real_smul, ← hxj]
    push_cast
    field_simp
  -- the parity of the winding number
  have hwe : Even w := by
    obtain ⟨Z, hZ⟩ := hpar
    let S : Finset ℝ := (Z ∪ (Finset.range m).image Q).image arg
    obtain ⟨φ, hφ, hφS⟩ := (Set.Ioc_infinite (by linarith [pi_pos] : -π < π)).exists_notMem_finset S
    have harg : arg (exp (φ * I)) = φ := by
      rw [exp_mul_I, arg_cos_add_sin_mul_I hφ]
    have hray : ∀ z ∈ Z ∪ (Finset.range m).image Q, ∀ s : ℝ, 0 < s → z ≠ s • exp (φ * I) := by
      intro z hz s hs heq
      exact hφS (Finset.mem_image.mpr ⟨z, hz, by rw [heq, Complex.real_smul, arg_real_mul _ hs,
        harg]⟩)
    have hQray : ∀ i, ∀ s : ℝ, 0 < s → Q i ≠ s • exp (φ * I) := by
      intro i
      rw [← (show Function.Periodic Q m from hper).map_mod_nat i]
      exact hray _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))))
    have hcard := hZ _ (exp_ne_zero _) (fun z hz => hray z (Finset.mem_union_left _ hz)) hQray
    have h2π : 0 < 2 * π := by linarith [pi_pos]
    set N : ℕ → ℤ := fun i => ⌊(x i - φ) / (2 * π)⌋ with hN
    have hgen : ∀ i (k : ℤ), (x i - φ) / (2 * π) ≠ k := by
      intro i k hk
      apply hQray i ‖Q i‖ (hpos i)
      have hxi := hx i
      set r := ‖Q i‖
      rw [← hxi, Complex.real_smul, show x i = φ + 2 * π * k by field_simp at hk; linarith]
      congr 1
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    have hfilter : ((Finset.range m).filter
        fun i => ∃ s : ℝ, 0 < s ∧ s • exp (φ * I) ∈ segment ℝ (Q i) (Q (i + 1))) =
        (Finset.range m).filter fun i => N (i + 1) ≠ N i := by
      refine Finset.filter_congr fun i _ => ?_
      simp_rw [Complex.real_smul]
      rw [hsector, ne_comm, hN, ← exists_int_mem_uIcc_iff (hgen i) (hgen (i + 1))]
      refine exists_congr fun k => ?_
      simp only [mem_uIcc, le_div_iff₀ h2π, div_le_iff₀ h2π]
      constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> [left; right; left; right] <;>
        constructor <;> linarith
    rw [hfilter, even_card_filter_floor_ne_iff N (fun i => by
      rcases floor_sub_floor_eq (a := (x i - φ) / (2 * π)) (b := (x (i + 1) - φ) / (2 * π)) (by
        rw [← sub_div, abs_div, abs_of_pos h2π, div_lt_one h2π, sub_sub_sub_cancel_right]
        linarith [hstep i]) with h | h | h <;> simp only [hN] <;> omega)] at hcard
    have hNm : N m = N 0 + w := by
      simp only [hN]
      have hxm : x m = x 0 + 2 * π * w := by simpa using hw 0
      rw [← Int.floor_add_intCast, hxm]
      congr 1
      field_simp
      ring
    rwa [hNm, add_sub_cancel_left] at hcard
  exact false_of_angleLift hm x w hwe hstep hw hfar'

local notation "E2" => EuclideanSpace ℝ (Fin 2)

open Classical in
/-- A planar angular lemma for the links in Section 6 of arXiv:1602.04131: a closed polygon
`P 0, …, P (m - 1)` (indices mod `m`) in the plane such that no edge passes through the origin,
the ray from the origin through a vertex `P j` meets no edge incident neither to `P j` nor to one
of its two neighbors, and a generic ray from the origin meets an even number of edges, has at
most four vertices. -/
theorem cycle_le_four {m : ℕ} (P : ℕ → E2) (hper : ∀ i, P (i + m) = P i)
    (hseg : ∀ i, (0 : E2) ∉ segment ℝ (P i) (P (i + 1)))
    (hfar : ∀ i j, j % m ≠ (i + m - 1) % m → j % m ≠ i % m → j % m ≠ (i + 1) % m →
      j % m ≠ (i + 2) % m → ∀ s : ℝ, 0 < s → s • P j ∉ segment ℝ (P i) (P (i + 1)))
    (hpar : ∃ Z : Finset E2, ∀ u : E2, u ≠ 0 → (∀ z ∈ Z, ∀ s : ℝ, 0 < s → z ≠ s • u) →
      (∀ i, ∀ s : ℝ, 0 < s → P i ≠ s • u) →
      Even ((Finset.range m).filter
        fun i => ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ (P i) (P (i + 1))).card) :
    m ≤ 4 := by
  by_contra hm5
  push Not at hm5
  let e : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hseg' : ∀ i a, e a ∈ segment ℝ (e (P i)) (e (P (i + 1))) ↔
      a ∈ segment ℝ (P i) (P (i + 1)) := fun i a => map_mem_segment_iff e
  refine false_of_cycle_complex (by omega) (fun i => e (P i)) (fun i => by simp [hper])
    (fun i h => hseg i ((hseg' i 0).mp (by simpa using h)))
    (fun i j h₁ h₂ h₃ h₄ s hs h => hfar i j h₁ h₂ h₃ h₄ s hs
      ((hseg' i _).mp (by simpa using h))) ?_
  obtain ⟨Z, hZ⟩ := hpar
  refine ⟨Z.image e, fun u hu hZu hPu => ?_⟩
  have key := hZ (e.symm u) (by simpa using hu)
    (fun z hz s hs h => hZu (e z) (Finset.mem_image_of_mem _ hz) s hs (by simp [h]))
    (fun i s hs h => hPu i s hs (by simp [h]))
  convert key using 3 with i
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← hseg' i _]
  simp

end EuclideanRips
