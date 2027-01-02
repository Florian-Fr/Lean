import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import SphericalRips.RipsSpecCertGeom
import SphericalRips.RipsSpecCert0
import SphericalRips.RipsSpecCert4A
import SphericalRips.RipsSpecCert4B
import SphericalRips.RipsSpecCert4C
import SphericalRips.RipsSpecCert4D

/-!
# Proposition `prop:cert` and the stationary spectrum of `S²` on `(r₅, r₉]`

Manuscript, Proposition `prop:cert`: "No stationary configuration on `S²` with diameter in
`[r₇, r₉]` has a stressed support of eight or nine points, except the regular heptagonal pyramid
at `r₇`." Appendix A reduces this to seven graphs (the enumeration with nauty, using Katz's count,
the facets of `conv S` and the planarity of the incidence graph), excludes `GEhvAw` (a `K₄`) and
`GCp`f{` (a universal vertex and a seven-cycle: the heptagonal pyramid) by hand, and the other
five by interval arithmetic.

Here the five interval exclusions are kernel-checked certificates (`no_config_prog0` to
`no_config_prog4`), the two hand cases are proved (`k4_impossible`, `heptagon_of_graphA`), and
the graph enumeration enters as the named proposition `TightGraphCover`. Then
`prop_cert` (Proposition `prop:cert`) and `s2_spectrum_r5_r9` (Theorem `thm:s2spectrum` on
`(r₅, r₉]`) follow, given `HasPolarTiling`, `SevenPattern` and `TightGraphCover`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

open Ival

/-! ## The scales `a₇` and `a₉` lie in the certified box -/

theorem aP_seven_ge : 4734 / 10000 ≤ aP 7 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hc := Real.one_sub_sq_div_two_le_cos (x := π / 7)
  have hc1 : cos (π / 7) < 1 := cos_pi_div_lt_one (by norm_num)
  have hx : (π / 7) ^ 2 < (3.1416 / 7) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hc0 : 0.8992 ≤ cos ((π : ℝ) / ((7 : ℕ) : ℝ)) := by push_cast; nlinarith
  unfold aP
  rw [le_div_iff₀ (by positivity)]
  push_cast at hc0 ⊢
  nlinarith

theorem aP_nine_le : aP 9 ≤ 4845 / 10000 := by
  have hb := aP_nine_cubic
  have h1 := twelve_div_lt_aP_nine.1
  have h2 := twelve_div_lt_aP_nine.2
  nlinarith [sq_nonneg (aP 9 - 4845 / 10000)]

/-! ## The five certified exclusions -/

theorem no_config_prog0 {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000)
    {x : ℕ → Eu 3} (hG : GraphConfig prog0 a x) : False :=
  no_config prog0_valid (fun _ _ _ _ h => by
    obtain ⟨rfl, rfl⟩ := h rfl; exact safe_0) h1 h2 hG

theorem no_config_prog1 {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000)
    {x : ℕ → Eu 3} (hG : GraphConfig prog1 a x) : False :=
  no_config prog1_valid (fun _ _ _ _ h => by
    obtain ⟨rfl, rfl⟩ := h rfl; exact safe_1) h1 h2 hG

theorem no_config_prog2 {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000)
    {x : ℕ → Eu 3} (hG : GraphConfig prog2 a x) : False :=
  no_config prog2_valid (fun _ _ _ _ h => by
    obtain ⟨rfl, rfl⟩ := h rfl; exact safe_2) h1 h2 hG

theorem no_config_prog3 {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000)
    {x : ℕ → Eu 3} (hG : GraphConfig prog3 a x) : False :=
  no_config prog3_valid (fun _ _ _ _ h => by
    obtain ⟨rfl, rfl⟩ := h rfl; exact safe_3) h1 h2 hG

theorem no_config_prog4 {a : ℝ} (h1 : 4734 / 10000 ≤ a) (h2 : a ≤ 4845 / 10000)
    {x : ℕ → Eu 3} (hG : GraphConfig prog4 a x) : False :=
  no_config prog4_valid (fun chart sg hc hs _ => by
    rcases hc with rfl | rfl <;> rcases hs with rfl | rfl
    exacts [safe_4pp, safe_4pm, safe_4mp, safe_4mm]) h1 h2 hG

/-! ## The two graphs excluded by hand -/

/-- `GEhvAw` contains a `K₄`: four unit vectors with pairwise inner products `-a`, `a > 1/3`,
do not exist. -/
theorem k4_impossible {a : ℝ} (ha : 1 / 3 < a) {x : ℕ → Eu 3} (hu : ∀ n < 8, ‖x n‖ = 1)
    (he : ∀ e ∈ edgesK, ⟪x e.1, x e.2⟫ = -a) : False := by
  have t : ∀ i j, (i, j) ∈ edgesK → ⟪x i, x j⟫ = -a := fun i j h => he (i, j) h
  have h13 := t 1 3 (by decide); have h15 := t 1 5 (by decide); have h17 := t 1 7 (by decide)
  have h35 := t 3 5 (by decide); have h37 := t 3 7 (by decide); have h57 := t 5 7 (by decide)
  have n1 := hu 1 (by norm_num); have n3 := hu 3 (by norm_num)
  have n5 := hu 5 (by norm_num); have n7 := hu 7 (by norm_num)
  have h := real_inner_self_nonneg (x := x 1 + x 3 + x 5 + x 7)
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, n1, n3, n5, n7] at h
  rw [real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 7),
    real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 7), real_inner_comm (x 5) (x 7)] at h
  rw [h13, h15, h17, h35, h37, h57] at h
  linarith

/-- The program for `GCp`f{`: apex `7` and the ring path around the seven-cycle. -/
def progA : Prog := ⟨8, 7, [0, 3, 6, 2, 5, 1, 4], [], [], edgesA⟩

theorem progA_valid : progA.Valid := by decide

theorem rotR_cos_sin {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (φ : ℝ) :
    rotR a 1 (cos φ, sin φ) = (cos (φ + arccos (cR a)), sin (φ + arccos (cR a))) := by
  have hc : |cR a| ≤ 1 := by
    have := cR_sq_lt ha0 ha1
    rw [abs_le]; constructor <;> nlinarith
  have h1 : cos (arccos (cR a)) = cR a := cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  have h2 : sin (arccos (cR a)) = snR a := by rw [sin_arccos]; rfl
  unfold rotR; simp only [Int.cast_one, mul_one]
  rw [cos_add, sin_add, h1, h2]

theorem rotR_iter {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) (n : ℕ) :
    (rotR a 1)^[n] (1, 0) = (cos (n * arccos (cR a)), sin (n * arccos (cR a))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, rotR_cos_sin ha0 ha1]; push_cast; ring_nf

/-- Seven steps of an angle in `(π/2, π)` close up only for `4π/7` and `6π/7`. -/
theorem angle_seven {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) (h : cos (7 * θ) = 1) :
    θ = 4 * π / 7 ∨ θ = 6 * π / 7 := by
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h
  have hpi := pi_pos
  have hk1 : (1 : ℝ) < k := by
    have : (1 : ℝ) * (2 * π) < k * (2 * π) := by rw [hk]; linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hk2 : (k : ℝ) < 4 := by
    have : (k : ℝ) * (2 * π) < 4 * (2 * π) := by rw [hk]; linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have a1 : (1 : ℤ) < k := by exact_mod_cast hk1
  have a2 : k < (4 : ℤ) := by exact_mod_cast hk2
  have hk3 : k = 2 ∨ k = 3 := by omega
  rcases hk3 with rfl | rfl
  · left; push_cast at hk; linarith
  · right; push_cast at hk; linarith

theorem cos_eight_sevenths : cos (2 * (4 * π / 7)) < cos (4 * π / 7) := by
  have hpi := pi_pos
  rw [show 2 * (4 * π / 7) = 2 * π - 6 * π / 7 by ring, cos_two_pi_sub]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

theorem ringV_inj {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) {v w : ℝ × ℝ}
    (h : ringV a v = ringV a w) : v = w := by
  have hs := (sR_pos ha0 ha1).ne'
  have e0 := congrArg (fun z : Eu 3 => z 0) h
  have e1 := congrArg (fun z : Eu 3 => z 1) h
  simp only [ringV_apply0, ringV_apply1] at e0 e1
  ext
  · exact mul_left_cancel₀ hs e0
  · exact mul_left_cancel₀ hs e1

/-- **The graph `GCp`f{`** (manuscript, Appendix A, first graph excluded by hand, via Lemmas
`lem:apex` and `lem:circle`): a configuration with a universal vertex whose other seven vertices
form a tight seven-cycle, with all pairs at least `-a`, `1/3 < a < 1/2`, has `a = a₇`: the ring
closes after seven steps of `θ = arccos(-a/(1-a))` only for `θ = 6π/7`. -/
theorem heptagon_of_graphA {a : ℝ} (h13 : 1 / 3 < a) (h12 : a < 1 / 2) {x : ℕ → Eu 3}
    (hG : GraphConfig progA a x) : a = aP 7 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨chart, sg, t, y, -, -, h11, hN⟩ := exists_normConfig progA_valid ha0 h12 hG
  obtain ⟨rfl, rfl⟩ := h11 rfl
  have hv10 : ((1 : ℝ), (0 : ℝ)).1 ^ 2 + ((1 : ℝ), (0 : ℝ)).2 ^ 2 = 1 := by norm_num
  obtain ⟨hp0, hp1⟩ := hN.p0 0 3 [6, 2, 5, 1, 4] rfl
  have hval := progA_valid
  obtain ⟨-, hnd, hadj, hc0, -, -, -, -, -⟩ := hval
  have hR := chain_real hN ha0 h12 (Or.inl rfl) [6, 2, 5, 1, 4] 0 3 (1, 0) hc0
    (fun z hz => hadj z (by simpa [progA] using hz)) (by decide) hv10 hp0 hp1
  simp only [PathReal] at hR
  obtain ⟨hy0, hy3, hy6, hy2, hy5, hy1, hy4, -⟩ := hR
  set θ := arccos (cR a) with hθ
  have it : ∀ n : ℕ, (rotR a 1)^[n] (1, 0) = (cos (n * θ), sin (n * θ)) := rotR_iter ha0 h12
  -- the closing edge `(0, 4)`
  have hv6 : ((rotR a 1)^[6] (1, 0)).1 ^ 2 + ((rotR a 1)^[6] (1, 0)).2 ^ 2 = 1 := by
    rw [it]; exact cos_sq_add_sin_sq _
  have hy4' : y 4 = ringV a ((rotR a 1)^[6] (1, 0)) := by
    rw [hy4]; simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  have hz0 : ⟪y 0, zN⟫ = -a := by
    rw [← hN.apex]; exact hN.adj_tight (by decide : adj progA 0 7 = true)
  have ht : ⟪y 0, ringV a ((rotR a 1)^[6] (1, 0))⟫ = -a := by
    rw [← hy4']; exact hN.adj_tight (by decide : adj progA 0 4 = true)
  have h7 : (rotR a 1)^[7] (1, 0) = (1, 0) := by
    rcases ring_tight ha0 h12 (hN.unit 0 (by decide)) hz0 hv6 ht with h | h
    · rw [Function.iterate_succ_apply']; exact (ringV_inj ha0 h12 (h.symm.trans hy0)).symm ▸ rfl
    · exfalso
      apply hN.inj 0 (by decide) 1 (by decide) (by decide)
      rw [h, hy1]; congr 1
      rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply']
      have e := rotR_inv ha0 h12 (sg := 1) (Or.inl rfl) ((rotR a 1)^[5] (1, 0))
      rw [e]; simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [it] at h7
  have hcos : cos (7 * θ) = 1 := by
    have := congrArg Prod.fst h7; push_cast at this; exact this
  have hc0 : cR a < 0 := by unfold cR; apply div_neg_of_neg_of_pos <;> linarith
  have hcm : -1 < cR a := by
    have := cR_sq_lt ha0 h12; nlinarith
  have hθ1 : π / 2 < θ := pi_div_two_lt_arccos.mpr hc0
  have hθ2 : θ < π := arccos_lt_pi.mpr hcm
  have hpi := pi_pos
  have hcθ : cos θ = cR a := cos_arccos (by linarith) (by linarith)
  rcases angle_seven hθ1 hθ2 hcos with hθv | hθv
  · -- `θ = 4π/7`: the pair `(0, 6)` would be closer than the diameter
    exfalso
    have hlo := hN.lo 0 (by decide) 6 (by decide) (by decide)
    have hy6' : y 6 = ringV a (cos (2 * θ), sin (2 * θ)) := by
      rw [hy6, ← show ((2 : ℕ) : ℝ) = 2 by norm_num, ← it]
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    rw [hy0, hy6', inner_ringV ha0 h12] at hlo
    have hsc := sR_sq_cR ha0 h12
    have hs2 := sR_pos ha0 h12
    have hlt : cos (2 * θ) < cos θ := by rw [hθv]; exact cos_eight_sevenths
    have hm := mul_lt_mul_of_pos_left hlt (pow_pos hs2 2)
    rw [hcθ] at hm
    have hlo' : -a ≤ sR a ^ 2 * cos (2 * θ) + a ^ 2 := by simpa using hlo
    linarith
  · have hc : cR a = -cos (π / 7) := by
      rw [← hcθ, hθv, show 6 * π / 7 = π - π / 7 by ring, cos_pi_sub]
    unfold cR at hc
    unfold aP
    have h1c : (1 : ℝ) - a ≠ 0 := by linarith
    have hc7 : 0 < cos (π / 7) := cos_pi_div_pos (by norm_num)
    push_cast
    rw [eq_div_iff (by linarith)]
    field_simp at hc
    linarith

/-! ## Proposition `prop:cert` -/

/-- The seven graphs of Appendix A: `GCp`f{`, `GCrbds`, `GEhvAw` (eight vertices) and
`H?`vAqz`, `H?q`v`]`, `HCp`fa]`, `HCrb`qi` (nine vertices), as vertex numbers and edge lists. -/
def sevenGraphs : List (ℕ × List (ℕ × ℕ)) :=
  [(8, edgesA), (8, prog0.edges), (8, edgesK), (9, prog1.edges), (9, prog2.edges),
    (9, prog3.edges), (9, prog4.edges)]

/-- **Named proposition (Appendix A: the reduction to graphs).** It is not a result of other
authors but the manuscript's own reduction (§"Reduction to graphs") together with a computer
enumeration. For a positively stressed set `S` of eight or nine points on `S²` at
`a ∈ [a₇, a₉]`, the tight graph has `2q - 2` edges
(Katz's count of tight pairs, the only result of other authors used here), minimum degree three,
at most two common neighbours per pair, and a connected planar incidence double cover (the
facets of `conv S`), which are the manuscript's reductions (2)–(4); the program
`enumerate_graphs.py` (nauty, cross-checked by `enum_indep.py`) lists the graphs with these
properties up to isomorphism. The proposition states its conclusion: the points of `S` can be
labelled so that all edges of one of the seven graphs are tight. It is proved from Katz's tiling
lemma as `tightGraphCover_of_katzTiling` (module `RipsTightCover`), where a kernel-checked search
replaces the computer enumeration; the theorems stated here take it as an explicit hypothesis,
never an axiom. -/
def TightGraphCover : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), aP 7 ≤ a → a ≤ aP 9 → IsStressedSet S a →
    (S.card = 8 ∨ S.card = 9) → ∃ G ∈ sevenGraphs, G.1 = S.card ∧ ∃ x : ℕ → Eu 3,
      (∀ n < G.1, x n ∈ S) ∧ (∀ n < G.1, ∀ m < G.1, n ≠ m → x n ≠ x m) ∧
        ∀ e ∈ G.2, ⟪x e.1, x e.2⟫ = -a

theorem aP_three_lt_aP {p : ℕ} (hp : 3 < p) : 1 / 3 < aP p := by
  rw [← aP_three]; exact aP_lt_aP (by norm_num) hp

/-- **Proposition `prop:cert`**, given `HasPolarTiling` (for (MW4) and the case of the regular
heptagonal pyramid) and the graph enumeration `TightGraphCover`: a positively stressed set of
eight or nine points on `S²` at `a ∈ [a₇, a₉]` (diameter in `[r₇, r₉]`) has `a = a₇`, eight
points, and is the regular heptagonal pyramid. The five interval exclusions are kernel-checked
certificates. -/
theorem prop_cert (hT : HasPolarTiling) (hG : TightGraphCover) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i := by
  have h13 : 1 / 3 < a := (aP_three_lt_aP (by norm_num)).trans_le h7
  have h12 : a < 1 / 2 := h9.trans_lt (aP_lt_half (by norm_num))
  have hlo : 4734 / 10000 ≤ a := aP_seven_ge.trans h7
  have hhi : a ≤ 4845 / 10000 := h9.trans aP_nine_le
  obtain ⟨-, hMW, -⟩ := hT S a h13.le h12 hS
  obtain ⟨G, hGm, hGq, x, hxS, hxi, hxe⟩ := hG S a h7 h9 hS hq
  have hcfg : ∀ g : Prog, g.q = G.1 → g.edges = G.2 → GraphConfig g a x := by
    intro g hq' he'
    refine ⟨fun n hn => hS.2.1 _ (hxS n (hq' ▸ hn)), fun n hn m hm h => hxi n (hq' ▸ hn) m
      (hq' ▸ hm) h, fun n hn m hm h => hS.2.2.1 _ (hxS n (hq' ▸ hn)) _ (hxS m (hq' ▸ hm))
      (hxi n (hq' ▸ hn) m (hq' ▸ hm) h), fun n hn m hm h => ?_, fun e he => hxe e (he' ▸ he)⟩
    have := hMW _ (hxS n (hq' ▸ hn)) _ (hxS m (hq' ▸ hm)) (hxi n (hq' ▸ hn) m (hq' ▸ hm) h)
    unfold betaR; convert this using 2; ring
  simp only [sevenGraphs, List.mem_cons, List.not_mem_nil, or_false] at hGm
  rcases hGm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ha := heptagon_of_graphA h13 h12 (hcfg progA rfl rfl)
    have hc : S.card = 7 + 1 := by rw [← hGq]
    obtain ⟨-, e, L, hL⟩ := cardinal_eq_of_tiling hT ⟨3, rfl⟩ (le_refl 7) h13.le ha.le hS hc
    exact ⟨ha, hc, e, L, hL⟩
  · exact (no_config_prog0 hlo hhi (hcfg prog0 rfl rfl)).elim
  · exact (k4_impossible h13 (fun n hn => hS.2.1 _ (hxS n hn)) hxe).elim
  · exact (no_config_prog1 hlo hhi (hcfg prog1 rfl rfl)).elim
  · exact (no_config_prog2 hlo hhi (hcfg prog2 rfl rfl)).elim
  · exact (no_config_prog3 hlo hhi (hcfg prog3 rfl rfl)).elim
  · exact (no_config_prog4 hlo hhi (hcfg prog4 rfl rfl)).elim

/-! ## Theorem `thm:s2spectrum` on `(r₅, r₉]` -/

/-- The classification of positively stressed sets on `S²` with `a ∈ (a₅, a₉]` (diameter in
`(r₅, r₉]`). -/
theorem s2_classify (hT : HasPolarTiling) (hP : SevenPattern) (hG : TightGraphCover)
    {S : Finset (Eu 3)} {a : ℝ} (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) := by
  have h13 : 1 / 3 < a := (aP_three_lt_aP (by norm_num)).trans h5
  have h12 : a < 1 / 2 := h9.trans_lt (aP_lt_half (by norm_num))
  have hPart := hasPolarPartition_of_tiling hT
  have hb9 := card_le_of_stressedSet hPart (p := 9) (by norm_num) h13.le h9 hS
  rcases Nat.lt_or_ge S.card 7 with hc | hc
  · obtain ⟨-, ha5, -⟩ := stressedSet_six_s2 hS h13 h12 (by omega)
    exact absurd ha5 h5.ne'
  rcases Nat.lt_or_ge S.card 8 with hc7 | hc8
  · obtain ⟨ha, e, L, hL⟩ := (prop_seven hP h13 h12 hS).2 (by omega)
    exact Or.inr (Or.inl ⟨ha, e, L, hL⟩)
  rcases Nat.lt_or_ge S.card 10 with hc9 | hc10
  · left
    have h7 : aP 7 ≤ a := by
      by_contra hlt; push Not at hlt
      have := (card_le_of_stressedSet hPart (p := 7) (by norm_num) h13.le hlt.le hS).2 hlt
      omega
    obtain ⟨ha, -, e, L, hL⟩ := prop_cert hT hG h7 h9 hS (by omega)
    exact ⟨ha, e, L, hL⟩
  · right; right
    have hc : S.card = 9 + 1 := by omega
    exact cardinal_eq_pyramid hT ⟨4, rfl⟩ (by norm_num) h13.le h9 hS hc

theorem neg_cos_mono {D D' : ℝ} (h0 : 0 ≤ D) (h : D ≤ D') (hπ : D' ≤ π) :
    -cos D ≤ -cos D' := by
  have := cos_le_cos_of_nonneg_of_le_pi h0 hπ h; linarith

/-- **Theorem `thm:s2spectrum` on `(r₅, r₉]`**, given the named propositions `HasPolarTiling`,
`SevenPattern` and `TightGraphCover`: `r₇` and `r₉` are stationary diameters of `S²`, they are
the only ones in `(r₅, r₉]`, the stressed supports at `r₇` are regular heptagonal pyramids, and
those at `r₉` are triangular stacks `Σ` or regular nonagonal pyramids. -/
theorem s2_spectrum_r5_r9 (hT : HasPolarTiling) (hP : SevenPattern) (hG : TightGraphCover) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) := by
  have h57 : aP 5 < aP 7 := aP_lt_aP (by norm_num) (by norm_num)
  have h79 : aP 7 < aP 9 := aP_lt_aP (by norm_num) (by norm_num)
  refine ⟨⟨stationary_rP (by decide) (by norm_num), stationary_rP (by decide) (by norm_num)⟩,
    fun D h1 h2 hst => ?_, fun {ι} _ x hx hb w hw hw0 => ?_, fun {ι} _ x hx hb w hw hw0 => ?_⟩
  · obtain ⟨hD0, hDπ, ι, _, x, hx, hb, w, hw, hw0⟩ := hst
    have hr9 := rP_lt_pi (p := 9) (by norm_num)
    have ha5 : aP 5 < -cos D := by
      have := cos_lt_cos_of_nonneg_of_le_pi (rP_pos (by norm_num : 2 < 5)).le hDπ.le h1
      rw [cos_rP (by norm_num)] at this; linarith
    have ha9 : -cos D ≤ aP 9 := by
      have := neg_cos_mono hD0.le h2 hr9.le; rw [cos_rP (by norm_num)] at this; linarith
    have hS := isStressedSet_stressedSupport x hx (by linarith [aP_pos (p := 5) (by norm_num)])
      hb hw hw0
    have hinj : ∀ p, 2 < p → -cos D = aP p → D = rP p := fun p hp e =>
      injOn_cos ⟨hD0.le, hDπ.le⟩ ⟨(rP_pos hp).le, (rP_lt_pi hp).le⟩ (by rw [cos_rP hp]; linarith)
    rcases s2_classify hT hP hG ha5 ha9 hS with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (hinj 7 (by norm_num) e)
    · exact Or.inr (hinj 9 (by norm_num) e)
    · exact Or.inr (hinj 9 (by norm_num) e)
  · have hS := isStressedSet_stressedSupport x hx (by linarith [aP_pos (p := 7) (by norm_num)])
      hb hw hw0
    rcases s2_classify hT hP hG h57 h79.le hS with ⟨-, h⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact h
    · exact absurd e h79.ne
    · exact absurd e h79.ne
  · have hS := isStressedSet_stressedSupport x hx (by linarith [aP_pos (p := 9) (by norm_num)])
      hb hw hw0
    rcases s2_classify hT hP hG (h57.trans h79) le_rfl hS with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd e h79.ne'
    · exact Or.inl h
    · exact Or.inr h

end SphericalRips
