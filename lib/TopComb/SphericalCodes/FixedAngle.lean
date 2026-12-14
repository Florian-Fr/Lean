module

public import TopComb.SphericalCodes.Rate
public import TopComb.SphericalCodes.KabatianskyLevenshtein
public import TopComb.SphericalCodes.Covering
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TopComb.Index.Basic
public import TopComb.Rips.Angular
public import TopComb.Rips.Basic

@[expose] public section

/-!
# Codes at a fixed angle

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/FixedAngle.lean`
(general part).
-/

noncomputable section
namespace TopComb.Rips

open Filter Topology Real Finset
open scoped Classical
def Rate (r : ℝ) (hr : r < π) (h : 0 ≤ r) (c : ℝ) :=
  ∀ b > c,∀ᶠ d : ℕ in atTop,index (action (whole d) hr h) ≤ ↑(exp (b*d))
def Code (δ : ℝ) {d : ℕ} (T : Finset (S d)) := ∀ x ∈ T,∀ y ∈ T,x ≠ y → δ ≤ θ x y
/-- Kabatiansky–Levenshtein (reference [44] of [2609.10402]) at a fixed angle for spherical
codes. -/
def CodeStatement := ∀ δ : ℝ,0 < δ → δ < π/2 → ∀ b > klRate (sin δ),∀ᶠ d : ℕ in atTop,
  ∀ T : Finset (S d),Code δ T → (T.card:ℝ) ≤ exp (b*d)

@[deprecated (since := "2026-12-13")] alias CodeInput := CodeStatement

/-- The Kabatiansky–Levenshtein bound, from the linear programming bound
`Zonal.sphere_lp` (see `kabatiansky_levenshtein`). -/
theorem eventually_card_le_of_code : CodeStatement :=
  fun _ h0 h1 _ hb => kabatiansky_levenshtein h0 h1 hb

@[deprecated (since := "2026-12-13")] alias codeInput := eventually_card_le_of_code

theorem code_transfer {s b : ℝ} (hs : 0 < s) (hs' : s < π/2) (hb : klRate (sin s) < b) :
    ∀ᶠ d : ℕ in atTop,∀ t ≥ s,(packing d t:ℝ) ≤ exp (b*d) := by
  filter_upwards [eventually_card_le_of_code s hs hs' b hb] with d h t ht
  obtain ⟨C,hC,he⟩ := packing_attained d (hs.trans_le ht)
  have hc : Code s (C.image rep) := by
    rintro _ hx _ hy hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact ht.trans ((hC x hx' y hy' (ne_of_apply_ne _ hn)).trans (min_le_left _ _))
  have hinj : Function.Injective (@rep d) := Function.LeftInverse.injective (fun x => rep_proj x)
  simpa only [card_image_of_injective _ hinj,he] using h _ hc

theorem moving_code {t b : ℝ} (ht : 0 < t) (ht' : t < π/2) (hb : klRate (sin t) < b)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 t)) : ∀ᶠ d : ℕ in atTop,(packing d (u d):ℝ) ≤ exp (b*d) := by
  obtain ⟨s,hs,hst,hb'⟩ := smaller ht ht' hb
  filter_upwards [code_transfer hs (hst.trans ht') hb',hu.eventually (lt_mem_nhds hst)] with d hd he
  exact hd _ he.le

theorem log_cover {ε : ℝ} (he : 0 < ε) (d : ℕ) (hd : 1 ≤ d) :
    0 ≤ log (2*(covering d ε:ℝ)) ∧ log (2*(covering d ε:ℝ)) ≤ (log 2 + 2*log (1+8/ε))*d := by
  have hp : (1:ℝ) ≤ covering d ε := Nat.one_le_cast.mpr (covering_pos he)
  have hB : 1 ≤ 1+8/ε := le_add_of_nonneg_right (by positivity)
  have hh := log_le_log (show (0:ℝ)<covering d ε by linarith) (covering_volumetric (d := d) he)
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [log_pow] at hh
  rw [log_mul (by norm_num) (by positivity)]
  push_cast at hh
  nlinarith [log_nonneg hB,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem log_subexp {ε b : ℝ} (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop,4*log (2*(covering d ε:ℝ))^2 ≤ exp (b*d) := by
  let c := log 2 + 2*log (1+8/ε)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 2 hb).const_mul_left (4*c^2)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with d hs hd
  have hl := log_cover he d hd
  calc
    _ ≤ 4*(c*d)^2 := by gcongr; exacts [hl.1,hl.2]
    _ = ‖4*c^2*(d:ℝ)^2‖ := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];ring
    _ ≤ _ := by simpa using hs

end TopComb.Rips
