module

public import TopComb.BorsukUlam
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Brouwer's fixed point theorem from the Borsuk–Ulam theorem

A. Yu. Volovikov, *Borsuk–Ulam implies Brouwer: a direct construction revisited*, Amer. Math.
Monthly 115 (2008), 553–556, assigns to a map `f` of the cube to itself the map
`g(x, t) = (1 + t)(t f(x) - x)` on the boundary of the cube of one dimension more. If
`g(x, t) = g(-x, -t)`, then `t = ±1` and `t x` is a fixed point of `f`; so the Borsuk–Ulam theorem
gives Brouwer's fixed point theorem. The construction and its proof are also in Proposition 5 of
arXiv:2103.04452 (E. Batziou, K. A. Hansen and K. Høgh, *Strong approximate consensus halving and
the Borsuk–Ulam theorem*).

The cube is the unit ball of the supremum norm, and the argument uses only that the norm of
`(x, t)` is the maximum of `‖x‖` and `|t|`. It is carried out here for the closed unit ball of an
arbitrary real normed space `E` and the unit sphere of `E × ℝ`:

* `TopComb.BorsukUlam.volovikovMap`: the map `(x, t) ↦ (1 + t)(t f(x) - x)`;
* `TopComb.BorsukUlam.abs_eq_one_and_fixed_of_volovikovMap_eq`: an antipodal coincidence of this
  map gives a fixed point of `f`;
* `TopComb.BorsukUlam.exists_fixedPoint_of_antipodal_coincidence`: the implication, for one space
  `E`, from the coincidence form of the Borsuk–Ulam theorem to Brouwer's theorem;
* `TopComb.BorsukUlam.exists_fixedPoint_closedBall`: Brouwer's theorem for the closed unit ball of
  a finite-dimensional normed space, and `TopComb.BorsukUlam.exists_fixedPoint_cube` for the cube.
-/

@[expose] public section

noncomputable section

open Metric TopComb.Examples

namespace TopComb.BorsukUlam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `(x, t) ↦ (1 + t)(t f(x) - x)` that A. Yu. Volovikov, *Borsuk–Ulam implies Brouwer: a
direct construction revisited* (2008), assigns to a map `f` of the unit ball to itself. -/
def volovikovMap (f : E → E) (p : E × ℝ) : E := (1 + p.2) • (p.2 • f p.1 - p.1)

theorem volovikovMap_sub_neg (f : E → E) (x : E) (t : ℝ) :
    volovikovMap f (x, t) - volovikovMap f (-x, -t) =
      (t * (1 + t)) • f x + (t * (1 - t)) • f (-x) - (2 : ℝ) • x := by
  simp only [volovikovMap]
  module

/-- **Volovikov's construction** (A. Yu. Volovikov, *Borsuk–Ulam implies Brouwer: a direct
construction revisited*, 2008): let `f` map the closed unit ball to itself and let `(x, t)` be a
point of the unit sphere of `E × ℝ`. If `(x, t) ↦ (1 + t)(t f(x) - x)` takes the same value at
`(x, t)` and `(-x, -t)`, then `|t| = 1` and `t x` is a fixed point of `f`. -/
theorem abs_eq_one_and_fixed_of_volovikovMap_eq {f : E → E} (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1)
    {x : E} {t : ℝ} (hxt : ‖(x, t)‖ = 1)
    (h : volovikovMap f (x, t) = volovikovMap f (-x, -t)) : |t| = 1 ∧ f (t • x) = t • x := by
  rw [Prod.norm_def, Real.norm_eq_abs] at hxt
  have hx : ‖x‖ ≤ 1 := (le_max_left _ _).trans hxt.le
  have ht : |t| ≤ 1 := (le_max_right _ _).trans hxt.le
  have key : (2 : ℝ) • x = (t * (1 + t)) • f x + (t * (1 - t)) • f (-x) := by
    have := volovikovMap_sub_neg f x t
    rw [h, sub_self] at this
    exact (sub_eq_zero.mp this.symm).symm
  have ht' := abs_le.mp ht
  have hle : 2 * ‖x‖ ≤ 2 * |t| := by
    calc 2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by rw [norm_smul]; norm_num
      _ ≤ ‖(t * (1 + t)) • f x‖ + ‖(t * (1 - t)) • f (-x)‖ := by rw [key]; exact norm_add_le _ _
      _ = |t| * (1 + t) * ‖f x‖ + |t| * (1 - t) * ‖f (-x)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      _ ≤ |t| * (1 + t) * 1 + |t| * (1 - t) * 1 := by
        have h1 : 0 ≤ |t| * (1 + t) := mul_nonneg (abs_nonneg _) (by linarith)
        have h2 : 0 ≤ |t| * (1 - t) := mul_nonneg (abs_nonneg _) (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_left (hf x hx) h1)
          (mul_le_mul_of_nonneg_left (hf (-x) (by rwa [norm_neg])) h2)
      _ = 2 * |t| := by ring
  have ht1 : |t| = 1 := by
    refine le_antisymm ht ?_
    rw [← hxt]
    exact max_le (by linarith) le_rfl
  refine ⟨ht1, ?_⟩
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  rcases eq_or_eq_neg_of_abs_eq ht1 with rfl | rfl
  · refine smul_right_injective E two ?_
    simp only [one_smul]
    rw [key]
    norm_num
  · refine smul_right_injective E two ?_
    simp only [neg_smul, one_smul, smul_neg]
    rw [key]
    norm_num

/-- **The Borsuk–Ulam theorem implies Brouwer's fixed point theorem**, by the construction of
A. Yu. Volovikov, *Borsuk–Ulam implies Brouwer: a direct construction revisited* (2008). If every
continuous map from the unit sphere of `E × ℝ` to `E` identifies two antipodal points, then every
continuous map of the closed unit ball of `E` to itself has a fixed point. -/
theorem exists_fixedPoint_of_antipodal_coincidence
    (hBU : ∀ g : sphere (0 : E × ℝ) 1 → E, Continuous g → ∃ p, g p = g (-p))
    {f : closedBall (0 : E) 1 → closedBall (0 : E) 1} (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let F : E → E := fun x => if hx : x ∈ closedBall (0 : E) 1 then (f ⟨x, hx⟩ : E) else 0
  have hF : ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1 := fun x _ => by
    simp only [F]
    split_ifs with h
    · exact mem_closedBall_zero_iff.mp (f ⟨x, h⟩).2
    · simp
  have hmem : ∀ p : sphere (0 : E × ℝ) 1, (p : E × ℝ).1 ∈ closedBall (0 : E) 1 := fun p =>
    mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (mem_sphere_zero_iff_norm.mp p.2).le)
  have hFp : ∀ p : sphere (0 : E × ℝ) 1, F (p : E × ℝ).1 = f ⟨(p : E × ℝ).1, hmem p⟩ := fun p =>
    dite_eq_left (hmem p)
  obtain ⟨p, hp⟩ := hBU (fun p => volovikovMap F p) (by
    simp only [volovikovMap, hFp]
    fun_prop)
  obtain ⟨ht, hfix⟩ := abs_eq_one_and_fixed_of_volovikovMap_eq hF
    (x := (p : E × ℝ).1) (t := (p : E × ℝ).2) (mem_sphere_zero_iff_norm.mp p.2) hp
  have hx : (p : E × ℝ).2 • (p : E × ℝ).1 ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, ht, one_mul]
    exact mem_closedBall_zero_iff.mp (hmem p)
  exact ⟨⟨_, hx⟩, Subtype.ext ((dite_eq_left hx).symm.trans hfix)⟩

/-- **Borsuk–Ulam** for the unit sphere of `E × ℝ`, where `E` is a finite-dimensional normed space:
every continuous map to `E` identifies two antipodal points. -/
theorem exists_antipodal_eq_prod [FiniteDimensional ℝ E] {g : sphere (0 : E × ℝ) 1 → E}
    (hg : Continuous g) : ∃ p, g p = g (-p) := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)) ≃L[ℝ] E × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hL : ∀ x : Sphere (Module.finrank ℝ E), ‖L x‖ ≠ 0 := fun x => by
    rw [norm_ne_zero_iff, Ne, L.map_eq_zero_iff]
    exact ne_zero_of_mem_unit_sphere x
  let φ : Sphere (Module.finrank ℝ E) → sphere (0 : E × ℝ) 1 := fun x =>
    ⟨‖L x‖⁻¹ • L x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hL x)]⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    ((Continuous.inv₀ (by fun_prop) hL).smul (by fun_prop)) _
  obtain ⟨x, hx⟩ := exists_antipodal_eq_finrank le_rfl (hg.comp hφ)
  have hneg : φ (-x) = -φ x := Subtype.ext (by simp [φ])
  exact ⟨φ x, by rw [← hneg]; exact hx⟩

/-- **Brouwer's fixed point theorem** for the closed unit ball of a finite-dimensional normed
space, deduced from the Borsuk–Ulam theorem by Volovikov's construction. -/
theorem exists_fixedPoint_closedBall [FiniteDimensional ℝ E]
    {f : closedBall (0 : E) 1 → closedBall (0 : E) 1} (hf : Continuous f) : ∃ x, f x = x :=
  exists_fixedPoint_of_antipodal_coincidence (fun _ => exists_antipodal_eq_prod) hf

/-- **Brouwer's fixed point theorem** for the cube `[-1, 1]ⁿ`, the form of A. Yu. Volovikov,
*Borsuk–Ulam implies Brouwer: a direct construction revisited* (2008). -/
theorem exists_fixedPoint_cube {n : ℕ}
    {f : Set.Icc (-1 : Fin n → ℝ) 1 → Set.Icc (-1 : Fin n → ℝ) 1} (hf : Continuous f) :
    ∃ x, f x = x := by
  have h : Set.Icc (-1 : Fin n → ℝ) 1 = closedBall 0 1 := by
    ext x
    simp [pi_norm_le_iff_of_nonneg, abs_le, Pi.le_def, forall_and]
  have key : ∀ s : Set (Fin n → ℝ), s = closedBall 0 1 → ∀ g : s → s, Continuous g →
      ∃ x, g x = x := by
    rintro _ rfl g hg
    exact exists_fixedPoint_closedBall hg
  exact key _ h f hf

end TopComb.BorsukUlam
