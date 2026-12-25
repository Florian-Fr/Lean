module

public import TopComb.ConfigurationBundle.PairMap
public import Mathlib.Topology.Homotopy.Basic

/-!
# Straight-line homotopies of families of unordered configurations

Let `f₀, f₁ : Y → F(ℝ^d, n)/𝔖_n` be maps that are given by maps `F₀, F₁ : Z → F(ℝ^d, n)` on an open
quotient `Z → Y`. If the points `(1 - t) F₀(z)_i + t F₁(z)_i` are different for all `t` and `z`, and
if the configurations at two points of `Z` over the same point of `Y` differ by the same permutation
for `F₀` and for `F₁`, then `f₀` and `f₁` are homotopic (`homotopic_of_line`).

The second part of the file has the estimates for the homeomorphism `σ` of `ℝ^d` with the open unit
ball: the maps `x ↦ a x + b σ(x)` with `a, b ≥ 0`, `a + b > 0` are injective
(`add_smul_ballMap_injective`).

The homotopies are used for the comparison of the maps in Definition 2.1 and in the proof of Theorem
4.1 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration

namespace TopComb.ConfigurationRestriction

section Line

variable {d n : ℕ} {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] {q : C(Z, Y)}
  {f₀ f₁ : C(Y, UnorderedEuclidean d n)}

/-- **Straight-line homotopies** of families of unordered configurations. -/
theorem homotopic_of_line (hq : IsOpenQuotientMap q) (F₀ F₁ : C(Z, Conf d n))
    (h₀ : ∀ z, f₀ (q z) = proj d n (F₀ z)) (h₁ : ∀ z, f₁ (q z) = proj d n (F₁ z))
    (hinj : ∀ (t : unitInterval) z, Function.Injective fun i ↦
      (1 - (t : ℝ)) • (F₀ z).1 i + (t : ℝ) • (F₁ z).1 i)
    (hperm : ∀ z z', q z = q z' → ∃ σ : Equiv.Perm (Fin n), ∀ i,
      (F₀ z).1 i = (F₀ z').1 (σ i) ∧ (F₁ z).1 i = (F₁ z').1 (σ i)) : f₀.Homotopic f₁ := by
  let G : C(unitInterval × Z, Conf d n) := ⟨fun z ↦ ⟨_, hinj z.1 z.2⟩, by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    have h0 : Continuous fun z : unitInterval × Z ↦ (F₀ z.2).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (F₀.continuous.comp continuous_snd))
    have h1 : Continuous fun z : unitInterval × Z ↦ (F₁ z.2).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (F₁.continuous.comp continuous_snd))
    have ht : Continuous fun z : unitInterval × Z ↦ (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul h0).add (ht.smul h1)⟩
  let Q : C(unitInterval × Z, unitInterval × Y) := (ContinuousMap.id unitInterval).prodMap q
  have hQ : IsOpenQuotientMap Q := IsOpenQuotientMap.id.prodMap hq
  have hf : Function.FactorsThrough ((proj d n).comp G) Q := fun ⟨t, z⟩ ⟨t', z'⟩ h ↦ by
    obtain rfl : t = t' := congrArg Prod.fst h
    obtain ⟨σ, hσ⟩ := hperm z z' (congrArg Prod.snd h)
    refine proj_eq_iff.2 ⟨σ, fun i ↦ ?_⟩
    change (1 - (t : ℝ)) • (F₀ z).1 i + (t : ℝ) • (F₁ z).1 i =
      (1 - (t : ℝ)) • (F₀ z').1 (σ i) + (t : ℝ) • (F₁ z').1 (σ i)
    rw [(hσ i).1, (hσ i).2]
  let H := hQ.isQuotientMap.lift _ hf
  have hH (t : unitInterval) (z : Z) : H (t, q z) = proj d n (G (t, z)) :=
    DFunLike.congr_fun (hQ.isQuotientMap.lift_comp _ hf) (t, z)
  refine ⟨⟨H, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hq.surjective y
    refine (hH 0 z).trans (.trans (congrArg _ (Subtype.ext (funext fun i ↦ ?_))) (h₀ z).symm)
    change (1 - (0 : ℝ)) • (F₀ z).1 i + (0 : ℝ) • (F₁ z).1 i = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · obtain ⟨z, rfl⟩ := hq.surjective y
    refine (hH 1 z).trans (.trans (congrArg _ (Subtype.ext (funext fun i ↦ ?_))) (h₁ z).symm)
    change (1 - (1 : ℝ)) • (F₀ z).1 i + (1 : ℝ) • (F₁ z).1 i = _
    rw [sub_self, one_smul, zero_smul, zero_add]

end Line

/-! ### The homeomorphism with the unit ball -/

section Ball

variable {d : ℕ}

theorem ballMap_eq (x : Vec d) : ballMap d x = (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
  rfl

/-- The function `r ↦ a r + b r (1 + r²)^{-1/2}` is strictly increasing for `r ≥ 0`. -/
theorem radius_strictMono {a b r r' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hr : 0 ≤ r)
    (h : r < r') : (a + b * (√(1 + r ^ 2))⁻¹) * r < (a + b * (√(1 + r' ^ 2))⁻¹) * r' := by
  have hr' : 0 < r' := hr.trans_lt h
  have h1 : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(1 + r' ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : (√(1 + r ^ 2))⁻¹ * r < (√(1 + r' ^ 2))⁻¹ * r' := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ h1 h2]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_self_lt_mul_self hr h]
  rw [add_mul, add_mul, mul_assoc, mul_assoc]
  rcases ha.lt_or_eq with ha | rfl
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left h3.le hb)
  · rw [zero_add] at hab
    exact add_lt_add_of_le_of_lt (by rw [zero_mul, zero_mul]) (mul_lt_mul_of_pos_left h3 hab)

/-- The maps `x ↦ a x + b σ(x)` are injective for `a, b ≥ 0`, `a + b > 0`. -/
theorem add_smul_ballMap_injective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    Function.Injective fun x : Vec d ↦ a • x + b • ballMap d x := by
  have h1 (x : Vec d) : a • x + b • ballMap d x = (a + b * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
    rw [ballMap_eq, add_smul, smul_smul]
  have h2 (x : Vec d) : 0 < a + b * (√(1 + ‖x‖ ^ 2))⁻¹ := by
    have h : 0 < (√(1 + ‖x‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    rcases ha.lt_or_eq with ha | rfl
    · positivity
    · rw [zero_add] at hab ⊢
      positivity
  intro x y h
  simp only [h1] at h
  have h3 := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (h2 x).le, Real.norm_of_nonneg (h2 y).le] at h3
  have h4 : ‖x‖ = ‖y‖ := by
    rcases lt_trichotomy ‖x‖ ‖y‖ with h5 | h5 | h5
    · exact absurd h3 (radius_strictMono ha hb hab (norm_nonneg x) h5).ne
    · exact h5
    · exact absurd h3 (radius_strictMono ha hb hab (norm_nonneg y) h5).ne'
  rw [h4] at h
  exact smul_right_injective _ (h2 y).ne' h

end Ball

end TopComb.ConfigurationRestriction
