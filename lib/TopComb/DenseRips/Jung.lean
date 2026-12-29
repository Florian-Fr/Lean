module

public import TopComb.Riemannian.Jung.Circumradius
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Finite Jung constant

The normalized finite Jung constant of Wang and Zhou, arXiv:2406.08664,
Definition 8, and the dimension bound by averaging and Helly's theorem.
-/

@[expose] public section

open Set Metric Module

namespace TopComb.DenseRips

/-- Supremum of finite circumradius-to-diameter ratios, normalized to zero
on the one-point space (Definition 8 of arXiv:2406.08664). -/
noncomputable def jung (E : Type*) [MetricSpace E] : ℝ :=
  sSup (insert 0 {t | ∃ S : Set E, S.Finite ∧ 0 < diam S ∧ circumradius S / diam S = t})

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jung_nonneg (E : Type*) [MetricSpace E] : 0 ≤ jung E :=
  Real.sSup_nonneg (by
    rintro _ (rfl | ⟨S, _, h, rfl⟩)
    · exact le_rfl
    · exact div_nonneg (circumradius_nonneg S) h.le)

theorem average_bound {S : Set E} (hS : S.Finite) (s : Finset E) (hs : (s : Set E) ⊆ S)
    (x : E) (hx : x ∈ s) :
    dist ((s.card : ℝ)⁻¹ • ∑ y ∈ s, y) x ≤
      ((s.card : ℝ) - 1) / s.card * diam S := by
  classical
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have he : ((s.card : ℝ)⁻¹ • ∑ y ∈ s, y) - x =
      (s.card : ℝ)⁻¹ • ∑ y ∈ s, (y - x) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hp.ne']
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (s.card : ℝ)⁻¹)]
  have he' : ∑ y ∈ s, (y - x) = ∑ y ∈ s.erase x, (y - x) := by
    rw [← Finset.sum_erase_add _ _ hx, sub_self, add_zero]
  rw [he']
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _y ∈ s.erase x, diam S := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      exact Finset.sum_le_sum fun y hy => by
        rw [← dist_eq_norm]
        exact dist_le_diam_of_mem hS.isBounded (hs (Finset.mem_of_mem_erase hy)) (hs hx)
    _ = _ := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, Finset.card_erase_of_mem hx,
        Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one, div_eq_inv_mul, mul_assoc]

variable [FiniteDimensional ℝ E]

/-- Bohnenblust's dimension estimate, Lemma 17 of arXiv:2406.08664,
for the circumradius of a finite set. -/
theorem dimension_radius {S : Set E} (hS : S.Finite) :
    circumradius S ≤ (finrank ℝ E : ℝ) / (finrank ℝ E + 1) * diam S := by
  classical
  let n : ℝ := finrank ℝ E
  let R := n / (n + 1) * diam S
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hI : (⋂ x ∈ hS.toFinset, closedBall x R).Nonempty := by
    refine Convex.helly_theorem' (fun x _ => convex_closedBall x R) ?_
    intro s hs hl
    refine ⟨(s.card : ℝ)⁻¹ • ∑ y ∈ s, y, mem_iInter₂.mpr fun x hx => mem_closedBall.mpr ?_⟩
    have hs' : (s : Set E) ⊆ S := fun _ hy => hS.mem_toFinset.mp (hs hy)
    refine (average_bound hS s hs' x hx).trans (mul_le_mul_of_nonneg_right ?_ diam_nonneg)
    have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
    have : (s.card : ℝ) ≤ n + 1 := by unfold n; exact_mod_cast hl
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith
  obtain ⟨z, hz⟩ := hI
  refine (circumradius_le_radiusAt S z).trans (radiusAt_le
    (mul_nonneg (by positivity) diam_nonneg) ?_)
  intro x hx
  rw [dist_comm]
  exact mem_closedBall.mp (mem_iInter₂.mp hz x (hS.mem_toFinset.mpr hx))

/-- Uniform upper bound for the finite Jung constant, Lemma 17 of arXiv:2406.08664. -/
theorem jung_le_dimension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : jung E ≤ (finrank ℝ E : ℝ) / (finrank ℝ E + 1) := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨S, hS, hd, rfl⟩)
  · positivity
  · exact (div_le_iff₀ hd).mpr (dimension_radius hS)

theorem jung_lt_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : jung E < 1 :=
  (jung_le_dimension E).trans_lt ((div_lt_one (by positivity)).mpr (lt_add_one _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radius_le_jung {S : Set E} (hS : S.Finite) (hne : S.Nonempty) :
    circumradius S ≤ jung E * diam S := by
  by_cases hp : 0 < diam S
  · refine (div_le_iff₀ hp).mp (le_csSup ⟨1, ?_⟩ (.inr ⟨S, hS, hp, rfl⟩))
    rintro _ (rfl | ⟨T, ht, hT, rfl⟩)
    · exact zero_le_one
    · exact (div_le_one hT).mpr (circumradius_le_diam ht.isBounded
        (Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hT))
  · have hd := le_antisymm (le_of_not_gt hp) diam_nonneg
    simpa [hd] using circumradius_le_diam hS.isBounded hne

theorem half_le_jung (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : 1 / 2 ≤ jung E := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hf : ({x, y} : Set E).Finite := by simp
  have hn : ({x, y} : Set E).Nonempty := by simp
  have := FiniteDimensional.proper ℝ E
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hf.isBounded hn
  have h := radius_le_jung hf hn
  rw [← show radiusAt _ c = _ from hc, diam_pair] at h
  have hx := dist_le_radiusAt hf.isBounded (show x ∈ ({x, y} : Set E) by simp) c
  have hy := dist_le_radiusAt hf.isBounded (show y ∈ ({x, y} : Set E) by simp) c
  apply le_of_mul_le_mul_right _ (dist_pos.mpr hxy)
  linarith [dist_triangle_right x y c]

end TopComb.DenseRips
