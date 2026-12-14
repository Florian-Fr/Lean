module

public import TopComb.PLTop.PolyBasic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

/-!
# Algebra of PL maps (C2♭)

Vector-valued versions of the PL operations of `PolyBasic`: sums, finite sums, a PL scalar times a
constant vector, composition with a continuous linear map, the clamp `clampSym a x` for PL `a`, `x`.
-/

noncomputable section

open Set

namespace TopComb

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E}

theorem _root_.TauCeti.IsPiecewiseAffineOn.clm_comp {f : E → F}
    (hf : TauCeti.IsPiecewiseAffineOn f S) (A : F →L[ℝ] G) :
    TauCeti.IsPiecewiseAffineOn (fun x => A (f x)) S :=
  (TauCeti.isPiecewiseAffineOn_continuousAffineMap A.toContinuousAffineMap univ).comp hf
    (mapsTo_univ _ _)

theorem _root_.TauCeti.IsPiecewiseAffineOn.vadd {f g : E → F}
    (hf : TauCeti.IsPiecewiseAffineOn f S) (hg : TauCeti.IsPiecewiseAffineOn g S) :
    TauCeti.IsPiecewiseAffineOn (fun x => f x + g x) S := by
  have h := hf.prodMk hg
  have hadd : TauCeti.IsPiecewiseAffineOn (fun p : F × F => p.1 + p.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap)
      univ
  exact hadd.comp h (mapsTo_univ _ _)

theorem _root_.TauCeti.isPiecewiseAffineOn_vconst (c : F) (S : Set E) :
    TauCeti.IsPiecewiseAffineOn (fun _ : E => c) S :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) S

theorem _root_.TauCeti.IsPiecewiseAffineOn.finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → E → F} (hf : ∀ i ∈ s, TauCeti.IsPiecewiseAffineOn (f i) S) :
    TauCeti.IsPiecewiseAffineOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TauCeti.isPiecewiseAffineOn_vconst (0 : F) S
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).vadd
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem _root_.TauCeti.IsPiecewiseAffineOn.smul_const {φ : E → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ S) (v : F) :
    TauCeti.IsPiecewiseAffineOn (fun x => φ x • v) S :=
  hφ.clm_comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v)

/-- The symmetric clamp `max (-a) (min x a)` of `x` to `[-a, a]`. -/
def clampS (a x : ℝ) : ℝ := max (-a) (min x a)

theorem _root_.TauCeti.IsPiecewiseAffineOn.clampS {a x : E → ℝ}
    (ha : TauCeti.IsPiecewiseAffineOn a S) (hx : TauCeti.IsPiecewiseAffineOn x S) :
    TauCeti.IsPiecewiseAffineOn (fun y => clampS (a y) (x y)) S :=
  ha.neg.max (hx.min ha)

theorem clampS_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clampS a x = x := by
  rw [abs_le] at h
  simp [clampS, min_eq_left h.2, max_eq_right h.1]

theorem clampS_zero_left (x : ℝ) : clampS 0 x = 0 := by
  rcases le_total x 0 with h | h
  · simp [clampS, h]
  · simp [clampS, min_eq_right h]

theorem clampS_zero_right {a : ℝ} (ha : 0 ≤ a) : clampS a 0 = 0 := by
  simp [clampS, ha]

/-- The clamp is `μ x` for some `μ ∈ [0, 1]`. -/
theorem exists_clampS_eq_mul {a x : ℝ} (ha : 0 ≤ a) :
    ∃ μ ∈ Icc (0 : ℝ) 1, clampS a x = μ * x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [clampS_zero_right ha]⟩
  refine ⟨clampS a x / x, ⟨?_, ?_⟩, by field_simp⟩
  · rcases lt_or_gt_of_ne hx with h | h
    · refine div_nonneg_of_nonpos ?_ h.le
      exact max_le (by linarith) ((min_le_left _ _).trans h.le)
    · refine div_nonneg ?_ h.le
      exact le_max_of_le_right (le_min h.le ha)
  · rcases lt_or_gt_of_ne hx with h | h
    · rw [div_le_one_of_neg h]
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · rw [div_le_one h]
      exact max_le (by linarith) (min_le_left _ _)

theorem abs_clampS_le {a x : ℝ} (ha : 0 ≤ a) : |clampS a x| ≤ |x| := by
  obtain ⟨μ, hμ, h⟩ := exists_clampS_eq_mul (x := x) ha
  rw [h, abs_mul, abs_of_nonneg hμ.1]
  exact mul_le_of_le_one_left (abs_nonneg x) hμ.2

theorem clampS_add_of_or {a x x' : ℝ} (ha : 0 ≤ a) (h : x = 0 ∨ x' = 0) :
    clampS a (x + x') = clampS a x + clampS a x' := by
  rcases h with rfl | rfl <;> simp [clampS_zero_right ha]

end TopComb
