module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Chapter 5, Section 1: shortest curves of the norm `|v₁| + |v₂|`

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 5.1.2, p. 140.

The plane with the length structure of the norm `|v₁| + |v₂|` is the metric space
`WithLp 1 (ℝ × ℝ)`. A shortest path is a curve whose length is the distance of its endpoints.
-/

public section

open Set

namespace MetricGeometry

/-- The plane with the norm `|v₁| + |v₂|`. -/
local notation "ℝ¹²" => WithLp 1 (ℝ × ℝ)

private theorem edist_eq (p q : ℝ¹²) : edist p q = edist p.fst q.fst + edist p.snd q.snd :=
  WithLp.prod_edist_eq_of_L1 p q

/-- A monotone or antitone real function has the length `|f b - f a|` on `[a, b]`. -/
private theorem eVariationOn_le_edist {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ edist (f a) (f b) := by
  have key {g : ℝ → ℝ} (hg : MonotoneOn g (Icc a b)) :
      eVariationOn g (Icc a b) ≤ edist (g a) (g b) := by
    have h := hg.eVariationOn_eq (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    rw [inter_self] at h
    rw [h, edist_dist, dist_comm, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.2 (hg (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))]
  rcases hf with hf | hf
  · exact key hf
  · have h := key (g := fun t ↦ -f t) hf.neg
    have h1 : eVariationOn (fun t ↦ -f t) (Icc a b) = eVariationOn f (Icc a b) := by
      simp only [eVariationOn, edist_neg_neg]
    rwa [h1, edist_neg_neg] at h

/-- A real function whose values satisfy the triangle equality with the values at the ends of the
interval is monotone or antitone. -/
private theorem monotoneOn_or_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      |f s - f a| + |f t - f s| + |f b - f t| ≤ |f b - f a|) :
    MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  rcases le_total (f a) (f b) with hab | hab
  · refine .inl fun s hs t ht hst ↦ ?_
    have h1 := h s hs t ht hst
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1
    linarith [le_abs_self (f s - f a), neg_abs_le (f t - f s), le_abs_self (f b - f t),
      le_abs_self (f t - f s), neg_le_abs (f t - f s)]
  · refine .inr fun s hs t ht hst ↦ ?_
    have h1 := h s hs t ht hst
    rw [abs_of_nonpos (sub_nonpos.2 hab)] at h1
    linarith [neg_le_abs (f s - f a), le_abs_self (f t - f s), neg_le_abs (f b - f t)]

/-- **Exercise 5.1.2** (p. 140): a curve in the plane with the norm `|v₁| + |v₂|` is a shortest path
if and only if each of its two coordinates is monotone (nondecreasing or nonincreasing). -/
theorem exercise_5_1_2 {γ : ℝ → ℝ¹²} {a b : ℝ} (hab : a ≤ b) :
    eVariationOn γ (Icc a b) = edist (γ a) (γ b) ↔
      (MonotoneOn (fun t ↦ (γ t).fst) (Icc a b) ∨ AntitoneOn (fun t ↦ (γ t).fst) (Icc a b)) ∧
        (MonotoneOn (fun t ↦ (γ t).snd) (Icc a b) ∨
          AntitoneOn (fun t ↦ (γ t).snd) (Icc a b)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  constructor
  · intro h
    have hd (p q : ℝ¹²) : dist p q = |q.fst - p.fst| + |q.snd - p.snd| := by
      rw [WithLp.prod_dist_eq_of_L1, dist_comm p.fst, dist_comm p.snd, Real.dist_eq, Real.dist_eq]
    have key (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) :
        dist (γ a) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ b) ≤ dist (γ a) (γ b) := by
      have e1 := eVariationOn.Icc_add_Icc γ (s := univ) hst ht.2 (mem_univ t)
      have e2 := eVariationOn.Icc_add_Icc γ (s := univ) hs.1 (hst.trans ht.2) (mem_univ s)
      simp only [univ_inter] at e1 e2
      have e3 : edist (γ a) (γ s) + (edist (γ s) (γ t) + edist (γ t) (γ b)) ≤
          edist (γ a) (γ b) := by
        rw [← h, ← e2, ← e1]
        exact add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1))
          (add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 hst) (right_mem_Icc.2 hst))
            (eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2)))
      simp only [edist_dist] at e3
      rwa [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add dist_nonneg (by positivity), ← add_assoc,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at e3
    have htri (f : ℝ → ℝ) (s t : ℝ) :
        |f b - f a| ≤ |f s - f a| + |f t - f s| + |f b - f t| := by
      have := abs_add_three (f s - f a) (f t - f s) (f b - f t)
      rwa [show f s - f a + (f t - f s) + (f b - f t) = f b - f a by ring] at this
    constructor
    · refine monotoneOn_or_antitoneOn fun s hs t ht hst ↦ ?_
      have h1 := key s hs t ht hst
      simp only [hd] at h1
      linarith [htri (fun t ↦ (γ t).snd) s t]
    · refine monotoneOn_or_antitoneOn fun s hs t ht hst ↦ ?_
      have h1 := key s hs t ht hst
      simp only [hd] at h1
      linarith [htri (fun t ↦ (γ t).fst) s t]
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (eVariationOn.edist_le γ ha hb)
    rw [edist_eq]
    refine le_trans ?_ (add_le_add (eVariationOn_le_edist hab h1) (eVariationOn_le_edist hab h2))
    refine iSup_le fun p ↦ ?_
    simp only [edist_eq, Finset.sum_add_distrib]
    exact add_le_add (eVariationOn.sum_le (f := fun t ↦ (γ t).fst) p.2.2.1 p.2.2.2)
      (eVariationOn.sum_le (f := fun t ↦ (γ t).snd) p.2.2.1 p.2.2.2)

/-- **Exercise 5.1.2**, the broken lines (p. 140): for `x, y ≥ 0` with `x + y ≤ 1`, or more
generally for `0 ≤ x, y ≤ 1`, the broken line from `(0, 0)` through `(x, y)` to `(1, 1)` is a
shortest path. -/
theorem exercise_5_1_2_brokenLine {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    let γ : ℝ → ℝ¹² := fun t ↦ if t ≤ 1 then WithLp.toLp 1 (t * x, t * y)
      else WithLp.toLp 1 (x + (t - 1) * (1 - x), y + (t - 1) * (1 - y))
    Continuous γ ∧ γ 0 = WithLp.toLp 1 (0, 0) ∧ γ 1 = WithLp.toLp 1 (x, y) ∧
      γ 2 = WithLp.toLp 1 (1, 1) ∧ eVariationOn γ (Icc 0 2) = edist (γ 0) (γ 2) := by
  intro γ
  have key {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
      Monotone fun t : ℝ ↦ if t ≤ 1 then t * c else c + (t - 1) * (1 - c) := by
    intro s t hst
    dsimp only
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_right hst hc.1
    · nlinarith [hc.1, hc.2, mul_nonneg (sub_nonneg.2 h1) hc.1,
        mul_nonneg (sub_nonneg.2 (not_le.1 h2).le) (sub_nonneg.2 hc.2)]
    · exact absurd (hst.trans h2) h1
    · nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hc.2)]
  refine ⟨?_, by simp [γ], by simp [γ], ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht ↦ ?_
    · exact (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp (by fun_prop)
    · exact (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp (by fun_prop)
    · simp [ht]
  · norm_num [γ]
  · refine (exercise_5_1_2 zero_le_two).2 ⟨.inl fun s _ t _ hst ↦ ?_, .inl fun s _ t _ hst ↦ ?_⟩
    · convert key hx hst using 1 <;> · simp only [γ]; split_ifs <;> rfl
    · convert key hy hst using 1 <;> · simp only [γ]; split_ifs <;> rfl

end MetricGeometry
