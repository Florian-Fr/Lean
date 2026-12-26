module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TopComb.IdealBoundary.Horofunctions
public import TopComb.HadamardSpaces.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopComb.LengthSpaces.Midpoints

/-!
# A space whose Busemann boundary differs from its ray boundary

Let `X = ℝ × [0, 1]` with the sum of the distances, `d((x, s), (y, t)) = |x - y| + |s - t|`. This is
a proper geodesic space.

* `Strip.natCard_idealBoundary`: it has exactly two classes of asymptotic rays, one for each end of
  the strip.
* `Strip.not_countable_busemannBoundary`: its Busemann boundary is uncountable. For `s ∈ [0, 1]` the
  points `(n, s)` give the function `(y, t) ↦ -y + |s - t| - s` (`Strip.horo`), and these functions
  are different.
* `Strip.isEmpty_equiv`: so there is no bijection of the two boundaries.

This answers Exercise 5.3.31 (4) in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces Topology
open scoped NNReal

namespace TopComb.IdealBoundary

/-- The strip `ℝ × [0, 1]` with the sum of the distances. -/
abbrev Strip : Type := WithLp 1 (ℝ × Icc (0 : ℝ) 1)

namespace Strip

/-- The point `(x, s)` of the strip. -/
def mk (x : ℝ) (s : Icc (0 : ℝ) 1) : Strip := WithLp.toLp 1 (x, s)

theorem dist_eq (p q : Strip) : dist p q = |p.fst - q.fst| + |(p.snd : ℝ) - q.snd| := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [Real.dist_eq, Subtype.dist_eq]

@[simp] theorem fst_mk (x : ℝ) (s : Icc (0 : ℝ) 1) : (mk x s).fst = x := rfl

@[simp] theorem snd_mk (x : ℝ) (s : Icc (0 : ℝ) 1) : (mk x s).snd = s := rfl

theorem abs_snd_sub_le (p q : Strip) : |(p.snd : ℝ) - q.snd| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [p.snd.2.1, p.snd.2.2, q.snd.2.1, q.snd.2.2]

instance : ProperSpace Strip :=
  (WithLp.prod_antilipschitzWith_toLp 1 ℝ (Icc (0 : ℝ) 1)).properSpace
    (WithLp.prod_continuous_toLp 1 ℝ (Icc (0 : ℝ) 1)) (WithLp.toLp_surjective 1)

instance : IsGeodesicSpace Strip := by
  refine isGeodesicSpace_of_exists_midpoint fun p q => ?_
  refine ⟨mk ((p.fst + q.fst) / 2) ⟨((p.snd : ℝ) + q.snd) / 2, ?_, ?_⟩, ?_, ?_⟩
  · linarith [p.snd.2.1, q.snd.2.1]
  · linarith [p.snd.2.2, q.snd.2.2]
  · rw [dist_eq, dist_eq, fst_mk, snd_mk, show p.fst - (p.fst + q.fst) / 2 = (p.fst - q.fst) / 2 by
      ring, show (p.snd : ℝ) - (p.snd + q.snd) / 2 = (p.snd - q.snd) / 2 by ring, abs_div, abs_div,
      abs_two]
    exact (by ring : _ = _).le
  · rw [dist_eq, dist_eq, fst_mk, snd_mk, show (p.fst + q.fst) / 2 - q.fst = (p.fst - q.fst) / 2 by
      ring, show ((p.snd : ℝ) + q.snd) / 2 - q.snd = (p.snd - q.snd) / 2 by ring, abs_div, abs_div,
      abs_two]
    exact (by ring : _ = _).le

/-! ### Rays -/

theorem isometry_right : Isometry fun t : ℝ≥0 => mk t 0 :=
  Isometry.of_dist_eq fun s t => by simp [dist_eq, NNReal.dist_eq]

theorem isometry_left : Isometry fun t : ℝ≥0 => mk (-t) 0 :=
  Isometry.of_dist_eq fun s t => by
    rw [dist_eq, fst_mk, fst_mk, snd_mk, snd_mk, sub_self, abs_zero, add_zero, NNReal.dist_eq,
      neg_sub_neg, abs_sub_comm]

/-- Every ray tends to one of the two ends of the strip. -/
theorem atBoundedDist_right_or_left {γ : ℝ≥0 → Strip} (hγ : Isometry γ) :
    AtBoundedDist γ (fun t => mk t 0) ∨ AtBoundedDist γ (fun t => mk (-t) 0) := by
  have h1 (t : ℝ≥0) : (t : ℝ) - 1 ≤ |(γ t).fst - (γ 0).fst| ∧ |(γ t).fst - (γ 0).fst| ≤ t := by
    have h2 := hγ.dist_eq t 0
    rw [dist_eq, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at h2
    constructor <;> linarith [abs_snd_sub_le (γ t) (γ 0), abs_nonneg (((γ t).snd : ℝ) - (γ 0).snd)]
  -- the sign of the first coordinate does not change for `t ≥ 2`
  have hc : Continuous fun t : ℝ≥0 => (γ t).fst - (γ 0).fst :=
    ((WithLp.prod_continuous_ofLp 1 ℝ (Icc (0 : ℝ) 1)).comp hγ.continuous).fst.sub continuous_const
  have h2 : (∀ t ∈ Ici (2 : ℝ≥0), 0 < (γ t).fst - (γ 0).fst) ∨
      ∀ t ∈ Ici (2 : ℝ≥0), (γ t).fst - (γ 0).fst < 0 := by
    by_contra! h
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
    obtain ⟨c, hc1, hc2⟩ := isPreconnected_Ici.intermediate_value₂ ha hb hc.continuousOn
      continuousOn_const ha' hb'
    have h3 := (h1 c).1
    have h4 : (2 : ℝ) ≤ c := hc1
    rw [hc2, abs_zero] at h3
    linarith
  have h3 (p : Strip) (b : ℝ) : dist p (mk b 0) ≤ |p.fst - b| + 1 := by
    rw [dist_eq, fst_mk]
    linarith [abs_snd_sub_le p (mk b 0)]
  have h5 (t : ℝ≥0) (ht : t < 2) (b : ℝ) (hb : |b| ≤ t) :
      dist (γ t) (mk b 0) ≤ |(γ 0).fst| + 6 := by
    have h6 : (t : ℝ) < 2 := ht
    refine (h3 _ _).trans ?_
    have h7 := abs_le.1 ((h1 t).2)
    have h8 := abs_le.1 hb
    have h9 : |(γ t).fst - b| ≤ |(γ 0).fst| + 4 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (γ 0).fst, le_abs_self (γ 0).fst]
    linarith
  refine h2.imp (fun h => ⟨|(γ 0).fst| + 6, fun t => ?_⟩) fun h => ⟨|(γ 0).fst| + 6, fun t => ?_⟩
  all_goals rcases lt_or_ge t 2 with ht | ht
  · exact h5 t ht _ (abs_of_nonneg t.coe_nonneg).le
  · have h6 := h1 t
    rw [abs_of_pos (h t ht)] at h6
    have h9 : |(γ t).fst - t| ≤ |(γ 0).fst| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (γ 0).fst, le_abs_self (γ 0).fst]
    linarith [h3 (γ t) t]
  · exact h5 t ht _ (by rw [abs_neg, abs_of_nonneg t.coe_nonneg])
  · have h6 := h1 t
    rw [abs_of_neg (h t ht)] at h6
    have h9 : |(γ t).fst - -t| ≤ |(γ 0).fst| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (γ 0).fst, le_abs_self (γ 0).fst]
    linarith [h3 (γ t) (-t)]

theorem not_atBoundedDist_right_left :
    ¬ AtBoundedDist (fun t : ℝ≥0 => mk t 0) (fun t : ℝ≥0 => mk (-t) 0) := by
  rintro ⟨C, hC⟩
  have h1 := hC (C.toNNReal + 1)
  rw [dist_eq, fst_mk, fst_mk, sub_neg_eq_add, abs_of_nonneg (by positivity)] at h1
  push_cast at h1
  linarith [Real.le_coe_toNNReal C, C.toNNReal.coe_nonneg,
    abs_nonneg (((mk ((C.toNNReal : ℝ) + 1) 0).snd : ℝ) - (mk (-((C.toNNReal : ℝ) + 1)) 0).snd)]

/-- **The strip has exactly two points at infinity that are given by rays.** -/
theorem univ_idealBoundary : (univ : Set (IdealBoundary Strip)) =
    {rayEnd isometry_right, rayEnd isometry_left} := by
  refine (eq_univ_of_forall fun ξ => ?_).symm
  obtain ⟨⟨γ, hγ⟩, rfl⟩ := Quotient.exists_rep ξ
  exact (atBoundedDist_right_or_left hγ).imp (fun h => (rayEnd_eq_iff hγ _).2 h)
    fun h => (rayEnd_eq_iff hγ _).2 h

theorem natCard_idealBoundary : Nat.card (IdealBoundary Strip) = 2 := by
  rw [← ncard_univ, univ_idealBoundary, ncard_pair]
  exact fun h => not_atBoundedDist_right_left ((rayEnd_eq_iff _ _).1 h)

/-! ### The Busemann boundary -/

/-- The function `(y, t) ↦ -y + |s - t| - s`, a limit of normalized distance functions. -/
noncomputable def horo (s : Icc (0 : ℝ) 1) : C(Strip, ℝ) where
  toFun p := -p.fst + |(s : ℝ) - p.snd| - s
  continuous_toFun := by
    have h := WithLp.prod_continuous_ofLp 1 ℝ (Icc (0 : ℝ) 1)
    exact (h.fst.neg.add (continuous_const.sub
      (continuous_subtype_val.comp h.snd)).abs).sub continuous_const

theorem horo_apply (s : Icc (0 : ℝ) 1) (p : Strip) :
    horo s p = -p.fst + |(s : ℝ) - p.snd| - s := rfl

theorem injective_horo : Function.Injective horo := fun s s' h => by
  have h1 := DFunLike.congr_fun h (mk 0 1)
  rw [horo_apply, horo_apply, fst_mk, snd_mk, Icc.coe_one, abs_of_nonpos (by linarith [s.2.2]),
    abs_of_nonpos (by linarith [s'.2.2])] at h1
  exact Subtype.ext (by linarith)

/-- The function of the point `(n, s)` agrees with `horo s` on the part of the strip on the left
of the point. -/
theorem normalizedDist_eq_horo (s : Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) {p : Strip}
    (hp : p.fst ≤ x) : normalizedDist (mk 0 0) (mk x s) p = horo s p := by
  rw [normalizedDist_apply, dist_eq, dist_eq, horo_apply]
  simp only [fst_mk, snd_mk, Icc.coe_zero, sub_zero]
  rw [abs_of_nonneg (sub_nonneg.2 hp), abs_of_nonneg hx, abs_of_nonneg s.2.1]
  ring

theorem horo_mem_busemannBoundary (s : Icc (0 : ℝ) 1) : horo s ∈ busemannBoundary (mk 0 0) := by
  have h1 (p : Strip) : ∀ᶠ x : ℝ in atTop, normalizedDist (mk 0 0) (mk x s) p = horo s p := by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop p.fst] with x hx hp
    exact normalizedDist_eq_horo s hx hp
  have h2 : LipschitzWith 1 (horo s) := LipschitzWith.of_dist_le_mul fun p q => by
    obtain ⟨x, hx1, hx2⟩ := ((h1 p).and (h1 q)).exists
    rw [← hx1, ← hx2]
    exact (lipschitzWith_normalizedDist _ _).dist_le_mul p q
  refine mem_busemannBoundary_of_tendsto (l := atTop) (u := fun x : ℝ => mk x s) ?_
    ((tendsto_iff_forall_of_lipschitzWith (fun x => lipschitzWith_normalizedDist _ _) h2).2
      fun p => tendsto_const_nhds.congr' ((h1 p).mono fun _ h => h.symm))
  refine tendsto_atTop_mono (fun x => ?_) tendsto_id
  rw [dist_eq, fst_mk, fst_mk, zero_sub, abs_neg]
  exact (le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- **The Busemann boundary of the strip is uncountable.** -/
theorem not_countable_busemannBoundary : ¬ (busemannBoundary (mk 0 0)).Countable := fun h => by
  have h1 : (range horo).Countable := h.mono (range_subset_iff.2 horo_mem_busemannBoundary)
  have : Countable (range horo) := h1.to_subtype
  have h2 : Countable (Icc (0 : ℝ) 1) := (Equiv.ofInjective _ injective_horo).injective.countable
  exact Cardinal.Real.Icc_countable_iff.1 (countable_coe_iff.1 h2) |>.not_gt one_pos

/-- **The ray boundary and the Busemann boundary of the strip are different**, even as sets. -/
theorem isEmpty_equiv : IsEmpty (IdealBoundary Strip ≃ busemannBoundary (mk 0 0)) := by
  refine ⟨fun e => not_countable_busemannBoundary ?_⟩
  have : Finite (IdealBoundary Strip) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_idealBoundary]; exact two_ne_zero)
  have : Countable (busemannBoundary (mk 0 0)) := e.symm.injective.countable
  exact countable_coe_iff.1 this

end Strip

end TopComb.IdealBoundary
