module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! # The flat torus and its geodesics

The flat `n`-torus of Section 3.1 of arXiv:2508.19362 is `ℝⁿ/ℤⁿ` with the quotient of the
Euclidean metric: the distance of the classes of `x` and `y` is the least Euclidean distance of
`x` from a point of `y + ℤⁿ`. Here it is the normed quotient group
`FlatTorus n = EuclideanSpace ℝ (Fin n) ⧸ ℤⁿ`.

The distance is explicit: `‖mk x‖ = ‖x - round x‖` with coordinatewise rounding
(`FlatTorus.norm_mk`). The geodesics are the images of straight segments to the nearest lifts of
the endpoint, as the paper uses:

* `FlatTorus.segment_dist`: `t ↦ mk (x + t • w)` has constant speed `‖w‖` when every
  coordinate of `w` lies in `[-1/2, 1/2]`.
* `FlatTorus.eq_segment`: conversely, every path of constant speed (a geodesic in the sense of
  Definition 1.4) starting at `mk x` is `t ↦ mk (x + t • w)` for such a `w`.
-/

noncomputable section
namespace GeodesicComplexity

open Set Topology unitInterval

/-- The integer lattice `ℤⁿ` in `ℝⁿ`. -/
def intLattice (n : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ k, ∃ m : ℤ, x k = m}
  add_mem' {x y} hx hy k := by
    obtain ⟨a, ha⟩ := hx k
    obtain ⟨b, hb⟩ := hy k
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' k := ⟨0, by simp⟩
  neg_mem' {x} hx k := by
    obtain ⟨a, ha⟩ := hx k
    exact ⟨-a, by simp [ha]⟩

lemma mem_intLattice {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intLattice n ↔ ∀ k, ∃ m : ℤ, x k = m := Iff.rfl

instance (n : ℕ) : IsClosed (intLattice n : Set (EuclideanSpace ℝ (Fin n))) := by
  have : (intLattice n : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ k, (fun x : EuclideanSpace ℝ (Fin n) => x k) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x; simp [mem_intLattice, eq_comm]
  rw [this]
  exact isClosed_iInter fun k =>
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

/-- The flat torus `ℝⁿ/ℤⁿ` with the quotient of the Euclidean metric. -/
abbrev FlatTorus (n : ℕ) := EuclideanSpace ℝ (Fin n) ⧸ intLattice n

namespace FlatTorus

variable {n : ℕ}

/-- The quotient map `ℝⁿ → ℝⁿ/ℤⁿ`. -/
abbrev mk (x : EuclideanSpace ℝ (Fin n)) : FlatTorus n := QuotientAddGroup.mk x

lemma continuous_mk : Continuous (mk : EuclideanSpace ℝ (Fin n) → FlatTorus n) :=
  QuotientAddGroup.continuous_mk

lemma mk_surjective : Function.Surjective (mk : EuclideanSpace ℝ (Fin n) → FlatTorus n) :=
  QuotientAddGroup.mk_surjective

lemma mk_eq_mk_iff {x y : EuclideanSpace ℝ (Fin n)} :
    mk x = mk y ↔ ∀ k, ∃ m : ℤ, x k - y k = m := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simp [mem_intLattice]

lemma mk_add_of_mem {x v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ intLattice n) :
    mk (x + v) = mk x := by
  rw [mk_eq_mk_iff]
  intro k
  obtain ⟨m, hm⟩ := hv k
  exact ⟨m, by simp [hm]⟩

lemma mk_sub (x y : EuclideanSpace ℝ (Fin n)) : mk (x - y) = mk x - mk y := rfl

lemma dist_mk (x y : EuclideanSpace ℝ (Fin n)) : dist (mk x) (mk y) = ‖mk (x - y)‖ := by
  rw [dist_eq_norm, mk_sub]

/-- Coordinatewise rounding to the nearest integer point. -/
def rnd (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => (round (x k) : ℝ)

@[simp] lemma rnd_apply (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    rnd x k = (round (x k) : ℝ) := rfl

lemma rnd_mem (x : EuclideanSpace ℝ (Fin n)) : rnd x ∈ intLattice n := fun _ => ⟨_, rfl⟩

lemma mk_sub_rnd (x : EuclideanSpace ℝ (Fin n)) : mk (x - rnd x) = mk x := by
  rw [sub_eq_add_neg]
  exact mk_add_of_mem (neg_mem (rnd_mem x))

/-- The Euclidean norm is monotone in the absolute values of the coordinates. -/
lemma norm_le_norm_of_abs_le {a b : EuclideanSpace ℝ (Fin n)} (h : ∀ k, |a k| ≤ |b k|) :
    ‖a‖ ≤ ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  simp only [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2

lemma abs_apply_le_norm (a : EuclideanSpace ℝ (Fin n)) (k : Fin n) : |a k| ≤ ‖a‖ := by
  simpa using PiLp.norm_apply_le a k

/-- The quotient norm is the norm of the coordinatewise reduction to `[-1/2, 1/2]`. -/
lemma norm_mk (x : EuclideanSpace ℝ (Fin n)) : ‖mk x‖ = ‖x - rnd x‖ := by
  apply le_antisymm
  · rw [← mk_sub_rnd x]
    exact QuotientAddGroup.norm_mk_le_norm
  · rw [QuotientAddGroup.le_norm_iff]
    intro m hm
    have hm' : mk m = mk x := hm
    rw [mk_eq_mk_iff] at hm'
    refine norm_le_norm_of_abs_le fun k => ?_
    obtain ⟨z, hz⟩ := hm' k
    have : m k = x k - (-z : ℤ) := by push_cast; linarith
    rw [this, PiLp.sub_apply, rnd_apply]
    exact round_le (x k) (-z)

lemma abs_sub_round_le_norm_mk (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |x k - round (x k)| ≤ ‖mk x‖ := by
  rw [norm_mk]
  simpa using abs_apply_le_norm (x - rnd x) k

lemma abs_le_half_of_abs_le_half {r : ℝ} (h : |r| ≤ 1 / 2) : |r| = |r - round r| := by
  refine le_antisymm ?_ (by simpa using round_le r 0)
  rcases le_or_gt (round r) 0 with h0 | h0
  · rcases lt_or_eq_of_le h0 with h1 | h1
    · have : round r ≤ -1 := by omega
      have : (round r : ℝ) ≤ -1 := by exact_mod_cast this
      rw [abs_le] at h
      rw [abs_of_nonneg (by linarith : 0 ≤ r - round r)]
      exact (abs_le.2 ⟨by linarith, by linarith⟩)
    · simp [h1]
  · have : (1 : ℝ) ≤ round r := by exact_mod_cast h0
    rw [abs_le] at h
    rw [abs_of_nonpos (by linarith : r - round r ≤ 0)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `‖mk w‖ = ‖w‖` when every coordinate of `w` lies in `[-1/2, 1/2]`. -/
lemma norm_mk_eq_norm {w : EuclideanSpace ℝ (Fin n)} (h : ∀ k, |w k| ≤ 1 / 2) :
    ‖mk w‖ = ‖w‖ := by
  rw [norm_mk]
  refine le_antisymm (norm_le_norm_of_abs_le fun k => ?_) (norm_le_norm_of_abs_le fun k => ?_)
  · simpa using round_le (w k) 0
  · rw [PiLp.sub_apply, rnd_apply, ← abs_le_half_of_abs_le_half (h k)]

/-- Conversely, if `‖w‖ ≤ ‖mk w‖`, then every coordinate of `w` lies in `[-1/2, 1/2]`. -/
lemma abs_le_half_of_norm_le {w : EuclideanSpace ℝ (Fin n)} (h : ‖w‖ ≤ ‖mk w‖) (k : Fin n) :
    |w k| ≤ 1 / 2 := by
  rw [norm_mk] at h
  have hle : ∀ j, (w - rnd w) j ^ 2 ≤ w j ^ 2 := fun j => by
    rw [PiLp.sub_apply, rnd_apply, ← sq_abs, ← sq_abs (w j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using round_le (w j) 0) 2
  have hsum : ∑ j, (w - rnd w) j ^ 2 = ∑ j, w j ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
    exact le_antisymm (pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_of_abs_le fun j => by simpa using round_le (w j) 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hk := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum k (Finset.mem_univ k)
  rw [PiLp.sub_apply, rnd_apply, ← sq_abs, ← sq_abs (w k)] at hk
  have := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) two_ne_zero).1 hk
  rw [← this]
  exact abs_sub_round _

/-- A nonzero lattice point with coordinates in `[-1, 1]`, scaled by `s`, has distance at least
`min s (1 - s)` from the lattice. -/
lemma min_le_norm_mk_smul {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ intLattice n)
    (he1 : ∀ k, |e k| ≤ 1) (he0 : e ≠ 0) (s : ℝ) :
    min s (1 - s) ≤ ‖mk (s • e)‖ := by
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (by ext k; simp [h k])
  obtain ⟨m, hm⟩ := he k
  have hm1 : |(m : ℝ)| ≤ 1 := hm ▸ he1 k
  have hm0 : m ≠ 0 := by rintro rfl; simp_all
  have hm1' : |m| ≤ 1 := by exact_mod_cast hm1
  refine le_trans ?_ (abs_sub_round_le_norm_mk _ k)
  rw [PiLp.smul_apply, hm, smul_eq_mul]
  set r := round (s * m)
  rcases abs_le.1 hm1' with ⟨h1, h2⟩
  have hm' : m = 1 ∨ m = -1 := by omega
  rcases hm' with rfl | rfl
  · simp only [Int.cast_one, mul_one]
    rcases le_or_gt r 0 with hr | hr
    · have : (r : ℝ) ≤ 0 := by exact_mod_cast hr
      exact (min_le_left _ _).trans (le_abs.2 (Or.inl (by linarith)))
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      exact (min_le_right _ _).trans (le_abs.2 (Or.inr (by linarith)))
  · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    rcases le_or_gt r (-1) with hr | hr
    · have : (r : ℝ) ≤ -1 := by exact_mod_cast hr
      exact (min_le_right _ _).trans (le_abs.2 (Or.inl (by linarith)))
    · have : (0 : ℝ) ≤ r := by exact_mod_cast (show (0 : ℤ) ≤ r by omega)
      exact (min_le_left _ _).trans (le_abs.2 (Or.inr (by linarith)))

/-- The path `t ↦ mk (x + t • w)` on the unit interval. -/
def segment (x w : EuclideanSpace ℝ (Fin n)) : C(I, FlatTorus n) :=
  ⟨fun t => mk (x + (t : ℝ) • w), continuous_mk.comp (by fun_prop)⟩

@[simp] lemma segment_apply (x w : EuclideanSpace ℝ (Fin n)) (t : I) :
    segment x w t = mk (x + (t : ℝ) • w) := rfl

/-- The segments from `mk x` depend `1`-Lipschitz on the direction, in the sup metric. -/
lemma dist_segment_le (x w w' : EuclideanSpace ℝ (Fin n)) :
    dist (segment x w) (segment x w') ≤ dist w w' := by
  refine (ContinuousMap.dist_le dist_nonneg).2 fun t => ?_
  rw [segment_apply, segment_apply, dist_mk, add_sub_add_left_eq_sub, ← smul_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

lemma continuous_segment (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (segment x : EuclideanSpace ℝ (Fin n) → C(I, FlatTorus n)) :=
  (LipschitzWith.of_dist_le' (K := 1) fun w w' => by
    simpa using dist_segment_le x w w').continuous

/-- A segment to a nearest lift has constant speed `‖w‖`. -/
lemma segment_dist {x w : EuclideanSpace ℝ (Fin n)} (hw : ∀ k, |w k| ≤ 1 / 2) (t t' : I) :
    dist (segment x w t) (segment x w t') = ‖w‖ * |(t : ℝ) - t'| := by
  rw [segment_apply, segment_apply, dist_mk, add_sub_add_left_eq_sub, ← sub_smul,
    norm_mk_eq_norm, norm_smul, Real.norm_eq_abs, mul_comm]
  intro k
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  have : |(t : ℝ) - t'| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
  calc |(t : ℝ) - t'| * |w k| ≤ 1 * |w k| := by gcongr
    _ ≤ 1 / 2 := by rw [one_mul]; exact hw k

/-- The pointwise step: a constant-speed path `γ` from `mk x`, at each time `t`, lies on the
segment from `mk x` to some nearest lift `x + b` of `γ 1`. -/
lemma exists_lift_at {γ : C(I, FlatTorus n)} {c : ℝ}
    (hγ : ∀ t t' : I, dist (γ t) (γ t') = c * |(t : ℝ) - t'|) {x : EuclideanSpace ℝ (Fin n)}
    (hx : mk x = γ 0) (t : I) :
    ∃ b, mk (x + b) = γ 1 ∧ ‖b‖ = c ∧ γ t = mk (x + (t : ℝ) • b) := by
  have h01 : dist (γ 0) (γ 1) = c := by simpa using hγ 0 1
  obtain ⟨z, hz⟩ := mk_surjective (γ t)
  obtain ⟨y, hy⟩ := mk_surjective (γ 1)
  set a := (z - x) - rnd (z - x) with ha
  have hxa : mk (x + a) = γ t := by
    rw [← hz, ha, ← add_sub_assoc, add_sub_cancel, sub_eq_add_neg]
    exact mk_add_of_mem (neg_mem (rnd_mem _))
  have hna : ‖a‖ = c * t := by
    rw [ha, ← norm_mk, ← dist_mk, hz, hx, hγ, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg t.2.1]
  set b := a + ((y - x - a) - rnd (y - x - a)) with hb
  have hxb : mk (x + b) = γ 1 := by
    rw [← hy, hb, ← add_assoc, sub_eq_add_neg _ (rnd _), ← add_assoc]
    rw [mk_add_of_mem (neg_mem (rnd_mem _))]
    congr 1
    abel
  have hnba : ‖b - a‖ = c * (1 - t) := by
    rw [hb, add_sub_cancel_left, ← norm_mk, sub_sub, ← dist_mk, hy, hxa, hγ, Set.Icc.coe_one,
      abs_of_nonneg (sub_nonneg.2 t.2.2)]
  have hc : 0 ≤ c := by
    have := hγ 0 1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_sub, abs_neg, abs_one, mul_one] at this
    rw [← this]; exact dist_nonneg
  have hnb : ‖b‖ = c := by
    apply le_antisymm
    · calc ‖b‖ = ‖a + (b - a)‖ := by rw [add_sub_cancel]
        _ ≤ ‖a‖ + ‖b - a‖ := norm_add_le _ _
        _ = c := by rw [hna, hnba]; ring
    · calc c = dist (γ 1) (γ 0) := by rw [dist_comm, h01]
        _ = ‖mk b‖ := by rw [← hxb, ← hx, dist_mk, add_sub_cancel_left]
        _ ≤ ‖b‖ := QuotientAddGroup.norm_mk_le_norm
  refine ⟨b, hxb, hnb, ?_⟩
  rw [← hxa]
  congr 2
  have h1 := norm_sub_sq_real a ((t : ℝ) • b)
  have h2 := norm_sub_sq_real b a
  rw [norm_smul, real_inner_smul_right, Real.norm_eq_abs, abs_of_nonneg t.2.1] at h1
  rw [real_inner_comm] at h2
  rw [hna, hnb] at h1
  rw [hnba, hnb, hna] at h2
  have h3 : ‖a - (t : ℝ) • b‖ ^ 2 = 0 := by rw [h1]; linear_combination (-(t : ℝ)) * h2
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h3
  exact h3

/-- Every constant-speed path `γ` from `mk x` (a geodesic in the sense of Definition 1.4) is
`t ↦ mk (x + t • w)` for a nearest lift `x + w` of its endpoint: every coordinate of `w` lies in
`[-1/2, 1/2]`. -/
theorem eq_segment {γ : C(I, FlatTorus n)} {c : ℝ}
    (hγ : ∀ t t' : I, dist (γ t) (γ t') = c * |(t : ℝ) - t'|) {x : EuclideanSpace ℝ (Fin n)}
    (hx : mk x = γ 0) :
    ∃ w, (∀ k, |w k| ≤ 1 / 2) ∧ γ = segment x w := by
  have h01 : dist (γ 0) (γ 1) = c := by simpa using hγ 0 1
  -- nearest lifts have coordinates in `[-1/2, 1/2]`
  have hhalf : ∀ b, mk (x + b) = γ 1 → ‖b‖ = c → ∀ k, |b k| ≤ 1 / 2 := fun b hb hnb =>
    abs_le_half_of_norm_le (by rw [hnb, ← h01, ← hx, ← hb, dist_comm, dist_mk,
      add_sub_cancel_left])
  have hhalfI : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  obtain ⟨w, hw1, hwn, hwh⟩ := exists_lift_at hγ hx ⟨1 / 2, hhalfI⟩
  refine ⟨w, hhalf w hw1 hwn, ?_⟩
  -- on `(0, 1)` the set of times where `γ` follows the segment to `x + w` is clopen
  let ι : Ioo (0 : ℝ) 1 → I := fun s => ⟨s, Ioo_subset_Icc_self s.2⟩
  have hι : Continuous ι := by fun_prop
  let A : Set (Ioo (0 : ℝ) 1) := {s | γ (ι s) = segment x w (ι s)}
  have hAc : IsClosed A := isClosed_eq (γ.continuous.comp hι) ((segment x w).continuous.comp hι)
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    have hs₀0 : 0 < (s₀ : ℝ) := s₀.2.1
    have hs₀1 : (s₀ : ℝ) < 1 := s₀.2.2
    set μ := min (s₀ : ℝ) (1 - s₀)
    have hμ : 0 < μ := lt_min hs₀0 (by linarith)
    have hc : 0 ≤ c := h01 ▸ dist_nonneg
    have hball : Metric.ball s₀ (μ / (2 * c + 1)) ∈ 𝓝 s₀ :=
      Metric.ball_mem_nhds _ (div_pos hμ (by linarith))
    filter_upwards [hball] with s hs
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    obtain ⟨b, hb1, hbn, hbs⟩ := exists_lift_at hγ hx (ι s)
    have hbw : b = w := by
      by_contra hne
      have he : b - w ∈ intLattice n := by
        have := hb1.trans hw1.symm
        rw [mk_eq_mk_iff] at this
        intro k
        obtain ⟨m, hm⟩ := this k
        exact ⟨m, by simp only [PiLp.add_apply, PiLp.sub_apply] at hm ⊢; linarith⟩
      have he1 : ∀ k, |(b - w) k| ≤ 1 := fun k => by
        rw [PiLp.sub_apply]
        have := hhalf b hb1 hbn k
        have := hhalf w hw1 hwn k
        rw [abs_le] at *
        constructor <;> linarith
      have hlow := min_le_norm_mk_smul he he1 (sub_ne_zero.2 hne) s₀
      have hup : ‖mk ((s₀ : ℝ) • (b - w))‖ ≤ 2 * c * |(s : ℝ) - s₀| := by
        have e1 : ‖mk ((s₀ : ℝ) • (b - w))‖ =
            dist (mk (x + (s₀ : ℝ) • b)) (mk (x + (s₀ : ℝ) • w)) := by
          rw [dist_mk, add_sub_add_left_eq_sub, smul_sub]
        have e2 : dist (mk (x + (s₀ : ℝ) • b)) (mk (x + (s : ℝ) • b)) ≤ c * |(s : ℝ) - s₀| := by
          rw [dist_mk, add_sub_add_left_eq_sub, ← sub_smul]
          refine QuotientAddGroup.norm_mk_le_norm.trans ?_
          rw [norm_smul, hbn, Real.norm_eq_abs, abs_sub_comm, mul_comm]
        have e3 : dist (mk (x + (s : ℝ) • b)) (mk (x + (s₀ : ℝ) • w)) = c * |(s : ℝ) - s₀| := by
          have := hγ (ι s) (ι s₀)
          rw [hbs, show γ (ι s₀) = segment x w (ι s₀) from hs₀] at this
          exact this
        rw [e1]
        calc _ ≤ dist (mk (x + (s₀ : ℝ) • b)) (mk (x + (s : ℝ) • b)) +
              dist (mk (x + (s : ℝ) • b)) (mk (x + (s₀ : ℝ) • w)) := dist_triangle _ _ _
          _ ≤ c * |(s : ℝ) - s₀| + c * |(s : ℝ) - s₀| := by rw [e3]; gcongr
          _ = 2 * c * |(s : ℝ) - s₀| := by ring
      have : 2 * c * |(s : ℝ) - s₀| < μ := by
        rw [lt_div_iff₀ (by linarith)] at hs
        nlinarith [abs_nonneg ((s : ℝ) - s₀)]
      linarith
    change γ (ι s) = segment x w (ι s)
    rw [hbs, hbw]
    rfl
  have hpc : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hA : A = univ := by
    refine (isClopen_iff.1 ⟨hAc, hAo⟩).resolve_left ?_
    refine Set.nonempty_iff_ne_empty.1 ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
    change γ ⟨1 / 2, hhalfI⟩ = segment x w ⟨1 / 2, hhalfI⟩
    rw [hwh]; rfl
  ext t
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · have : t = 0 := Subtype.ext h0.symm
    subst this
    simp [← hx]
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · have : t = 1 := Subtype.ext h1
    subst this
    simp [← hw1]
  have : (⟨t, h0, h1⟩ : Ioo (0 : ℝ) 1) ∈ A := hA ▸ mem_univ _
  exact this

end FlatTorus

end GeodesicComplexity
