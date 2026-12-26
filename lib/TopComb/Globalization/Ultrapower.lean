module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import TopComb.AlexandrovSpaces.LocalQuadruples
import TopComb.LengthSpaces.Midpoints
import TopComb.LengthStructures.FiniteDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ultrapowers of metric spaces

Let `X` be a metric space and let `U` be a nonprincipal ultrafilter on `ℕ`. The ultrapower of `X`
consists of the bounded sequences in `X` with the distance `lim_U d(x n, y n)`, where sequences at
distance zero are identified. The space `X` embeds isometrically by constant sequences.

An ultrapower is complete (`Ultrapower.completeSpace`), and if `X` is a length space then any two
points of the ultrapower are joined by a shortest path (`Ultrapower.isGeodesicSpace`). Conditions on
finitely many distances pass from `X` to the ultrapower; here this is used for the quadruple
condition (`Ultrapower.quadrupleOn_ball`). So a statement on complete length spaces, in which
shortest paths need not exist, can be reduced to geodesic spaces.

## References

* M. Bridson, A. Haefliger, *Metric spaces of non-positive curvature*, 1999, Section I.5.
* S. Alexander, V. Kapovitch, A. Petrunin, *Alexandrov geometry: foundations*.
-/

@[expose] public section

open Filter Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [PseudoMetricSpace X]

variable (X) in
/-- The bounded sequences of points of `X`. -/
@[ext]
structure BoundedSequence where
  /-- The members of the sequence. -/
  seq : ℕ → X
  /-- The distances of the members have a common bound. -/
  exists_forall_dist_le : ∃ D : ℝ, ∀ n m, dist (seq n) (seq m) ≤ D

namespace BoundedSequence

theorem exists_dist_le (x y : BoundedSequence X) : ∃ D : ℝ, ∀ n, dist (x.1 n) (y.1 n) ≤ D := by
  obtain ⟨D, hD⟩ := x.2
  obtain ⟨E, hE⟩ := y.2
  refine ⟨D + dist (x.1 0) (y.1 0) + E, fun n => ?_⟩
  linarith [dist_triangle4 (x.1 n) (x.1 0) (y.1 0) (y.1 n), hD n 0, hE 0 n]

/-- The distances of the members of two bounded sequences converge along the ultrafilter. -/
theorem exists_tendsto (x y : BoundedSequence X) :
    ∃ d, Tendsto (fun n => dist (x.1 n) (y.1 n)) (hyperfilter ℕ) (𝓝 d) := by
  obtain ⟨D, hD⟩ := exists_dist_le x y
  obtain ⟨d, -, hd⟩ := (isCompact_Icc (a := 0) (b := D)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => dist (x.1 n) (y.1 n)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun n => ⟨dist_nonneg, hD n⟩)
  exact ⟨d, hd⟩

/-- The distance of two bounded sequences, see `BoundedSequence.tendsto_dist`. -/
noncomputable def udist (x y : BoundedSequence X) : ℝ := (exists_tendsto x y).choose

theorem tendsto_udist (x y : BoundedSequence X) :
    Tendsto (fun n => dist (x.1 n) (y.1 n)) (hyperfilter ℕ) (𝓝 (udist x y)) :=
  (exists_tendsto x y).choose_spec

/-- The distance of two bounded sequences is the limit of the distances of their members along the
ultrafilter. -/
noncomputable instance : PseudoMetricSpace (BoundedSequence X) where
  dist := udist
  dist_self x := tendsto_nhds_unique (tendsto_udist x x) (by simp)
  dist_comm x y := tendsto_nhds_unique (tendsto_udist x y) (by
    simpa only [dist_comm] using tendsto_udist y x)
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_udist x z)
    ((tendsto_udist x y).add (tendsto_udist y z)) (.of_forall fun _ => dist_triangle _ _ _)

theorem tendsto_dist (x y : BoundedSequence X) :
    Tendsto (fun n => dist (x.1 n) (y.1 n)) (hyperfilter ℕ) (𝓝 (dist x y)) :=
  tendsto_udist x y

/-- The constant sequence. -/
def const (x : X) : BoundedSequence X := ⟨fun _ => x, 0, fun _ _ => (dist_self x).le⟩

theorem dist_const (x y : X) : dist (const x) (const y) = dist x y :=
  tendsto_nhds_unique (tendsto_dist _ _) tendsto_const_nhds

/-- The space of bounded sequences is complete, for every space `X`. -/
instance : CompleteSpace (BoundedSequence X) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  -- the indices at which the first `k` sequences have the right distances
  set S : ℕ → Set ℕ := fun k => {n | ∀ i ≤ k, ∀ j ≤ k, i ≤ j →
    dist ((u i).1 n) ((u j).1 n) ≤ (1 / 2 : ℝ) ^ i}
  have hS (k : ℕ) : S k ∈ hyperfilter ℕ := by
    have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ Set.Iic k, ∀ j ∈ Set.Iic k, i ≤ j →
        dist ((u i).1 n) ((u j).1 n) ≤ (1 / 2 : ℝ) ^ i := by
      refine (Set.finite_Iic k).eventually_all.2 fun i _ => (Set.finite_Iic k).eventually_all.2
        fun j _ => ?_
      by_cases hij : i ≤ j
      · exact ((tendsto_order.1 (tendsto_dist (u i) (u j))).2 _ (hu i i j le_rfl hij)).mono
          fun n hn _ => hn.le
      · exact .of_forall fun n h => absurd h hij
    exact this
  have hS0 (n : ℕ) : n ∈ S 0 := fun i hi j hj _ => by
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ S k) n
  have hK (n : ℕ) : n ∈ S (K n) :=
    Nat.findGreatest_spec (P := fun k => n ∈ S k) (Nat.zero_le n) (hS0 n)
  have hdist {j n : ℕ} (hj : j ≤ K n) :
      dist ((u j).1 n) ((u (K n)).1 n) ≤ (1 / 2 : ℝ) ^ j := hK n j hj _ le_rfl hj
  let z : BoundedSequence X := ⟨fun n => (u (K n)).1 n, by
    obtain ⟨D, hD⟩ := (u 0).2
    refine ⟨1 + D + 1, fun n m => ?_⟩
    have h1 := hdist (Nat.zero_le (K n))
    have h2 := hdist (Nat.zero_le (K m))
    rw [pow_zero] at h1 h2
    rw [dist_comm] at h1
    linarith [dist_triangle4 ((u (K n)).1 n) ((u 0).1 n) ((u 0).1 m) ((u (K m)).1 m), hD n m]⟩
  have hz (j : ℕ) : dist (u j) z ≤ (1 / 2 : ℝ) ^ j := by
    refine le_of_tendsto (tendsto_dist _ _) ?_
    have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), j ≤ n :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop j)
    filter_upwards [hS j, h1] with n hn hjn
    exact hdist (Nat.le_findGreatest hjn hn)
  refine ⟨z, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hz ?_)⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- In the space of bounded sequences of a length space any two points are joined by a shortest
path. -/
instance {X : Type*} [MetricSpace X] [IsLengthSpace X] : IsGeodesicSpace (BoundedSequence X) where
  exists_isGeodesicSegment x y := by
    have h1 (n : ℕ) : ∃ γ : ℝ → X, γ 0 = x.1 n ∧ γ 1 = y.1 n ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) ≤ (dist (x.1 n) (y.1 n) + 1 / ((n : ℝ) + 1)) * |s - t| := by
      have hpos : dist (x.1 n) (y.1 n) < dist (x.1 n) (y.1 n) + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have h0 := dist_nonneg.trans_lt hpos
      obtain ⟨γ, hγ, hl⟩ := LengthStructures.exists_lipschitzOnWith (x := x.1 n) (y := y.1 n)
        (r := (dist (x.1 n) (y.1 n) + 1 / ((n : ℝ) + 1)).toNNReal) (by
          rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff h0).2 hpos)
      refine ⟨γ, hγ.source, hγ.target, fun s hs t ht => ?_⟩
      have := hl.dist_le_mul s hs t ht
      rwa [Real.coe_toNNReal _ h0.le, Real.dist_eq] at this
    choose γ g0 g1 hγ using h1
    have hc (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hc' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : max 0 (min 1 t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hbd (t : ℝ) :
        ∃ D : ℝ, ∀ n m, dist (γ n (max 0 (min 1 t))) (γ m (max 0 (min 1 t))) ≤ D := by
      obtain ⟨D, hD⟩ := x.2
      obtain ⟨E, hE⟩ := exists_dist_le x y
      have h2 (n : ℕ) : dist (x.1 n) (γ n (max 0 (min 1 t))) ≤ E + 1 := by
        rw [← g0 n]
        refine (hγ n 0 ⟨le_rfl, zero_le_one⟩ _ (hc t)).trans ?_
        rw [zero_sub, abs_neg, abs_of_nonneg (hc t).1]
        have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        exact (mul_le_of_le_one_right (by positivity) (hc t).2).trans (add_le_add (hE n) h3)
      refine ⟨(E + 1) + D + (E + 1), fun n m => ?_⟩
      have := h2 n
      rw [dist_comm] at this
      linarith [dist_triangle4 (γ n (max 0 (min 1 t))) (x.1 n) (x.1 m) (γ m (max 0 (min 1 t))),
        h2 m, hD n m]
    let σ : ℝ → BoundedSequence X := fun t => ⟨fun n => γ n (max 0 (min 1 t)), hbd t⟩
    refine ⟨σ, isGeodesicSegment_of_dist_le_mul_abs (BoundedSequence.ext (funext fun n => ?_))
      (BoundedSequence.ext (funext fun n => ?_)) fun s hs t ht => ?_⟩
    · simp [σ, g0]
    · simp [σ, g1]
    · have h2 : Tendsto (fun n : ℕ => (dist (x.1 n) (y.1 n) + 1 / ((n : ℝ) + 1)) * |s - t|)
          (hyperfilter ℕ) (𝓝 (dist x y * |s - t|)) := by
        simpa using ((tendsto_dist x y).add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
          Nat.hyperfilter_le_atTop)).mul_const |s - t|
      refine le_of_tendsto_of_tendsto' (tendsto_dist _ _) h2 fun n => ?_
      simp only [σ, hc' hs, hc' ht]
      exact hγ n s hs t ht

end BoundedSequence

variable (X) in
/-- **The ultrapower of a metric space** with respect to a nonprincipal ultrafilter on `ℕ`: bounded
sequences with the limit of the distances, where sequences at distance zero are identified. -/
abbrev Ultrapower : Type _ := SeparationQuotient (BoundedSequence X)

namespace Ultrapower

open SeparationQuotient

instance completeSpace : CompleteSpace (Ultrapower X) := inferInstance

/-- **Shortest paths exist in the ultrapower of a length space.** -/
instance isGeodesicSpace {X : Type*} [MetricSpace X] [IsLengthSpace X] :
    IsGeodesicSpace (Ultrapower X) where
  exists_isGeodesicSegment x y := by
    obtain ⟨x, rfl⟩ := surjective_mk x
    obtain ⟨y, rfl⟩ := surjective_mk y
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    exact ⟨mk ∘ γ, by rw [Function.comp_apply, hγ.source], by rw [Function.comp_apply, hγ.target],
      fun s hs t ht => by
        rw [Function.comp_apply, Function.comp_apply, dist_mk, dist_mk, hγ.dist_eq s hs t ht]⟩

/-- The point of the ultrapower given by a constant sequence. -/
noncomputable def of (x : X) : Ultrapower X := mk (.const x)

theorem dist_of (x y : X) : dist (of x) (of y) = dist x y := by
  rw [of, of, dist_mk, BoundedSequence.dist_const]

theorem isometry_of : Isometry (of : X → Ultrapower X) := Isometry.of_dist_eq dist_of

/-- An upper bound for the distances of `X` holds in the ultrapower. -/
theorem dist_le {D : ℝ} (h : ∀ x y : X, dist x y ≤ D) (x y : Ultrapower X) : dist x y ≤ D := by
  obtain ⟨x, rfl⟩ := surjective_mk x
  obtain ⟨y, rfl⟩ := surjective_mk y
  rw [dist_mk]
  exact le_of_tendsto' (x.tendsto_dist y) fun n => h _ _

/-- **The quadruple condition passes to the ultrapower**: if it holds in the balls of radius `r`
about the points of the ball `ball p R` of `X`, then it holds in the balls of radius `r` about the
points of the ball of radius `R` about `p` in the ultrapower. -/
theorem quadrupleOn_ball {κ r R : ℝ} {p : X} (h : ∀ y ∈ ball p R, QuadrupleOn κ (ball y r))
    (y : Ultrapower X) (hy : y ∈ ball (of p) R) : QuadrupleOn κ (ball y r) := by
  obtain ⟨y, rfl⟩ := surjective_mk y
  intro m hm a ha b hb c hc hma hmb hmc hab hbc hca
  obtain ⟨m, rfl⟩ := surjective_mk m
  obtain ⟨a, rfl⟩ := surjective_mk a
  obtain ⟨b, rfl⟩ := surjective_mk b
  obtain ⟨c, rfl⟩ := surjective_mk c
  have pa := (sn_pos hma (isModelTriangle_dist hab).lt₂).ne'
  have pb := (sn_pos hmb (isModelTriangle_dist hbc).lt₂).ne'
  have pc := (sn_pos hmc (isModelTriangle_dist hca).lt₂).ne'
  simp only [dist_mk, mem_ball, of] at *
  have T := fun u v : BoundedSequence X => u.tendsto_dist v
  have hlt {u v : BoundedSequence X} {t : ℝ} (ht : dist u v < t) :
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), dist (u.1 n) (v.1 n) < t :=
        (tendsto_order.1 (T u v)).2 _ ht
  have hgt {u v : BoundedSequence X} (ht : 0 < dist u v) :
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 0 < dist (u.1 n) (v.1 n) :=
        (tendsto_order.1 (T u v)).1 _ ht
  have hper {u v w : BoundedSequence X}
      (ht : √κ * (dist u v + dist v w + dist w u) < 2 * π) :
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        √κ * (dist (u.1 n) (v.1 n) + dist (v.1 n) (w.1 n) + dist (w.1 n) (u.1 n)) < 2 * π :=
    (tendsto_order.1 ((((T u v).add (T v w)).add (T w u)).const_mul √κ)).2 _ ht
  refine le_of_tendsto (((tendsto_compAngle (T m a) (T m b) (T a b) pa pb).add
    (tendsto_compAngle (T m b) (T m c) (T b c) pb pc)).add
    (tendsto_compAngle (T m c) (T m a) (T c a) pc pa)) ?_
  filter_upwards [hlt hy, hlt hm, hlt ha, hlt hb, hlt hc, hgt hma, hgt hmb, hgt hmc, hper hab,
    hper hbc, hper hca] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact h _ h1 _ h2 _ h3 _ h4 _ h5 h6 h7 h8 h9 h10 h11

/-- The quadruple condition for constant sequences is the quadruple condition in `X`. -/
theorem quadrupleOn_of {κ : ℝ} {U : Set (Ultrapower X)} (h : QuadrupleOn κ U) :
    QuadrupleOn κ (of ⁻¹' U) := by
  intro m hm a ha b hb c hc
  have := h (of m) hm (of a) ha (of b) hb (of c) hc
  simpa only [dist_of] using this

end Ultrapower

end TopComb.Globalization
