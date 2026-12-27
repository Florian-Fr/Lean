module

public import TopComb.MetricEmbeddings.SquaredEuclideanMetrics
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Weights for the exact Euclidean distortion

Let `D` be the least number such that a finite metric space `(V, ρ)` has a Euclidean `D`-embedding.
The lower bound for `D` by the ratio of two weighted sums of squared distances is exact for suitable
weights: there are weights `η, φ ≥ 0` on the pairs of points whose ratio is at least `D` for `ρ`
and at most `1` for all Euclidean metrics on `V`. The weights are the positive and the negative part
of a linear functional that separates the cone of squared Euclidean metrics from the open set of the
functions `x` with `ρ² < x < D² ρ²`.

## Main results

* `IsMetric.exists_weights`: the weights `η` and `φ`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Proposition 15.5.2.
-/

@[expose] public section

noncomputable section

open Finset Topology

namespace TopComb.MetricEmbeddings

variable {V : Type*}

/-- **A separating functional.** Let `D > 1`, and let `ρ` have no Euclidean `D'`-embedding for
`D' < D`. There are symmetric coefficients `b` with `∑ b y ≥ 0` for all `y` in the cone of
squared Euclidean metrics, with `∑ b y ≤ 0` for all symmetric `y` between `ρ²` and `D² ρ²`, and with
`∑ b ρ² < 0`. -/
theorem IsMetric.exists_separating [Fintype V] {ρ : V → V → ℝ} (h : IsMetric ρ)
    {D : ℝ} (hD1 : 1 < D) (hD : D ∈ lowerBounds
      {D : ℝ | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f}) :
    ∃ b : V → V → ℝ, (∀ u v, b u v = b v u) ∧
      (∀ y ∈ squaredEuclideanCone V, 0 ≤ ∑ u, ∑ v, b u v * y u v) ∧
      (∀ y : V → V → ℝ, (∀ u v, y u v = y v u) →
        (∀ u v, ρ u v ^ 2 ≤ y u v ∧ y u v ≤ D ^ 2 * ρ u v ^ 2) → ∑ u, ∑ v, b u v * y u v ≤ 0) ∧
      ∑ u, ∑ v, b u v * ρ u v ^ 2 < 0 := by
  classical
  have hρ := h.toIsPseudometric.nonneg
  let Ω := {p : V × V // p.1 ≠ p.2}
  -- the restriction to the pairs of different points
  let R : (V → V → ℝ) →ₗ[ℝ] Ω → ℝ :=
    { toFun := fun y p => y p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpos : ∀ p : Ω, 0 < ρ p.1.1 p.1.2 ^ 2 := fun p => pow_pos (h.pos p.2) 2
  have hDD : 1 < D ^ 2 := by nlinarith
  have hlt : ∀ p : Ω, ρ p.1.1 p.1.2 ^ 2 < D ^ 2 * ρ p.1.1 p.1.2 ^ 2 := fun p =>
    lt_mul_of_one_lt_left (hpos p) hDD
  let K : Set (Ω → ℝ) :=
    Set.pi Set.univ fun p => Set.Ioo (ρ p.1.1 p.1.2 ^ 2) (D ^ 2 * ρ p.1.1 p.1.2 ^ 2)
  let L : Set (Ω → ℝ) := R '' (squaredEuclideanCone V : Set (V → V → ℝ))
  have hKo : IsOpen K := isOpen_set_pi Set.finite_univ fun p _ => isOpen_Ioo
  have hKc : Convex ℝ K := convex_pi fun p _ => convex_Ioo _ _
  have hLc : Convex ℝ L := (squaredEuclideanCone V).convex.linear_image R
  have hdisj : Disjoint K L := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    -- finitely many strict inequalities hold also for some `t < D`
    have h1 : ∀ᶠ t in 𝓝[<] D, t < D ∧ 1 < t ∧
        ∀ p : Ω, y p.1.1 p.1.2 < t ^ 2 * ρ p.1.1 p.1.2 ^ 2 := by
      refine Filter.Eventually.and (eventually_mem_nhdsWithin (a := D) (s := Set.Iio D))
        (Filter.Eventually.and ?_ ?_)
      · exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hD1)
      · rw [Filter.eventually_all]
        intro p
        have h2 : Filter.Tendsto (fun t : ℝ => t ^ 2 * ρ p.1.1 p.1.2 ^ 2) (𝓝[<] D)
            (𝓝 (D ^ 2 * ρ p.1.1 p.1.2 ^ 2)) :=
          (((continuous_id.pow 2).mul continuous_const).tendsto D).mono_left nhdsWithin_le_nhds
        exact h2.eventually_const_lt (hx p trivial).2
    obtain ⟨t, htD, ht1, ht⟩ := h1.exists
    refine absurd (hD ((exists_isDEmbeddingOf_iff_mem_cone hρ ht1.le).2 ⟨y, hy, fun u v => ?_⟩))
      (not_le.2 htD)
    rcases eq_or_ne u v with rfl | huv
    · rw [self_of_mem_squaredEuclideanCone hy, h.self]
      simp
    · exact ⟨(hx ⟨(u, v), huv⟩ trivial).1.le, (ht ⟨(u, v), huv⟩).le⟩
  obtain ⟨f, s, hK, hL⟩ := geometric_hahn_banach_open hKc hKo hLc hdisj
  have hs : s ≤ 0 := by
    have := hL 0 ⟨0, Submodule.zero_mem _, map_zero R⟩
    rwa [map_zero] at this
  have hL0 : ∀ y ∈ squaredEuclideanCone V, 0 ≤ f (R y) := by
    intro y hy
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (s / f (R y))
    have h1 := hL (R ((n : ℝ) • y)) ⟨_, ?_, rfl⟩
    · rw [map_smul, map_smul, smul_eq_mul] at h1
      rw [div_lt_iff_of_neg hneg] at hn
      linarith
    · exact (squaredEuclideanCone V).smul_mem (Nat.cast_nonneg n) hy
  have hKle : ∀ x ∈ closure K, f x ≤ 0 := fun x hx =>
    (closure_minimal (fun y hy => (hK y hy).le) (isClosed_le f.continuous continuous_const) hx
      : f x ≤ s).trans hs
  have hclosure : closure K =
      Set.pi Set.univ fun p : Ω => Set.Icc (ρ p.1.1 p.1.2 ^ 2) (D ^ 2 * ρ p.1.1 p.1.2 ^ 2) := by
    rw [closure_pi_set]
    congr 1
    ext1 p
    exact closure_Ioo (hlt p).ne
  -- the coefficients
  let a : V → V → ℝ := fun u v => if huv : u ≠ v then f (Pi.single ⟨(u, v), huv⟩ 1) else 0
  have ha : ∀ y : V → V → ℝ, ∑ u, ∑ v, a u v * y u v = f (R y) := by
    intro y
    have h1 : f (R y) = ∑ p : Ω, y p.1.1 p.1.2 * f (Pi.single p 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (R y), map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 2
    have h2 : ∀ p : Ω, y p.1.1 p.1.2 * f (Pi.single p 1) = a p.1.1 p.1.2 * y p.1.1 p.1.2 := by
      rintro ⟨⟨u, v⟩, huv⟩
      have h3 : a u v = f (Pi.single ⟨(u, v), huv⟩ 1) := dite_eq_left huv
      rw [h3, mul_comm]
    rw [h1, Finset.sum_congr rfl fun p _ => h2 p,
      ← Fintype.sum_prod_type' (f := fun u v => a u v * y u v)]
    have h4 := Finset.sum_subtype_eq_sum_filter (s := univ) (p := fun p : V × V => p.1 ≠ p.2)
      (fun p : V × V => a p.1 p.2 * y p.1 p.2)
    rw [Finset.subtype_univ] at h4
    rw [h4]
    refine (Finset.sum_filter_of_ne (p := fun p : V × V => p.1 ≠ p.2) fun p _ hp hp' =>
      hp ?_).symm
    have h5 : a p.1 p.2 = 0 := dite_eq_right (not_not.2 hp')
    rw [h5, zero_mul]
  have hb : ∀ y : V → V → ℝ, (∀ u v, y u v = y v u) →
      ∑ u, ∑ v, (a u v + a v u) * y u v = 2 * f (R y) := by
    intro y hy
    simp only [add_mul, Finset.sum_add_distrib]
    rw [ha y, Finset.sum_comm (f := fun u v => a v u * y u v)]
    have h1 : ∑ v, ∑ u, a v u * y u v = f (R y) := by
      rw [← ha y]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hy]
    rw [h1, two_mul]
  refine ⟨fun u v => a u v + a v u, fun u v => add_comm _ _, fun y hy => ?_, fun y hy hy' => ?_, ?_⟩
  · rw [hb y (symm_of_mem_squaredEuclideanCone hy)]
    exact mul_nonneg zero_le_two (hL0 y hy)
  · rw [hb y hy]
    refine mul_nonpos_of_nonneg_of_nonpos zero_le_two (hKle _ ?_)
    rw [hclosure]
    exact fun p _ => hy' _ _
  · -- the middle of the interval is a positive multiple of `ρ²`
    have h1 : f (R (((1 + D ^ 2) / 2 : ℝ) • fun u v => ρ u v ^ 2)) < 0 := by
      refine (hK _ fun p _ => ?_).trans_le hs
      have h2 := hlt p
      change ρ p.1.1 p.1.2 ^ 2 < (1 + D ^ 2) / 2 * ρ p.1.1 p.1.2 ^ 2 ∧
        (1 + D ^ 2) / 2 * ρ p.1.1 p.1.2 ^ 2 < D ^ 2 * ρ p.1.1 p.1.2 ^ 2
      constructor <;> linarith
    rw [map_smul, map_smul, smul_eq_mul] at h1
    rw [hb _ fun u v => by rw [h.comm]]
    have h2 : 0 < (1 + D ^ 2) / 2 := by positivity
    linarith [neg_of_mul_neg_right h1 h2.le]

/-- **Exact lower bounds for the Euclidean distortion.** Let `(V, ρ)` be a finite metric space with
at least two points, and let `D` be the least number such that it has a Euclidean `D`-embedding.
There are weights `η, φ ≥ 0` on the pairs of points such that the ratio of the weighted sums of
squared distances is at least `D` for `ρ` and at most `1` for every Euclidean metric on `V`
(J. Matoušek, *Lectures on Discrete Geometry*, Proposition 15.5.2). -/
theorem IsMetric.exists_weights [Fintype V] [Nontrivial V] {ρ : V → V → ℝ} (h : IsMetric ρ)
    {D : ℝ} (hD : IsLeast
      {D : ℝ | ∃ (k : ℕ) (f : V → EuclideanSpace ℝ (Fin k)), IsDEmbeddingOf D ρ f} D) :
    ∃ η φ : V → V → ℝ, (∀ u v, 0 ≤ η u v ∧ η u v = η v u) ∧ (∀ u v, 0 ≤ φ u v ∧ φ u v = φ v u) ∧
      D ≤ distanceRatio η φ ρ ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E),
        distanceRatio η φ (fun u v => dist (f u) (f v)) ≤ 1 := by
  classical
  have hD1 : 1 ≤ D := by
    obtain ⟨_, _, hf⟩ := hD.1
    exact hf.one_le
  rcases hD1.eq_or_lt with rfl | hD1
  · -- for `D = 1` all weights are `1`
    refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => ⟨zero_le_one, rfl⟩,
      fun _ _ => ⟨zero_le_one, rfl⟩, ?_, fun f => ?_⟩
    · obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have h1 : 0 < sqSum (fun _ _ : V => (1 : ℝ)) ρ := by
        have h0 : ∀ u v, 0 ≤ (1 : ℝ) * ρ u v ^ 2 := fun u v => by positivity
        refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun v _ => h0 u v)
          ⟨u, Finset.mem_univ u, Finset.sum_pos' (fun v _ => h0 u v) ⟨v, Finset.mem_univ v, ?_⟩⟩
        have := h.pos huv
        positivity
      rw [distanceRatio, div_self h1.ne', Real.sqrt_one]
    · rw [distanceRatio, Real.sqrt_le_one]
      exact div_self_le_one _
  obtain ⟨b, hsymm, hcone, hbox, hneg⟩ := h.exists_separating hD1 hD.2
  let η : V → V → ℝ := fun u v => max (b u v) 0
  let φ : V → V → ℝ := fun u v => max (-b u v) 0
  have hη0 : ∀ u v, 0 ≤ η u v := fun u v => le_max_right _ _
  have hφ0 : ∀ u v, 0 ≤ φ u v := fun u v => le_max_right _ _
  have hsub : ∀ u v, η u v - φ u v = b u v := fun u v => max_zero_sub_eq_self (b u v)
  have hsum : ∀ y : V → V → ℝ, sqSum η y - sqSum φ y = ∑ u, ∑ v, b u v * y u v ^ 2 := fun y => by
    simp only [sqSum, ← Finset.sum_sub_distrib, ← sub_mul, hsub]
  have hEuclid : ∀ σ : V → V → ℝ, (fun u v => σ u v ^ 2) ∈ squaredEuclideanCone V →
      sqSum φ σ ≤ sqSum η σ := by
    intro σ hσ
    rw [← sub_nonneg, hsum]
    exact hcone _ hσ
  -- the choice of an element of the box where the functional is largest
  have hmain : D ^ 2 * sqSum η ρ ≤ sqSum φ ρ := by
    have h1 := hbox (fun u v => if 0 ≤ b u v then D ^ 2 * ρ u v ^ 2 else ρ u v ^ 2)
      (fun u v => by rw [hsymm u v, h.comm u v]) fun u v => by
        have h2 : ρ u v ^ 2 ≤ D ^ 2 * ρ u v ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
        split_ifs
        · exact ⟨h2, le_rfl⟩
        · exact ⟨le_rfl, h2⟩
    have h3 : (∑ u, ∑ v, b u v * if 0 ≤ b u v then D ^ 2 * ρ u v ^ 2 else ρ u v ^ 2) =
        D ^ 2 * sqSum η ρ - sqSum φ ρ := by
      simp only [sqSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h4 : 0 ≤ b u v
      · simp only [η, φ, h4, ite_true, max_eq_left h4, max_eq_right (neg_nonpos.2 h4)]
        ring
      · have h5 : b u v ≤ 0 := (not_le.1 h4).le
        simp only [η, φ, h4, ite_false, max_eq_right h5, max_eq_left (neg_nonneg.2 h5)]
        ring
    rw [h3] at h1
    linarith
  have hηρ : 0 < sqSum η ρ := by
    refine (sqSum_nonneg hη0 ρ).lt_of_ne' fun h0 => ?_
    -- the weights `η` vanish, and then also the weights `φ`
    have hzero : ∀ {θ y : V → V → ℝ}, (∀ u v, 0 ≤ θ u v) → sqSum θ y ≤ 0 →
        ∀ u v, θ u v * y u v ^ 2 = 0 := by
      intro θ y hθ hy u v
      have h1 : ∀ u v, 0 ≤ θ u v * y u v ^ 2 := fun u v => mul_nonneg (hθ u v) (sq_nonneg _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ => h1 u v).1
        (le_antisymm hy (sqSum_nonneg hθ y)) u (Finset.mem_univ u)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h1 u v).1 h2 v (Finset.mem_univ v)
    have hη1 : ∀ u v, u ≠ v → η u v = 0 := fun u v huv =>
      (mul_eq_zero.1 (hzero hη0 h0.le u v)).resolve_right (pow_pos (h.pos huv) 2).ne'
    have h1 := hEuclid _ (dist_sq_mem_squaredEuclideanCone fun u : V =>
      EuclideanSpace.single u (1 : ℝ))
    have h2 : sqSum η (fun u v => dist (EuclideanSpace.single u (1 : ℝ))
        (EuclideanSpace.single v (1 : ℝ))) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rcases eq_or_ne u v with rfl | huv
        · simp
        · rw [hη1 u v huv, zero_mul]
    rw [h2] at h1
    have hφ1 : ∀ u v, u ≠ v → φ u v = 0 := fun u v huv => by
      refine (mul_eq_zero.1 (hzero hφ0 h1 u v)).resolve_right (pow_ne_zero 2 (dist_ne_zero.2 ?_))
      intro h3
      have h4 := congr_arg (fun x : EuclideanSpace ℝ V => x u) h3
      simp [huv] at h4
    refine hneg.ne (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_)
    rcases eq_or_ne u v with rfl | huv
    · simp [h.self]
    · rw [← hsub, hη1 u v huv, hφ1 u v huv, sub_self, zero_mul]
  refine ⟨η, φ, fun u v => ⟨hη0 u v, ?_⟩, fun u v => ⟨hφ0 u v, ?_⟩, ?_, fun f => ?_⟩
  · simp only [η, hsymm u v]
  · simp only [φ, hsymm u v]
  · refine Real.le_sqrt_of_sq_le ?_
    rwa [le_div_iff₀ hηρ]
  · rw [distanceRatio, Real.sqrt_le_one]
    exact div_le_one_of_le₀ (hEuclid _ (dist_sq_mem_squaredEuclideanCone f)) (sqSum_nonneg hη0 _)

end TopComb.MetricEmbeddings
