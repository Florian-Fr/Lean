module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# The stable norm

An invariant pseudometric `d` on an abelian group `G` is the same as a seminorm `p` on the group
(`AddGroupSeminorm G`): `p g = d (0, g)`. The limit of `p (n • g) / n` exists for every `g`
(`tendsto_stableLimit`), by Fekete's lemma.

Let `G` be a lattice `L` in a finite-dimensional real vector space `V`. Then the limit is the
restriction of a unique seminorm on `V` (`existsUnique_stableNorm`), the **stable norm**
`stableNorm p` of `p`. The seminorm `p` differs from its stable norm by less than every multiple of
the norm of `V`, up to a constant (`exists_abs_sub_stableNorm_le`):

`stableNorm p g ≤ p g ≤ stableNorm p g + ε * ‖g‖ + C`.

The proof extends `p` to `V` by a map `r : V → L` that moves all points by at most a constant. The
function `p ∘ r` is subadditive up to a constant, so `p (r (k • x)) / k` converges for every
`x : V`. The convergence is uniform on the unit ball, because it is so on a finite net.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 8.5.1
-/

@[expose] public section

open Filter Module Set Topology Metric

namespace TopComb.PeriodicMetrics

/-! ### The limit on the group -/

section Group

variable {G : Type*} [AddCommGroup G] (p : AddGroupSeminorm G)

/-- The seminorm of an invariant pseudometric `m` on an abelian group: the distance from `0`. -/
def ofInvariantDist (m : PseudoMetricSpace G)
    (h : ∀ a b c : G, m.dist (a + b) (a + c) = m.dist b c) : AddGroupSeminorm G where
  toFun g := m.dist 0 g
  map_zero' := m.dist_self 0
  add_le' a b := by
    have h1 := h a 0 b
    rw [add_zero] at h1
    exact (m.dist_triangle 0 a (a + b)).trans_eq (by rw [h1])
  neg' a := by
    have h1 := h a 0 (-a)
    rw [add_zero, add_neg_cancel] at h1
    rw [← h1, m.dist_comm]

@[simp]
theorem ofInvariantDist_apply (m : PseudoMetricSpace G)
    (h : ∀ a b c : G, m.dist (a + b) (a + c) = m.dist b c) (g : G) :
    ofInvariantDist m h g = m.dist 0 g := rfl

theorem ofInvariantDist_sub (m : PseudoMetricSpace G)
    (h : ∀ a b c : G, m.dist (a + b) (a + c) = m.dist b c) (g g' : G) :
    ofInvariantDist m h (g' - g) = m.dist g g' := by
  have h1 := h g 0 (g' - g)
  rw [add_zero, add_sub_cancel] at h1
  exact h1.symm

theorem map_nsmul_le (n : ℕ) (g : G) : p (n • g) ≤ n * p g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_one_mul]
    exact (map_add_le_add p _ _).trans (add_le_add_left ih _)

theorem subadditive_nsmul (g : G) : Subadditive fun n : ℕ ↦ p (n • g) := fun m n ↦ by
  simpa only [add_nsmul] using map_add_le_add p (m • g) (n • g)

theorem bddBelow_nsmul_div (g : G) : BddBelow (range fun n : ℕ ↦ p (n • g) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (apply_nonneg p _) n.cast_nonneg⟩

/-- The limit of `p (n • g) / n`, for a seminorm `p` on an abelian group. -/
noncomputable def stableLimit (g : G) : ℝ := (subadditive_nsmul p g).lim

/-- **The limit of `p (n • g) / n` exists.** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 8.5.1.) -/
theorem tendsto_stableLimit (g : G) :
    Tendsto (fun n : ℕ ↦ p (n • g) / n) atTop (𝓝 (stableLimit p g)) :=
  (subadditive_nsmul p g).tendsto_lim (bddBelow_nsmul_div p g)

theorem stableLimit_nonneg (g : G) : 0 ≤ stableLimit p g :=
  ge_of_tendsto' (tendsto_stableLimit p g) fun n ↦ div_nonneg (apply_nonneg p _) n.cast_nonneg

theorem stableLimit_le_div {n : ℕ} (hn : n ≠ 0) (g : G) : stableLimit p g ≤ p (n • g) / n :=
  (subadditive_nsmul p g).lim_le_div (bddBelow_nsmul_div p g) hn

/-- The limit is at most the seminorm itself. -/
theorem stableLimit_le (g : G) : stableLimit p g ≤ p g := by
  simpa using stableLimit_le_div p one_ne_zero g

/-- Two seminorms with bounded difference have the same limit. -/
theorem stableLimit_congr {p q : AddGroupSeminorm G} {C : ℝ} (h : ∀ g, |p g - q g| ≤ C) :
    stableLimit p = stableLimit q := by
  funext g
  refine tendsto_nhds_unique (tendsto_stableLimit p g) ?_
  have h0 : Tendsto (fun n : ℕ ↦ p (n • g) / n - q (n • g) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (h _) n.cast_nonneg
  simpa using h0.add (tendsto_stableLimit q g)

end Group

/-! ### Lattices -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A seminorm on a finite-dimensional space is bounded by a multiple of the norm. -/
theorem exists_seminorm_le_mul_norm (N : Seminorm ℝ V) : ∃ C : ℝ, 0 < C ∧ ∀ x, N x ≤ C * ‖x‖ := by
  let b := finBasis ℝ V
  have h (i) : ∃ K : ℝ, 0 < K ∧ ∀ x, |b.repr x i| ≤ K * ‖x‖ := by
    obtain ⟨K, hK, h⟩ := (LinearMap.toContinuousLinearMap (b.coord i)).bound
    exact ⟨K, hK, h⟩
  choose K hK hb using h
  refine ⟨∑ i, K i * N (b i) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK i).le (apply_nonneg N _)) one_pos, fun x ↦ ?_⟩
  calc N x = N (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, N (b.repr x i • b i) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ ≤ ∑ i, K i * N (b i) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [map_smul_eq_mul, Real.norm_eq_abs, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (hb i x) (apply_nonneg N _)
    _ ≤ (∑ i, K i * N (b i) + 1) * ‖x‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

theorem continuous_seminorm (N : Seminorm ℝ V) : Continuous N := by
  obtain ⟨C, hC, h⟩ := exists_seminorm_le_mul_norm N
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub N x y).trans (h _)

variable {L : Submodule ℤ V} [DiscreteTopology L]

/-- An additive seminorm on a lattice is bounded by a multiple of the norm of the space. -/
theorem exists_le_mul_norm (p : AddGroupSeminorm L) : ∃ C : ℝ, 0 < C ∧ ∀ g, p g ≤ C * ‖g‖ := by
  let b := Module.Free.chooseBasis ℤ L
  have hz (n : ℤ) (g : L) : p (n • g) ≤ |(n : ℝ)| * p g := by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using map_nsmul_le p k g
    · simpa using map_nsmul_le p k g
  have h0 := ZLattice.normBound_pos b
  refine ⟨∑ i, (ZLattice.normBound b)⁻¹ * p (b i) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_pos.2 h0).le (apply_nonneg p _)) one_pos,
    fun g ↦ ?_⟩
  calc p g = p (∑ i, b.repr g i • b i) := by rw [b.sum_repr]
    _ ≤ ∑ i, p (b.repr g i • b i) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ ≤ ∑ i, (ZLattice.normBound b)⁻¹ * p (b i) * ‖g‖ := Finset.sum_le_sum fun i _ ↦ by
        refine (hz _ _).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ZLattice.abs_repr_le b g i)
          (apply_nonneg p _)
    _ ≤ (∑ i, (ZLattice.normBound b)⁻¹ * p (b i) + 1) * ‖g‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g)

/-- The number of points of a lattice in a bounded set is finite. -/
theorem finite_norm_le (R : ℝ) : {g : L | ‖g‖ ≤ R}.Finite := by
  have h : ((closedBall (0 : V) R) ∩ (L : Set V)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
      (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
  refine Finite.of_finite_image (f := ((↑) : L → V)) (h.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨by simpa using hg, g.2⟩

variable [IsZLattice ℝ L]

variable (L) in
/-- There is a map from `V` to the lattice `L` that fixes the points of `L` and moves all points by
at most a constant. -/
theorem exists_rounding :
    ∃ (r : V → L) (D : ℝ), 0 ≤ D ∧ (∀ x, ‖(r x : V) - x‖ ≤ D) ∧ ∀ g : L, r g = g := by
  let b := Module.Free.chooseBasis ℤ L
  let β := b.ofZLatticeBasis ℝ L
  have hβ : Submodule.span ℤ (range β) = L := b.ofZLatticeBasis_span ℝ
  refine ⟨fun x ↦ ⟨ZSpan.floor β x, hβ.le (ZSpan.floor β x).2⟩, ∑ i, ‖β i‖,
    Finset.sum_nonneg fun i _ ↦ norm_nonneg _,
    fun x ↦ ?_, fun g ↦ Subtype.ext (ZSpan.floor_eq_self_of_mem β _ (hβ.ge g.2))⟩
  rw [norm_sub_rev]
  exact ZSpan.norm_fract_le β x

variable (p : AddGroupSeminorm L)

omit [IsZLattice ℝ L] in
private theorem exists_seminorm_aux {r : V → L} {D : ℝ} (hD : ∀ x, ‖(r x : V) - x‖ ≤ D)
    (hr : ∀ g : L, r g = g) :
    ∃ N : Seminorm ℝ V, ∀ x, Tendsto (fun k : ℕ ↦ p (r ((k : ℝ) • x)) / k) atTop (𝓝 (N x)) := by
  obtain ⟨C, hC, hp⟩ := exists_le_mul_norm p
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hsub (g h : L) : p g ≤ p h + C * ‖(g : V) - h‖ := by
    have h1 : p g ≤ p h + p (g - h) := by simpa using map_add_le_add p h (g - h)
    exact h1.trans (add_le_add_right (hp (g - h)) _)
  -- `p ∘ r` is Lipschitz, subadditive and symmetric up to constants
  have hlip (x y : V) : p (r x) ≤ p (r y) + C * (‖x - y‖ + 2 * D) := by
    refine (hsub _ (r y)).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC.le) _)
    have : (r x : V) - r y = (r x - x) + (x - y) - (r y - y) := by abel
    rw [this]
    linarith [norm_sub_le ((r x : V) - x + (x - y)) (r y - y), norm_add_le ((r x : V) - x) (x - y),
      hD x, hD y]
  have hadd (x y : V) : p (r (x + y)) ≤ p (r x) + p (r y) + C * (3 * D) := by
    have h1 := hsub (r (x + y)) (r x + r y)
    have h2 : ‖(r (x + y) : V) - (r x + r y : L)‖ ≤ 3 * D := by
      have : (r (x + y) : V) - (r x + r y : L) = (r (x + y) - (x + y)) - (r x - x) - (r y - y) := by
        push_cast; abel
      rw [this]
      linarith [norm_sub_le ((r (x + y) : V) - (x + y) - (r x - x)) (r y - y),
        norm_sub_le ((r (x + y) : V) - (x + y)) (r x - x), hD x, hD y, hD (x + y)]
    linarith [map_add_le_add p (r x) (r y), mul_le_mul_of_nonneg_left h2 hC.le]
  have hneg (x : V) : p (r (-x)) ≤ p (r x) + C * (2 * D) := by
    have h1 := hsub (r (-x)) (-r x)
    have h2 : ‖(r (-x) : V) - (-r x : L)‖ ≤ 2 * D := by
      have : (r (-x) : V) - (-r x : L) = (r (-x) - -x) + (r x - x) := by push_cast; abel
      rw [this]
      linarith [norm_add_le ((r (-x) : V) - -x) (r x - x), hD x, hD (-x)]
    rw [map_neg_eq_map] at h1
    linarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hconst (K : ℝ) : Tendsto (fun k : ℕ ↦ K / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  -- the limit exists
  have hlim (x : V) : ∃ l, Tendsto (fun k : ℕ ↦ p (r ((k : ℝ) • x)) / k) atTop (𝓝 l) := by
    have hs : Subadditive fun k : ℕ ↦ p (r ((k : ℝ) • x)) + C * (3 * D) := fun m n ↦ by
      have := hadd ((m : ℝ) • x) ((n : ℝ) • x)
      rw [← add_smul] at this
      push_cast
      linarith
    have h1 := hs.tendsto_lim ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (add_nonneg (apply_nonneg p _) (by positivity)) n.cast_nonneg⟩
    refine ⟨hs.lim, ?_⟩
    simpa [add_div] using h1.sub (hconst (C * (3 * D)))
  choose N hN using hlim
  have hNzero : N 0 = 0 := by
    refine tendsto_nhds_unique (hN 0) ?_
    have : r 0 = 0 := by simpa using hr 0
    simp [this]
  have hNadd (x y : V) : N (x + y) ≤ N x + N y := by
    have h := ((hN x).add (hN y)).add (hconst (C * (3 * D)))
    rw [add_zero] at h
    refine le_of_tendsto_of_tendsto' (hN (x + y)) h fun k ↦ ?_
    rw [← add_div, ← add_div, smul_add]
    exact div_le_div_of_nonneg_right (hadd _ _) k.cast_nonneg
  have hNneg (x : V) : N (-x) ≤ N x := by
    have h := (hN x).add (hconst (C * (2 * D)))
    rw [add_zero] at h
    refine le_of_tendsto_of_tendsto' (hN (-x)) h fun k ↦ ?_
    rw [← add_div, smul_neg]
    exact div_le_div_of_nonneg_right (hneg _) k.cast_nonneg
  have hNpos (t : ℝ) (ht : 0 < t) (x : V) : N (t • x) = t * N x := by
    have hj : Tendsto (fun k : ℕ ↦ ⌊(k : ℝ) * t⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
    have h1 : Tendsto (fun k : ℕ ↦ ((⌊(k : ℝ) * t⌋₊ : ℕ) : ℝ) / k) atTop (𝓝 t) := by
      have := (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun k ↦ ?_
      simp [mul_comm]
    have h2 : Tendsto (fun k : ℕ ↦ p (r ((⌊(k : ℝ) * t⌋₊ : ℝ) • x)) / k) atTop (𝓝 (t * N x)) := by
      refine (h1.mul ((hN x).comp hj)).congr' ?_
      filter_upwards [hj.eventually_ne_atTop 0] with k hk
      have hk' : ((⌊(k : ℝ) * t⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk
      simp only [Function.comp_apply]
      field_simp
    have hd (k : ℕ) : ‖(k : ℝ) • t • x - (⌊(k : ℝ) * t⌋₊ : ℝ) • x‖ ≤ ‖x‖ := by
      rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg x) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [Nat.floor_le (mul_nonneg k.cast_nonneg ht.le)]
      · linarith [Nat.lt_floor_add_one ((k : ℝ) * t)]
    refine le_antisymm ?_ ?_
    · have h := h2.add (hconst (C * (‖x‖ + 2 * D)))
      rw [add_zero] at h
      refine le_of_tendsto_of_tendsto' (hN (t • x)) h fun k ↦ ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ((hlip _ ((⌊(k : ℝ) * t⌋₊ : ℝ) • x)).trans ?_) k.cast_nonneg
      gcongr
      exact hd k
    · have h := (hN (t • x)).add (hconst (C * (‖x‖ + 2 * D)))
      rw [add_zero] at h
      refine le_of_tendsto_of_tendsto' h2 h fun k ↦ ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ((hlip _ ((k : ℝ) • t • x)).trans ?_) k.cast_nonneg
      gcongr
      rw [norm_sub_rev]
      exact hd k
  have hNsmul (t : ℝ) (x : V) : N (t • x) = ‖t‖ * N x := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : N (t • x) = N ((-t) • x) := le_antisymm
        (by simpa using hNneg ((-t) • x)) (by simpa using hNneg (t • x))
      rw [h1, hNpos _ (neg_pos.2 ht), Real.norm_eq_abs, abs_of_neg ht]
    · simp [hNzero]
    · rw [hNpos t ht, Real.norm_eq_abs, abs_of_pos ht]
  exact ⟨Seminorm.of N hNadd hNsmul, hN⟩

/-- **The stable norm.** For a seminorm `p` on a lattice `L` in `V` there is a unique seminorm on
`V` whose value at every `g ∈ L` is the limit of `p (n • g) / n`. (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Proposition 8.5.3.) -/
theorem existsUnique_stableNorm : ∃! N : Seminorm ℝ V,
    ∀ g : L, Tendsto (fun n : ℕ ↦ p (n • g) / n) atTop (𝓝 (N g)) := by
  obtain ⟨r, D, hD0, hD, hr⟩ := exists_rounding L
  obtain ⟨N, hN⟩ := exists_seminorm_aux p hD hr
  refine ⟨N, fun g ↦ (hN g).congr fun n ↦ ?_, fun N' hN' ↦ ?_⟩
  · have h : (n : ℝ) • (g : V) = ((n • g : L) : V) := by
      push_cast; exact Nat.cast_smul_eq_nsmul ℝ n _
    rw [h, hr]
  have hL (g : L) : N' g = N g := by
    refine tendsto_nhds_unique (hN' g) ((hN g).congr fun n ↦ ?_)
    have h : (n : ℝ) • (g : V) = ((n • g : L) : V) := by
      push_cast; exact Nat.cast_smul_eq_nsmul ℝ n _
    rw [h, hr]
  -- a seminorm on `V` is determined by its values on `L`
  have key (M : Seminorm ℝ V) (x : V) :
      Tendsto (fun k : ℕ ↦ M (r ((k : ℝ) • x)) / k) atTop (𝓝 (M x)) := by
    obtain ⟨C, hC, h⟩ := exists_seminorm_le_mul_norm M
    have h0 : Tendsto (fun k : ℕ ↦ M (r ((k : ℝ) • x)) / k - M x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C * D))
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : M (r ((k : ℝ) • x)) / k - M x = (M (r ((k : ℝ) • x)) - M ((k : ℝ) • x)) / k := by
        rw [map_smul_eq_mul, Real.norm_natCast]
        field_simp
      rw [h1, norm_div, Real.norm_natCast, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ((abs_sub_map_le_sub M _ _).trans ((h _).trans ?_)) hk'.le
      exact mul_le_mul_of_nonneg_left (hD _) hC.le
    simpa using h0.add_const (M x)
  ext x
  exact tendsto_nhds_unique (key N' x) ((key N x).congr fun k ↦ by rw [hL])

/-- The **stable norm** of a seminorm `p` on a lattice `L` in `V`: the unique seminorm on `V` whose
value at `g ∈ L` is the limit of `p (n • g) / n`. -/
noncomputable def stableNorm : Seminorm ℝ V := (existsUnique_stableNorm p).choose

theorem tendsto_stableNorm (g : L) :
    Tendsto (fun n : ℕ ↦ p (n • g) / n) atTop (𝓝 (stableNorm p g)) :=
  (existsUnique_stableNorm p).choose_spec.1 g

theorem eq_stableNorm {N : Seminorm ℝ V}
    (h : ∀ g : L, Tendsto (fun n : ℕ ↦ p (n • g) / n) atTop (𝓝 (N g))) : N = stableNorm p :=
  (existsUnique_stableNorm p).choose_spec.2 N h

theorem stableNorm_coe (g : L) : stableNorm p g = stableLimit p g :=
  tendsto_nhds_unique (tendsto_stableNorm p g) (tendsto_stableLimit p g)

/-- A seminorm with the values of `stableLimit p` on the lattice is the stable norm. -/
theorem eq_stableNorm_of_forall_eq {N : Seminorm ℝ V} (h : ∀ g : L, N g = stableLimit p g) :
    N = stableNorm p :=
  eq_stableNorm p fun g ↦ h g ▸ tendsto_stableLimit p g

/-- The stable norm is at most the seminorm. -/
theorem stableNorm_le (g : L) : stableNorm p g ≤ p g :=
  (stableNorm_coe p g).trans_le (stableLimit_le p g)

/-- Seminorms with bounded difference have the same stable norm. -/
theorem stableNorm_congr {p q : AddGroupSeminorm L} {C : ℝ} (h : ∀ g, |p g - q g| ≤ C) :
    stableNorm p = stableNorm q :=
  eq_stableNorm_of_forall_eq q fun g ↦ by rw [stableNorm_coe, stableLimit_congr h]

/-- For a map `r : V → L` that moves all points by at most a constant, `p (r (k • x)) / k` converges
to the stable norm of `x`. -/
theorem tendsto_rounding_stableNorm {r : V → L} {D : ℝ} (hD : ∀ x, ‖(r x : V) - x‖ ≤ D)
    (hr : ∀ g : L, r g = g) (x : V) :
    Tendsto (fun k : ℕ ↦ p (r ((k : ℝ) • x)) / k) atTop (𝓝 (stableNorm p x)) := by
  obtain ⟨N, hN⟩ := exists_seminorm_aux p hD hr
  rw [← eq_stableNorm p (N := N) fun g ↦ (hN g).congr fun n ↦ ?_]
  · exact hN x
  · have h : (n : ℝ) • (g : V) = ((n • g : L) : V) := by
      push_cast; exact Nat.cast_smul_eq_nsmul ℝ n _
    rw [h, hr]

/-- **The seminorm and its stable norm are asymptotically equal**, with an error that is small
compared to the norm of `V`: for every `ε > 0` there is a constant `C` with
`p g ≤ stableNorm p g + ε * ‖g‖ + C` for all `g ∈ L`. The other inequality is `stableNorm_le`. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.4 and Remark 8.5.6.)
-/
theorem exists_le_stableNorm_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, p g ≤ stableNorm p g + ε * ‖g‖ + C := by
  obtain ⟨r, D, hD0, hD, hr⟩ := exists_rounding L
  obtain ⟨C₁, hC₁, hp⟩ := exists_le_mul_norm p
  obtain ⟨C₂, hC₂, hN⟩ := exists_seminorm_le_mul_norm (stableNorm p)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (C₁ + C₂) * δ ≤ ε / 2 :=
    ⟨ε / 2 / (C₁ + C₂), by positivity, by field_simp; rfl⟩
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : V) 1).finite_cover_balls hδ
  -- for large `k` the estimate holds at the points of the net
  have hev : ∀ᶠ k : ℕ in atTop, ∀ x ∈ t, p (r ((k : ℝ) • x)) / k < stableNorm p x + ε / 2 :=
    (ht.eventually_all).2 fun x _ ↦
      (tendsto_rounding_stableNorm p hD hr x).eventually_lt_const (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨ε * (K + 2) + C₁ * D, by positivity, fun g ↦ ?_⟩
  -- `g = k • y` with `‖y‖ ≤ 1` and `K ≤ k ≤ ‖g‖ + K + 2`
  let k : ℕ := ⌈‖g‖⌉₊ + K + 1
  have hk0 : (0 : ℝ) < k := by positivity
  have hkg : ‖g‖ ≤ k := by
    have : (⌈‖g‖⌉₊ : ℝ) ≤ k := by simp only [k]; push_cast; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    exact (Nat.le_ceil _).trans this
  have hkle : (k : ℝ) ≤ ‖g‖ + K + 2 := by
    have := (Nat.ceil_lt_add_one (norm_nonneg g)).le
    simp only [k]; push_cast; linarith
  let y : V := (k : ℝ)⁻¹ • (g : V)
  have hy : (k : ℝ) • y = g := smul_inv_smul₀ hk0.ne' _
  have hy1 : y ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hk0,
      mul_one]
    exact hkg
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy1)
  rw [mem_ball, dist_eq_norm] at hxy
  have h1 : p (r ((k : ℝ) • x)) ≤ k * (stableNorm p x + ε / 2) := by
    have := (hK k (by omega) x hx).le
    rwa [div_le_iff₀' hk0] at this
  have hgx : ‖(g : V) - (k : ℝ) • x‖ ≤ k * δ := by
    rw [← hy, ← smul_sub, norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left hxy.le hk0.le
  have h2 : p g ≤ p (r ((k : ℝ) • x)) + C₁ * (k * δ + D) := by
    have h3 : p g ≤ p (r ((k : ℝ) • x)) + p (g - r ((k : ℝ) • x)) := by
      simpa using map_add_le_add p (r ((k : ℝ) • x)) (g - r ((k : ℝ) • x))
    refine h3.trans (add_le_add_right ((hp _).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)) _)
    have h4 : ((g - r ((k : ℝ) • x) : L) : V) =
        ((g : V) - (k : ℝ) • x) - (r ((k : ℝ) • x) - (k : ℝ) • x) := by push_cast; abel
    change ‖((g - r ((k : ℝ) • x) : L) : V)‖ ≤ _
    rw [h4]
    exact (norm_sub_le _ _).trans (add_le_add hgx (hD _))
  have h5 : k * stableNorm p x ≤ stableNorm p g + C₂ * (k * δ) := by
    have h6 : (k : ℝ) * stableNorm p x = stableNorm p ((k : ℝ) • x) := by
      rw [map_smul_eq_mul, Real.norm_natCast]
    have h7 := (le_abs_self _).trans (abs_sub_map_le_sub (stableNorm p) ((k : ℝ) • x) g)
    have h8 := hN ((k : ℝ) • x - g)
    rw [norm_sub_rev] at h8
    rw [h6]
    linarith [mul_le_mul_of_nonneg_left hgx hC₂.le]
  have h9 : (k : ℝ) * ((C₁ + C₂) * δ) ≤ k * (ε / 2) := mul_le_mul_of_nonneg_left hδε hk0.le
  have h10 : ε * k ≤ ε * (‖g‖ + K + 2) := mul_le_mul_of_nonneg_left hkle hε.le
  linarith

/-- The difference of a seminorm and its stable norm is small compared to the norm: for every
`ε > 0` it is at most `ε * ‖g‖` for all `g ∈ L` outside of a ball. -/
theorem exists_abs_sub_stableNorm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ g : L, R ≤ ‖g‖ → |p g - stableNorm p g| ≤ ε * ‖g‖ := by
  obtain ⟨C, hC, h⟩ := exists_le_stableNorm_add p (half_pos hε)
  refine ⟨2 * C / ε + 1, by positivity, fun g hg ↦ ?_⟩
  have h1 : C ≤ ε / 2 * ‖g‖ := by
    have : 2 * C / ε ≤ ‖g‖ := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  rw [abs_of_nonneg (sub_nonneg.2 (stableNorm_le p g))]
  linarith [h g]

/-- `(p g - stableNorm p g) / ‖g‖` tends to zero for `g → ∞` in the lattice. -/
theorem tendsto_sub_stableNorm_div_norm :
    Tendsto (fun g : L ↦ (p g - stableNorm p g) / ‖g‖) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨R, hR, h⟩ := exists_abs_sub_stableNorm_le p (half_pos hε)
  refine (finite_norm_le R).subset fun g hg ↦ ?_
  by_contra hgR
  rw [mem_ofPred_eq, not_le] at hgR
  refine hg ?_
  have h0 : 0 < ‖g‖ := hR.trans hgR
  rw [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_norm, div_lt_iff₀ h0]
  linarith [h g hgR.le, mul_pos hε h0]

/-! ### When the stable norm is a norm -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A seminorm on `V` that is positive outside of `0` is bounded below by a multiple of the norm. -/
theorem exists_mul_norm_le {N : Seminorm ℝ V} (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (continuous_seminorm N).continuousOn
  have h0 : 0 < N x₀ := lt_of_le_of_ne (apply_nonneg N _) fun h ↦ by
    have := hN x₀ h.symm
    simp [this] at hx₀
  refine ⟨N x₀, h0, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : N x₀ ≤ N (‖x‖⁻¹ • x) := hmin (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, norm_norm, le_inv_mul_iff₀ hx'] at h1
  linarith

/-- **If the stable norm is a norm, then `p g / stableNorm p g → 1`** for `g → ∞` in the lattice.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.4 (1).) -/
theorem exists_abs_div_stableNorm_sub_one_le (hN : ∀ x, stableNorm p x = 0 → x = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℝ, ∀ g : L, R ≤ stableNorm p g → |p g / stableNorm p g - 1| ≤ ε := by
  obtain ⟨c, hc, h⟩ := exists_mul_norm_le hN
  obtain ⟨C, hC, hCN⟩ := exists_seminorm_le_mul_norm (stableNorm p)
  obtain ⟨R, hR, h'⟩ := exists_abs_sub_stableNorm_le p (mul_pos hε hc)
  refine ⟨C * R, fun g hg ↦ ?_⟩
  have h0 : 0 < stableNorm p g := (mul_pos hC hR).trans_le hg
  have h1 : R ≤ ‖g‖ := le_of_mul_le_mul_left (hg.trans (hCN g)) hC
  rw [div_sub_one h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0]
  refine (h' g h1).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) hε.le

end TopComb.PeriodicMetrics
