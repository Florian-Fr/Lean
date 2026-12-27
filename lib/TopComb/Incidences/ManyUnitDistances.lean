module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.Incidences.CircleArcs
public import TopComb.Incidences.MaximumUnitDistances
public import TopComb.NumberTheory.PrimesInProgressions
public import TopComb.NumberTheory.SumsOfTwoSquares

@[expose] public section

/-!
# Many unit distances

Lower bounds for the largest number `U(n)` of unit distances between `n` points in the plane. They
are due to P. Erdős.

* `TopComb.Incidences.ncard_mul_sq_le_maxUnitDistances`: if `4 M ≤ s²` and `M` is a sum of the
  squares of two integers in `R` ways, then `U(s²) ≥ R s² / 8`, from the square grid.
* `TopComb.Incidences.eventually_rpow_le_maxUnitDistances`: for `c < log 2` and all large `n`,
  `U(n) ≥ n^(1 + c / log log n)`, with natural logarithms.
* `TopComb.Incidences.exists_forall_rpow_le_maxUnitDistances`: there is a constant `c > 0` with
  `U(n) ≥ n^(1 + c / log log n)` for all `n ≥ 4`.
* `TopComb.Incidences.lt_maxUnitDistances`: `U(n) > n` for `n ≥ 4`.

For the second statement `M` is the product of `r` primes of the form `4 k + 1`, which has at least
`2^r` representations. By the prime number theorem for arithmetic progressions there are `r` such
primes below `r^(1 + δ)`, so that `r` can be chosen of order `log n / log log n`.

## References

* P. Erdős, *On sets of distances of n points*, Amer. Math. Monthly 53 (1946), 248–250.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 4.2.2.
-/

noncomputable section

open Filter Finset Topology

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The square grid -/

/-- **Unit distances in a grid**: let `M` be a sum of the squares of two integers in `R` ways, and
let `4 M ≤ s²`. In the grid of `s²` points with integral coordinates at least `R s² / 8` pairs have
the distance `√M`, hence `R s² ≤ 8 U(s²)`. -/
theorem ncard_mul_sq_le_maxUnitDistances {M s : ℕ} (hM : 0 < M) (h : 4 * M ≤ s ^ 2) :
    {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = M}.ncard * s ^ 2 ≤ 8 * maxUnitDistances (s ^ 2) := by
  classical
  let pt : ℤ × ℤ ↪ ℝ² := ⟨fun q => !₂[(q.1 : ℝ), (q.2 : ℝ)], fun q q' h => by
    have h0 : (q.1 : ℝ) = q'.1 := congrArg (fun x : ℝ² => x 0) h
    have h1 : (q.2 : ℝ) = q'.2 := congrArg (fun x : ℝ² => x 1) h
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)⟩
  let G : Finset (ℤ × ℤ) := Ico (0 : ℤ) s ×ˢ Ico (0 : ℤ) s
  let P : Finset ℝ² := G.map pt
  have hP : #P = s ^ 2 := by simp [P, G, sq]
  have hr : (0 : ℝ) < √M := Real.sqrt_pos.2 (by exact_mod_cast hM)
  set R := (finite_sq_add_sq M).toFinset with hR
  have hmem {q : ℤ × ℤ} (hq : q ∈ R) : q.1 ^ 2 + q.2 ^ 2 = M :=
    ((finite_sq_add_sq M).mem_toFinset).1 hq
  rw [Set.ncard_eq_toFinset_card _ (finite_sq_add_sq M), ← hR]
  -- the points of the grid whose translates by `q` lie in the grid
  let J (x : ℤ) : Finset ℤ := Ico (max 0 (-x)) (min s (s - x))
  have hJ {x : ℤ} (hx : 4 * x ^ 2 ≤ (s : ℤ) ^ 2) : s ≤ 2 * #(J x) := by
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' (by linarith : (2 * x) ^ 2 ≤ (s : ℤ) ^ 2) (by positivity)
    rw [Int.card_Ico]
    omega
  have h1 : #R * s ^ 2 ≤ 4 * #(R.sigma fun q => J q.1 ×ˢ J q.2) := by
    rw [card_sigma, mul_sum, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun q hq => ?_
    have hq := hmem hq
    have h' : (4 * M : ℤ) ≤ (s : ℤ) ^ 2 := by exact_mod_cast h
    have h2 := hJ (x := q.1) (by nlinarith [sq_nonneg q.2])
    have h3 := hJ (x := q.2) (by nlinarith [sq_nonneg q.1])
    rw [card_product]
    nlinarith [Nat.mul_le_mul h2 h3]
  have h2 : #(R.sigma fun q => J q.1 ×ˢ J q.2) ≤ #{q ∈ P ×ˢ P | dist q.1 q.2 = √M} := by
    refine card_le_card_of_injOn (fun q => (pt q.2, pt (q.2 + q.1))) (fun q hq => ?_) ?_
    · obtain ⟨hq1, hq2⟩ := mem_sigma.1 (mem_coe.1 hq)
      obtain ⟨h3, h4⟩ := mem_product.1 hq2
      have h3 := mem_Ico.1 h3
      have h4 := mem_Ico.1 h4
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_map_of_mem pt (mem_product.2
        ⟨mem_Ico.2 ?_, mem_Ico.2 ?_⟩), mem_map_of_mem pt (mem_product.2
        ⟨mem_Ico.2 ?_, mem_Ico.2 ?_⟩)⟩, ?_⟩)
      · omega
      · omega
      · rw [Prod.fst_add]
        omega
      · rw [Prod.snd_add]
        omega
      · rw [dist_eq_iff_sq hr.le, Real.sq_sqrt (Nat.cast_nonneg M)]
        change ((q.2.1 : ℝ) - (q.2.1 + q.1.1 : ℤ)) ^ 2 + ((q.2.2 : ℝ) - (q.2.2 + q.1.2 : ℤ)) ^ 2 = M
        have h5 : ((q.1.1 : ℝ)) ^ 2 + (q.1.2 : ℝ) ^ 2 = M := by exact_mod_cast hmem hq1
        push_cast
        rw [← h5]
        ring
    · rintro ⟨q, x⟩ - ⟨q', x'⟩ - h
      obtain rfl : x = x' := pt.injective (congrArg Prod.fst h)
      obtain rfl : q = q' := add_left_cancel (pt.injective (congrArg Prod.snd h))
      rfl
  rw [card_filter_dist_eq P hr.ne'] at h2
  have h3 := card_distPairs_le_maxUnitDistances hr hP.le
  omega

/-! ### One more point -/

/-- A further point at distance one from a point of the set: `U(n) + 1 ≤ U(n + 1)` for `n ≥ 1`. -/
theorem maxUnitDistances_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    maxUnitDistances n + 1 ≤ maxUnitDistances (n + 1) := by
  classical
  obtain ⟨P, rfl, he⟩ := exists_card_distPairs_eq_maxUnitDistances n
  obtain ⟨x, hx⟩ := card_pos.1 hn
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ := (Set.infinite_range_of_injective
    (injective_circleCurve x one_ne_zero)).exists_notMem_finset P
  set y := circleCurve x 1 t
  have hyx : dist y x = 1 := dist_circleCurve zero_le_one t
  rw [← he, ← card_insert_of_notMem hy]
  refine le_trans ?_ (card_distPairs_le_maxUnitDistances one_pos (le_refl #(insert y P)))
  rw [← card_insert_of_notMem (a := s(y, x)) fun h => hy (mk_mem_distPairs.1 h).1]
  refine card_le_card (insert_subset (mk_mem_distPairs.2
    ⟨mem_insert_self y P, mem_insert_of_mem hx, hyx⟩) (distPairs_mono (subset_insert y P) 1))

/-- **More unit distances than points**: `U(n) > n` for `n ≥ 4`. -/
theorem lt_maxUnitDistances {n : ℕ} (hn : 4 ≤ n) : n < maxUnitDistances n := by
  induction n, hn using Nat.le_induction with
  | base => rw [maxUnitDistances_four]; norm_num
  | succ n hn ih => exact (Nat.succ_lt_succ ih).trans_le (maxUnitDistances_add_one_le (by omega))

/-! ### The lower bound of Erdős -/

/-- The product of `r` primes of the form `4 k + 1` gives `2^r n ≤ 32 U(n)`, if it is at most
`n / 16`. -/
theorem two_pow_card_mul_le_maxUnitDistances {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) (h : 16 * ∏ p ∈ S, p ≤ n) :
    2 ^ #S * n ≤ 32 * maxUnitDistances n := by
  have h1 := Nat.lt_succ_sqrt' n
  have h2 : 1 ≤ n.sqrt := Nat.sqrt_pos.2 hn
  have h3 : n ≤ 4 * n.sqrt ^ 2 := by
    rw [Nat.succ_eq_add_one] at h1
    nlinarith
  have h4 := ncard_mul_sq_le_maxUnitDistances (M := ∏ p ∈ S, p) (s := n.sqrt)
    (prod_pos fun p hp => (hS p hp).1.pos) (by omega)
  have h5 := two_pow_card_le_ncard_sq_add_sq S hS
  have h6 := maxUnitDistances_mono (Nat.sqrt_le' n)
  calc 2 ^ #S * n ≤ 2 ^ #S * (4 * n.sqrt ^ 2) := Nat.mul_le_mul_left _ h3
    _ = 4 * (2 ^ #S * n.sqrt ^ 2) := by ring
    _ ≤ 4 * ({q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (∏ p ∈ S, p : ℕ)}.ncard * n.sqrt ^ 2) := by gcongr
    _ ≤ 4 * (8 * maxUnitDistances (n.sqrt ^ 2)) := by gcongr
    _ ≤ _ := by omega

/-- **Many unit distances** (P. Erdős, *On sets of distances of n points*, 1946): for every
`c < log 2` and all large `n` there are `n` points in the plane with at least
`n^(1 + c / log log n)` unit distances. The logarithms are natural. -/
theorem eventually_rpow_le_maxUnitDistances {c : ℝ} (hc : c < Real.log 2) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ maxUnitDistances n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨a, ha, ha1⟩ := exists_between
    (max_lt ((div_lt_one hlog2).2 hc) zero_lt_one : max (c / Real.log 2) 0 < 1)
  have ha0 : 0 < a := (le_max_right _ _).trans_lt ha
  have hca : 0 < a * Real.log 2 - c :=
    sub_pos.2 ((div_lt_iff₀ hlog2).1 ((le_max_left _ _).trans_lt ha))
  -- the logarithms
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hq : Tendsto (fun n : ℕ => Real.log n / Real.log (Real.log n)) atTop atTop :=
    TauCeti.Real.tendsto_div_log_atTop.comp hL
  have hr : Tendsto (fun n : ℕ => ⌊a * (Real.log n / Real.log (Real.log n))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hq.const_mul_atTop ha0)
  have h1 := hr.eventually (eventually_le_card_primesModEq (d := 4) (a := 1) (by norm_num)
    (by norm_num) (sub_pos.2 ha1))
  have hb : 0 < (1 - a) ^ 2 := pow_pos (sub_pos.2 ha1) 2
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log 16 ≤ (1 - a) ^ 2 * Real.log n :=
    (hL.const_mul_atTop hb).eventually_ge_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop,
      Real.log 64 ≤ (a * Real.log 2 - c) * (Real.log n / Real.log (Real.log n)) :=
    (hq.const_mul_atTop hca).eventually_ge_atTop _
  filter_upwards [h1, h2, h3, hr.eventually_ge_atTop 1, hLL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6 h7
  have hn : (0 : ℝ) < n := by exact_mod_cast h7
  set L := Real.log n with hLdef
  set r := ⌊a * (L / Real.log L)⌋₊ with hrdef
  have hr1 : (r : ℝ) ≤ a * (L / Real.log L) := Nat.floor_le (by positivity)
  have hr2 : a * (L / Real.log L) < r + 1 := Nat.lt_floor_add_one _
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast h4
  obtain ⟨S, hS, hSr⟩ := exists_subset_card_eq h1
  -- the product of the primes
  have hlogr : Real.log r ≤ Real.log L := by
    refine Real.log_le_log (by linarith) (hr1.trans ?_)
    calc a * (L / Real.log L) ≤ 1 * (L / 1) := by gcongr
      _ = L := by ring
  have hM : (∏ p ∈ S, p : ℕ) ≤ ((r : ℝ) ^ (1 + (1 - a))) ^ r := by
    rw [Nat.cast_prod, ← hSr, ← prod_const, hSr]
    refine prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) fun p hp => ?_
    exact (Nat.le_floor_iff (by positivity)).1 (mem_primesModEq.1 (hS hp)).2.1
  have hM2 : ((r : ℝ) ^ (1 + (1 - a))) ^ r ≤ n / 16 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow (by linarith), Real.log_div hn.ne' (by norm_num)]
    have h8 : r * Real.log L ≤ a * L := by
      refine (mul_le_mul_of_nonneg_right hr1 (by linarith)).trans_eq ?_
      have : Real.log L ≠ 0 := by linarith
      field_simp
    calc (r : ℝ) * ((1 + (1 - a)) * Real.log r) ≤ r * ((1 + (1 - a)) * Real.log L) := by
          have : 0 ≤ 1 + (1 - a) := by linarith
          gcongr
      _ = (1 + (1 - a)) * (r * Real.log L) := by ring
      _ ≤ (1 + (1 - a)) * (a * L) := mul_le_mul_of_nonneg_left h8 (by linarith)
      _ = L - (1 - a) ^ 2 * L := by ring
      _ ≤ _ := by linarith
  have h8 := two_pow_card_mul_le_maxUnitDistances h7 S (fun p hp => by
    obtain ⟨h9, -, h10⟩ := mem_primesModEq.1 (hS hp)
    exact ⟨h9, h10⟩) (by
      have := hM.trans hM2
      rw [le_div_iff₀ (by norm_num), mul_comm] at this
      exact_mod_cast this)
  rw [hSr] at h8
  have h9 : (2 : ℝ) ^ r * n ≤ 32 * maxUnitDistances n := by exact_mod_cast h8
  -- the exponent
  have h10 : (n : ℝ) ^ (c / Real.log L) * 64 ≤ 2 * 2 ^ r := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by norm_num), Real.log_rpow hn, ← hLdef, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have h11 : a * (L / Real.log L) * Real.log 2 ≤ (r + 1) * Real.log 2 := by gcongr
    have h12 : c / Real.log L * L = c * (L / Real.log L) := by ring
    rw [h12]
    linarith
  rw [Real.rpow_add hn, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h10 hn.le]

theorem log_log_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (Real.log n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.log_pos ((Real.lt_log_iff_exp_lt (by linarith)).2 ?_)
  exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le hn'

/-- **Many unit distances for all `n ≥ 4`** (P. Erdős, *On sets of distances of n points*, 1946;
J. Matoušek, *Lectures on Discrete Geometry*, Theorem 4.2.2): there is a constant `c > 0` such that
for every `n ≥ 4` there are `n` points in the plane with at least `n^(1 + c / log log n)` unit
distances. For `n = 3` this does not hold, since `U(3) = 3`. -/
theorem exists_forall_rpow_le_maxUnitDistances : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
    (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ maxUnitDistances n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_rpow_le_maxUnitDistances (half_lt_self hlog2))
  -- small `n`
  have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ n ∈ Finset.Ico 4 N,
      (n : ℝ) ^ (1 + c / Real.log (Real.log n)) ≤ maxUnitDistances n := by
    refine (eventually_all_finset _).2 fun n hn => ?_
    have hn4 := (Finset.mem_Ico.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 : Tendsto (fun c : ℝ => (n : ℝ) ^ (1 + c / Real.log (Real.log n))) (𝓝 0) (𝓝 n) := by
      have : Continuous fun c : ℝ => (n : ℝ) ^ (1 + c / Real.log (Real.log n)) :=
        Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl hn0.ne'
      simpa using this.tendsto 0
    have h3 : (n : ℝ) < maxUnitDistances n := by exact_mod_cast lt_maxUnitDistances hn4
    exact ((h2.eventually_lt_const h3).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨c, h2, h3, h4⟩ := (h1.and ((Ioo_mem_nhdsGT (half_pos hlog2)))).exists
  refine ⟨c, h3, fun n hn => ?_⟩
  rcases lt_or_ge n N with h5 | h5
  · exact h2 n (Finset.mem_Ico.2 ⟨hn, h5⟩)
  · refine le_trans ?_ (hN n h5)
    have h6 := log_log_pos (by omega : 3 ≤ n)
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
    gcongr

/-- For `n = 3` there is no lower bound `n^(1 + c / log log n)` with `c > 0`. -/
theorem maxUnitDistances_three_lt {c : ℝ} (hc : 0 < c) :
    (maxUnitDistances 3 : ℝ) < (3 : ℝ) ^ (1 + c / Real.log (Real.log 3)) := by
  have h1 : 0 < Real.log (Real.log 3) := by exact_mod_cast log_log_pos (le_refl 3)
  rw [maxUnitDistances_eq_choose le_rfl]
  refine lt_of_eq_of_lt ?_ (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (lt_add_of_pos_right 1 (div_pos hc h1)))
  norm_num [Nat.choose]

end TopComb.Incidences
