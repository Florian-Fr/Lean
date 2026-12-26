module

public import TopComb.PeriodicMetrics.StableNorm
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
import TopComb.HobbyRice.Cuts

/-!
# Roughly geodesic metrics on lattices are at bounded distance from their stable norm

Let `p` be the seminorm of an invariant pseudometric on a lattice `L` in a real vector space `V` of
dimension `n`. Suppose that the pseudometric is roughly geodesic: every `g ∈ L` is joined to `0` by
a sequence `γ 0 = 0, …, γ N = g` with `|(j - i) - p (γ j - γ i)| ≤ c` for all `i ≤ j ≤ N`; and
suppose that sets of bounded `p` are finite. Then `p` differs from its stable norm by a bounded
function (`exists_le_stableNorm_add_const`), and the stable norm is a norm
(`exists_mul_norm_le_stableNorm`).

The main step is `2 * p g ≤ p (2 • g) + C` (`exists_two_mul_le`). Join the points of a sequence from
`0` to `2 • g` by segments in `V`. By the theorem of Hobby and Rice (a consequence of the theorem of
Borsuk and Ulam) this curve can be cut at `n` points and the pieces can be divided into two families
such that the displacements of the pieces of each family add up to `g`. After a change by a
bounded amount the cuts are at points of the lattice, and the pieces of each family can be put
together to a sequence from `0` to a point near `g`. Hence `p g` is at most the total length of each
family, up to a constant.

## References

* D. Burago, *Periodic metrics*, 1992
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 8.5.9
-/

@[expose] public section

open Filter Module Set Topology Metric

namespace TopComb.PeriodicMetrics

section Defs

variable {G : Type*} [AddCommGroup G]

/-- A seminorm on an abelian group is **roughly geodesic** with constant `c` if the group is a
roughly geodesic space with the pseudometric of the seminorm. -/
def IsRoughlyGeodesicSeminorm (c : ℝ) (p : AddGroupSeminorm G) : Prop :=
  @IsRoughlyGeodesicWith c G p.toSeminormedAddCommGroup.toPseudoMetricSpace

theorem isRoughlyGeodesicSeminorm_iff {c : ℝ} {p : AddGroupSeminorm G} :
    IsRoughlyGeodesicSeminorm c p ↔ 0 ≤ c ∧ ∀ g : G, ∃ (N : ℕ) (γ : ℕ → G), γ 0 = 0 ∧ γ N = g ∧
      ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - i - p (γ j - γ i)| ≤ c := by
  have hd (x y : G) : @dist G p.toSeminormedAddCommGroup.toPseudoMetricSpace.toDist x y =
      p (y - x) := by
    change p (-x + y) = p (y - x)
    rw [neg_add_eq_sub]
  refine and_congr_right fun _ ↦ ⟨fun h g ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨N, γ, h0, h1, h2⟩ := h 0 g
    exact ⟨N, γ, h0, h1, fun i j hij hj ↦ by simpa only [hd] using h2 hij hj⟩
  · obtain ⟨N, γ, h0, h1, h2⟩ := h (y - x)
    refine ⟨N, fun i ↦ x + γ i, by simp [h0], by simp [h1], fun i j hij hj ↦ ?_⟩
    simpa only [hd, add_sub_add_left_eq_sub] using h2 hij hj

end Defs

private theorem sum_succ_sub_castSucc {A : Type*} [AddCommGroup A] {m : ℕ} (f : Fin (m + 1) → A) :
    ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, add_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The broken line through a sequence -/

section BrokenLine

/-- The broken line that starts at `0` and has the displacement `d i` for `i ≤ t ≤ i + 1`. -/
private noncomputable def brokenLine (d : ℕ → V) (N : ℕ) (t : ℝ) : V :=
  ∑ i ∈ Finset.range N, max 0 (min 1 (t - i)) • d i

private theorem continuous_brokenLine (d : ℕ → V) (N : ℕ) : Continuous (brokenLine d N) := by
  unfold brokenLine
  fun_prop

private theorem norm_brokenLine_sub_le {d : ℕ → V} {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i < N, ‖d i‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    ‖brokenLine d N t - ∑ i ∈ Finset.range ⌊t⌋₊, d i‖ ≤ M := by
  have hk : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le htN
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one t
  have hlow : ∑ i ∈ Finset.range ⌊t⌋₊, max 0 (min 1 (t - i)) • d i =
      ∑ i ∈ Finset.range ⌊t⌋₊, d i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : (i : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast Finset.mem_range.1 hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have hhigh (i : ℕ) (hi : ⌊t⌋₊ + 1 ≤ i) : max 0 (min 1 (t - i)) • d i = 0 := by
    have : ((⌊t⌋₊ : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hi
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]
  rcases hk.eq_or_lt with hk | hk
  · rw [brokenLine, ← hk, hlow, sub_self, norm_zero]
    exact hM
  · have h3 : brokenLine d N t = ∑ i ∈ Finset.range (⌊t⌋₊ + 1), max 0 (min 1 (t - i)) • d i := by
      refine (Finset.sum_subset (Finset.range_mono hk) fun i _ hi ↦ hhigh i ?_).symm
      simpa using hi
    rw [h3, Finset.sum_range_succ, hlow, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (max_le zero_le_one (min_le_left _ _))).trans (hd _ hk)

variable [FiniteDimensional ℝ V]

/-- **Halving a curve.** A curve in a space of dimension `n` can be cut at `n` points into pieces
that belong to two families with the same total displacement: a consequence of the theorem of Hobby
and Rice. -/
theorem exists_cuts_sum_eq {f : ℝ → V} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ (t : Fin (finrank ℝ V + 2) → ℝ) (S : Finset (Fin (finrank ℝ V + 1))), Monotone t ∧ t 0 = 0 ∧
      t (Fin.last _) = 1 ∧
      ∑ j ∈ S, (f (t j.succ) - f (t j.castSucc)) = ∑ j ∈ Sᶜ, (f (t j.succ) - f (t j.castSucc)) := by
  classical
  let β := finBasis ℝ V
  obtain ⟨x, hx⟩ := Necklace.exists_sum_sign_mul_increment_eq_zero
    (fun k s ↦ β.repr (f s) k) fun k ↦
      ((LinearMap.continuous_of_finiteDimensional (β.coord k)).comp_continuousOn hf)
  refine ⟨HobbyRice.cuts x, Finset.univ.filter fun j ↦ HobbyRice.sign x j = 1,
    HobbyRice.cuts_monotone x, HobbyRice.cuts_zero x, HobbyRice.cuts_last x, β.ext_elem fun k ↦ ?_⟩
  have h := hx k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ HobbyRice.sign x j = 1)] at h
  have h1 : ∑ j with HobbyRice.sign x j = 1, HobbyRice.sign x j *
      (β.repr (f (HobbyRice.cuts x j.succ)) k - β.repr (f (HobbyRice.cuts x j.castSucc)) k) =
      ∑ j with HobbyRice.sign x j = 1,
      (β.repr (f (HobbyRice.cuts x j.succ)) k - β.repr (f (HobbyRice.cuts x j.castSucc)) k) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2, one_mul]
  have h2 : ∑ j with ¬ HobbyRice.sign x j = 1, HobbyRice.sign x j *
      (β.repr (f (HobbyRice.cuts x j.succ)) k - β.repr (f (HobbyRice.cuts x j.castSucc)) k) =
      -∑ j with ¬ HobbyRice.sign x j = 1,
      (β.repr (f (HobbyRice.cuts x j.succ)) k - β.repr (f (HobbyRice.cuts x j.castSucc)) k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(HobbyRice.sign_eq_one_or_neg_one x j).resolve_left (Finset.mem_filter.1 hj).2, neg_one_mul]
  rw [h1, h2] at h
  rw [Finset.compl_filter]
  simp only [map_sum, map_sub, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_sub,
    Pi.sub_apply]
  linarith

end BrokenLine

/-! ### Bounded difference -/

variable [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] {p : AddGroupSeminorm L}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
/-- A seminorm with finite balls has bounded balls. -/
private theorem exists_norm_le_of_le (hfin : ∀ r, {g : L | p g ≤ r}.Finite) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : L, p g ≤ r → ‖g‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((hfin r).image fun g ↦ ‖g‖).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun g hg ↦ (hM ⟨g, hg, rfl⟩).trans (le_max_left _ _)⟩

/-- **`2 * p g ≤ p (2 • g) + C`** for a roughly geodesic seminorm on a lattice with finite balls. -/
theorem exists_two_mul_le {c : ℝ} (hp : IsRoughlyGeodesicSeminorm c p)
    (hfin : ∀ r, {g : L | p g ≤ r}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, 2 * p g ≤ p (2 • g) + C := by
  classical
  obtain ⟨hc, hγ⟩ := isRoughlyGeodesicSeminorm_iff.1 hp
  obtain ⟨M, hM, hjump⟩ := exists_norm_le_of_le hfin (1 + c)
  obtain ⟨C₁, hC₁, hC⟩ := exists_le_mul_norm p
  set n := finrank ℝ V
  refine ⟨c + (n + 1) * c + 2 * (C₁ * ((n + 1) * (2 * M))), by positivity, fun g ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, h⟩ := hγ (2 • g)
  let d : ℕ → V := fun i ↦ γ (i + 1) - γ i
  have hd (i : ℕ) (hi : i < N) : ‖d i‖ ≤ M := by
    refine hjump (γ (i + 1) - γ i) ?_
    have := (abs_le.1 (h i.le_succ hi)).1
    push_cast at this
    linarith
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, d i = γ k := by
    rw [Finset.sum_range_sub (fun i ↦ (γ i : V)), h0]
    simp
  let F : ℝ → V := fun s ↦ brokenLine d N (N * s)
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖F s - γ ⌊N * s⌋₊‖ ≤ M := by
    rw [← hsum]
    exact norm_brokenLine_sub_le hM hd (mul_nonneg N.cast_nonneg hs.1)
      (mul_le_of_le_one_right N.cast_nonneg hs.2)
  have hF0 : F 0 = 0 := by
    simp only [F, mul_zero, brokenLine]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [max_eq_left ((min_le_right _ _).trans (by simp)), zero_smul]
  have hF1 : F 1 = 2 • (g : V) := by
    have h1 : F 1 = ∑ i ∈ Finset.range N, d i := by
      simp only [F, mul_one, brokenLine]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
    rw [h1, hsum, hN]
    push_cast
    rfl
  obtain ⟨t, S, ht, ht0, ht1, hS⟩ := exists_cuts_sum_eq (f := F)
    ((continuous_brokenLine d N).comp (continuous_const_mul _)).continuousOn
  have htI (j) : t j ∈ Icc (0 : ℝ) 1 := ⟨ht0 ▸ ht (Fin.zero_le j), ht1 ▸ ht (Fin.le_last j)⟩
  let a : Fin (n + 2) → ℕ := fun j ↦ ⌊N * t j⌋₊
  have ha : Monotone a := fun i j hij ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (ht hij) N.cast_nonneg)
  have haN (j) : a j ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right N.cast_nonneg (htI j).2)
  have hall : ∑ j : Fin (n + 1), (F (t j.succ) - F (t j.castSucc)) = 2 • (g : V) := by
    rw [sum_succ_sub_castSucc fun j ↦ F (t j), ht0, ht1, hF0, hF1, sub_zero]
  -- the estimate for one of the two families
  have key (T : Finset (Fin (n + 1)))
      (hT : ∑ j ∈ T, (F (t j.succ) - F (t j.castSucc)) = (g : V)) :
      p g ≤ ∑ j ∈ T, (((a j.succ : ℝ) - a j.castSucc) + c) + C₁ * ((n + 1) * (2 * M)) := by
    let g' : L := ∑ j ∈ T, (γ (a j.succ) - γ (a j.castSucc))
    have h1 : p g' ≤ ∑ j ∈ T, (((a j.succ : ℝ) - a j.castSucc) + c) := by
      refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      have := (abs_le.1 (h (ha j.castSucc_le_succ) (haN _))).1
      linarith
    have h2 : ‖g - g'‖ ≤ (n + 1) * (2 * M) := by
      have h3 : ((g - g' : L) : V) = ∑ j ∈ T, ((F (t j.succ) - γ (a j.succ)) -
          (F (t j.castSucc) - γ (a j.castSucc))) := by
        simp only [g']
        push_cast
        rw [← hT, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by abel
      change ‖((g - g' : L) : V)‖ ≤ _
      rw [h3]
      calc _ ≤ ∑ _j ∈ T, (2 * M) := norm_sum_le_of_le _ fun j _ ↦ by
            linarith [norm_sub_le (F (t j.succ) - γ (a j.succ))
                (F (t j.castSucc) - γ (a j.castSucc)),
              hF _ (htI j.succ), hF _ (htI j.castSucc)]
        _ ≤ (n + 1) * (2 * M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin _)
    have h4 : p g ≤ p g' + p (g - g') := by simpa using map_add_le_add p g' (g - g')
    linarith [hC (g - g'), mul_le_mul_of_nonneg_left h2 hC₁.le]
  have hsplit := Finset.sum_add_sum_compl S fun j : Fin (n + 1) ↦ F (t j.succ) - F (t j.castSucc)
  rw [hall, ← hS, ← two_nsmul] at hsplit
  have hSg : ∑ j ∈ S, (F (t j.succ) - F (t j.castSucc)) = (g : V) := by
    have := congrArg ((2 : ℝ)⁻¹ • ·) hsplit
    simpa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] using this
  have e1 := key S hSg
  have e2 := key Sᶜ (hS ▸ hSg)
  have e3 := Finset.sum_add_sum_compl S fun j : Fin (n + 1) ↦ ((a j.succ : ℝ) - a j.castSucc) + c
  have e4 : ∑ j : Fin (n + 1), (((a j.succ : ℝ) - a j.castSucc) + c) = N + (n + 1) * c := by
    have ha0 : a 0 = 0 := by simp [a, ht0]
    have ha1 : a (Fin.last (n + 1)) = N := by
      change ⌊(N : ℝ) * t (Fin.last (finrank ℝ V + 1))⌋₊ = N
      rw [ht1, mul_one, Nat.floor_natCast]
    rw [Finset.sum_add_distrib, sum_succ_sub_castSucc fun j ↦ (a j : ℝ), ha0, ha1]
    simp
  have e5 := (abs_le.1 (h N.zero_le le_rfl)).2
  rw [hN, h0, sub_zero] at e5
  push_cast at e5
  linarith

/-- **A roughly geodesic seminorm on a lattice differs from its stable norm by a bounded function**,
if sets of bounded seminorm are finite: `stableNorm p g ≤ p g ≤ stableNorm p g + C`. (Theorem of D.
Burago, *Periodic metrics*, 1992; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 8.5.9.) The first inequality is `stableNorm_le`. -/
theorem exists_le_stableNorm_add_const [IsZLattice ℝ L] {c : ℝ} (hp : IsRoughlyGeodesicSeminorm c p)
    (hfin : ∀ r, {g : L | p g ≤ r}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, p g ≤ stableNorm p g + C := by
  obtain ⟨C, hC, h⟩ := exists_two_mul_le hp hfin
  refine ⟨C, hC, fun g ↦ ?_⟩
  have h1 (k : ℕ) : 2 ^ k * (p g - C) ≤ p (2 ^ k • g) - C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (2 ^ k • g)
      rw [← mul_smul, ← pow_succ'] at this
      rw [pow_succ']
      linarith
  have h2 : Tendsto (fun k : ℕ ↦ p (2 ^ k • g) / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 (stableNorm p g)) :=
    (tendsto_stableNorm p g).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [← sub_le_iff_le_add]
  refine ge_of_tendsto' h2 fun k ↦ ?_
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith [h1 k]

/-- A lower bound for a seminorm on the lattice, up to a constant, is a lower bound for the stable
norm. -/
theorem le_stableNorm_of_le_add [IsZLattice ℝ L] {q : Seminorm ℝ V} {C : ℝ}
    (h : ∀ g : L, q g ≤ p g + C) : q ≤ stableNorm p := by
  obtain ⟨r, D, hD0, hD, hr⟩ := exists_rounding L
  obtain ⟨K, hK, hq⟩ := exists_seminorm_le_mul_norm q
  intro x
  have h1 : Tendsto (fun k : ℕ ↦ p (r ((k : ℝ) • x)) / k + (C + K * D) / k) atTop
      (𝓝 (stableNorm p x)) := by
    simpa using (tendsto_rounding_stableNorm p hD hr x).add
      (tendsto_const_div_atTop_nhds_zero_nat (C + K * D))
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← add_div, le_div_iff₀' hk']
  have h2 : (k : ℝ) * q x = q ((k : ℝ) • x) := by rw [map_smul_eq_mul, Real.norm_natCast]
  have h3 := (abs_le.1 (abs_sub_map_le_sub q (r ((k : ℝ) • x) : V) ((k : ℝ) • x))).1
  have h4 := (hq (r ((k : ℝ) • x) - (k : ℝ) • x)).trans (mul_le_mul_of_nonneg_left (hD _) hK.le)
  rw [h2]
  linarith [h (r ((k : ℝ) • x))]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] in
/-- A roughly geodesic seminorm with finite balls grows at least linearly. -/
theorem exists_mul_norm_le_add {c : ℝ} (hp : IsRoughlyGeodesicSeminorm c p)
    (hfin : ∀ r, {g : L | p g ≤ r}.Finite) :
    ∃ a C : ℝ, 0 < a ∧ ∀ g : L, a * ‖g‖ ≤ p g + C := by
  obtain ⟨hc, hγ⟩ := isRoughlyGeodesicSeminorm_iff.1 hp
  obtain ⟨M, hM, hjump⟩ := exists_norm_le_of_le hfin (1 + c)
  refine ⟨(M + 1)⁻¹, c, by positivity, fun g ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, h⟩ := hγ g
  have h1 (k : ℕ) (hk : k ≤ N) : ‖γ k‖ ≤ k * (M + 1) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h2 : ‖γ (k + 1) - γ k‖ ≤ M := by
        refine hjump _ ?_
        have := (abs_le.1 (h k.le_succ hk)).1
        push_cast at this
        linarith
      push_cast
      linarith [ih (by omega), norm_le_norm_add_norm_sub' (γ (k + 1)) (γ k)]
  have h3 := h1 N le_rfl
  have h4 := (abs_le.1 (h N.zero_le le_rfl)).2
  rw [hN] at h3
  rw [hN, h0, sub_zero] at h4
  rw [inv_mul_le_iff₀ (by positivity)]
  push_cast at h4
  nlinarith

/-- **The stable norm of a roughly geodesic seminorm with finite balls is a norm**: it is bounded
below by a multiple of the norm of `V`. -/
theorem exists_mul_norm_le_stableNorm [IsZLattice ℝ L] {c : ℝ} (hp : IsRoughlyGeodesicSeminorm c p)
    (hfin : ∀ r, {g : L | p g ≤ r}.Finite) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : V, a * ‖x‖ ≤ stableNorm p x := by
  obtain ⟨a, C, ha, h⟩ := exists_mul_norm_le_add hp hfin
  lift a to NNReal using ha.le
  exact ⟨a, ha, le_stableNorm_of_le_add (q := a • normSeminorm ℝ V) h⟩

end TopComb.PeriodicMetrics
