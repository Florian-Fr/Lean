module

public import TopComb.Strainers.OpenMaps

/-!
# Improving strainers

If `p` is an `(m, ε)`-strained point of an Alexandrov space with `ε ≤ 1 / (24 m)`, then every
neighbourhood of `p` contains `(m, ε')`-strained points for every `ε' > 0` (`IsStrained.improve`; D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.8.17). One pair
`(a i, b i)` is replaced by two points `u`, `v` near `p` with the same distances from the other
points `a j`, which exist because the distance coordinates are an open map, and `p` by the midpoint
of `u` and `v` (`IsStrainer.exists_replace`). When this was done for every `i`, all opposite angles
are close to `π`; after a second round also the other angles are close to `π / 2`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovVolume
open scoped Topology

namespace TopComb.Strainers

variable {X ι : Type*} [MetricSpace X] {κ ε ε' : ℝ} [H : IsAlexandrov κ X] {p : X} {a b : ι → X}

include H in
/-- Midpoints of close points see the two points under the comparison angle `π`. -/
theorem exists_midpoint_pointAngle_eq_pi {u v : X} (huv : u ≠ v) (h : √κ * dist u v < π) :
    ∃ w, dist u w = dist u v / 2 ∧ dist w v = dist u v / 2 ∧ pointAngle κ w u v = π := by
  have := H.isGeodesicSpace
  have h0 := dist_pos.2 huv
  obtain ⟨w, h1, h2⟩ := exists_dist_eq_and_dist_eq_sub u v (r := dist u v / 2) (by positivity)
    (by linarith)
  have h3 : dist w v = dist u v / 2 := by rw [h2]; ring
  refine ⟨w, h1, h3, pointAngle_eq_pi (by rw [h1, h3]; ring) (dist_pos.1 (by rw [h1]; positivity))
    (dist_pos.1 (by rw [dist_comm, h3]; positivity)) h⟩

/-- **Replacing one pair of a strainer.** Let `(a, b)` be a strainer of `m` pairs for `p` with
constant `ε ≤ 1 / (24 m)`, let `i` be an index and `0 < ε' ≤ ε`. In every neighbourhood of `p` there
are points `u`, `v` and `q` such that one obtains a strainer for `q` with constant `ε` if the pair
`i` is replaced by `(u, v)`. The new opposite angle is `π`, and the new pair is almost orthogonal
with the better constant `ε'` to all pairs whose opposite angle at `p` is larger than `π - ε'`. -/
theorem IsStrainer.exists_replace [Fintype ι] [DecidableEq ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : 24 * Fintype.card ι * ε ≤ 1) (i : ι) (hε0' : 0 < ε') (hεε' : ε' ≤ ε)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, ∃ u v : X, IsStrainer κ ε q (Function.update a i u) (Function.update b i v) ∧
      pointAngle κ q u v = π ∧ ∀ j, j ≠ i → π - ε' < pointAngle κ p (a j) (b j) →
        IsCross κ ε' q (a j) (b j) u v := by
  have hm : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  set m : ℝ := (Fintype.card ι : ℝ)
  have hε2 : ε ≤ 1 / 24 := by nlinarith
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h.eventually_nhds)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ Metric.ball p r, ∀ u ∈ Metric.ball p r,
      ∀ v ∈ Metric.ball p r, π - ε < pointAngle κ x u v → |dist u (a j) - dist v (a j)| ≤
        2 * ε * dist u v → IsCross κ ε x (a j) (b j) u v :=
    eventually_all.2 fun j => eventually_isCross hε0 (by linarith) (h.1 j)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, π - ε' < pointAngle κ p (a j) (b j) →
      ∀ x ∈ Metric.ball p r, ∀ u ∈ Metric.ball p r,
      ∀ v ∈ Metric.ball p r, π - ε' < pointAngle κ x u v → |dist u (a j) - dist v (a j)| ≤
        2 * ε' * dist u v → IsCross κ ε' x (a j) (b j) u v :=
    eventually_all.2 fun j => eventually_all.2 fun hj =>
      eventually_isCross hε0' (by linarith) hj
  have hκ : (0 : ℝ) < 1 / (√κ + 1) := by positivity
  obtain ⟨r, hr1, hr2, hr3, hr⟩ := ((h.eventually_exists_dist_eq hε0 hε).and (h1.and (h2.and
    (Ioo_mem_nhdsGT (lt_min hρ hκ))))).exists
  have hrρ : r < ρ := hr.2.trans_le (min_le_left _ _)
  have hrκ : r < 1 / (√κ + 1) := hr.2.trans_le (min_le_right _ _)
  -- a point `v` with the same coordinates as `p`, except for the `i`-th one
  set s : ℝ := r / (4 * m) with hs
  have hr0 := hr.1
  have hs0 : 0 < s := by positivity
  have hsum : 2 * m * ∑ j, |dist p (a j) - (dist p (a j) + if j = i then s else 0)| = r / 2 := by
    have (j : ι) : |dist p (a j) - (dist p (a j) + if j = i then s else 0)| =
        if j = i then s else 0 := by
      split_ifs <;> simp [abs_of_pos hs0]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), hs]
    field_simp
    norm_num
  obtain ⟨v, hv, hpv⟩ := hr1 p (Metric.mem_ball_self hr0)
    (fun j => dist p (a j) + if j = i then s else 0) (by rw [hsum]; linarith)
  rw [hsum] at hpv
  have hne : p ≠ v := by
    rintro rfl
    have := hv i
    rw [ite_eq_left rfl] at this
    linarith
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_midpoint_pointAngle_eq_pi (κ := κ) hne (by
    have h3 : √κ * dist p v ≤ √κ * (1 / (√κ + 1)) := by gcongr; linarith
    have h4 : √κ * (1 / (√κ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith [two_le_pi])
  have hqr : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm, hq1]; linarith
  have hvr : v ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_comm]; linarith
  have hpr := Metric.mem_ball_self (x := p) hr0
  have hqU := hρU (Metric.ball_subset_ball hrρ.le hqr)
  have hv' (j : ι) (hj : j ≠ i) : |dist p (a j) - dist v (a j)| = 0 := by
    rw [hv j]; simp [hj]
  have hcross (j : ι) (hj : j ≠ i) : IsCross κ ε q (a j) (b j) p v :=
    hr2 j q hqr p hpr v hvr (by rw [hq3]; linarith) (by rw [hv' j hj]; positivity)
  refine ⟨q, hqU.1, p, v, ⟨fun j => ?_, fun j k hjk => ?_⟩, hq3, fun j hj hj' =>
    hr3 j hj' q hqr p hpr v hvr (by rw [hq3]; linarith) (by rw [hv' j hj]; positivity)⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self, hq3]; linarith
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact hqU.2.1 j
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hjk.symm,
        Function.update_of_ne hjk.symm]
      exact (hcross k hjk.symm).symm
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self, Function.update_self]
        exact hcross j hj
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        exact hqU.2.2 j k hjk

/-- First round: the opposite angles become close to `π`. -/
private theorem IsStrainer.exists_opposite [Fintype ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : 24 * Fintype.card ι * ε ≤ 1) (hε0' : 0 < ε') (hεε' : ε' ≤ ε)
    {U : Set X} (hU : U ∈ 𝓝 p) (s : Finset ι) :
    ∃ q ∈ U, ∃ u v : ι → X, IsStrainer κ ε q u v ∧
      ∀ j ∈ s, π - ε' < pointAngle κ q (u j) (v j) := by
  classical
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  refine (?_ : ∃ q ∈ V, _).imp fun q hq => ⟨hVU hq.1, hq.2⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨p, hpV, a, b, h, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, hq, u, v, h1, h2⟩ := ih
    have hW : V ∩ {x | ∀ j ∈ s, π - ε' < pointAngle κ x (u j) (v j)} ∈ 𝓝 q :=
      inter_mem (hV.mem_nhds hq) ((s.eventually_all).2 fun j hj =>
        (isOpen_setOf_lt_pointAngle κ _ (u j) (v j)).mem_nhds (h2 j hj))
    obtain ⟨q', hq', u', v', h3, h4, -⟩ := h1.exists_replace hε0 hε i hε0' hεε' hW
    refine ⟨q', hq'.1, _, _, h3, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self, Function.update_self, h4]; linarith
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact hq'.2 j ((Finset.mem_insert.1 hj).resolve_left hji)

/-- Second round: the other angles become close to `π / 2`. -/
private theorem IsStrainer.exists_cross [Fintype ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : 24 * Fintype.card ι * ε ≤ 1) (hε0' : 0 < ε') (hεε' : ε' ≤ ε)
    (hopp : ∀ j, π - ε' < pointAngle κ p (a j) (b j)) {U : Set X} (hU : U ∈ 𝓝 p) (s : Finset ι) :
    ∃ q ∈ U, ∃ u v : ι → X, IsStrainer κ ε q u v ∧ (∀ j, π - ε' < pointAngle κ q (u j) (v j)) ∧
      ∀ j k, j ≠ k → j ∈ s ∨ k ∈ s → IsCross κ ε' q (u j) (v j) (u k) (v k) := by
  classical
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  refine (?_ : ∃ q ∈ V, _).imp fun q hq => ⟨hVU hq.1, hq.2⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨p, hpV, a, b, h, hopp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, hq, u, v, h1, h2, h3⟩ := ih
    have hW : V ∩ ({x | ∀ j, π - ε' < pointAngle κ x (u j) (v j)} ∩
        {x | ∀ j k, j ≠ k → j ∈ s ∨ k ∈ s → IsCross κ ε' x (u j) (v j) (u k) (v k)}) ∈ 𝓝 q := by
      refine inter_mem (hV.mem_nhds hq) (inter_mem (eventually_all.2 fun j =>
        (isOpen_setOf_lt_pointAngle κ _ (u j) (v j)).mem_nhds (h2 j)) (eventually_all.2 fun j =>
        eventually_all.2 fun k => eventually_all.2 fun hjk => eventually_all.2 fun hs => ?_))
      have h4 := h3 j k hjk hs
      filter_upwards [(isOpen_setOf_lt_pointAngle κ _ _ _).mem_nhds h4.1,
        (isOpen_setOf_lt_pointAngle κ _ _ _).mem_nhds h4.2,
        (isOpen_setOf_lt_pointAngle κ _ _ _).mem_nhds h4.3,
        (isOpen_setOf_lt_pointAngle κ _ _ _).mem_nhds h4.4] with x k1 k2 k3 k4
      exact ⟨k1, k2, k3, k4⟩
    obtain ⟨q', hq', u', v', h4, h5, h6⟩ := h1.exists_replace hε0 hε i hε0' hεε' hW
    refine ⟨q', hq'.1, _, _, h4, fun j => ?_, fun j k hjk hs => ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self, Function.update_self, h5]; linarith
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hq'.2.1 j
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self, Function.update_of_ne hjk.symm,
          Function.update_of_ne hjk.symm]
        exact (h6 k hjk.symm (h2 k)).symm
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rcases eq_or_ne k i with rfl | hk
        · rw [Function.update_self, Function.update_self]
          exact h6 j hj (h2 j)
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
          exact hq'.2.2 j k hjk (hs.imp (fun h => (Finset.mem_insert.1 h).resolve_left hj)
            fun h => (Finset.mem_insert.1 h).resolve_left hk)

/-- **Improving a strainer** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 10.8.17): if `p` has a strainer of `m` pairs with constant `ε ≤ 1 / (24 m)`, then every
neighbourhood of `p` contains, for every `ε' > 0`, a point with a strainer of `m` pairs with
constant `ε'`. -/
theorem IsStrainer.improve [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * Fintype.card ι * ε ≤ 1) (hε0' : 0 < ε') {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, ∃ u v : ι → X, IsStrainer κ ε' q u v := by
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  have h0 : 0 < min ε' ε := lt_min hε0' hε0
  obtain ⟨q₁, hq₁, u₁, v₁, h1, h2⟩ :=
    h.exists_opposite hε0 hε h0 (min_le_right _ _) (hV.mem_nhds hpV) Finset.univ
  obtain ⟨q₂, hq₂, u₂, v₂, -, h3, h4⟩ := h1.exists_cross hε0 hε h0 (min_le_right _ _)
    (fun j => h2 j (Finset.mem_univ j)) (hV.mem_nhds hq₁) Finset.univ
  exact ⟨q₂, hVU hq₂, u₂, v₂, IsStrainer.mono ⟨h3, fun i j hij =>
    h4 i j hij (.inl (Finset.mem_univ i))⟩ (min_le_left _ _)⟩

/-- **Improving a strained point**: every neighbourhood of an `(m, ε)`-strained point with `ε ≤ 1 /
(24 m)` contains `(m, ε')`-strained points for every `ε' > 0`. -/
theorem IsStrained.improve {m : ℕ} (h : IsStrained κ m ε p) (hε0 : 0 < ε) (hε : 24 * m * ε ≤ 1)
    (hε0' : 0 < ε') {U : Set X} (hU : U ∈ 𝓝 p) : ∃ q ∈ U, IsStrained κ m ε' q := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨q, hq, u, v, h'⟩ := h.improve hε0 (by rwa [Fintype.card_fin]) hε0' hU
  exact ⟨q, hq, u, v, h'⟩

/-- Every neighbourhood of an `m`-strained point contains `(m, ε)`-strained points for every
`ε > 0`. -/
theorem IsStrainedPoint.improve {m : ℕ} (h : IsStrainedPoint κ m p) (hε0 : 0 < ε) {U : Set X}
    (hU : U ∈ 𝓝 p) : ∃ q ∈ U, IsStrained κ m ε q := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨p, mem_of_mem_nhds hU, isStrained_zero _ _ _⟩
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact IsStrained.improve h (by positivity) (by field_simp; norm_num) hε0 hU

end TopComb.Strainers
