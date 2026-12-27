module

public import TopComb.Polytopes.PolyhedronDiameter

/-!
# Lecture 3: Kalai's bound for the diameter

G. M. Ziegler, *Lectures on Polytopes*, Section 3.3, pp. 86–90.

* `maxDiam d n` and `maxDiamPolyhedron d n` are the numbers `Δ(d, n)` and `Δ_u(d, n)`.
* `maxIncreasingPolytope d n` and `maxIncreasingPolyhedron d n` are the numbers `H(d, n)` and
  `H_u(d, n)`: the smallest number of steps that suffices for increasing walks to the top.
* `Nat.log 2 n` is `⌊log₂ n⌋`, and `Real.logb 2 n` is `log₂ n`.

A facet of `P` is active for a vertex `v` if it contains a point that is higher than `v`.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {c : E →ₗ[ℝ] ℝ}

/-- **The top vertex** (p. 86). Let `c` be a linear functional in general position with respect to
the pointed polyhedron `P` that is bounded above on `P`. Then `c` attains its maximum at exactly one
point of `P`, and this point is a vertex. -/
theorem page_86_top (hP : IsPointedPolyhedron P) (hc : IsInGeneralPosition P c)
    (hbdd : BddAbove (c '' P)) : ∃ m ∈ P.extremePoints ℝ, ∀ x ∈ P, x ≠ m → c x < c m :=
  hc.exists_max hP hbdd

/-- **The number `H_u(d, n)`** (p. 86): it is the smallest number `k` such that for all pointed
polyhedra `P` of dimension `d` in `ℝ^d` with at most `n` facets, all functionals `c` in general
position that are bounded above on `P` and all vertices `v` there is an increasing walk with at most
`k` steps from `v` to a vertex at which `c` is maximal. -/
theorem page_86_increasing_paths (d n : ℕ) :
    IsLeast {k | ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsPointedPolyhedron P → affineDim P = d →
      {H | IsFacet P H}.ncard ≤ n → ∀ c : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ,
        IsInGeneralPosition P c → BddAbove (c '' P) → ∀ v : P.extremePoints ℝ,
          ∃ m : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c m) ∧ ∃ p : (graph P).Walk v m,
            p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧ p.length ≤ k}
      (maxIncreasingPolyhedron d n) :=
  ⟨fun P hP => maxIncreasingPolyhedron_mem d n P hP trivial,
    fun _ hk => Nat.sInf_le fun P hP _ => hk P hP⟩

/-- `H(d, n) ≤ H_u(d, n)` (p. 86). -/
theorem page_86_bounded_le (d n : ℕ) : maxIncreasingPolytope d n ≤ maxIncreasingPolyhedron d n :=
  maxIncreasingPolytope_le_maxIncreasingPolyhedron d n

/-- **Diameters and increasing paths** (p. 88): `Δ(d, n) ≤ Δ_u(d, n) ≤ H_u(d, n)`. -/
theorem page_88_inequalities (d n : ℕ) : maxDiam d n ≤ maxDiamPolyhedron d n ∧
    maxDiamPolyhedron d n ≤ maxIncreasingPolyhedron d n :=
  ⟨maxDiam_le_maxDiamPolyhedron d n, maxDiamPolyhedron_le_maxIncreasingPolyhedron d n⟩

/-- **Theorem 3.10** (pp. 87–88, G. Kalai). Let `P` be a polyhedron of dimension `d ≥ 1` with at
most `n` facets, and let `c` be a linear functional that attains its maximum on `P` only at the
vertex `w`. From every vertex `v` an increasing walk leads to `w` whose length is at most
`2 n * (d + ⌊log₂ n⌋ - 1).choose (d - 1)`, and hence at most `2 n ^ (log₂ d + 1)`. -/
theorem theorem_3_10 (hP : TauCeti.IsConvexPolyhedron P) {d n : ℕ} (hd : affineDim P = d)
    (hd1 : 1 ≤ d) (hn : {H | IsFacet P H}.ncard ≤ n) (w : P.extremePoints ℝ)
    (hw : ∀ x ∈ P, x ≠ w → c x < c w) (v : P.extremePoints ℝ) :
    ∃ p : (graph P).Walk v w, p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧
      p.length ≤ 2 * n * (d + Nat.log 2 n - 1).choose (d - 1) ∧
        (p.length : ℝ) ≤ 2 * (n : ℝ) ^ (Real.logb 2 d + 1) := by
  have hle : ∀ x ∈ P, c x ≤ c w := fun x hx => by
    rcases eq_or_ne x w with rfl | h
    · exact le_rfl
    · exact (hw x hx h).le
  have hfin := finite_facets_of_isConvexPolyhedron hP
  obtain ⟨m, hm, p, hp, hpl⟩ := exists_isIncreasing_walk hP
    ⟨c w, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ v
    ((ncard_le_ncard (sep_subset _ _) hfin).trans hn)
  obtain rfl : m = w := by
    by_contra h
    exact (hw m m.2.1 fun h' => h (Subtype.ext h')).not_ge (hm w w.2.1)
  have hn1 : 1 ≤ n := by
    refine (hd1.trans_eq hd.symm).trans
      ((affineDim_le_ncard_facets_of_mem_extremePoints hP v.2).trans (le_trans ?_ hn))
    exact ncard_le_ncard (fun _ h => h.1) hfin
  rw [hd] at hpl
  have h := hpl.trans (stepBound_le_choose hd1 hn1)
  exact ⟨p, hp, h, (Nat.cast_le.2 h).trans (two_mul_choose_le_rpow hd1 hn1)⟩

/-- **Theorem 3.10, the bounds for `H_u(d, n)`** (pp. 87–88), for `d ≥ 1` and `n ≥ 1`:
`H_u(d, n) ≤ 2 n * (d + ⌊log₂ n⌋ - 1).choose (d - 1) ≤ 2 n ^ (log₂ d + 1) = 2 (2 d) ^ log₂ n`. -/
theorem theorem_3_10_bounds {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    maxIncreasingPolyhedron d n ≤ 2 * n * (d + Nat.log 2 n - 1).choose (d - 1) ∧
      ((2 * n * (d + Nat.log 2 n - 1).choose (d - 1) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (Real.logb 2 d + 1) ∧
      2 * (n : ℝ) ^ (Real.logb 2 d + 1) = 2 * (2 * d : ℝ) ^ Real.logb 2 n :=
  ⟨(maxIncreasingPolyhedron_le_stepBound d n).trans (stepBound_le_choose hd hn),
    two_mul_choose_le_rpow hd hn, by
      rw [two_mul_rpow_logb (by exact_mod_cast hd) (by exact_mod_cast hn)]⟩

/-- **Theorem 3.10 for arbitrary functionals**. Let `P` be a polyhedron of dimension `d ≥ 1` with at
most `n` facets, and let `c` be a linear functional that is bounded above on `P`. From every vertex
an increasing walk with at most `2 n * (d + ⌊log₂ n⌋ - 1).choose (d - 1)` steps leads to a vertex at
which `c` is maximal. General position is not needed. -/
theorem theorem_3_10_arbitrary (hP : TauCeti.IsConvexPolyhedron P) {n : ℕ} (hd : 1 ≤ affineDim P)
    (hn1 : 1 ≤ n) (hn : {H | IsFacet P H}.ncard ≤ n) (hbdd : BddAbove (c '' P))
    (v : P.extremePoints ℝ) :
    ∃ m : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c m) ∧ ∃ p : (graph P).Walk v m,
      p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧
        p.length ≤ 2 * n * (affineDim P + Nat.log 2 n - 1).choose (affineDim P - 1) := by
  obtain ⟨m, hm, p, hp, hpl⟩ := exists_isIncreasing_walk hP hbdd v
    ((ncard_le_ncard (sep_subset _ _)
      (finite_facets_of_isConvexPolyhedron hP)).trans hn)
  exact ⟨m, hm, p, hp, hpl.trans (stepBound_le_choose hd hn1)⟩

/-- **Active facets** (proof of Theorem 3.10, p. 88). Let `v` be a vertex of a polyhedron `P` of
dimension `d ≥ 2` such that at most `n` facets are active for `v`; the number of the other facets is
arbitrary, and `c` need not be bounded on `P`. An increasing edge path from `v` to the top, whose
last step can be an unbounded edge, needs at most `2 n * (d + ⌊log₂ n⌋ - 2).choose (d - 2)` steps.
For `d = 2` this can be replaced by `n`, and for `n ≤ d - 2` the vertex `v` is at the top. -/
theorem page_88_active_facets (hP : TauCeti.IsConvexPolyhedron P) (hd : 2 ≤ affineDim P) {v : E}
    (hv : v ∈ P.extremePoints ℝ) {n : ℕ}
    (hn : {H | IsFacet P H ∧ ∃ x ∈ H, c v < c x}.ncard ≤ n) :
    ReachesTop P c (2 * n * (affineDim P + Nat.log 2 n - 2).choose (affineDim P - 2)) v ∧
      (affineDim P = 2 → ReachesTop P c n v) ∧
      (n ≤ affineDim P - 2 → ∀ x ∈ P, c x ≤ c v) := by
  have h := reachesTop_of_ncard_facets_le hP c hv hn
  refine ⟨h.mono (stepBound_le_choose_sub_two hd n), fun h2 => ?_, fun hnd => ?_⟩
  · rwa [h2, stepBound_two] at h
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hd
    rw [he, stepBound_eq_zero e n (by omega)] at h
    cases h with
    | top _ h => exact h

/-- **The recursion** (proof of Theorem 3.10, p. 89). Let `1 ≤ k ≤ n`. If `r` steps suffice in
dimension `d + 1` with at most `n - k` active inequalities, `s` steps in dimension `d` with at most
`n - 1`, and `t` steps in dimension `d + 1` with at most `k - 1`, then `r + s + t` steps suffice in
dimension `d + 1` with at most `n` active inequalities. In the notation of the book:
`H̄(d, n) ≤ H̄(d, n - k) + H̄(d - 1, n - 1) + H̄(d, k - 1)`. Here the active inequalities of a
system are counted, for all systems from a fixed family `g`, and not the active facets. -/
theorem page_89_recursion {ι : Type*} (g : ι → (E →ᵃ[ℝ] ℝ)) (c : E →ₗ[ℝ] ℝ) {d n k r s t : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hr : StepsSuffice g c (d + 1) (n - k) r)
    (hs : StepsSuffice g c d (n - 1) s) (ht : StepsSuffice g c (d + 1) (k - 1) t) :
    StepsSuffice g c (d + 1) n (r + s + t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (hk.trans hkn)
  exact hr.succ hs ht (by omega)

/-- **The sharper form of the bound** (p. 90), for `d ≥ 2` and `n ≥ 1`:
`H_u(d, n) ≤ 2 n * (d + ⌊log₂ n⌋ - 2).choose (d - 2) ≤ 2 n ^ (1 + log₂ (d - 1))`. -/
theorem page_90_bounds {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    maxIncreasingPolyhedron d n ≤ 2 * n * (d + Nat.log 2 n - 2).choose (d - 2) ∧
      ((2 * n * (d + Nat.log 2 n - 2).choose (d - 2) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (1 + Real.logb 2 (d - 1)) := by
  refine ⟨(maxIncreasingPolyhedron_le_stepBound d n).trans (stepBound_le_choose_sub_two hd n), ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := two_mul_choose_add_le_rpow e hn
  rw [show e + 2 + Nat.log 2 n - 2 = e + Nat.log 2 n by omega, Nat.add_sub_cancel, add_comm 1,
    show ((e + 2 : ℕ) : ℝ) - 1 = e + 1 by push_cast; ring]
  exact h

/-- **The inequality `(a + b).choose a ≤ (a + 1) ^ b`** (p. 90). -/
theorem page_90_choose (a b : ℕ) : (a + b).choose a ≤ (a + 1) ^ b := choose_add_le_pow a b

/-- **The bound of Kalai and Kleitman** (p. 90), for `d ≥ 1` and `n ≥ 1`:
`H_u(d, n) ≤ (2 d) ^ log₂ n = n ^ (log₂ d + 1)`. -/
theorem page_90_kalai_kleitman {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (maxIncreasingPolyhedron d n : ℝ) ≤ (2 * d : ℝ) ^ Real.logb 2 n ∧
      (2 * d : ℝ) ^ Real.logb 2 n = (n : ℝ) ^ (Real.logb 2 d + 1) :=
  ⟨(Nat.cast_le.2 (maxIncreasingPolyhedron_le_stepBound d n)).trans (stepBound_le_rpow hd hn),
    two_mul_rpow_logb (by exact_mod_cast hd) (by exact_mod_cast hn)⟩

/-- The diameter of a pointed polyhedron: `Δ_u(d, n) ≤ n ^ (log₂ d + 1)`. -/
theorem maxDiamPolyhedron_le_rpow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (maxDiamPolyhedron d n : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 d + 1) := by
  have h := page_90_kalai_kleitman hd hn
  rw [← h.2]
  exact (Nat.cast_le.2 (page_88_inequalities d n).2).trans h.1

/-- **Polytopes with `2 d` facets** (p. 90): `Δ(d, 2 d) ≤ (2 d) ^ (log₂ d + 1)`. -/
theorem page_90_two_mul {d : ℕ} (hd : 1 ≤ d) :
    (maxDiam d (2 * d) : ℝ) ≤ (2 * d : ℝ) ^ (Real.logb 2 d + 1) := by
  have h := (Nat.cast_le.2 (page_88_inequalities d (2 * d)).1).trans
    (maxDiamPolyhedron_le_rpow hd (show 1 ≤ 2 * d by omega))
  rwa [Nat.cast_mul, Nat.cast_two] at h

/-- **The earlier bounds** (p. 87), for `d ≥ 1` and `n ≥ 2`: `Δ_u(d, n) < n ^ (log₂ d + 2)` and
`Δ_u(d, n) < n ^ (2 log₂ d + 3)`. -/
theorem page_87_bounds {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (maxDiamPolyhedron d n : ℝ) < (n : ℝ) ^ (Real.logb 2 d + 2) ∧
      (maxDiamPolyhedron d n : ℝ) < (n : ℝ) ^ (2 * Real.logb 2 d + 3) := by
  have h := maxDiamPolyhedron_le_rpow hd (one_le_two.trans hn)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.logb 2 d := Real.logb_nonneg one_lt_two (by exact_mod_cast hd)
  exact ⟨h.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith)),
    h.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith))⟩

end LecturesOnPolytopes
