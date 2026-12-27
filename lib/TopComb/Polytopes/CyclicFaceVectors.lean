module

public import TopComb.FaceNumbers.CyclicPeaks
public import TopComb.Polytopes.ConnectedSums
public import TopComb.Polytopes.CyclicTypes

/-!
# The f-vectors of cyclic polytopes, their polars, and their connected sums

* `TopComb.Polytopes.fVector_cyclicPolytope`: the entries of the f-vector of `C_d(n)`.
* `TopComb.Polytopes.IsCombinatoriallyPolar.fVector_eq`: polar polytopes have reversed f-vectors.
* `TopComb.Polytopes.exists_forall_fVector_cyclicPolytope_peak`,
  `TopComb.Polytopes.exists_forall_fVector_polar_peak`: for fixed `d ≥ 3` and large `n` the f-vector
  of `C_d(n)` has its peak in dimension `⌊3 (d - 1) / 4⌋`, and that of the polar polytope has its
  peak in dimension `⌈(d - 1) / 4⌉`.
* `TopComb.Polytopes.IsConnectedSum.fVector_polar`: the f-vector of a connected sum of a polytope
  and a polar polytope.
* `TopComb.Polytopes.exists_forall_not_isUnimodalUpTo`: **for fixed `d ≥ 8` and large `n` the
  connected sums of `C_d(n)` and its polar have f-vectors that are not unimodal.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 8.41.
-/

public section

open Set Convex OrderDual TopComb.Polytope TopComb.PolytopeTverberg TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {d k l N : ℕ}

/-- **The f-vector of the cyclic polytope** `C_d(N + 1)`, `N ≥ d ≥ 2`. -/
theorem fVector_cyclicPolytope {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N)
    (hk : k ≤ d) : fVector (cyclicPolytope d t) k = cyclicFaceNumber (N + 1) d k := by
  rcases k with _ | k
  · rw [fVector_zero, cyclicFaceNumber]
    simp [cyclicHNumber]
  · rw [fVector_succ, ncard_isKFace_eq_cyclicFaceNumber (isPolytope_cyclicPolytope d t)
      (isSimplicial_hull_cyclicPts ht) (finrank_vectorSpan_hull_cyclicPts ht hd)
      (isNeighborly_cyclicPolytope ht (by omega)) hk, ncard_extremePoints_cyclicPolytope ht h2]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P F S : Set E} {Q : Set E'}

/-- **Polar polytopes have reversed f-vectors.** -/
theorem IsCombinatoriallyPolar.fVector_eq (h : IsCombinatoriallyPolar P Q) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hkl : k + l = faceRank Q) : fVector Q l = fVector P k := by
  obtain ⟨e⟩ := h
  rw [fVector, fVector]
  refine (ncard_congr (fun F _ => ofDual (e F)) (fun F hF => ?_) (fun F G _ _ hFG => ?_)
    fun G hG => ?_).symm
  · have h1 := faceRank_add_faceRank_of_orderIso_dual hP hQ e F
    rw [mem_ofPred_eq] at hF ⊢
    omega
  · exact e.injective (ofDual.injective hFG)
  · have h1 := faceRank_add_faceRank_of_orderIso_dual hP hQ e (e.symm (toDual G))
    rw [e.apply_symm_apply, ofDual_toDual] at h1
    rw [mem_ofPred_eq] at hG
    refine ⟨e.symm (toDual G), ?_, by rw [e.apply_symm_apply, ofDual_toDual]⟩
    rw [mem_ofPred_eq]
    omega

/-- **The peak of the f-vector of a cyclic polytope with many vertices**: for `d ≥ 3`,
`p = ⌊3 (d - 1) / 4⌋` and all sufficiently large `n`, the f-vector of `C_d(n)` satisfies
`f_(-1) < f_0 < … < f_p > … > f_(d-1)`. -/
theorem exists_forall_fVector_cyclicPolytope_peak (hd : 3 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t →
      (∀ k ≤ 3 * (d - 1) / 4,
        fVector (cyclicPolytope d t) k < fVector (cyclicPolytope d t) (k + 1)) ∧
      ∀ k, 3 * (d - 1) / 4 < k → k < d →
        fVector (cyclicPolytope d t) (k + 1) < fVector (cyclicPolytope d t) k := by
  obtain ⟨n₀, h0, h⟩ := exists_forall_cyclicFaceNumber_peak hd
  refine ⟨n₀, fun N hN t ht => ?_⟩
  have key : ∀ k ≤ d, fVector (cyclicPolytope d t) k = cyclicFaceNumber (N + 1) d k :=
    fun k hk => fVector_cyclicPolytope ht (by omega) (by omega) hk
  refine ⟨fun k hk => ?_, fun k hk hkd => ?_⟩
  · rw [key k (by omega), key (k + 1) (by omega)]
    exact (h (N + 1) hN).1 k hk
  · rw [key k (by omega), key (k + 1) (by omega)]
    exact (h (N + 1) hN).2 k hk hkd

/-- **The peak of the f-vector of the polar of a cyclic polytope with many vertices**: for `d ≥ 3`,
`q = ⌈(d - 1) / 4⌉ = ⌊(d + 2) / 4⌋` and all sufficiently large `n`, the f-vector of a polytope that
is polar to `C_d(n)` satisfies `f_(-1) < f_0 < … < f_q > … > f_(d-1)`. -/
theorem exists_forall_fVector_polar_peak (hd : 3 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t → ∀ {E' : Type*}
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {Q : Set E'},
      IsPolytope Q → IsCombinatoriallyPolar (cyclicPolytope d t) Q →
      (∀ k ≤ (d + 2) / 4, fVector Q k < fVector Q (k + 1)) ∧
      ∀ k, (d + 2) / 4 < k → k < d → fVector Q (k + 1) < fVector Q k := by
  obtain ⟨n₀, h⟩ := exists_forall_fVector_cyclicPolytope_peak hd
  refine ⟨max n₀ (d + 1), fun N hN t ht E' _ _ _ Q hQ hpol => ?_⟩
  have hC := isPolytope_cyclicPolytope d t
  have hdN : d ≤ N := by omega
  have hdC : affineDim (cyclicPolytope d t) = d := finrank_vectorSpan_hull_cyclicPts ht hdN
  have hQd : affineDim Q = d := (hpol.affineDim_eq hC hQ).symm.trans hdC
  have hr : faceRank Q = d + 1 := by
    rw [faceRank_of_nonempty (nonempty_of_affineDim_pos (by omega)), hQd]
  have key : ∀ k l, k + l = d + 1 → fVector Q l = fVector (cyclicPolytope d t) k :=
    fun k l hkl => hpol.fVector_eq hC hQ (hkl.trans hr.symm)
  obtain ⟨h1, h2⟩ := h N (by omega) t ht
  refine ⟨fun k hk => ?_, fun k hk hkd => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h3 := faceRank_le_ncard_extremePoints hQ
      rw [fVector_zero, zero_add, fVector_one hQ]
      omega
    · have h3 := h2 (d - k) (by omega) (by omega)
      rw [key (d - k + 1) k (by omega), key (d - k) (k + 1) (by omega)]
      exact h3
  · have h3 := h1 (d - k) (by omega)
    rw [key (d - k + 1) k (by omega), key (d - k) (k + 1) (by omega)]
    exact h3

/-- **The f-vector of a connected sum of polar polytopes**: `f_i(P) + f_(d-1-i)(P)`, minus `1` for
`i = 0` and for `i = d - 1`. -/
theorem IsConnectedSum.fVector_polar {v : E'} (h : IsConnectedSum P F Q v S) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hpol : IsCombinatoriallyPolar P Q) (hk : 1 ≤ k) (hkd : k ≤ affineDim P) :
    fVector S k + (if k = 1 then 1 else 0) + (if k = affineDim P then 1 else 0) =
      fVector P k + fVector P (affineDim P + 1 - k) := by
  have hdim := hpol.affineDim_eq hP hQ
  rw [h.fVector_add hP hQ hdim hk hkd]
  congr 1
  refine hpol.fVector_eq hP hQ ?_
  rw [faceRank_of_nonempty (nonempty_of_affineDim_pos (by omega)), ← hdim]
  omega

/-- **Connected sums with f-vectors that are not unimodal**: let `d ≥ 8`. For all sufficiently large
`n`, every connected sum of the cyclic polytope `C_d(n)` and a polar polytope has
`f_2 > f_m < f_(d-3)` for `m = ⌊(d - 1) / 2⌋`. -/
theorem exists_forall_not_isUnimodalUpTo (hd : 8 ≤ d) :
    ∃ n₀, ∀ N, n₀ ≤ N + 1 → ∀ t : Fin (N + 1) → ℝ, StrictMono t → ∀ {E' : Type*}
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {Q : Set E'},
      IsPolytope Q → IsCombinatoriallyPolar (cyclicPolytope d t) Q → ∀ {F S v},
      IsConnectedSum (cyclicPolytope d t) F Q v S →
      fVector S ((d + 1) / 2) < fVector S 3 ∧ fVector S ((d + 1) / 2) < fVector S (d - 2) ∧
        ¬IsUnimodalUpTo (d + 1) (fVector S) := by
  obtain ⟨n₀, h0, h⟩ := exists_forall_cyclicFaceNumber_add_lt hd
  refine ⟨n₀, fun N hN t ht E' _ _ _ Q hQ hpol F S v hS => ?_⟩
  have hC := isPolytope_cyclicPolytope d t
  have hdN : d ≤ N := by omega
  have hdC : affineDim (cyclicPolytope d t) = d := finrank_vectorSpan_hull_cyclicPts ht hdN
  have key : ∀ k, 2 ≤ k → k < d → fVector S k =
      cyclicFaceNumber (N + 1) d k + cyclicFaceNumber (N + 1) d (d + 1 - k) := by
    intro k hk hkd
    have h1 := hS.fVector_polar hC hQ hpol (k := k) (by omega) (by omega)
    rwa [hdC, ite_eq_right (by omega), ite_eq_right (by omega),
      fVector_cyclicPolytope ht (by omega) hdN hkd.le,
      fVector_cyclicPolytope ht (by omega) hdN (by omega)] at h1
  have h1 := h (N + 1) hN
  have h2 := key ((d + 1) / 2) (by omega) (by omega)
  have h3 := key 3 (by omega) (by omega)
  have h4 := key (d - 2) (by omega) (by omega)
  rw [show d + 1 - 3 = d - 2 by omega] at h3
  rw [show d + 1 - (d - 2) = 3 by omega] at h4
  have h5 : fVector S ((d + 1) / 2) < fVector S 3 := by omega
  have h6 : fVector S ((d + 1) / 2) < fVector S (d - 2) := by omega
  exact ⟨h5, h6, not_isUnimodalUpTo (by omega : 3 ≤ (d + 1) / 2) (by omega) (by omega) h5 h6⟩

end TopComb.Polytopes
