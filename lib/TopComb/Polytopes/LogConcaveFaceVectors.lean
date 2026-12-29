module

public import TopComb.FaceNumbers.LogConcavity
public import TopComb.Polytopes.CyclicFaceVectors

/-!
# The f-vectors of cyclic polytopes are log-concave and unimodal

Let `C_d(v)` be the convex hull of `v ≥ d + 1` points on the moment curve in `ℝ^d`, `d ≥ 0`, with
the f-vector `(f_(-1), f_0, …, f_(d-1))` and `f_d = 1`.

* `TopComb.Polytopes.isLogConcaveUpTo_fVector_cyclicPolytope`: **the f-vectors of cyclic polytopes
  are log-concave**, `f_(i-1) f_(i+1) ≤ f_i ^ 2` for `0 ≤ i ≤ d - 1`.
* `TopComb.Polytopes.isUnimodalUpTo_fVector_cyclicPolytope`: **the f-vectors of cyclic polytopes
  are unimodal**.

## References

* L. Major, *Unimodality of f-vectors of cyclic polytopes*, arXiv:1106.4597.
-/

public section

open Set Convex TopComb.Polytope TopComb.PolytopeTverberg TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {d k N : ℕ}

/-- The parameters of a cyclic polytope can be sorted. -/
theorem exists_strictMono_cyclicPolytope_eq (d : ℕ) {t : Fin (N + 1) → ℝ}
    (ht : Function.Injective t) :
    ∃ s : Fin (N + 1) → ℝ, StrictMono s ∧ cyclicPolytope d s = cyclicPolytope d t := by
  refine ⟨t ∘ Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp (Tuple.sort t).injective), ?_⟩
  rw [cyclicPolytope, cyclicPolytope]
  exact congrArg _ ((Tuple.sort t).surjective.range_comp (cyclicPts d t))

/-- The entries of the f-vector of a cyclic polytope are positive. -/
theorem fVector_cyclicPolytope_pos {t : Fin (N + 1) → ℝ} (ht : Function.Injective t) (hd : d ≤ N)
    (hk : k ≤ d + 1) : 0 < fVector (cyclicPolytope d t) k := by
  obtain ⟨s, hs, hst⟩ := exists_strictMono_cyclicPolytope_eq d ht
  rw [← hst]
  have hP := isPolytope_cyclicPolytope d s
  have hdim : affineDim (cyclicPolytope d s) = d := finrank_vectorSpan_hull_cyclicPts hs hd
  have hne : (cyclicPolytope d s).Nonempty := (range_nonempty (cyclicPts d s)).convexHull
  rcases hk.eq_or_lt with rfl | hk
  · have h := fVector_affineDim hP hne
    rw [hdim] at h
    rw [h]
    exact Nat.one_pos
  · rcases k with _ | k
    · rw [fVector_zero]
      exact Nat.one_pos
    · rcases (show 1 ≤ d by omega).eq_or_lt with rfl | h2
      · obtain rfl : k = 0 := by omega
        have h := faceRank_le_ncard_extremePoints hP
        rw [faceRank_of_nonempty hne] at h
        rw [zero_add, fVector_one hP]
        omega
      · rw [fVector_cyclicPolytope hs h2 hd (by omega)]
        exact cyclicFaceNumber_pos (by omega) (by omega)

/-- **The f-vectors of cyclic polytopes are log-concave** (the theorem of arXiv:1106.4597, for even
and for odd `d`): let `P` be the convex hull of `N + 1 ≥ d + 1` points on the moment curve in `ℝ^d`.
Then `f_(i-1) f_(i+1) ≤ f_i ^ 2` for `0 ≤ i ≤ d - 1`, where `f_i = fVector P (i + 1)` is the number
of the faces of dimension `i`, `f_(-1) = 1` and `f_d = 1`. -/
theorem isLogConcaveUpTo_fVector_cyclicPolytope {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    (hd : d ≤ N) : IsLogConcaveUpTo (d + 1) (fVector (cyclicPolytope d t)) := by
  intro k hk
  have hpos := fVector_cyclicPolytope_pos ht hd (k := k + 1) (by omega)
  obtain ⟨s, hs, hst⟩ := exists_strictMono_cyclicPolytope_eq d ht
  rw [← hst] at hpos ⊢
  have hP := isPolytope_cyclicPolytope d s
  have hdim : affineDim (cyclicPolytope d s) = d := finrank_vectorSpan_hull_cyclicPts hs hd
  have hne : (cyclicPolytope d s).Nonempty := (range_nonempty (cyclicPts d s)).convexHull
  have hlast := fVector_affineDim hP hne
  rw [hdim] at hlast
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rcases (show k ≤ e by omega).eq_or_lt with rfl | hke
  · rw [hlast, mul_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [fVector_zero]
      exact Nat.one_le_pow _ _ hpos
    · rw [fVector_cyclicPolytope hs (by omega) hd (by omega),
        fVector_cyclicPolytope hs (by omega) hd le_rfl]
      exact cyclicFaceNumber_le_sq (by omega)
  · rw [fVector_cyclicPolytope hs (by omega) hd (by omega),
      fVector_cyclicPolytope hs (by omega) hd (by omega),
      fVector_cyclicPolytope hs (by omega) hd (by omega)]
    exact isLogConcaveUpTo_cyclicFaceNumber (by omega) k (by omega)

/-- The f-vector of a cyclic polytope with the entry `f_d = 1` at the end is unimodal. -/
theorem isUnimodalUpTo_succ_fVector_cyclicPolytope {t : Fin (N + 1) → ℝ}
    (ht : Function.Injective t) (hd : d ≤ N) :
    IsUnimodalUpTo (d + 1) (fVector (cyclicPolytope d t)) :=
  isUnimodalUpTo_natCast.1 ((isLogConcaveUpTo_natCast.2
    (isLogConcaveUpTo_fVector_cyclicPolytope ht hd)).isUnimodalUpTo fun _ hk => by
      exact_mod_cast fVector_cyclicPolytope_pos ht hd hk)

/-- **The f-vectors of cyclic polytopes are unimodal** (arXiv:1106.4597): let `P` be the convex hull
of `N + 1 ≥ d + 1` points on the moment curve in `ℝ^d`. Then there is an index `j` with
`f_(-1) ≤ f_0 ≤ … ≤ f_j ≥ … ≥ f_(d-1)`. -/
theorem isUnimodalUpTo_fVector_cyclicPolytope {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    (hd : d ≤ N) : IsUnimodalUpTo d (fVector (cyclicPolytope d t)) :=
  isUnimodalUpTo_natCast.1 ((isLogConcaveUpTo_natCast.2
    ((isLogConcaveUpTo_fVector_cyclicPolytope ht hd).mono (Nat.le_succ d))).isUnimodalUpTo
      fun _ hk => by exact_mod_cast fVector_cyclicPolytope_pos ht hd (by omega))

end TopComb.Polytopes
