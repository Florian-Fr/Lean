module

public import TopComb.ShellableCount.Basic
public import TopComb.FaceNumbers.UpperBound
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.FaceNumbers.CohenMacaulay

/-!
# Facets of shellable spheres

An explicit power bound follows from the upper bound theorem and
the cyclic h-vector.
-/

@[expose] public section

open TopComb.FaceNumbers TopComb.ShellableCount Finset

namespace TopComb.SphereCounts

theorem cyclic_facets {d N : ℕ} (hd : d ≤ N) (hn : 0 < N) :
    cyclicFaceNumber N d d ≤ (d + 1) * N ^ (d / 2) := by
  unfold cyclicFaceNumber
  calc
    _ ≤ ∑ _k ∈ range (d+1), N ^ (d/2) := by
      refine sum_le_sum fun k _ => ?_
      rw [Nat.choose_self, one_mul, cyclicHNumber]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (show
        N - d + min k (d-k) - 1 ≤ N by omega) _).trans (Nat.pow_le_pow_right hn (by omega)))
    _ = _ := by simp

/-- The facet count is bounded by a constant times `N^⌊(D+1)/2⌋`. -/
theorem facets {D N : ℕ} {K : PreAbstractSimplicialComplex ℕ} (h : K ∈ spheres D N)
    (hn : D + 1 ≤ N) : K.faceCount D ≤ (D + 2) * N ^ ((D+1)/2) := by
  have hv : K.faceCount 0 = N := by
    rw [← card_vertices_eq_faceCount_zero]
    have he : (fun v : ℕ => ({v} : Finset ℕ) ∈ K) = (fun v => v < N) :=
      funext fun v => propext (h.2.2 v)
    rw [he]
    exact (Nat.card_congr (Fin.equivSubtype.symm)).trans (by simp)
  have hb := faceCount_le_of_isEulerianSphere h.1
    (isEulerianSphere_of_isCombinatorialSphere h.2.1) D
  rw [hv] at hb
  exact hb.trans (cyclic_facets hn (by omega))

end TopComb.SphereCounts
