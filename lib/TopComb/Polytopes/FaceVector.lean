module

public import TopComb.Polytopes.FaceDictionary
public import TopComb.Polytopes.UpperBoundEquality

/-!
# The f-vector of a polytope

The f-vector of a polytope of dimension `d` is `(f_(-1), f_0, …, f_(d-1), f_d)`, where `f_i` is the
number of the faces of dimension `i`, the empty face has dimension `-1`, and `f_(-1) = f_d = 1`. The
entry `f_(k-1)` is written `TopComb.Polytopes.fVector P k`: the number of the elements of rank `k`
of the face lattice.

* `TopComb.Polytopes.fVector_zero`, `fVector_one`, `fVector_affineDim`: `f_(-1) = 1`, `f_0` is the
  number of the vertices, and `f_d = 1`.
* `TopComb.Polytopes.fVector_succ`: `f_k` as the number of the faces of dimension `k`.
* `TopComb.Polytopes.fVector_eq_augFaceCount`: for a simplicial polytope the entries `f_(k-1)`,
  `k ≤ d`, are the face numbers of the boundary complex.
* `TopComb.Polytopes.fVector_eq_of_orderIso`: combinatorially equivalent polytopes have the same
  f-vector.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Definition 8.16.
-/

@[expose] public section

open Set Convex PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {k d : ℕ}

/-- The entry `f_(k-1)` of the f-vector of `P`: the number of the faces of rank `k`, where the empty
face has rank `0` and a face of dimension `i` has rank `i + 1`. -/
noncomputable def fVector (P : Set E) (k : ℕ) : ℕ := {F : FaceLattice P | faceRank F.1 = k}.ncard

/-- `f_(-1) = 1`: the empty face. -/
@[simp] theorem fVector_zero (P : Set E) : fVector P 0 = 1 := by
  rw [fVector, ncard_eq_one]
  refine ⟨⟨∅, isFace_empty P⟩, ?_⟩
  ext F
  rw [mem_ofPred_eq, faceRank_eq_zero_iff, mem_singleton_iff, Subtype.ext_iff]

theorem fVector_succ_eq_faceCount (P : Set E) (k : ℕ) : fVector P (k + 1) = faceCount P k :=
  (faceCount_eq_ncard_faceRank P k).symm

/-- The entry `f_k` is the number of the faces of dimension `k`. -/
theorem fVector_succ (P : Set E) (k : ℕ) : fVector P (k + 1) = {G | IsKFace P k G}.ncard := by
  rw [fVector_succ_eq_faceCount, Convex.faceCount_def, ← Nat.card_coe_set_eq]
  rfl

variable [FiniteDimensional ℝ E]

/-- `f_0` is the number of the vertices. -/
theorem fVector_one (hP : IsPolytope P) : fVector P 1 = (P.extremePoints ℝ).ncard := by
  rw [← zero_add 1, fVector_succ_eq_faceCount, faceCount_zero_eq hP]

/-- `f_d = 1`: the only face of dimension `d = dim P` is `P`. -/
theorem fVector_affineDim (hP : IsPolytope P) (hne : P.Nonempty) :
    fVector P (affineDim P + 1) = 1 := by
  rw [fVector_succ, ncard_eq_one]
  refine ⟨P, ?_⟩
  ext G
  rw [mem_ofPred_eq, mem_singleton_iff, isKFace_iff]
  constructor
  · rintro ⟨hG, hGne, hdim⟩
    by_contra hne'
    exact (affineDim_lt_of_isFace_ne hP.convex hG hGne hne').ne hdim
  · rintro rfl
    exact ⟨isFace_self _, hne, rfl⟩

/-- There are no faces of dimension greater than `dim P`. -/
theorem fVector_eq_zero (h : affineDim P + 1 < k) : fVector P k = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h0 : {G | IsKFace P i G} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun G hG => ?_
    have h1 := affineDim_mono (IsExposed.subset hG.1)
    have h2 := hG.2.2
    omega
  rw [fVector_succ, h0, ncard_empty]

/-- **The f-vector of a simplicial polytope** consists of the face numbers of the boundary complex
and of `f_d = 1`. -/
theorem fVector_eq_augFaceCount (hP : IsPolytope P) (hs : IsSimplicial P)
    (hk : k ≤ affineDim P) : fVector P k = (boundaryComplex P).augFaceCount k := by
  cases k with
  | zero => rw [fVector_zero, augFaceCount_zero]
  | succ i => rw [fVector_succ, ncard_isKFace_eq_augFaceCount hP hs (by omega)]

/-- The f-vector is an invariant of the face lattice. -/
theorem fVector_eq_of_orderIso {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) (k : ℕ) : fVector P k = fVector Q k := by
  cases k with
  | zero => rw [fVector_zero, fVector_zero]
  | succ i => rw [fVector_succ_eq_faceCount, fVector_succ_eq_faceCount,
      faceCount_eq_of_orderIso hP hQ e]

end TopComb.Polytopes
