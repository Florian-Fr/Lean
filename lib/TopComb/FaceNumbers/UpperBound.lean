module

public import TopComb.FaceNumbers.Shellable
public import TopComb.FaceNumbers.PolytopeShelling
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The upper bound theorem

P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179–184:
among all polytopes of dimension `d` with `n` vertices the cyclic polytope has the largest number of
faces of every dimension. This file proves the theorem for simplicial polytopes in the numerical
form; the face numbers of the cyclic polytopes and the comparison are in
`TopComb.FaceNumbers.Cyclic`.

* `TopComb.FaceNumbers.cyclicHNumber n d i`: the number `binom (n - d + l - 1) l`,
  `l = min i (d - i)`, the `i`-th `h`-number of the cyclic `d`-polytope with `n` vertices.
* `TopComb.FaceNumbers.cyclicFaceNumber n d j`: the number of faces with `j` vertices computed from
  these `h`-numbers; it is `binom n j` for `2 j ≤ d` (`cyclicFaceNumber_eq_choose`).
* `TopComb.FaceNumbers.augFaceCount_le_cyclicFaceNumber`: the passage from the `h`-vector to the
  `f`-vector, for every complex with `h_{d-i} = h_i` and `h_i ≤ binom (n - d + i - 1) i`.
* `TopComb.FaceNumbers.faceCount_boundaryComplex_le`: **the upper bound theorem for simplicial
  polytopes**.
* `TopComb.FaceNumbers.faceCount_le_of_isShellable`: the upper bound theorem for shellable complexes
  that satisfy the Dehn–Sommerville equations, in particular for shellable Eulerian spheres
  (`TopComb.FaceNumbers.faceCount_le_of_isEulerianSphere`).
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.FaceNumbers

/-! ### The numbers -/

/-- The `i`-th `h`-number of the cyclic polytope of dimension `d` with `n` vertices:
`binom (n - d + l - 1) l` with `l = min i (d - i)`. -/
def cyclicHNumber (n d i : ℕ) : ℕ :=
  (n - d + min i (d - i) - 1).choose (min i (d - i))

/-- The number of faces with `j` vertices of the cyclic polytope of dimension `d` with `n` vertices,
in terms of its `h`-numbers. -/
def cyclicFaceNumber (n d j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (j + 1), (d - k).choose (j - k) * cyclicHNumber n d k

/-- `∑_{k ≤ j} binom (d - k) (j - k) binom (n - d + k - 1) k = binom n j` for `j ≤ d < n`. -/
theorem sum_choose_mul_choose {n d j : ℕ} (hj : j ≤ d) (hd : d < n) :
    ∑ k ∈ Finset.range (j + 1), (d - k).choose (j - k) * (n - d + k - 1).choose k =
      n.choose j := by
  -- Compare coefficients in `(1 - X)⁻⁽ᵈ⁻ʲ⁺¹⁾ (1 - X)⁻⁽ⁿ⁻ᵈ⁾ = (1 - X)⁻⁽ⁿ⁻ʲ⁺¹⁾`.
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hd
  have h : (PowerSeries.mk 1 : PowerSeries ℤ) ^ (b + 1) * (PowerSeries.mk 1) ^ (a + 1) =
      (PowerSeries.mk 1) ^ (a + b + 1 + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [PowerSeries.mk_one_pow_eq_mk_choose_add] at h
  have h' := congrArg (PowerSeries.coeff j) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h'
  simp only [PowerSeries.coeff_mk] at h'
  have h'' : (∑ k ∈ Finset.range (j + 1), (b + k).choose b * (a + (j - k)).choose a) =
      (a + b + 1 + j).choose (a + b + 1) := by exact_mod_cast h'
  rw [show j + a + b + 1 = a + b + 1 + j by ring,
    ← Nat.choose_symm_add (a := a + b + 1) (b := j), ← h'']
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show j + a - k = a + (j - k) by omega, show a + b + 1 + j - (j + a) + k - 1 = b + k by omega,
    ← Nat.choose_symm_add (a := a), ← Nat.choose_symm_add (a := b), mul_comm]

/-- The cyclic polytope is neighborly: for `2 j ≤ d` it has `binom n j` faces with `j` vertices. -/
theorem cyclicFaceNumber_eq_choose {n d j : ℕ} (hj : 2 * j ≤ d) (hd : d < n) :
    cyclicFaceNumber n d j = n.choose j := by
  rw [← sum_choose_mul_choose (by omega : j ≤ d) hd]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [cyclicHNumber, min_eq_left (by omega)]

/-! ### From the h-vector to the f-vector -/

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- If `K` has all `binom n j` faces with `j` vertices for `j ≤ i`, then
`h_i = binom (n - d + i - 1) i`. -/
theorem hNumber_eq_of_augFaceCount_eq {n i : ℕ} (hd : d < n) (hi : i ≤ d)
    (h : ∀ j ≤ i, K.augFaceCount j = n.choose j) :
    K.hNumber d i = (n - d + i - 1).choose i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h1 := augFaceCount_eq_sum_hNumber (K := K) hi
    rw [h i le_rfl, ← sum_choose_mul_choose hi hd, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_sum] at h1
    have h2 : ∑ k ∈ Finset.range i, (((d - k).choose (i - k) * (n - d + k - 1).choose k : ℕ) : ℤ) =
        ∑ k ∈ Finset.range i, ((d - k).choose (i - k) : ℤ) * K.hNumber d k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [ih k hk' (by omega) fun j hj => h j (by omega), Nat.cast_mul]
    rw [h2] at h1
    simpa using (add_left_cancel h1).symm

/-- **From the h-vector to the f-vector.** Let `h_{d-i} = h_i` for `i ≤ d` and
`h_i ≤ binom (n - d + i - 1) i` for `2 i ≤ d`. Then `K` has at most as many faces with `j` vertices
as the cyclic polytope of dimension `d` with `n` vertices. -/
theorem augFaceCount_le_cyclicFaceNumber {n : ℕ}
    (hsymm : ∀ i ≤ d, K.hNumber d (d - i) = K.hNumber d i)
    (hle : ∀ i, 2 * i ≤ d → K.hNumber d i ≤ (n - d + i - 1).choose i) {j : ℕ} (hj : j ≤ d) :
    K.augFaceCount j ≤ cyclicFaceNumber n d j := by
  have key : ∀ i ≤ d, K.hNumber d i ≤ cyclicHNumber n d i := by
    intro i hi
    rcases le_total i (d - i) with h | h
    · rw [cyclicHNumber, min_eq_left h]
      exact hle i (by omega)
    · rw [cyclicHNumber, min_eq_right h, ← hsymm i hi]
      exact hle (d - i) (by omega)
  have h1 := augFaceCount_eq_sum_hNumber (K := K) hj
  have h2 : (K.augFaceCount j : ℤ) ≤ cyclicFaceNumber n d j := by
    rw [h1, cyclicFaceNumber, Nat.cast_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (key k (by have := Finset.mem_range.mp hk; omega))
      (Nat.cast_nonneg _)
  exact_mod_cast h2

/-- **The upper bound theorem for shellable complexes that satisfy the Dehn–Sommerville equations.**
A shellable complex of dimension `d` with `n` vertices and `h_{d+1-i} = h_i` has at most as many
`j`-dimensional faces as the cyclic polytope of dimension `d + 1` with `n` vertices. -/
theorem faceCount_le_of_isShellable (hK : K.IsShellable d)
    (hsymm : ∀ i ≤ d + 1, K.hNumber (d + 1) (d + 1 - i) = K.hNumber (d + 1) i) (j : ℕ) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) := by
  rcases eq_or_ne K ⊥ with rfl | hne
  · rw [faceCount_bot]; exact Nat.zero_le _
  rcases Nat.lt_or_ge d j with hj | hj
  · rw [K.faceCount_eq_zero_of_bound (fun σ hσ => hK.isPure.card_le hσ) (by omega : d + 1 ≤ j)]
    exact Nat.zero_le _
  · rw [← augFaceCount_succ]
    exact augFaceCount_le_cyclicFaceNumber hsymm (fun i _ => hNumber_le_of_isShellable hK hne i)
      (by omega)

/-- **The upper bound theorem for shellable spheres.** A shellable complex of dimension `d` with `n`
vertices in which the complex and all links of faces have the Euler characteristic of a sphere of
the same dimension has at most as many `j`-dimensional faces as the cyclic polytope of dimension
`d + 1` with `n` vertices. -/
theorem faceCount_le_of_isEulerianSphere [DecidableEq ι] (hK : K.IsShellable d)
    (hE : K.IsEulerianSphere (d + 1)) (j : ℕ) :
    K.faceCount j ≤ cyclicFaceNumber (K.faceCount 0) (d + 1) (j + 1) :=
  faceCount_le_of_isShellable hK (fun _ hi => hE.hNumber_sub_eq hi) j

/-! ### Polytopes -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- The boundary complex of a polytope of positive dimension has the vertices of the polytope. -/
theorem faceCount_zero_boundaryComplex (hP : Convex.IsPolytope P)
    (hd : 0 < Module.finrank ℝ (vectorSpan ℝ P)) :
    (boundaryComplex P).faceCount 0 = (P.extremePoints ℝ).ncard := by
  rw [faceCount_def]
  symm
  refine Set.ncard_congr (fun v _ => {v}) ?_ ?_ ?_
  · intro v hv
    refine ⟨⟨Finset.singleton_nonempty v, by simpa using hv, {v}, ?_, ?_, by simp⟩, by simp⟩
    · exact hP.isFace_iff_convex_and_isExtreme.mpr
        ⟨convex_singleton v, isExtreme_singleton.mpr hv⟩
    · rintro rfl
      rw [vectorSpan_singleton, finrank_bot] at hd
      exact lt_irrefl _ hd
  · exact fun a b _ _ h => Finset.singleton_injective h
  · rintro σ ⟨hσ, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, by simpa using hσ.2.1, rfl⟩

/-- **The upper bound theorem for simplicial polytopes** (P. McMullen, 1970). A simplicial polytope
of dimension `d + 1` with `n` vertices has at most as many `j`-dimensional proper faces as the cyclic
polytope of dimension `d + 1` with `n` vertices. -/
theorem faceCount_boundaryComplex_le (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) (j : ℕ) :
    (boundaryComplex P).faceCount j ≤
      cyclicFaceNumber (P.extremePoints ℝ).ncard (d + 1) (j + 1) := by
  rw [← faceCount_zero_boundaryComplex hP (by omega)]
  exact faceCount_le_of_isShellable (isShellable_boundaryComplex hP hsimp hd)
    (fun _ hi => hNumber_sub_eq_boundaryComplex hP hsimp hd hi) j

/-- **The upper bound for the h-vector of a simplicial polytope** (P. McMullen, 1970): for a
simplicial polytope of dimension `d + 1` with `n` vertices,
`h_i ≤ binom (n - d - 1 + i - 1) i`. -/
theorem hNumber_boundaryComplex_le (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) (i : ℕ) :
    (boundaryComplex P).hNumber (d + 1) i ≤
      ((P.extremePoints ℝ).ncard - (d + 1) + i - 1).choose i := by
  rw [← faceCount_zero_boundaryComplex hP (by omega)]
  exact hNumber_le_of_isShellable (isShellable_boundaryComplex hP hsimp hd)
    (boundaryComplex_ne_bot hP hsimp hd) i

end TopComb.FaceNumbers
