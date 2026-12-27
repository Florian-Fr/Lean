module

public import TopComb.FaceNumbers.PolytopeShelling
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TopComb.Polytopes.Eulerian

/-!
# Lecture 8: face numbers, h-vectors and the Dehn–Sommerville equations

G. M. Ziegler, *Lectures on Polytopes*, Sections 8.2 and 8.3, pp. 245–252.

The number of the `j`-dimensional faces of a polytope `P` is `{G | Convex.IsKFace P j G}.ncard`. For
an abstract simplicial complex `K` the number `K.augFaceCount i` is the entry `f_(i-1)` of the
f-vector, with the value `1` for `i = 0`, and `K.hNumber d k` is the entry `h_k` of the h-vector of
a complex of dimension `d - 1`. The library polynomial `K.fPolynomial d` has the coefficients of the
polynomial of the book in the opposite order; here the polynomials of the book are written out.
-/

@[expose] public section

open Set Convex Polynomial PreAbstractSimplicialComplex TopComb.Polytopes TopComb.Polytope
open TopComb.FaceNumbers

namespace LecturesOnPolytopes

section EulerPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Corollary 8.17** (p. 246), the Euler–Poincaré formula. The numbers `f_i` of the faces of a
nonempty polytope of dimension `d` satisfy `f_0 - f_1 + ⋯ + (-1)^(d-1) f_(d-1) = 1 - (-1)^d`. -/
theorem corollary_8_17 {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) :
    ∑ i ∈ Finset.range (affineDim P), (-1 : ℤ) ^ i * {G | IsKFace P i G}.ncard =
      1 - (-1) ^ affineDim P := by
  classical
  have hcount : ∀ i, {G | IsKFace P i G}.ncard =
      (hP.nonemptyFacesFinset.filter fun F => affineDim F = i).card := by
    intro i
    rw [← ncard_coe_finset]
    congr 1
    ext G
    simp only [mem_ofPred_eq, Finset.coe_filter, hP.mem_nonemptyFacesFinset_iff, and_assoc, IsKFace]
  have htop : {G | IsKFace P (affineDim P) G} = {P} := by
    ext G
    constructor
    · rintro ⟨hG, hGne, hdim⟩
      by_contra hne'
      exact (affineDim_lt_of_isFace_ne hP.convex hG hGne hne').ne hdim
    · rintro rfl
      exact ⟨isFace_self _, hne, rfl⟩
  have h := sum_neg_one_pow_affineDim hP hne
  rw [← Finset.sum_fiberwise_of_maps_to (s := hP.nonemptyFacesFinset)
    (t := Finset.range (affineDim P + 1)) (g := affineDim) (fun F hF => ?_)] at h
  · have h2 : ∀ i ∈ Finset.range (affineDim P + 1),
        ∑ F ∈ hP.nonemptyFacesFinset.filter (fun F => affineDim F = i), (-1 : ℤ) ^ affineDim F =
          (-1) ^ i * {G | IsKFace P i G}.ncard := by
      intro i _
      rw [hcount, Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.1 hF).2],
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h2, Finset.sum_range_succ, htop, ncard_singleton] at h
    push_cast at h
    linarith
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (affineDim_mono (IsExposed.subset (hP.mem_nonemptyFacesFinset_iff.1 hF).1)))

end EulerPoincare

section SimplicialComplexes

variable {ι : Type*}

/-- **Definition 8.16** (p. 245). The entries of the f-vector of a simplicial complex: `f_(-1) = 1`,
and `f_i` is the number of the faces with `i + 1` vertices. -/
theorem definition_8_16 (K : PreAbstractSimplicialComplex ι) :
    K.augFaceCount 0 = 1 ∧ ∀ i, K.augFaceCount (i + 1) = {σ | σ ∈ K ∧ σ.card = i + 1}.ncard :=
  ⟨augFaceCount_zero K, fun i => (augFaceCount_succ K i).trans (faceCount_def K i)⟩

/-- **Restriction sets** (p. 247). Let `F 1, …, F s` be a shelling of a pure simplicial complex, and
let `R j` be the set of the vertices `v` of `F j` such that `F j \ {v}` lies in a preceding facet.
The faces, with the empty face, are partitioned into the intervals from `R j` to `F j`, and the
faces in the `j`-th interval are those that do not lie in a preceding facet. -/
theorem page_247_restriction [DecidableEq ι] {d s : ℕ} {F : Fin s → Finset ι} (hs : 0 < s)
    (hF : IsShellingOrder d F) :
    (∀ j v, v ∈ restrictionSet F j ↔ v ∈ F j ∧ ∃ i < j, F j \ {v} ⊆ F i) ∧
      (∀ σ, σ = ∅ ∨ σ ∈ ofFacets F → ∃! j, restrictionSet F j ⊆ σ ∧ σ ⊆ F j) ∧
      ∀ j, ∀ σ ⊆ F j, (restrictionSet F j ⊆ σ ↔ ∀ i < j, ¬σ ⊆ F i) := by
  refine ⟨fun j v => ?_, fun σ hσ => hF.existsUnique_restrictionSet_subset hs hσ, fun j σ hσ => ?_⟩
  · rw [mem_restrictionSet_iff_erase_subset]
    simp only [Finset.sdiff_singleton_eq_erase]
  · have h := (hF.exists_lt_subset_iff hσ).not
    rw [not_not] at h
    rw [← h]
    simp only [not_exists, not_and]

/-- **The f-polynomial and the h-polynomial** (p. 249). With `f(x) = ∑ i, f_(i-1) x^(d-i)` and
`h(x) = ∑ i, h_i x^(d-i)` one has `f(x) = h(x + 1)`. -/
theorem page_249_polynomials (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    (∑ i ∈ Finset.range (d + 1), C (K.augFaceCount i : ℤ) * X ^ (d - i)) =
      (∑ i ∈ Finset.range (d + 1), C (K.hNumber d i) * X ^ (d - i)).comp (X + 1) := by
  have hpow : ∀ i ∈ Finset.range (d + 1), ((X : ℤ[X]) + 1) ^ (d - i) =
      ∑ j ∈ Finset.Ico i (d + 1), C ((d - i).choose (j - i) : ℤ) * X ^ (d - j) := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [add_comm, add_pow, Finset.sum_Ico_eq_sum_range, Nat.succ_sub hi']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, one_mul, Nat.add_sub_cancel_left, ← Nat.sub_sub, mul_comm]
    simp
  have hcoeff : ∀ j ∈ Finset.range (d + 1), C (K.augFaceCount j : ℤ) * X ^ (d - j) =
      ∑ i ∈ Finset.range (j + 1),
        C (K.hNumber d i) * (C ((d - i).choose (j - i) : ℤ) * X ^ (d - j)) := by
    intro j hj
    rw [augFaceCount_eq_sum_hNumber (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl hcoeff, Polynomial.sum_comp,
    Finset.sum_comm' (t' := Finset.range (d + 1)) (s' := fun i => Finset.Ico i (d + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, ← hpow i hi]
    simp
  · intro j i
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

/-- **The f-vector in terms of the h-vector** (p. 249): `f_(k-1) = ∑ i ≤ k, binom (d-i) (k-i) h_i`
for `k ≤ d`. -/
theorem page_249_f_of_h (K : PreAbstractSimplicialComplex ι) {d k : ℕ} (hk : k ≤ d) :
    (K.augFaceCount k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), ((d - i).choose (k - i) : ℤ) * K.hNumber d i :=
  augFaceCount_eq_sum_hNumber hk

/-- **Definition 8.18** (p. 250). The entries of the h-vector of a simplicial complex of dimension
`d - 1` are `h_k = ∑ i ≤ k, (-1)^(k-i) binom (d-i) (d-k) f_(i-1)`. -/
theorem definition_8_18 (K : PreAbstractSimplicialComplex ι) {d k : ℕ} (hk : k ≤ d) :
    K.hNumber d k = ∑ i ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - i) * ((d - i).choose (d - k) : ℤ) * K.augFaceCount i := by
  rw [hNumber_eq_sum hk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.choose_symm_of_eq_add (n := d - i) (a := k - i) (b := d - k)]
  have := Finset.mem_range.1 hi
  omega

/-- **Entries of the h-vector** (p. 250): `h_0 = 1`, `h_1 = f_0 - d`, and `h_d` is the alternating
sum of the entries of the f-vector; the sum of all entries is `f_(d-1)`. -/
theorem page_250_entries (K : PreAbstractSimplicialComplex ι) {d : ℕ} (hd : 1 ≤ d) :
    K.hNumber d 0 = 1 ∧ K.hNumber d 1 = (K.faceCount 0 : ℤ) - d ∧
      K.hNumber d d = ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - i) * K.augFaceCount i ∧
      ∑ k ∈ Finset.range (d + 1), K.hNumber d k = (K.faceCount (d - 1) : ℤ) := by
  refine ⟨hNumber_zero K d, hNumber_one hd, ?_, sum_hNumber hd⟩
  rw [definition_8_18 K le_rfl]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    mul_one]

end SimplicialComplexes

/-- **Theorem 8.21** (p. 252), the Dehn–Sommerville equations. The h-vector of the boundary complex
of a simplicial polytope of dimension `d ≥ 1` satisfies `h_k = h_(d-k)` for `0 ≤ k ≤ d`. -/
theorem theorem_8_21 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsPolytope P) (hsimp : IsSimplicial P) {d : ℕ} (hd : affineDim P = d)
    (hd1 : 1 ≤ d) {k : ℕ} (hk : k ≤ d) :
    (boundaryComplex P).hNumber d k = (boundaryComplex P).hNumber d (d - k) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact (hNumber_sub_eq_boundaryComplex hP hsimp hd hk).symm

end LecturesOnPolytopes
