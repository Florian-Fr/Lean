module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TopComb.Rigidity.LowerBound

/-!
# The h-vectors of the links of the vertices

Let `K` be a finite simplicial complex, and let `h_k` be the numbers `K.hNumber (d + 1) k` of the
h-vector of a complex of dimension `d`. The link of a vertex `v` has the h-numbers
`(link K {v}).hNumber d k`.

* `TopComb.FaceNumbers.sum_hNumber_link`: **the sum over the links of the vertices**,
  `∑ v, h_k (link v) = (k + 1) h_(k+1) + (d + 1 - k) h_k`. The complex need not be pure or
  shellable.
* `TopComb.FaceNumbers.hNumber_star`: a complex that is a cone with apex `v` has the h-vector of the
  link of `v`.
* `TopComb.FaceNumbers.hNumber_link_le_of_isShellingOrder`: if a shelling begins with the facets
  that contain `v`, then `h_k (link v) ≤ h_k`.

These are two steps in the proof of the upper bound theorem by P. McMullen, *The maximum numbers of
faces of a convex polytope*, Mathematika 17 (1970), 179–184.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, pp. 256–257.
-/

public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold TopComb.Rigidity

namespace TopComb.FaceNumbers

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The faces with `i` vertices in the links of the vertices, with the empty face for `i = 0`. -/
theorem sum_augFaceCount_link (hfin : K.faces.Finite) (i : ℕ) :
    ∑ v ∈ (finite_vertices hfin).toFinset, (link K {v}).augFaceCount i =
      (i + 1) * K.augFaceCount (i + 1) := by
  rcases i with _ | i
  · simp only [augFaceCount_zero, sum_const, smul_eq_mul, mul_one, zero_add, one_mul,
      augFaceCount_succ]
    exact card_toFinset_vertices hfin
  · simp only [augFaceCount_succ]
    exact sum_faceCount_link hfin i

/-- **The h-vectors of the links of the vertices** (P. McMullen; G. M. Ziegler, *Lectures on
Polytopes*, (8.27a)). For a finite simplicial complex `K` with the h-numbers `h_k` of a complex of
dimension `d` one has `∑ v, h_k (link v) = (k + 1) h_(k+1) + (d + 1 - k) h_k`, where the sum is over
the vertices of `K`. -/
theorem sum_hNumber_link (hfin : K.faces.Finite) (d k : ℕ) :
    ∑ v ∈ (finite_vertices hfin).toFinset, (link K {v}).hNumber d k =
      (k + 1) * K.hNumber (d + 1) (k + 1) + (d + 1 - k) * K.hNumber (d + 1) k := by
  rcases Nat.lt_or_ge d k with hk | hk
  · rw [sum_eq_zero fun v _ => hNumber_eq_zero_of_lt hk, hNumber_eq_zero_of_lt (by omega)]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
    · push_cast
      ring
    · rw [hNumber_eq_zero_of_lt hk']
      ring
  set f : ℕ → ℤ := fun i => K.augFaceCount i with hf
  have h1 : ∑ v ∈ (finite_vertices hfin).toFinset, (link K {v}).hNumber d k =
      ∑ i ∈ range (k + 1),
        (-1) ^ (k - i) * ((d - i).choose (k - i) : ℤ) * ((i + 1) * f (i + 1)) := by
    rw [sum_congr rfl fun v _ => hNumber_eq_sum hk, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    congr 1
    have h := congrArg (Nat.cast (R := ℤ)) (sum_augFaceCount_link hfin i)
    push_cast at h
    exact h
  have h2 : ∑ i ∈ range (k + 1), (-1) ^ (k - i) * ((d - i).choose (k - i) : ℤ) *
      ((i + 1) * f (i + 1)) =
      ∑ i ∈ range (k + 1 + 1),
        (-1) ^ (k + 1 - i) * ((d + 1 - i).choose (k + 1 - i) : ℤ) * (i * f i) := by
    rw [sum_range_succ' _ (k + 1), Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact sum_congr rfl fun i _ => by
      rw [Nat.add_sub_add_right, Nat.add_sub_add_right]; push_cast; rfl
  rw [h1, h2, hNumber_eq_sum (Nat.succ_le_succ hk), hNumber_eq_sum (Nat.le_succ_of_le hk),
    sum_range_succ, sum_range_succ _ (k + 1), mul_add, mul_sum, mul_sum, add_right_comm,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h3 := Nat.choose_succ_right_eq (d + 1 - i) (k - i)
    rw [show d + 1 - i - (k - i) = d + 1 - k by omega, show k - i + 1 = k + 1 - i by omega] at h3
    have h4 : ((d + 1 - i).choose (k + 1 - i) : ℤ) * (k + 1 - i) =
        (d + 1 - i).choose (k - i) * (d + 1 - k) := by
      have h5 := congrArg (Nat.cast (R := ℤ)) h3
      push_cast [Nat.cast_sub (by omega : i ≤ k + 1), Nat.cast_sub (by omega : k ≤ d + 1)] at h5
      exact h5
    rw [show k + 1 - i = k - i + 1 by omega, pow_succ] at *
    linear_combination ((-1) ^ (k - i) * f i) * h4
  · push_cast
    ring

/-- **Cones.** Let `K` be a finite complex of dimension at most `d` such that `σ ∪ {v}` is a face
for every face `σ`. Then the h-vector of `K` is the h-vector of the link of `v`. -/
theorem hNumber_star (hfin : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d + 1) {v : ι}
    (hv : {v} ∈ K) (hstar : ∀ σ ∈ K, insert v σ ∈ K) (k : ℕ) :
    K.hNumber (d + 1) k = (link K {v}).hNumber d k := by
  have hdel : deletion K {v} = link K {v} := by
    refine SetLike.ext fun σ => ?_
    rw [mem_deletion, mem_link, singleton_subset_iff, disjoint_singleton_right]
    refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [union_comm, ← insert_eq]
    exact hstar σ h.1
  have h0 : ∀ i, K.augFaceCount (i + 1) =
      (link K {v}).augFaceCount (i + 1) + (link K {v}).augFaceCount i := by
    rintro (_ | i)
    · rw [augFaceCount_succ, augFaceCount_succ, augFaceCount_zero,
        faceCount_zero_eq_deletion_add_one hfin hv, hdel]
    · rw [augFaceCount_succ, augFaceCount_succ, augFaceCount_succ,
        faceCount_succ_eq_deletion_add_link hfin, hdel]
  have hlast : (link K {v}).augFaceCount (d + 1) = 0 := by
    rw [augFaceCount_succ]
    refine faceCount_eq_zero_of_bound (d := d) (fun σ hσ => ?_) le_rfl
    have h1 := hd _ (insert_mem_link_singleton hσ)
    rw [card_insert_of_notMem (notMem_of_mem_link_singleton hσ)] at h1
    omega
  suffices h : K.hPolynomial (d + 1) = (link K {v}).hPolynomial d by
    rw [hNumber_def, hNumber_def, h]
  set g : ℕ → Polynomial ℤ := fun i => Polynomial.C ((link K {v}).augFaceCount i : ℤ) with hg
  have h1 : ∀ i, Polynomial.C (K.augFaceCount (i + 1) : ℤ) = g (i + 1) + g i := fun i => by
    rw [h0, Nat.cast_add, map_add]
  have h2 : g (d + 1) = 0 := by simp only [hg, hlast, Nat.cast_zero, map_zero]
  have h3 : Polynomial.C (K.augFaceCount 0 : ℤ) = g 0 := by
    simp only [hg, augFaceCount_zero]
  rw [hPolynomial_def, hPolynomial_def, sum_range_succ' _ (d + 1), h3]
  simp only [h1, add_mul, sum_add_distrib]
  rw [add_right_comm, ← sum_range_succ' (fun i => g i * Polynomial.X ^ i *
    (1 - Polynomial.X) ^ (d + 1 - i)) (d + 1), sum_range_succ, h2, zero_mul, zero_mul, add_zero,
    ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [Nat.add_sub_add_right, show d + 1 - i = d - i + 1 by omega, pow_succ, pow_succ]
  ring

/-- **A shelling that begins with the star of a vertex** (G. M. Ziegler, *Lectures on Polytopes*, p.
257). Let `F 0, F 1, …` be a shelling in which the facets that contain `v` come first. Then
`0 ≤ h_k (link v) ≤ h_k` for all `k`. -/
theorem hNumber_link_le_of_isShellingOrder {m s : ℕ} {F : Fin m → Finset ι}
    (hF : IsShellingOrder d F) {v : ι} (hs : ∀ i, v ∈ F i ↔ i.1 < s) (hs0 : 0 < s) (hsm : s ≤ m)
    (k : ℕ) : 0 ≤ (link (ofFacets F) {v}).hNumber d k ∧
      (link (ofFacets F) {v}).hNumber d k ≤ (ofFacets F).hNumber (d + 1) k := by
  obtain ⟨hcard, hF'⟩ := isShellingOrder_iff_finset.1 hF
  let e : Fin s → Fin m := Fin.castLE hsm
  have he : ∀ {i : Fin m}, i.1 < s → ∃ j, e j = i := fun {i} hi => ⟨⟨i, hi⟩, rfl⟩
  have hve : ∀ j, v ∈ F (e j) := fun j => (hs _).2 j.2
  have hG : IsShellingOrder d (F ∘ e) := by
    refine isShellingOrder_iff_finset.2 ⟨fun j => hcard _, fun i j hij => ?_⟩
    obtain ⟨l, x, hl, h⟩ := hF' (e i) (e j) hij
    obtain ⟨l, rfl⟩ := he ((show l.1 < j.1 from hl).trans j.2)
    exact ⟨l, x, hl, h⟩
  -- the star and the link of `v`
  have hinsert : ∀ σ ∈ ofFacets (F ∘ e), insert v σ ∈ ofFacets (F ∘ e) := by
    intro σ hσ
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 hσ
    exact mem_ofFacets_iff.2 ⟨insert_nonempty v σ, j, insert_subset (hve j) hj⟩
  have hlink : link (ofFacets (F ∘ e)) {v} = link (ofFacets F) {v} := by
    refine SetLike.ext fun σ => ?_
    have hle : ∀ τ, τ ∈ ofFacets (F ∘ e) → τ ∈ ofFacets F := fun τ hτ => by
      obtain ⟨h1, j, hj⟩ := mem_ofFacets_iff.1 hτ
      exact mem_ofFacets_iff.2 ⟨h1, e j, hj⟩
    simp only [mem_link]
    refine ⟨fun h => ⟨hle _ h.1, h.2.1, hle _ h.2.2⟩, fun h => ?_⟩
    obtain ⟨h1, i, hi⟩ := mem_ofFacets_iff.1 h.2.2
    obtain ⟨j, rfl⟩ := he ((hs i).1 (hi (mem_union_right _ (mem_singleton_self v))))
    have h2 := mem_ofFacets_iff.1 h.1
    exact ⟨mem_ofFacets_iff.2 ⟨h2.1, j, subset_union_left.trans hi⟩, h.2.1,
      mem_ofFacets_iff.2 ⟨h1, j, hi⟩⟩
  have hstar := hNumber_star (finite_faces_ofFacets (F ∘ e)) (d := d) (v := v)
    (fun σ hσ => by
      obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 hσ
      exact (card_le_card hj).trans (hcard _).le)
    (mem_ofFacets_iff.2 ⟨singleton_nonempty v, ⟨0, hs0⟩, singleton_subset_iff.2 (hve _)⟩) hinsert k
  rw [← hlink, ← hstar, hG.hNumber_ofFacets hs0, hF.hNumber_ofFacets (hs0.trans_le hsm)]
  refine ⟨Nat.cast_nonneg _, Nat.cast_le.2 (card_le_card_of_injOn e ?_
    (Fin.castLE_injective hsm).injOn)⟩
  intro j hj
  have hR : restrictionSet F (e j) = restrictionSet (F ∘ e) j := by
    ext x
    simp only [mem_restrictionSet_iff_erase_subset, Function.comp_apply]
    refine and_congr_right fun _ => ⟨?_, fun ⟨i, hi, h⟩ => ⟨e i, hi, h⟩⟩
    rintro ⟨i, hi, h⟩
    obtain ⟨i, rfl⟩ := he ((show i.1 < j.1 from hi).trans j.2)
    exact ⟨i, hi, h⟩
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
  rw [hR, hj]

end TopComb.FaceNumbers
