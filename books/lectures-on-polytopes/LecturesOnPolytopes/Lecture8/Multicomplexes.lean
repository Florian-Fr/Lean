module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import TopComb.FaceNumbers.Shellable
public import TopComb.SimplicialPolytopes.Macaulay

/-!
# Lecture 8: multicomplexes and the theorem of Macaulay

G. M. Ziegler, *Lectures on Polytopes*, Section 8.5, pp. 264–267.

A multiset with elements in `Fin r` is given by the multiplicities `u : Fin r →₀ ℕ`, and `u.degree`
is its size. A multicomplex is a finite lower set of such multisets that contains the empty one. The
reverse lexicographic order on multisets of the same size is the colexicographic order.
-/

public section

open Finset TopComb.GTheorem TopComb.SimplicialPolytopes

namespace LecturesOnPolytopes

/-- **The number of the divisors** (p. 266). Let `n = binom (a_k) k + ⋯ + binom (a_j) j` with
`a_k > ⋯ > a_j ≥ j ≥ 1`, and let `A` be the set of the first `n` multisets of size `k ≥ 1` with
elements in `Fin r`, in the reverse lexicographic order. The number of the multisets of size `k - 1`
that are contained in elements of `A` is
`∂^k(n) = binom (a_k - 1) (k - 1) + ⋯ + binom (a_j - 1) (j - 1)`, which is `divisorBound k n`. -/
theorem page_266_divisors {r k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin r →₀ ℕ)}
    (hdeg : ∀ u ∈ A, u.degree = k)
    (hA : ∀ u ∈ A, ∀ w : Fin r →₀ ℕ, w.degree = k → toColex w < toColex u → w ∈ A) :
    {w : Fin r →₀ ℕ | ∃ v, w + Finsupp.single v 1 ∈ A}.ncard = divisorBound k A.card := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have h : IsInitial A (i + 1) := ⟨hdeg, hA⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hempty : A = ∅ := eq_empty_of_forall_notMem fun u hu => by
      have h1 := hdeg u hu
      rw [Subsingleton.elim u 0, map_zero] at h1
      omega
    subst hempty
    simp
  · let v₀ : Fin r := ⟨0, hr⟩
    have hset : {w : Fin r →₀ ℕ | ∃ v, w + Finsupp.single v 1 ∈ A} = quotientBy A v₀ := by
      ext w
      rw [mem_coe]
      refine ⟨fun ⟨v, hv⟩ => ?_, fun hw => ⟨v₀, mem_quotientBy.1 hw⟩⟩
      exact h.quotientBy_subset (v₀ := v₀) (v := v) (Fin.le_def.2 (Nat.zero_le _))
        (mem_quotientBy.2 hv)
    have hstable : IsStableFrom A 0 (i + 1) :=
      ⟨hdeg, fun _ _ _ hv => absurd hv (Nat.not_lt_zero _), fun w a b _ hab hw => by
        refine h.mem_of_lt _ hw _ ?_ (toColex_add_single_lt hab w)
        have := hdeg _ hw
        rw [map_add, Finsupp.degree_single] at this ⊢
        exact this⟩
    rw [hset, Set.ncard_coe_finset]
    exact (card_quotientBy_le_divisorBound h rfl).antisymm (hstable.divisorBound_le rfl)

/-- **The numbers `∂^k(n)` in terms of the binomial expansion** (p. 266). -/
theorem page_266_formula {k t x : ℕ} (ht : 1 ≤ t) (hx : x < t.choose k) :
    divisorBound (k + 1) (t.choose (k + 1) + x) = (t - 1).choose k + divisorBound k x :=
  divisorBound_add_of_lt (by omega) hx

/-- **Theorem 8.34, parts (i)–(iii)** (p. 267), the theorem of Macaulay. For a sequence
`h_0, …, h_d` of natural numbers, continued by `0`, the following conditions are equivalent: it
counts the multisets of each size in a multicomplex; it counts the multisets of each size in a
compressed multicomplex; one has `h_0 = 1` and `∂^k(h_k) ≤ h_(k-1)` for `k ≥ 1`. -/
theorem theorem_8_34_i_iii {d : ℕ} {h : ℕ → ℕ} (hd : ∀ i, d < i → h i = 0) :
    List.TFAE [
      ∃ (r : ℕ) (M : Set (Fin r →₀ ℕ)), M.Finite ∧ IsLowerSet M ∧ 0 ∈ M ∧
        ∀ i, {m ∈ M | m.degree = i}.ncard = h i,
      ∃ (r : ℕ) (M : Set (Fin r →₀ ℕ)), M.Finite ∧ IsLowerSet M ∧ 0 ∈ M ∧
        (∀ m ∈ M, ∀ n : Fin r →₀ ℕ, n.degree = m.degree → toColex n < toColex m → n ∈ M) ∧
        ∀ i, {m ∈ M | m.degree = i}.ncard = h i,
      h 0 = 1 ∧ ∀ k, 1 ≤ k → divisorBound k (h k) ≤ h (k - 1)] := by
  have hiff : IsMSequence h ↔ h 0 = 1 ∧ ∀ k, 1 ≤ k → divisorBound k (h k) ≤ h (k - 1) := by
    rw [isMSequence_iff]
    refine and_congr_right fun h0 => ⟨fun hh k hk => ?_, fun hh i hi => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      cases i with
      | zero =>
        rw [zero_add, Nat.sub_self, h0]
        simpa using divisorBound_le_choose (r := 0) (t := h 1 + 1) (x := h 1) (by simp)
      | succ i => exact divisorBound_le_iff.2 (hh (i + 1) (by omega))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact divisorBound_le_iff.1 (hh (j + 2) (by omega))
  tfae_have 2 → 1 := fun ⟨r, M, h1, h2, h3, _, h5⟩ => ⟨r, M, h1, h2, h3, h5⟩
  tfae_have 1 → 3 := fun ⟨r, M, _, h2, h3, h4⟩ => hiff.1 ⟨r, M, h2, h3, h4⟩
  tfae_have 3 → 2 := by
    intro hh
    obtain ⟨M, h1, h2, h3, h4⟩ := exists_isCompressed (hiff.2 hh)
    refine ⟨_, M, (Finsupp.finite_of_degree_le d).subset fun m hm => ?_, h1, h3, h2, h4⟩
    by_contra hlt
    have hfin : {n ∈ M | n.degree = m.degree}.Finite :=
      (Finsupp.finite_of_degree_le m.degree).subset fun n hn => hn.2.le
    have hempty := (Set.ncard_eq_zero hfin).1 ((h4 _).trans (hd _ (not_le.1 hlt)))
    exact (hempty.subset ⟨hm, rfl⟩ : m ∈ (∅ : Set _))
  tfae_finish

/-- **The upper bound for M-sequences** (p. 267). If a sequence satisfies the conditions of
Theorem 8.34, then `h_k ≤ binom (h_1 + k - 1) k`. -/
theorem page_267_bound {h : ℕ → ℕ} (hh : IsMSequence h) (k : ℕ) :
    h k ≤ (h 1 + k - 1).choose k := by
  rw [← Nat.multichoose_eq]
  exact hh.le_multichoose k

/-- **The upper bound for shellable complexes** (p. 267). The h-vector of a shellable complex of
dimension `d - 1` satisfies `h_k ≤ binom (h_1 + k - 1) k`. -/
theorem page_267_shellable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsShellable (d - 1)) (hd : 1 ≤ d) (hne : K ≠ ⊥) (k : ℕ) :
    K.hNumber d k ≤ ((K.hNumber d 1).toNat + k - 1).choose k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 : (K.hNumber (e + 1) 1).toNat = K.faceCount 0 - (e + 1) := by
    rw [PreAbstractSimplicialComplex.hNumber_one hd]
    omega
  rw [h1]
  exact TopComb.FaceNumbers.hNumber_le_of_isShellable hK hne k

end LecturesOnPolytopes
