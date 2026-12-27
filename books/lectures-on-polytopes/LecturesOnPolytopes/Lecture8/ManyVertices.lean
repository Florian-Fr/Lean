module

public import TopComb.FaceNumbers.SpernerRatio
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# Lecture 8: Sperner's lemma and the upper bound theorem for complexes with many vertices

G. M. Ziegler, *Lectures on Polytopes*, Sections 8.4 and 8.5, pp. 258–261.

The complexes are finite abstract simplicial complexes. `K.faceCount k` is the number `f_k` of the
faces of dimension `k`, and `K.augFaceCount k` is `f_(k-1)`, with `f_(-1) = 1`.
-/

public section

open Finset PreAbstractSimplicialComplex TopComb.FaceNumbers TopComb.Polytope

namespace LecturesOnPolytopes

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

private theorem augFaceCount_ne_zero (hK : K.faces.Finite) {m : ℕ}
    (hdim : ∃ σ ∈ K, σ.card = m) {k : ℕ} (hk : k ≤ m) : K.augFaceCount k ≠ 0 := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨σ, hσ, rfl⟩ := hdim
    obtain ⟨τ, h1, h2⟩ := exists_subset_card_eq hk
    have h3 : τ ∈ K := (K.isRelLowerSet_faces hσ).2 h1 (card_pos.1 (by omega))
    rw [augFaceCount_succ, faceCount_def]
    exact Set.ncard_ne_zero_of_mem (a := τ) ⟨h3, h2⟩ (hK.subset fun _ h => h.1)

/-- **Lemma 8.29** (p. 259), Sperner's lemma. Let `K` be a finite complex of dimension `d` with
`f_0 ≤ n` vertices. For `0 ≤ k ≤ d` one has `f_k / f_(k-1) ≤ (n - k) / (k + 1)`, and the number on
the right is `binom n (k + 1) / binom n k`. The following conditions are equivalent: equality holds;
one has `f_k = binom n (k + 1)` and `f_(k-1) = binom n k`; the complex has `n` vertices and is
`(k + 1)`-neighborly, that is, all sets of `k + 1` vertices are faces. -/
theorem lemma_8_29 (hK : K.faces.Finite) {n d k : ℕ} (hn : K.faceCount 0 ≤ n)
    (hdim : ∃ σ ∈ K, σ.card = d + 1) (hk : k ≤ d) :
    (K.faceCount k / K.augFaceCount k : ℚ) ≤ (n - k) / (k + 1) ∧
      ((n - k) / (k + 1) : ℚ) = n.choose (k + 1) / n.choose k ∧
      List.TFAE [
        (K.faceCount k / K.augFaceCount k : ℚ) = (n - k) / (k + 1),
        K.faceCount k = n.choose (k + 1) ∧ K.augFaceCount k = n.choose k,
        K.faceCount 0 = n ∧
          ∀ σ : Finset ι, (∀ v ∈ σ, ({v} : Finset ι) ∈ K) → σ.card = k + 1 → σ ∈ K] := by
  have h0 := augFaceCount_ne_zero hK hdim (k := k) (by omega)
  have h1 := Nat.pos_of_ne_zero (augFaceCount_ne_zero hK hdim (k := k + 1) (by omega))
  rw [augFaceCount_succ] at h1
  have hle := succ_mul_augFaceCount_succ_le hK k
  rw [augFaceCount_succ] at hle
  have hk0 : k < K.faceCount 0 := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (not_lt.1 h), zero_mul] at hle
    exact absurd hle (not_le.2 (Nat.mul_pos (Nat.succ_pos k) h1))
  have hkn := hk0.trans_le hn
  have hle' : (k + 1) * K.faceCount k ≤ (n - k) * K.augFaceCount k :=
    hle.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hn k))
  have hq0 : (0 : ℚ) < K.augFaceCount k := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hqk : (0 : ℚ) < k + 1 := by positivity
  have hc : (0 : ℚ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hiff : (K.faceCount k / K.augFaceCount k : ℚ) = (n - k) / (k + 1) ↔
      (k + 1) * K.faceCount k = (n - k) * K.augFaceCount k := by
    rw [div_eq_div_iff hq0.ne' hqk.ne', ← Nat.cast_inj (R := ℚ)]
    push_cast [Nat.cast_sub hkn.le]
    rw [mul_comm]
  have hch := Nat.choose_succ_right_eq n k
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hq0 hqk, mul_comm]
    rw [← Nat.cast_le (α := ℚ)] at hle'
    push_cast [Nat.cast_sub hkn.le] at hle'
    exact hle'
  · rw [div_eq_div_iff hqk.ne' hc.ne']
    rw [← Nat.cast_inj (R := ℚ)] at hch
    push_cast [Nat.cast_sub hkn.le] at hch
    linarith
  · tfae_have 1 → 3 := by
      rw [hiff]
      intro h
      have hn' : K.faceCount 0 = n := by
        by_contra hne
        have h2 : (K.faceCount 0 - k) * K.augFaceCount k < (n - k) * K.augFaceCount k :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero h0)
        omega
      subst hn'
      rw [← augFaceCount_succ] at h
      have h2 := (augFaceCount_eq_choose_iff hK (k + 1)).1
        ((succ_mul_augFaceCount_succ_eq_iff hK h0 hk0).1 h)
      exact ⟨rfl, fun σ hσ hc => h2 σ (card_pos.1 (by omega)) hσ hc⟩
    tfae_have 3 → 2 := by
      rintro ⟨rfl, h⟩
      have h2 := (augFaceCount_eq_choose_iff hK (k + 1)).2 fun σ _ hσ hc => h σ hσ hc
      exact ⟨by rw [← augFaceCount_succ, h2],
        augFaceCount_eq_choose_of_le hK (Nat.le_succ k) hk0 h2⟩
    tfae_have 2 → 1 := by
      rintro ⟨h2, h3⟩
      rw [hiff, h2, h3, mul_comm, hch, mul_comm]
    tfae_finish

/-- **Lemma 8.30** (pp. 259–260). Let `K` be a finite complex of dimension `d - 1` with `n = f_0`
vertices, and let `k ≤ d`. If `n ≥ d k - (k - 1) ^ 2`, then `h_k ≤ binom (n - d - 1 + k) k`, and the
following conditions are equivalent: equality holds; one has `f_(k-1) = binom n k`; the complex is
`k`-neighborly, that is, all sets of `k` vertices are faces. The upper number of the binomial
coefficient is written `n - d + k - 1`, since `n = d` is possible for `k ≤ 1`. The dimension is used
only for the equality. -/
theorem lemma_8_30 (hK : K.faces.Finite) {n d k : ℕ} (hn : K.faceCount 0 = n)
    (hdim : ∃ σ ∈ K, σ.card = d) (hk : k ≤ d) (hlarge : (d * k - (k - 1) ^ 2 : ℤ) ≤ n) :
    K.hNumber d k ≤ (n - d + k - 1).choose k ∧
      List.TFAE [
        K.hNumber d k = (n - d + k - 1).choose k,
        K.augFaceCount k = n.choose k,
        ∀ σ : Finset ι, σ.Nonempty → (∀ v ∈ σ, ({v} : Finset ι) ∈ K) → σ.card = k → σ ∈ K] := by
  subst hn
  have h1 : (d * k : ℤ) ≤ K.faceCount 0 + (k - 1) ^ 2 := by linarith
  refine ⟨hNumber_le_of_many_vertices hK hk h1, ?_⟩
  tfae_have 1 ↔ 2 := hNumber_eq_iff_of_many_vertices hK hk h1
    (augFaceCount_ne_zero hK hdim ((Nat.sub_le k 1).trans hk))
  tfae_have 2 ↔ 3 := augFaceCount_eq_choose_iff hK k
  tfae_finish

/-- **Corollary 8.31** (pp. 260–261), the upper bound theorem for complexes with many vertices. Let
`K` be a finite complex with `n = N + 1` vertices whose h-vector, formed for the dimension `d - 1`,
satisfies the Dehn–Sommerville equations `h_i = h_(d-i)`. If `n ≥ d ⌊d/2⌋ - (⌊d/2⌋ - 1) ^ 2`, then
for `0 ≤ k < d` the complex has at most as many faces of dimension `k` as the cyclic polytope of
dimension `d` with `n` vertices. This polytope is defined for `n > d ≥ 2`. A complex of dimension
`d - 1` with these equations has `n > d`, since a simplex with `d` vertices has `h_d = 0 ≠ h_0`. -/
theorem corollary_8_31 (hK : K.faces.Finite) {d N : ℕ} (hd : 2 ≤ d) (hdN : d ≤ N)
    (hn : K.faceCount 0 = N + 1) (hsymm : ∀ i ≤ d, K.hNumber d i = K.hNumber d (d - i))
    (hlarge : (d * (d / 2 : ℕ) - ((d / 2 : ℕ) - 1) ^ 2 : ℤ) ≤ (N + 1 : ℕ))
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {k : ℕ} (hk : k < d) :
    K.faceCount k ≤
      {G | Convex.IsKFace (convexHull ℝ (Set.range (cyclicPts d t))) k G}.ncard := by
  have h1 := augFaceCount_le_of_many_vertices hK (fun i hi => (hsymm i hi).symm)
    (by rw [hn]; linarith) (Nat.succ_le_of_lt hk)
  rw [augFaceCount_succ, hn] at h1
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rwa [← faceCount_cyclic ht hd hdN hk, TopComb.SimplicialPolytopes.faceCount_boundaryComplex_eq
    (isPolytope_hull _) (isSimplicial_hull_cyclicPts ht) (finrank_vectorSpan_hull_cyclicPts ht hdN)
    (Nat.lt_succ_iff.1 hk)] at h1

end LecturesOnPolytopes
