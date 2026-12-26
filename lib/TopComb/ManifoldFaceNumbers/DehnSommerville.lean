module

public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.ManifoldFaceNumbers.Numbers
public import TopComb.PolyhedralProducts.EulerCharacteristic

/-!
# The Dehn–Sommerville equations for the numbers `h''`

Let `K` be a closed homology manifold of dimension `D - 1` over the field `k`, and suppose that its
Betti numbers satisfy the equations of Poincaré duality. Then the numbers `h''_s` are symmetric.

* `TopComb.ManifoldFaceNumbers.HasBettiSymmetry`: the equations `β_i = β_{D-1-i}` for the Betti
  numbers of the unreduced homology.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_self`: `h''_D = dim H̃_{D-1}(K; k)` for all
  complexes of dimension `D - 1`.
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.novikSwartzNumber_sub`: **the symmetry**
  `h''_{D-s} = h''_s` for `1 ≤ s ≤ D - 1`, and for all `s ≤ D` if `K` is connected
  (`TopComb.ManifoldFaceNumbers.IsSemiEulerian.novikSwartzNumber_sub_of_connected`).
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.hasBettiSymmetry`: conversely the symmetry
  of the numbers `h''` implies the symmetry of the Betti numbers.

## References

* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
* I. Novik, E. Swartz, *Applications of Klee's Dehn–Sommerville relations*, Discrete Comput. Geom.
  42 (2009), 261–276; arXiv:0805.2773.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing
  TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

variable {ι : Type*} [Finite ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι} {D : ℕ}

variable (k K D) in
/-- **The equations of Poincaré duality** for the Betti numbers of a complex of dimension `D - 1`.
The number `dim H̃_{p-1}(K; k)`, plus one for `p = 1`, is the unreduced Betti number `β_{p-1}`. -/
def HasBettiSymmetry : Prop :=
  ∀ p q, 1 ≤ p → 1 ≤ q → p + q = D + 1 →
    Module.finrank k (homologyOfCard k (augFaces K) p) + (if p = 1 then 1 else 0) =
      Module.finrank k (homologyOfCard k (augFaces K) q) + if q = 1 then 1 else 0

variable (k) in
/-- The Euler–Poincaré formula for the Euler characteristic. -/
theorem one_sub_eulerChar_eq_sum (hd : ∀ σ ∈ K, σ.card ≤ D) : 1 - K.eulerChar =
    ∑ p ∈ range (D + 1), (-1 : ℤ) ^ p *
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) := by
  rw [PolyhedralProducts.sum_finrank_homologyOfCard augFaces_down (Set.toFinite _) (n := D)
    fun s hs => by
    rcases hs with rfl | hs
    · exact Nat.zero_le _
    · exact hd s hs]
  cases D with
  | succ d =>
    rw [← neg_reducedEulerChar_eq_sum_ncard (Set.toFinite _) hd, reducedEulerChar_def]
    ring
  | zero =>
    have hbot : K = ⊥ := by
      by_contra hne
      obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
      have := (K.isRelLowerSet_faces hτ).1.card_pos
      have := hd τ hτ
      omega
    subst hbot
    have h4 : faces (augFaces (⊥ : PreAbstractSimplicialComplex ι)) 0 = {∅} := by
      refine Set.ext fun s => ⟨fun h => Finset.card_eq_zero.mp h.2, ?_⟩
      rintro rfl
      exact ⟨.inl rfl, rfl⟩
    simp [h4]

theorem sum_neg_one_pow_sub (f : ℕ → ℤ) (n s : ℕ) (hn : n ≤ s + 1) :
    ∑ p ∈ range n, (-1 : ℤ) ^ (s - p) * f p = (-1) ^ s * ∑ p ∈ range n, (-1) ^ p * f p := by
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h1 : p ≤ s := by
    have := mem_range.mp hp
    omega
  have h2 : (-1 : ℤ) ^ p * (-1) ^ p = 1 := by
    rw [← mul_pow]
    simp
  have h3 : (-1 : ℤ) ^ s = (-1) ^ (s - p) * (-1) ^ p := by rw [← pow_add, Nat.sub_add_cancel h1]
  rw [h3]
  linear_combination (-(-1 : ℤ) ^ (s - p) * f p) * h2

/-- **The last number**: `h''_D = dim H̃_{D-1}(K; k)` for every complex of dimension at most
`D - 1`. -/
theorem novikSwartzNumber_self (hd : ∀ σ ∈ K, σ.card ≤ D) (hD : D ≠ 0) :
    novikSwartzNumber k K D D = Module.finrank k (homologyOfCard k (augFaces K) D) := by
  have h1 := one_sub_eulerChar_eq_sum k hd
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD
  have h2 := hNumber_self (Set.toFinite _) hd
  rw [novikSwartzNumber, ite_eq_right (lt_irrefl _), schenzelNumber, Nat.choose_self, h2]
  have h3 := sum_neg_one_pow_sub
    (fun p => (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)) (d + 1) d le_rfl
  have h4 : ∀ p, d + 1 - p - 1 = d - p := fun p => by omega
  simp only [Nat.succ_eq_add_one, h4]
  rw [h3]
  rw [sum_range_succ] at h1
  have h5 : (-1 : ℤ) ^ d * (-1) ^ d = 1 := by
    rw [← mul_pow]
    simp
  rw [reducedEulerChar_def]
  rw [pow_succ] at h1
  linear_combination (-(-1 : ℤ) ^ d) * h1 +
    (Module.finrank k (homologyOfCard k (augFaces K) (d + 1)) : ℤ) * h5

/-- The difference of the numbers `h''` in complementary degrees. -/
theorem IsSemiEulerian.novikSwartzNumber_sub_sub (h : IsSemiEulerian K D) {s : ℕ} (hs : 1 ≤ s)
    (hsD : s < D) : novikSwartzNumber k K D (D - s) - novikSwartzNumber k K D s =
      (-1) ^ s * D.choose s * ((-1) ^ D *
        (1 - ∑ p ∈ range (D - s + 1), (-1) ^ p *
          (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)) -
        (∑ p ∈ range (D + 1), (-1) ^ p *
          (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) -
        ∑ p ∈ range (s + 1), (-1) ^ p *
          (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ))) := by
  have h1 := one_sub_eulerChar_eq_sum k h.1
  have h2 := h.hNumber_sub_sub hsD.le
  rw [novikSwartzNumber_eq hsD, novikSwartzNumber_eq (by omega : D - s < D),
    sum_neg_one_pow_sub _ _ _ le_rfl, sum_neg_one_pow_sub _ _ _ le_rfl, Nat.choose_symm hsD.le,
    ← h1]
  have h3 : (-1 : ℤ) ^ D = (-1) ^ (D - s) * (-1) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hsD.le]
  have h4 : (-1 : ℤ) ^ s * (-1) ^ s = 1 := by
    rw [← mul_pow]
    simp
  linear_combination h2 + (-1 : ℤ) ^ s * D.choose s *
    (∑ p ∈ range (D - s + 1), (-1) ^ p *
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)) * h3 + D.choose s * (-1) ^ (D - s) *
    (∑ p ∈ range (D - s + 1), (-1) ^ p *
      (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ)) * h4

/-- **The Dehn–Sommerville equations for the numbers `h''`.** Let `K` be a semi-Eulerian complex of
dimension `D - 1` whose Betti numbers satisfy the equations of Poincaré duality. Then
`h''_{D-s} = h''_s` for `1 ≤ s ≤ D - 1`. -/
theorem IsSemiEulerian.novikSwartzNumber_sub (h : IsSemiEulerian K D) (hb : HasBettiSymmetry k K D)
    (hne : K ≠ ⊥) {s : ℕ} (hs : 1 ≤ s) (hsD : s < D) :
    novikSwartzNumber k K D (D - s) = novikSwartzNumber k K D s := by
  have := Fintype.ofFinite ι
  set b : ℕ → ℕ := fun p => Module.finrank k (homologyOfCard k (augFaces K) p) with hbdef
  have h0 : b 0 = 0 := finrank_homologyOfCard_zero (k := k) hne
  have hb' : ∀ p q, 1 ≤ p → 1 ≤ q → p + q = D + 1 →
      b p + (if p = 1 then 1 else 0) = b q + if q = 1 then 1 else 0 := hb
  have key : ∀ m, m + 2 ≤ D → ∑ p ∈ range (D + 1), (-1 : ℤ) ^ p * (b p : ℤ) -
      ∑ p ∈ range (D - (m + 1) + 1), (-1) ^ p * (b p : ℤ) =
        (-1) ^ D * (1 - ∑ p ∈ range (m + 1 + 1), (-1) ^ p * (b p : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h1 := hb' 1 D le_rfl (by omega) (by omega)
      rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero] at h1
      have h2 : (b D : ℤ) = b 1 + 1 := by exact_mod_cast h1.symm
      rw [zero_add, Nat.sub_add_cancel (by omega : 1 ≤ D), sum_range_succ, sum_range_succ,
        sum_range_one, h0, h2]
      ring
    | succ m ih =>
      intro hm
      have h1 := hb' (m + 2) (D - (m + 1)) (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      have h2 : (b (m + 1 + 1) : ℤ) = b (D - (m + 1)) := by exact_mod_cast h1
      have h3 := ih (by omega)
      rw [sum_range_succ (n := D - (m + 1))] at h3
      rw [sum_range_succ (n := m + 1 + 1), show D - (m + 1 + 1) + 1 = D - (m + 1) by omega, h2]
      have h4 : (-1 : ℤ) ^ D * (-1) ^ (m + 1 + 1) = -(-1) ^ (D - (m + 1)) := by
        have h5 : (-1 : ℤ) ^ D = (-1) ^ (D - (m + 1)) * (-1) ^ (m + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h6 : (-1 : ℤ) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
          rw [← mul_pow]
          simp
        rw [h5, pow_succ _ (m + 1)]
        linear_combination (-(-1 : ℤ) ^ (D - (m + 1))) * h6
      linear_combination h3 + (b (D - (m + 1)) : ℤ) * h4
  have h1 := key (D - s - 1) (by omega)
  rw [show D - (D - s - 1 + 1) = s by omega, show D - s - 1 + 1 = D - s by omega] at h1
  have h2 := h.novikSwartzNumber_sub_sub (k := k) hs hsD
  rw [← sub_eq_zero, h2]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr h1.symm)

/-- For a connected complex the symmetry of the numbers `h''` holds in all degrees. -/
theorem IsSemiEulerian.novikSwartzNumber_sub_of_connected (h : IsSemiEulerian K D)
    (hb : HasBettiSymmetry k K D) (hne : K ≠ ⊥) (hD : 2 ≤ D)
    (hconn : Module.finrank k (homologyOfCard k (augFaces K) 1) = 0) {s : ℕ} (hsD : s ≤ D) :
    novikSwartzNumber k K D (D - s) = novikSwartzNumber k K D s := by
  have := Fintype.ofFinite ι
  have h1 : novikSwartzNumber k K D D = novikSwartzNumber k K D 0 := by
    have h2 := hb 1 D le_rfl (by omega) (by omega)
    rw [ite_eq_left rfl, ite_eq_right (by omega), hconn] at h2
    rw [novikSwartzNumber_self h.1 (by omega), show Module.finrank k
      (homologyOfCard k (augFaces K) D) = 1 from h2.symm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
    rw [novikSwartzNumber_zero hne]
    simp
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact h1
  rcases hsD.eq_or_lt with rfl | hsD
  · rw [Nat.sub_self]
    exact h1.symm
  · exact h.novikSwartzNumber_sub hb hne hs hsD

/-- **The symmetry of the numbers `h''` implies the symmetry of the Betti numbers.** -/
theorem IsSemiEulerian.hasBettiSymmetry (h : IsSemiEulerian K D) (hne : K ≠ ⊥)
    (hs : ∀ s, 1 ≤ s → s < D → novikSwartzNumber k K D (D - s) = novikSwartzNumber k K D s) :
    HasBettiSymmetry k K D := by
  have := Fintype.ofFinite ι
  set b : ℕ → ℕ := fun p => Module.finrank k (homologyOfCard k (augFaces K) p) with hbdef
  have h0 : b 0 = 0 := finrank_homologyOfCard_zero (k := k) hne
  have key : ∀ s, 1 ≤ s → s < D → (-1) ^ D * (1 - ∑ p ∈ range (D - s + 1), (-1) ^ p * (b p : ℤ)) =
      ∑ p ∈ range (D + 1), (-1 : ℤ) ^ p * (b p : ℤ) -
        ∑ p ∈ range (s + 1), (-1) ^ p * (b p : ℤ) := by
    intro s h1 h2
    have h3 := h.novikSwartzNumber_sub_sub (k := k) h1 h2
    rw [hs s h1 h2, sub_self] at h3
    refine sub_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_left (mul_ne_zero ?_ ?_))
    · exact pow_ne_zero _ (by norm_num)
    · exact_mod_cast (Nat.choose_pos h2.le).ne'
  have hone : 2 ≤ D → b D = b 1 + 1 := by
    intro hD
    zify
    have h1 := key (D - 1) (by omega) (by omega)
    rw [show D - (D - 1) + 1 = 1 + 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ D),
      sum_range_succ (n := D), sum_range_succ (n := 1), sum_range_one, h0] at h1
    have h2 : (-1 : ℤ) ^ D * (-1) ^ D = 1 := by
      rw [← mul_pow]
      simp
    linear_combination ((b 1 : ℤ) + 1 - b D) * h2 - (-1 : ℤ) ^ D * h1
  intro p q hp hq hpq
  change b p + (if p = 1 then 1 else 0) = b q + if q = 1 then 1 else 0
  rcases hp.eq_or_lt with rfl | hp
  · obtain rfl : D = q := by omega
    rcases hq.eq_or_lt with rfl | hq
    · rfl
    · rw [ite_eq_left rfl, ite_eq_right (by omega)]
      exact (hone hq).symm
  rcases hq.eq_or_lt with rfl | hq
  · obtain rfl : D = p := by omega
    rw [ite_eq_left rfl, ite_eq_right (by omega)]
    exact hone hp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    have h1 := key q (by omega) (by omega)
    have h2 := key (q - 1) (by omega) (by omega)
    rw [show D - q + 1 = p by omega] at h1
    rw [show D - (q - 1) + 1 = p + 1 by omega, sum_range_succ (n := p),
      Nat.sub_add_cancel (by omega : 1 ≤ q)] at h2
    rw [sum_range_succ (n := q)] at h1
    have h4 : (-1 : ℤ) ^ D * (-1) ^ p * (-1) ^ q = -1 := by
      rw [← pow_add, ← pow_add, show D + p + q = 2 * D + 1 by omega, pow_succ, pow_mul]
      norm_num
    have h5 : (-1 : ℤ) ^ q * (-1) ^ q = 1 := by
      rw [← mul_pow]
      simp
    zify
    linear_combination (-1 : ℤ) ^ q * h2 - (-1 : ℤ) ^ q * h1 + (b p : ℤ) * h4 + (b q : ℤ) * h5

end TopComb.ManifoldFaceNumbers
