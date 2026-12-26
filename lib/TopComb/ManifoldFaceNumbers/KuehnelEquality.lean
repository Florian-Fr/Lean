module

public import TopComb.ManifoldFaceNumbers.EulerCharacteristic

/-!
# Equality in Kühnel's bound

Let `K` be a closed homology manifold of dimension `2 m ≥ 2` with `n` vertices that satisfies
Poincaré duality. Suppose that `(2m+1 choose m+1) β_m = binom (n - m - 2) (m + 1)`.

* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.homology_eq_zero_of_middle_eq`: the reduced Betti
  numbers below the middle dimension vanish.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.augFaceCount_of_middle_eq`: all sets of at most
  `m + 1` vertices are faces.

The vanishing of the Betti numbers is a part of Theorem 4.1 of I. Novik and E. Swartz,
*Applications of Klee's Dehn–Sommerville relations*, arXiv:0805.2773.

The proof uses that the difference `x ↦ x^{<m>} - x` of the bound of Macaulay is strictly larger at
`x = binom N m` than at all smaller numbers, if `N ≥ m + 1`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceNumbers TopComb.SimplicialPolytopes
  TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

/-! ### Binomial coefficients and the bound of Macaulay -/

private theorem pseudopower_choose_sub_one_step {r N : ℕ} (hN : r + 1 ≤ N)
    (h : pseudopower r (N.choose r - 1) + 2 ≤ (N + 1).choose (r + 1)) :
    pseudopower (r + 1) ((N + 1).choose (r + 1) - 1) + 2 ≤ (N + 1 + 1).choose (r + 2) := by
  have h1 : 0 < N.choose r := Nat.choose_pos (by omega)
  have h2 : (N + 1).choose (r + 1) - 1 = N.choose (r + 1) + (N.choose r - 1) := by
    rw [Nat.choose_succ_succ']
    omega
  rw [h2, pseudopower_add (Nat.sub_one_lt h1.ne'), Nat.choose_succ_succ' (N + 1) (r + 1),
    show r + 1 + 1 = r + 2 from rfl]
  omega

/-- The bound of Macaulay drops by at least two from `binom N (r + 1)` to `binom N (r + 1) - 1`. -/
theorem pseudopower_choose_sub_one (r : ℕ) : ∀ N, r + 2 ≤ N →
    pseudopower (r + 1) (N.choose (r + 1) - 1) + 2 ≤ (N + 1).choose (r + 2) := by
  induction r with
  | zero =>
    intro N hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    refine pseudopower_choose_sub_one_step (by omega) ?_
    rw [pseudopower, Nat.choose_one_right]
    omega
  | succ s ih =>
    intro N hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    exact pseudopower_choose_sub_one_step (by omega) (ih N (by omega))

/-- The function `x ↦ x^{<r+1>} - x` is larger at `binom N (r + 1)` than at all smaller numbers. -/
theorem pseudopower_add_lt {r N x : ℕ} (hN : r + 2 ≤ N) (hx : x < N.choose (r + 1)) :
    pseudopower (r + 1) x + N.choose (r + 1) < (N + 1).choose (r + 2) + x := by
  have h1 := pseudopower_add_le (r := r) (Nat.le_sub_one_of_lt hx)
  have h2 := pseudopower_choose_sub_one r N hN
  omega

/-! ### Homology manifolds -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι} {m : ℕ}

private theorem novikSwartzNumber_of_middle_eq (hm : m ≠ 0) (h : IsHomologyManifold k K (2 * m))
    (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥) (hn : 2 * m + 3 ≤ K.faceCount 0)
    (heq : (2 * m + 1).choose (m + 1) *
      Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) =
        (K.faceCount 0 - m - 2).choose (m + 1)) {i : ℕ} (hi : i ≤ m) :
    novikSwartzNumber k K (2 * m + 1) i = (K.faceCount 0 - (2 * m + 1) + i - 1).choose i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [Nat.succ_eq_add_one] at h hb hn heq hi ⊢
  set n := K.faceCount 0
  obtain ⟨a, ha, has⟩ := exists_isMSequence_novikSwartzNumber h.isBuchsbaum h.isPure hne
  have hle : ∀ i, a i ≤ (n - (2 * (r + 1) + 1) + i - 1).choose i := fun i => by
    exact_mod_cast (has i).trans_le
      (novikSwartzNumber_le_choose h.isBuchsbaum h.isPure hne (by omega) i)
  obtain ⟨h0, hstep⟩ := isMSequence_iff.mp ha
  have htop : a (r + 1) = (n - (2 * (r + 1) + 1) + (r + 1) - 1).choose (r + 1) := by
    refine (hle _).antisymm (le_of_not_gt fun hlt => ?_)
    have h1 := h.isSemiEulerian.novikSwartzNumber_sub hb hne (Nat.succ_le_succ (Nat.zero_le r))
      (by omega : r + 1 < 2 * (r + 1) + 1)
    have h2 := schenzelNumber_succ_le_pseudopower h.isBuchsbaum h.isPure hne (Nat.succ_ne_zero r)
    have h5 := has (r + 1)
    rw [novikSwartzNumber, ite_eq_left (by omega)] at h5
    rw [Nat.succ_eq_add_one, ← h5, Int.toNat_natCast] at h2
    rw [show 2 * (r + 1) + 1 - (r + 1) = r + 1 + 1 by omega, ← has (r + 1), novikSwartzNumber,
      ite_eq_left (by omega)] at h1
    have h7 := pseudopower_add_lt (r := r) (by omega) hlt
    rw [show n - (2 * (r + 1) + 1) + (r + 1) - 1 = n - (r + 1) - 2 by omega,
      Nat.choose_succ_succ' _ (r + 1)] at h7
    zify at h7 heq
    linarith
  have hall : ∀ j ≤ r, a (r + 1 - j) =
      (n - (2 * (r + 1) + 1) + (r + 1 - j) - 1).choose (r + 1 - j) := by
    intro j
    induction j with
    | zero => exact fun _ => htop
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      obtain ⟨s, hs⟩ : ∃ s, r + 1 - (j + 1) = s + 1 := ⟨r - 1 - j, by omega⟩
      rw [hs]
      rw [show r + 1 - j = s + 1 + 1 by omega] at h1
      refine (hle _).antisymm (le_of_not_gt fun hlt => ?_)
      have h2 := (hstep (s + 1) (Nat.succ_ne_zero s)).trans_lt (pseudopower_strictMono s hlt)
      rw [pseudopower_choose, h1] at h2
      refine absurd h2 (Nat.not_lt.mpr (le_of_eq ?_))
      congr 1
  rw [← has]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h0, Nat.choose_zero_right]
  · have h1 := hall (r + 1 - i) (by omega)
    rw [show r + 1 - (r + 1 - i) = i by omega] at h1
    exact_mod_cast h1

/-- **Equality in Kühnel's bound.** Let `K` be a closed homology manifold of dimension `2 m ≥ 2`
with `n ≥ 2 m + 3` vertices that satisfies Poincaré duality. If
`(2m+1 choose m+1) β_m = binom (n - m - 2) (m + 1)`, then the reduced Betti numbers `β_i` for
`i < m` vanish. This is a part of Theorem 4.1 of arXiv:0805.2773. -/
theorem IsHomologyManifold.homology_eq_zero_of_middle_eq (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hn : 2 * m + 3 ≤ K.faceCount 0) (heq : (2 * m + 1).choose (m + 1) *
      Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) =
        (K.faceCount 0 - m - 2).choose (m + 1)) {p : ℕ} (hp : p ≤ m) :
    Module.finrank k (homologyOfCard k (augFaces K) p) = 0 := by
  have h1 := novikSwartzNumber_of_middle_eq hm h hb hne hn heq hp
  have h2 := schenzelNumber_le_choose h.isBuchsbaum h.isPure hne p
  rw [novikSwartzNumber, ite_eq_left (by omega)] at h1
  have h3 : ((2 * m + 1).choose p : ℤ) *
      Module.finrank k (homologyOfCard k (augFaces K) p) ≤ 0 := by linarith
  have h4 : (2 * m + 1).choose p * Module.finrank k (homologyOfCard k (augFaces K) p) = 0 := by
    exact_mod_cast le_antisymm h3 (by positivity)
  exact (Nat.mul_eq_zero.mp h4).resolve_left (Nat.choose_pos (by omega)).ne'

/-- **Equality in Kühnel's bound.** Under the same conditions all sets of at most `m + 1` vertices
are faces of `K`: the number of faces with `j ≤ m + 1` vertices is `binom n j`. -/
theorem IsHomologyManifold.augFaceCount_of_middle_eq (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hn : 2 * m + 3 ≤ K.faceCount 0) (heq : (2 * m + 1).choose (m + 1) *
      Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) =
        (K.faceCount 0 - m - 2).choose (m + 1)) {j : ℕ} (hj : j ≤ m + 1) :
    K.augFaceCount j = (K.faceCount 0).choose j := by
  have h0 := fun p (hp : p ≤ m) => h.homology_eq_zero_of_middle_eq hm hb hne hn heq hp
  have halt : ∀ i ≤ m + 1, alternatingBetti k K i = 0 := fun i hi =>
    Finset.sum_eq_zero fun p hp => by
      rw [h0 p (by have := Finset.mem_range.mp hp; omega), Nat.cast_zero, mul_zero]
  have hh : ∀ i ≤ m + 1, K.hNumber (2 * m + 1) i =
      (K.faceCount 0 - (2 * m + 1) + i - 1).choose i := by
    intro i hi
    have h1 := schenzelNumber_eq (k := k) (K := K) (2 * m + 1) i
    rw [halt i hi, mul_zero, add_zero] at h1
    rw [← h1]
    rcases Nat.lt_or_ge m i with hi' | hi'
    · obtain rfl : i = m + 1 := by omega
      have h2 := h.isSemiEulerian.novikSwartzNumber_sub hb hne (Nat.one_le_iff_ne_zero.mpr hm)
        (by omega : m < 2 * m + 1)
      rw [novikSwartzNumber_of_middle_eq hm h hb hne hn heq le_rfl,
        show 2 * m + 1 - m = m + 1 by omega, novikSwartzNumber, ite_eq_left (by omega)] at h2
      rw [show K.faceCount 0 - (2 * m + 1) + (m + 1) - 1 = K.faceCount 0 - m - 2 + 1 by omega,
        Nat.choose_succ_succ', ← heq]
      rw [show K.faceCount 0 - (2 * m + 1) + m - 1 = K.faceCount 0 - m - 2 by omega] at h2
      push_cast
      linarith
    · have h2 := novikSwartzNumber_of_middle_eq hm h hb hne hn heq hi'
      rwa [novikSwartzNumber, ite_eq_left (by omega), h0 i hi', Nat.cast_zero, mul_zero,
        sub_zero] at h2
  have h3 := augFaceCount_eq_sum_hNumber (K := K) (show j ≤ 2 * m + 1 by omega)
  rw [← sum_choose_mul_choose (by omega : j ≤ 2 * m + 1) (by omega : 2 * m + 1 < K.faceCount 0)]
  zify
  rw [h3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hh i (by have := Finset.mem_range.mp hi; omega)]

end TopComb.ManifoldFaceNumbers
