module

public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.GTheorem.BallBoundary
public import TopComb.KuehnelBounds.Bounds

/-!
# Equality in Kühnel's bounds

Let `L` be a closed homology manifold of dimension `d` with `n` vertices over a field `k` of
characteristic two, `D = d + 1` and `1 ≤ j ≤ D / 2`. Suppose that
`(D+1 choose j) dim H̃_{j-1}(L; k) = binom (n - D + j - 2) j`.

* `TopComb.KuehnelBounds.finrank_eq_zero_of_eq`: the reduced homology in the degrees below `j - 1`
  vanishes.
* `TopComb.KuehnelBounds.augFaceCount_of_eq`, `TopComb.KuehnelBounds.mem_of_eq`: all sets of at most
  `j` vertices are faces.
* `TopComb.KuehnelBounds.finrank_eq_zero_of_eq_of_charZero`,
  `TopComb.KuehnelBounds.mem_of_eq_of_charZero`: the same conclusions if equality holds for the
  Betti numbers over a field of characteristic zero.

For the middle degree of a manifold of even dimension the corresponding statements are
`TopComb.ManifoldFaceNumbers.IsHomologyManifold.homology_eq_zero_of_middle_eq` and
`TopComb.ManifoldFaceNumbers.IsHomologyManifold.augFaceCount_of_middle_eq`.

In the case of equality the quotient of the face ring by the generic linear system of parameters and
the generic linear form agrees up to degree `j` with the polynomial ring in `n - D - 1` variables,
and this also holds after division by parts of the socle.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceRingLocalCohomology
  TopComb.FaceNumbers TopComb.SimplicialPolytopes TopComb.ManifoldFaceNumbers Module

namespace TopComb.KuehnelBounds

/-- A sequence with the growth condition of Macaulay that attains the maximal value
`binom (N + j) j` in degree `j ≥ 1` attains the maximal values in all smaller degrees. -/
theorem eq_choose_of_eq_choose {g : ℕ → ℕ} {N : ℕ}
    (hstep : ∀ i, i ≠ 0 → g (i + 1) ≤ pseudopower i (g i))
    (hle : ∀ i, g (i + 1) ≤ (N + i).choose (i + 1)) {j : ℕ}
    (hj : g (j + 1) = (N + j).choose (j + 1)) {i : ℕ} (hi : i ≤ j) :
    g (i + 1) = (N + i).choose (i + 1) := by
  induction j with
  | zero => rwa [Nat.le_zero.mp hi]
  | succ j ih =>
    rcases Nat.of_le_succ hi with hi' | rfl
    · refine ih ((hle j).antisymm (le_of_not_gt fun hlt => ?_)) hi'
      have h1 := (hstep (j + 1) (Nat.succ_ne_zero j)).trans_lt (pseudopower_strictMono j hlt)
      rw [pseudopower_choose, hj] at h1
      exact lt_irrefl _ h1
    · exact hj

section Equality

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- In the case of equality all numbers of the M-sequences attain their maximal values. -/
private theorem novikSwartzNumber_sub_of_eq (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ}
    (hjd : 2 * (j + 1) ≤ d + 1) (heq : (d + 2).choose (j + 1) *
      finrank k (homologyOfCard k (augFaces L) (j + 1)) =
        (L.faceCount 0 - (d + 2) + j).choose (j + 1))
    (T : Set ℕ) [DecidablePred (· ∈ T)] (hT : j + 1 ∉ T) {i : ℕ} (hi : i ≤ j) :
    novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
      (if i + 1 ∈ T then 0 else
        (d + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ)) =
          (L.faceCount 0 - (d + 2) + i).choose (i + 1) := by
  obtain ⟨hn, g, -, hstep, hle, hg⟩ := exists_lefschetz_numbers hL hne (by omega) T
  have hle' : ∀ i, g (i + 1) ≤ (L.faceCount 0 - (d + 2) + i).choose (i + 1) := fun i =>
    (hle (i + 1)).trans_eq (by congr 1; omega)
  have h1 := hg j (by omega)
  rw [ite_eq_right hT] at h1
  have h2 := (choose_mul_finrank_le_sub_add hL hne hjd).trans_eq h1.symm
  have h3 : g (j + 1) = (L.faceCount 0 - (d + 2) + j).choose (j + 1) :=
    (hle' j).antisymm (heq ▸ by exact_mod_cast h2)
  rw [← hg i (by omega), eq_choose_of_eq_choose hstep hle' h3 hi]

/-- **Equality in Kühnel's bounds: the homology in lower degrees.** Let `L` be a closed homology
manifold of dimension `d` with `n` vertices over a field `k` of characteristic two, `D = d + 1` and
`1 ≤ j ≤ D / 2`. If `(D+1 choose j) dim H̃_{j-1}(L; k) = binom (n - D + j - 2) j`, then
`H̃_{i-1}(L; k) = 0` for all `i < j`. -/
theorem finrank_eq_zero_of_eq (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ d + 1) (heq : (d + 2).choose j * finrank k (homologyOfCard k (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) {i : ℕ} (hi : i < j) :
    finrank k (homologyOfCard k (augFaces L) i) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  rcases i with _ | i
  · exact finrank_homologyOfCard_zero hne
  have hn := add_two_le_faceCount hL hne (by omega)
  rw [Nat.succ_eq_add_one, show L.faceCount 0 - (d + 1) + (j + 1) - 2 =
    L.faceCount 0 - (d + 2) + j by omega] at heq
  have h1 := novikSwartzNumber_sub_of_eq hL hne hjd heq ∅ (Set.notMem_empty _)
    (show i ≤ j by omega)
  have h2 := novikSwartzNumber_sub_of_eq hL hne hjd heq {i + 1} (by simp; omega)
    (show i ≤ j by omega)
  rw [ite_eq_right (Set.notMem_empty _)] at h1
  rw [ite_eq_left (Set.mem_singleton _)] at h2
  have h3 : ((d + 1).choose (i + 1) : ℤ) *
      finrank k (homologyOfCard k (augFaces L) (i + 1)) = 0 := by linarith
  have h4 : (d + 1).choose (i + 1) * finrank k (homologyOfCard k (augFaces L) (i + 1)) = 0 := by
    exact_mod_cast h3
  exact (Nat.mul_eq_zero.mp h4).resolve_left (Nat.choose_pos (by omega)).ne'

/-- **Equality in Kühnel's bounds: the number of faces.** Under the conditions of
`TopComb.KuehnelBounds.finrank_eq_zero_of_eq` the number of faces with `i ≤ j` vertices is
`binom n i`. -/
theorem augFaceCount_of_eq (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ d + 1) (heq : (d + 2).choose j * finrank k (homologyOfCard k (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) {i : ℕ} (hi : i ≤ j) :
    L.augFaceCount i = (L.faceCount 0).choose i := by
  classical
  have := Fintype.ofFinite ι
  have hzero := fun i (hi : i < j) => finrank_eq_zero_of_eq hL hne hj hjd heq hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hn := add_two_le_faceCount hL hne (by omega)
  rw [Nat.succ_eq_add_one, show L.faceCount 0 - (d + 1) + (j + 1) - 2 =
    L.faceCount 0 - (d + 2) + j by omega] at heq
  have halt : ∀ i ≤ j + 1, alternatingBetti k L i = 0 := fun i hi =>
    Finset.sum_eq_zero fun p hp => by
      rw [hzero p (by have := Finset.mem_range.mp hp; omega), Nat.cast_zero, mul_zero]
  have hh' : ∀ i ≤ j + 1, schenzelNumber k L (d + 1) i = L.hNumber (d + 1) i := fun i hi => by
    rw [schenzelNumber_eq, halt i hi, mul_zero, add_zero]
  have hh'' : ∀ i ≤ j, novikSwartzNumber k L (d + 1) i = L.hNumber (d + 1) i := fun i hi => by
    rw [novikSwartzNumber, ite_eq_left (by omega), hh' i (by omega), hzero i (by omega),
      Nat.cast_zero, mul_zero, sub_zero]
  have hstep : ∀ i ≤ j, L.hNumber (d + 1) (i + 1) - L.hNumber (d + 1) i =
      (L.faceCount 0 - (d + 2) + i).choose (i + 1) := fun i hi => by
    have h1 := novikSwartzNumber_sub_of_eq hL hne hjd heq ∅ (Set.notMem_empty _) hi
    rw [ite_eq_right (Set.notMem_empty _), novikSwartzNumber, ite_eq_left (by omega),
      hh' _ (by omega), hh'' i hi] at h1
    linarith
  have hh : ∀ i ≤ j + 1, L.hNumber (d + 1) i =
      (L.faceCount 0 - (d + 1) + i - 1).choose i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [← hh' 0 (Nat.zero_le _), schenzelNumber_zero, Nat.choose_zero_right, Nat.cast_one]
    | succ i ih =>
      intro hi
      have h1 := hstep i (by omega)
      rw [ih (by omega)] at h1
      rw [show L.faceCount 0 - (d + 1) + (i + 1) - 1 = L.faceCount 0 - (d + 2) + i + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add, ← h1, show L.faceCount 0 - (d + 1) + i - 1 =
          L.faceCount 0 - (d + 2) + i by omega]
      ring
  have h3 := augFaceCount_eq_sum_hNumber (K := L) (show i ≤ d + 1 by omega)
  rw [← sum_choose_mul_choose (by omega : i ≤ d + 1) (by omega : d + 1 < L.faceCount 0)]
  zify
  rw [h3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hh i (by have := Finset.mem_range.mp hi; omega)]

omit [LinearOrder ι] in
/-- If a complex with `n` vertices has `binom n i` faces with `i` vertices, then every nonempty set
of `i` vertices is a face. -/
theorem mem_of_augFaceCount_eq {K : PreAbstractSimplicialComplex ι} {i : ℕ}
    (h : K.augFaceCount i = (K.faceCount 0).choose i) {σ : Finset ι} (hσ : σ.Nonempty)
    (hσi : σ.card = i) (hσK : ∀ v ∈ σ, {v} ∈ K) : σ ∈ K := by
  classical
  have := Fintype.ofFinite ι
  set V := Finset.univ.filter fun v => ({v} : Finset ι) ∈ K with hV
  have hVc : K.faceCount 0 = V.card := by
    rw [← card_vertices_eq_faceCount_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : {τ : Finset ι | (τ = ∅ ∨ τ ∈ K) ∧ τ.card = i} ⊆ ↑(V.powersetCard i) := by
    rintro τ ⟨hτ, hc⟩
    refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun v hv => ?_, hc⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hτK : τ ∈ K := hτ.resolve_left (Finset.ne_empty_of_mem hv)
    exact (K.isRelLowerSet_faces hτK).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, ← hVc, ← h, GTheorem.augFaceCount_eq_ncard])
    (Finset.finite_toSet _)
  have h1 : σ ∈ (↑(V.powersetCard i) : Set (Finset ι)) :=
    Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσK v hv⟩, hσi⟩)
  rw [← heq] at h1
  exact h1.1.resolve_left hσ.ne_empty

/-- **Equality in Kühnel's bounds: neighborliness.** Under the conditions of
`TopComb.KuehnelBounds.finrank_eq_zero_of_eq` every nonempty set of at most `j` vertices of `L` is a
face of `L`. -/
theorem mem_of_eq (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ d + 1) (heq : (d + 2).choose j * finrank k (homologyOfCard k (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) {σ : Finset ι} (hσ : σ.Nonempty)
    (hσj : σ.card ≤ j) (hσL : ∀ v ∈ σ, {v} ∈ L) : σ ∈ L :=
  mem_of_augFaceCount_eq (augFaceCount_of_eq hL hne hj hjd heq hσj) hσ rfl hσL

section CharZero

variable (F : Type*) [Field F] [CharZero F]

/-- If equality holds in characteristic zero, then it holds in characteristic two, and the two Betti
numbers agree. -/
theorem finrank_eq_of_eq_of_charZero (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) (hjd : 2 * j ≤ d + 1)
    (heq : (d + 2).choose j * finrank F (homologyOfCard F (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) :
    finrank k (homologyOfCard k (augFaces L) j) = finrank F (homologyOfCard F (augFaces L) j) := by
  refine (finrank_homologyOfCard_le_of_charZero k F (isLowerSet_augFaces L) j).antisymm' ?_
  exact Nat.le_of_mul_le_mul_left ((choose_mul_finrank_le hL hne hj hjd).trans_eq heq.symm)
    (Nat.choose_pos (by omega))

/-- **Equality in Kühnel's bounds in characteristic zero: the homology in lower degrees.** Let `L`
be a closed homology manifold over a field `k` of characteristic two. If the Betti numbers over a
field `F` of characteristic zero satisfy
`(D+1 choose j) dim H̃_{j-1}(L; F) = binom (n - D + j - 2) j`, then `H̃_{i-1}(L; F) = 0` for all
`i < j`. -/
theorem finrank_eq_zero_of_eq_of_charZero (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) (hjd : 2 * j ≤ d + 1)
    (heq : (d + 2).choose j * finrank F (homologyOfCard F (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) {i : ℕ} (hi : i < j) :
    finrank F (homologyOfCard F (augFaces L) i) = 0 := by
  have h1 := finrank_homologyOfCard_le_of_charZero k F (isLowerSet_augFaces L) i
  rw [finrank_eq_zero_of_eq hL hne hj hjd
    (by rwa [finrank_eq_of_eq_of_charZero F hL hne hj hjd heq]) hi] at h1
  exact Nat.le_zero.mp h1

/-- **Equality in Kühnel's bounds in characteristic zero: neighborliness.** Under the conditions of
`TopComb.KuehnelBounds.finrank_eq_zero_of_eq_of_charZero` every nonempty set of at most `j` vertices
of `L` is a face of `L`. -/
theorem mem_of_eq_of_charZero (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {j : ℕ} (hj : 1 ≤ j)
    (hjd : 2 * j ≤ d + 1) (heq : (d + 2).choose j * finrank F (homologyOfCard F (augFaces L) j) =
      (L.faceCount 0 - (d + 1) + j - 2).choose j) {σ : Finset ι} (hσ : σ.Nonempty)
    (hσj : σ.card ≤ j) (hσL : ∀ v ∈ σ, {v} ∈ L) : σ ∈ L :=
  mem_of_eq hL hne hj hjd (by rwa [finrank_eq_of_eq_of_charZero F hL hne hj hjd heq]) hσ hσj hσL

end CharZero

end Equality

end TopComb.KuehnelBounds
