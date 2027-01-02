module

public import TopComb.GeometryOfNumbers.AntiBlockingBodies
public import TopComb.GeometryOfNumbers.LatticeCoordinates

/-!
# Reduction to anti-blocking bodies

A convex body `K` in `ℝ^n` is shaken along the coordinates `0, …, n - 1` in this order. The result
is an anti-blocking body with the same volume, at least as many integer points and at most as many
integer points in the interior. In coordinates of a lattice basis adapted to the successive minima
`λ j` of `(K - K) / 2`, its intercepts are at least `2 / λ j`. This is the reduction of A. Freyer
and E. Lucas.

* `shakeSeq K k`: the result of the first `k` shakings;
* `isAntiBlocking_shakeSeq`, `volume_shakeSeq`, `ncard_integerPoints_le_shakeSeq`,
  `ncard_integerPoints_interior_shakeSeq_le`;
* `le_intercept_shakeSeq`: two points of `K` with the same coordinates after the `j`-th one, whose
  `j`-th coordinates differ by at least `r`, give an intercept of at least `r`;
* `successiveMin_eq_two_div_intercept`: **the successive minima of an anti-blocking body** with the
  intercepts `b_0 ≥ b_1 ≥ …` are `2 / b_i`;
* `exists_isAntiBlocking_reduction`: **the reduction theorem**.

The proof of the bound for the intercepts: a shaking in a direction before `j` keeps the two points
up to the coordinates before `j`; after these shakings the body is down-closed in the directions
before `j`, so that both points can be moved to a line in the direction `j`.

## References

* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatsh. Math. 198 (2022), 717–740, Theorem 3.1 and Lemma 3.3.
-/

@[expose] public section

open Set Function MeasureTheory Module Submodule
open scoped Pointwise NNReal Topology

namespace TopComb.GeometryOfNumbers

variable {n : ℕ} {K : Set (Fin n → ℝ)}

/-- The result of the shakings of `K` in the directions `0, …, k - 1`, in this order. -/
def shakeSeq (K : Set (Fin n → ℝ)) : ℕ → Set (Fin n → ℝ)
  | 0 => K
  | k + 1 => if h : k < n then shake ⟨k, h⟩ (shakeSeq K k) else shakeSeq K k

@[simp]
theorem shakeSeq_zero : shakeSeq K 0 = K := rfl

theorem shakeSeq_succ {k : ℕ} (h : k < n) :
    shakeSeq K (k + 1) = shake ⟨k, h⟩ (shakeSeq K k) := by
  simp [shakeSeq, h]

theorem shakeSeq_succ_of_le {k : ℕ} (h : n ≤ k) : shakeSeq K (k + 1) = shakeSeq K k := by
  simp [shakeSeq, h.not_gt]

/-- Properties that are preserved by shaking hold for all `shakeSeq K k`. -/
theorem shakeSeq_induction {P : Set (Fin n → ℝ) → Prop} (h0 : P K)
    (h : ∀ i L, P L → P (shake i L)) (k : ℕ) : P (shakeSeq K k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    by_cases hk : k < n
    · rw [shakeSeq_succ hk]; exact h _ _ ih
    · rw [shakeSeq_succ_of_le (not_lt.1 hk)]; exact ih

theorem interior_shake_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)} {i : ι}
    (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) :
    (interior (shake i K)).Nonempty :=
  interior_nonempty_of_volume_ne_zero (convex_shake hK) (by
    rw [volume_shake hc hK]; exact volume_ne_zero_of_interior_nonempty hi)

section

variable (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (k : ℕ)
include hc hK

theorem isCompact_convex_shakeSeq : IsCompact (shakeSeq K k) ∧ Convex ℝ (shakeSeq K k) :=
  shakeSeq_induction (P := fun L => IsCompact L ∧ Convex ℝ L) ⟨hc, hK⟩
    (fun _ _ h => ⟨isCompact_shake h.1, convex_shake h.2⟩) k

theorem volume_shakeSeq : volume (shakeSeq K k) = volume K :=
  (shakeSeq_induction (P := fun L => (IsCompact L ∧ Convex ℝ L) ∧ volume L = volume K)
    ⟨⟨hc, hK⟩, rfl⟩ (fun _ _ h => ⟨⟨isCompact_shake h.1.1, convex_shake h.1.2⟩, by
      rw [volume_shake h.1.1 h.1.2, h.2]⟩) k).2

theorem ncard_integerPoints_shakeSeq_mono {k l : ℕ} (h : k ≤ l) :
    (integerPoints (shakeSeq K k)).ncard ≤ (integerPoints (shakeSeq K l)).ncard := by
  refine monotone_nat_of_le_succ (f := fun k => (integerPoints (shakeSeq K k)).ncard)
    (fun k => ?_) h
  have h1 := isCompact_convex_shakeSeq hc hK k
  by_cases hk : k < n
  · simp only [shakeSeq_succ hk]; exact ncard_integerPoints_le_shake h1.1 h1.2
  · simp only [shakeSeq_succ_of_le (not_lt.1 hk), le_refl]

theorem ncard_integerPoints_le_shakeSeq :
    (integerPoints K).ncard ≤ (integerPoints (shakeSeq K k)).ncard :=
  ncard_integerPoints_shakeSeq_mono hc hK (Nat.zero_le k)

include hi

theorem interior_shakeSeq_nonempty : (interior (shakeSeq K k)).Nonempty :=
  interior_nonempty_of_volume_ne_zero (isCompact_convex_shakeSeq hc hK k).2 (by
    rw [volume_shakeSeq hc hK]; exact volume_ne_zero_of_interior_nonempty hi)

theorem ncard_integerPoints_interior_shakeSeq_le :
    (integerPoints (interior (shakeSeq K k))).ncard ≤ (integerPoints (interior K)).ncard := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := isCompact_convex_shakeSeq hc hK k
    by_cases hk : k < n
    · rw [shakeSeq_succ hk]
      exact (ncard_integerPoints_interior_shake_le h1.1 h1.2
        (interior_shakeSeq_nonempty hc hK hi k)).trans ih
    · rwa [shakeSeq_succ_of_le (not_lt.1 hk)]

omit hi in
theorem isDownClosed_shakeSeq (i : Fin n) (h : (i : ℕ) < k) : IsDownClosed i (shakeSeq K k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < n
    · rw [shakeSeq_succ hk]
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; exact isDownClosed_shake (isCompact_convex_shakeSeq hc hK k).2
      · have : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
        exact (ih (by omega)).shake hik
    · rw [shakeSeq_succ_of_le (not_lt.1 hk)]; exact ih (by omega)

/-- The result of all shakings is an anti-blocking body. -/
theorem isAntiBlocking_shakeSeq : IsAntiBlocking (shakeSeq K n) :=
  isAntiBlocking_of_isDownClosed (isCompact_convex_shakeSeq hc hK n).2
    (isCompact_convex_shakeSeq hc hK n).1 (interior_shakeSeq_nonempty hc hK hi n)
    fun i => isDownClosed_shakeSeq hc hK n i i.2

/-- Let `p` and `q` be points of `K` that agree in the coordinates after the `j`-th one, and let
their `j`-th coordinates differ by at least `r`. Then the `j`-th intercept of the result of all
shakings is at least `r`. -/
theorem le_intercept_shakeSeq {j : Fin n} {p q : Fin n → ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hpq : ∀ h, j < h → p h = q h) {r : ℝ} (hr : r ≤ q j - p j) :
    r ≤ intercept (shakeSeq K n) j := by
  have hB := isAntiBlocking_shakeSeq hc hK hi
  rcases le_or_gt r 0 with h0 | h0
  · exact h0.trans (hB.intercept_nonneg j)
  -- the first `j` shakings
  have h1 (k : ℕ) (hk : k ≤ j) : ∃ p ∈ shakeSeq K k, ∃ q ∈ shakeSeq K k,
      (∀ h, j < h → p h = q h) ∧ r ≤ q j - p j := by
    induction k with
    | zero => exact ⟨p, hp, q, hq, hpq, hr⟩
    | succ k ih =>
      obtain ⟨p, hp, q, hq, h1, h2⟩ := ih (by omega)
      have hk' : k < n := by omega
      have hj : j ≠ ⟨k, hk'⟩ := fun h => by rw [h] at hk; simp at hk
      rw [shakeSeq_succ hk']
      refine ⟨_, update_zero_mem_shake hp, _, update_zero_mem_shake hq, fun h hh => ?_, ?_⟩
      · have : h ≠ ⟨k, hk'⟩ := fun h' => by
          rw [h', Fin.lt_def] at hh; simp at hh; omega
        rw [update_of_ne this, update_of_ne this, h1 h hh]
      · rwa [update_of_ne hj, update_of_ne hj]
  obtain ⟨p, hp, q, hq, h2, h3⟩ := h1 j le_rfl
  -- remove the coordinates before `j`
  have h4 (x) (hx : x ∈ shakeSeq K j) (s : Finset (Fin n)) (hs : ∀ i ∈ s, i < j) :
      s.piecewise 0 x ∈ shakeSeq K j := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert i s hi ih =>
      have h5 := isDownClosed_shakeSeq hc hK j i (hs i (by simp)) _
        (ih fun i hi => hs i (by simp [hi]))
      rw [Finset.piecewise_insert]
      exact h5.2 0 le_rfl h5.1
  -- the shaking in the direction `j`
  have h6 : ∃ x ∈ shakeSeq K (j + 1), r ≤ x j := by
    rw [shakeSeq_succ j.2]
    have h7 : (Finset.Iio j).piecewise 0 q =
        update ((Finset.Iio j).piecewise 0 p) j (p j + (q j - p j)) := by
      ext h
      rcases lt_trichotomy h j with hh | rfl | hh
      · simp [hh, hh.ne]
      · simp
      · simp [hh.not_gt, hh.ne', h2 h hh]
    refine ⟨update ((Finset.Iio j).piecewise 0 p) j (q j - p j), ⟨by simpa using h0.le.trans h3,
      p j, ?_, ?_⟩, by simpa using h3⟩
    · have h8 := h4 p hp (Finset.Iio j) fun i hi => Finset.mem_Iio.1 hi
      have h9 : update ((Finset.Iio j).piecewise 0 p) j (p j) = (Finset.Iio j).piecewise 0 p := by
        conv_rhs => rw [← update_eq_self j ((Finset.Iio j).piecewise 0 p)]
        simp
      simpa [h9] using h8
    · have h8 := h4 q hq (Finset.Iio j) fun i hi => Finset.mem_Iio.1 hi
      rw [h7] at h8
      simpa using h8
  -- the shakings after `j`
  have h7 (k : ℕ) (hk : j + 1 ≤ k) : ∃ x ∈ shakeSeq K k, r ≤ x j := by
    induction k, hk using Nat.le_induction with
    | base => exact h6
    | succ k hk ih =>
      obtain ⟨x, hx, hxr⟩ := ih
      by_cases hk' : k < n
      · rw [shakeSeq_succ hk']
        have hj : j ≠ ⟨k, hk'⟩ := fun h => by rw [h] at hk; simp at hk
        exact ⟨_, update_zero_mem_shake hx, by rwa [update_of_ne hj]⟩
      · rw [shakeSeq_succ_of_le (not_lt.1 hk')]; exact ⟨x, hx, hxr⟩
  obtain ⟨x, hx, hxr⟩ := h7 n j.2
  exact hxr.trans (hB.le_intercept hx j)

end

/-! ### The successive minima of an anti-blocking body -/

/-- Points of `r (B - B) / 2` have `i`-th coordinates of absolute value at most `r b_i / 2`. -/
theorem IsAntiBlocking.abs_le_of_mem_smul_halfDifference {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Set (ι → ℝ)} (hB : IsAntiBlocking B) {r : ℝ} (hr : 0 ≤ r) {x : ι → ℝ}
    (hx : x ∈ r • halfDifference B) (i : ι) : |x i| ≤ r / 2 * intercept B i := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smul_halfDifference.1 hx
  have h1 := hB.le_intercept hp i
  have h2 := hB.le_intercept hq i
  have h3 : 0 ≤ p i := hB.nonneg p hp i
  have h4 : 0 ≤ q i := hB.nonneg q hq i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

/-- If all intercepts with the indices at most `i` are at least `2 / r`, then the successive minimum
with the index `i` (counted from `0`) is at most `r`. -/
theorem IsAntiBlocking.successiveMin_le {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B)
    {r : ℝ≥0} (hr : 0 < r) (i : Fin n) (h : ∀ j ≤ i, 2 / (r : ℝ) ≤ intercept B j) :
    successiveMin (integerLattice (Fin n)) (halfDifference B) i ≤ r := by
  have hr' : (0 : ℝ) < r := hr
  refine successiveMin_le_of_lt_setFinrank ?_
  have h1 : (fun j : Iic i => (Pi.basisFun ℝ (Fin n)) j) '' univ ⊆
      r • halfDifference B ∩ (integerLattice (Fin n) : Set (Fin n → ℝ)) := by
    rintro _ ⟨⟨j, hj⟩, -, rfl⟩
    refine ⟨mem_smul_halfDifference.2 ⟨Pi.single j (2 / r),
      (hB.single_mem_iff (by positivity)).2 (h j hj), 0, hB.zero_mem, ?_⟩, subset_span ⟨j, rfl⟩⟩
    ext k
    by_cases hk : k = j
    · subst hk; simp [hr'.ne']
    · simp [hk]
  have h2 := Submodule.finrank_mono (span_mono (R := ℝ) h1)
  have hli : LinearIndependent ℝ fun j : Iic i => (Pi.basisFun ℝ (Fin n)) j :=
    (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ Subtype.val_injective
  rw [image_univ, finrank_span_eq_card hli] at h2
  have h3 : Fintype.card (Iic i) = i + 1 := by simp
  rw [Set.finrank]
  exact (by omega : (i : ℕ) < Fintype.card (Iic i)).trans_le h2

/-- **The successive minima of an anti-blocking body** (A. Freyer, E. Lucas, Lemma 3.3): if the
intercepts are `b_0 ≥ b_1 ≥ …`, then the successive minima of `(B - B) / 2` with respect to the
lattice of integer points are `2 / b_i`. -/
theorem IsAntiBlocking.successiveMin_eq_two_div_intercept {B : Set (Fin n → ℝ)}
    (hB : IsAntiBlocking B) (hb : Antitone (intercept B)) (i : Fin n) :
    (successiveMin (integerLattice (Fin n)) (halfDifference B) i : ℝ) = 2 / intercept B i := by
  have h0 := hB.intercept_pos i
  refine le_antisymm ?_ ?_
  · have h1 := hB.successiveMin_le (r := ⟨2 / intercept B i, by positivity⟩)
      (by change (0 : ℝ) < 2 / intercept B i; positivity) i fun j hj => by
        change 2 / (2 / intercept B i) ≤ _
        rw [div_div_cancel₀ two_ne_zero]; exact hb hj
    exact h1
  · by_contra hlt
    rw [not_le, lt_div_iff₀ h0] at hlt
    set r := successiveMin (integerLattice (Fin n)) (halfDifference B) i
    have h1 := (lt_setFinrank_iff_successiveMin_le (Λ := integerLattice (Fin n)) hB.isCompact
      hB.convex hB.interior_nonempty (i := i) (by simp) (r := r)).2 le_rfl
    have h2 : (r : ℝ) • halfDifference B ∩ (integerLattice (Fin n) : Set (Fin n → ℝ)) ⊆
        span ℝ (range fun j : Iio i => (Pi.basisFun ℝ (Fin n)) j) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨z, rfl⟩ := mem_integerLattice.1 hx'
      have h3 (j : Fin n) (hj : i ≤ j) : z j = 0 := by
        have h4 := hB.abs_le_of_mem_smul_halfDifference r.2 hx j
        have h5 : (r : ℝ) / 2 * intercept B j < 1 := by
          have := mul_le_mul_of_nonneg_left (hb hj) r.2
          change (r : ℝ) * _ ≤ r * _ at this
          linarith
        have h6 := h4.trans_lt h5
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
      rw [← (Pi.basisFun ℝ (Fin n)).sum_repr fun i => (z i : ℝ)]
      refine sum_mem fun j _ => ?_
      by_cases hj : i ≤ j
      · simp [h3 j hj]
      · exact smul_mem _ _ (subset_span ⟨⟨j, not_le.1 hj⟩, rfl⟩)
    have h3 := Submodule.finrank_mono (span_le.2 h2)
    have hli : LinearIndependent ℝ fun j : Iio i => (Pi.basisFun ℝ (Fin n)) j :=
      (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card hli] at h3
    have h4 : Fintype.card (Iio i) = i := by simp
    rw [Set.finrank] at h1
    exact absurd (h1.trans_le h3) (by omega)

/-! ### The reduction -/

/-- **Reduction to an anti-blocking body** (A. Freyer, E. Lucas, Theorem 3.1). Let `λ_j` be the
successive minima of `(K - K) / 2` with respect to the lattice `Λ`, where `j = 0, …, n - 1`. There
is a `ℤ`-basis of `Λ` such that the shakings of `K` in the directions `0, …, n - 1`, in the
coordinates of this basis, give an anti-blocking body whose `j`-th intercept is at least `2 / λ_j`.
The volume and the numbers of integer points are compared by `volume_shakeSeq`,
`ncard_integerPoints_le_shakeSeq` and `ncard_integerPoints_interior_shakeSeq_le`. -/
theorem exists_isAntiBlocking_reduction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E}
    (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ Λ,
      IsAntiBlocking (shakeSeq ((b.ofZLatticeBasis ℝ Λ).equivFun '' K) n) ∧
      ∀ j : Fin n, 2 / (successiveMin Λ (halfDifference K) j : ℝ) ≤
        intercept (shakeSeq ((b.ofZLatticeBasis ℝ Λ).equivFun '' K) n) j := by
  obtain ⟨b, hb⟩ := exists_basis_adapted (Λ := Λ) hc hK hi hn
  have hc' : IsCompact ((b.ofZLatticeBasis ℝ Λ).equivFun '' K) :=
    hc.image (b.ofZLatticeBasis ℝ Λ).equivFunL.continuous
  have hK' : Convex ℝ ((b.ofZLatticeBasis ℝ Λ).equivFun '' K) :=
    hK.linear_image (b.ofZLatticeBasis ℝ Λ).equivFun.toLinearMap
  have hi' : (interior ((b.ofZLatticeBasis ℝ Λ).equivFun '' K)).Nonempty := by
    rw [← image_equivFun_interior]; exact hi.image _
  refine ⟨b, isAntiBlocking_shakeSeq hc' hK' hi', fun j => ?_⟩
  obtain ⟨p, hp, q, hq, h1, h2⟩ := hb j
  exact le_intercept_shakeSeq hc' hK' hi' hp hq h1 h2

end TopComb.GeometryOfNumbers
