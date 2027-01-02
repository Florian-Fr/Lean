module

public import TopComb.GeometryOfNumbers.AntiBlockingBodies
public import TopComb.GeometryOfNumbers.ShakingIntegerPoints

/-!
# Diagonal compression of anti-blocking bodies

Let `i ≠ j` be coordinates of `ℝ^ι`. The diagonal compression `compress i j B` moves every chord of
`B` in the direction `e_j - e_i` along its line until its lower end lies in the hyperplane
`x j = 0`. In the coordinates `x i + x j` and `x j` this is the shaking in the direction `j`.

* `compress`, `mem_compress_iff`: the definition and a description by chords;
* `IsAntiBlocking.compress`: the compression of an anti-blocking body is an anti-blocking body;
* `volume_compress`, `ncard_integerPoints_le_compress`, `ncard_integerPoints_interior_compress_le`:
  the volume is preserved, the number of integer points does not decrease, and the number of integer
  points in the interior does not increase;
* `IsAntiBlocking.isGreatest_intercept_compress`, `IsAntiBlocking.intercept_compress_right`,
  `IsAntiBlocking.intercept_compress_of_ne`: the intercepts of the compression.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 3.1.
* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatsh. Math. 198 (2022), 717–740, Lemma 5.1.
-/

@[expose] public section

open Set Function MeasureTheory

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [DecidableEq ι] {i j : ι} {B K L : Set (ι → ℝ)} {x : ι → ℝ}

/-! ### The shear -/

/-- The shear that adds the `j`-th coordinate to the `i`-th one. -/
def addCoord (h : i ≠ j) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := update x i (x i + x j)
  invFun x := update x i (x i - x j)
  map_add' x y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  map_smul' c x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  left_inv x := by simp [h.symm]
  right_inv x := by simp [h.symm]

theorem addCoord_apply (h : i ≠ j) : addCoord h x = update x i (x i + x j) := rfl

theorem addCoord_symm_apply (h : i ≠ j) : (addCoord h).symm x = update x i (x i - x j) := rfl

theorem mem_addCoord_image (h : i ≠ j) : x ∈ addCoord h '' K ↔ update x i (x i - x j) ∈ K := by
  rw [LinearEquiv.image_eq_preimage_symm]; rfl

theorem isCompact_addCoord_image [Fintype ι] (h : i ≠ j) (hK : IsCompact K) :
    IsCompact (addCoord h '' K) :=
  hK.image (addCoord h).toContinuousLinearEquiv.continuous

/-- The shear preserves the volume. -/
theorem volume_addCoord_image [Fintype ι] (h : i ≠ j) (hK : MeasurableSet K) :
    volume (addCoord h '' K) = volume K := by
  have hm : MeasurableSet (addCoord h '' K) :=
    (addCoord h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hK
  have h1 (x : ι → ℝ) : volume (coordFiber i (addCoord h '' K) x) = volume (coordFiber i K x) := by
    have h2 : coordFiber i (addCoord h '' K) x = (fun t => t + -x j) ⁻¹' coordFiber i K x := by
      ext t
      rw [mem_coordFiber, mem_addCoord_image, mem_preimage, mem_coordFiber]
      simp [h.symm, sub_eq_add_neg]
    rw [h2, measure_preimage_add_right]
  exact (volume_le_of_fibers hm hK i fun x => (h1 x).le).antisymm
    (volume_le_of_fibers hK hm i fun x => (h1 x).ge)

theorem measurePreserving_addCoord [Fintype ι] (h : i ≠ j) :
    MeasurePreserving (addCoord h) (volume : Measure (ι → ℝ)) volume := by
  have hm : Measurable (addCoord h) := (addCoord h).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, ← volume_addCoord_image h (hm hs),
    image_preimage_eq _ (addCoord h).surjective]

/-- The shear preserves the number of integer points. -/
theorem ncard_integerPoints_addCoord_image (h : i ≠ j) (K : Set (ι → ℝ)) :
    (integerPoints (addCoord h '' K)).ncard = (integerPoints K).ncard := by
  have h1 : Injective fun z : ι → ℤ => update z i (z i + z j) := fun z w hzw => by
    ext k
    have h2 := congrFun hzw k
    by_cases hk : k = i
    · subst hk
      have h3 : z j = w j := by simpa [h.symm] using congrFun hzw j
      simpa [h3] using h2
    · simpa [hk] using h2
  have h2 (z : ι → ℤ) (s : ℤ) : (fun k => ((update z i s) k : ℝ)) =
      update (fun k => (z k : ℝ)) i s := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [← ncard_image_of_injective (integerPoints K) h1]
  congr 1
  ext z
  constructor
  · intro hz
    refine ⟨update z i (z i - z j), ?_, by simp [h.symm]⟩
    rw [mem_integerPoints, mem_addCoord_image] at hz
    rw [mem_integerPoints, h2]
    push_cast
    exact hz
  · rintro ⟨w, hw, rfl⟩
    rw [mem_integerPoints, mem_addCoord_image, h2]
    simpa [h.symm] using mem_integerPoints.1 hw

theorem interior_addCoord_image [Fintype ι] (h : i ≠ j) (K : Set (ι → ℝ)) :
    interior (addCoord h '' K) = addCoord h '' interior K :=
  ((addCoord h).toContinuousLinearEquiv.toHomeomorph.image_interior K).symm

/-! ### Compression -/

/-- **The diagonal compression** `C_ij K`: the shaking in the direction `j` in the coordinates
`x i + x j` and `x j`. -/
def compress (h : i ≠ j) (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  (addCoord h).symm '' shake j (addCoord h '' K)

/-- A point `x` belongs to the compression if `x j ≥ 0` is the difference of the `j`-th coordinates
of two points of `K` on the line through `x` in the direction `e_j - e_i`. -/
theorem mem_compress_iff (h : i ≠ j) : x ∈ compress h K ↔ 0 ≤ x j ∧
    ∃ t, update (update x j t) i (x i + x j - t) ∈ K ∧
      update (update x j (t + x j)) i (x i - t) ∈ K := by
  rw [compress, LinearEquiv.image_symm_eq_preimage, mem_preimage, shake, Set.mem_ofPred_eq]
  simp only [mem_addCoord_image, addCoord_apply]
  have h1 (t : ℝ) : update (update (update x i (x i + x j)) j t) i
      ((update (update x i (x i + x j)) j t) i - (update (update x i (x i + x j)) j t) j) =
      update (update x j t) i (x i + x j - t) := by
    rw [update_comm h]; simp [h.symm]
  simp only [h1, ne_eq, h.symm, not_false_eq_true, update_of_ne]
  have h2 (t : ℝ) : x i + x j - (t + x j) = x i - t := by ring
  simp only [h2]

theorem compress_mono (h : i ≠ j) (hKL : K ⊆ L) : compress h K ⊆ compress h L :=
  image_mono (shake_mono (image_mono hKL))

theorem convex_compress (h : i ≠ j) (hK : Convex ℝ K) : Convex ℝ (compress h K) :=
  (convex_shake (hK.linear_image (addCoord h).toLinearMap)).linear_image
    (addCoord h).symm.toLinearMap

section Fintype

variable [Fintype ι]

theorem isCompact_compress (h : i ≠ j) (hK : IsCompact K) : IsCompact (compress h K) :=
  (isCompact_shake (isCompact_addCoord_image h hK)).image
    (addCoord h).symm.toContinuousLinearEquiv.continuous

omit [Fintype ι] in
theorem addCoord_image_compress (h : i ≠ j) :
    addCoord h '' compress h K = shake j (addCoord h '' K) := by
  rw [compress, image_image]; simp

/-- **Compression preserves the volume.** -/
theorem volume_compress (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K) :
    volume (compress h K) = volume K := by
  rw [← volume_addCoord_image h (isCompact_compress h hc).measurableSet, addCoord_image_compress,
    volume_shake (isCompact_addCoord_image h hc)
      (hK.linear_image (addCoord h).toLinearMap), volume_addCoord_image h hc.measurableSet]

/-- **Compression does not decrease the number of integer points.** -/
theorem ncard_integerPoints_le_compress (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K) :
    (integerPoints K).ncard ≤ (integerPoints (compress h K)).ncard := by
  rw [← ncard_integerPoints_addCoord_image h K,
    ← ncard_integerPoints_addCoord_image h (compress h K),
    addCoord_image_compress]
  exact ncard_integerPoints_le_shake (isCompact_addCoord_image h hc)
    (hK.linear_image (addCoord h).toLinearMap)

theorem interior_compress_nonempty (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) : (interior (compress h K)).Nonempty :=
  interior_nonempty_of_volume_ne_zero (convex_compress h hK) (by
    rw [volume_compress h hc hK]; exact volume_ne_zero_of_interior_nonempty hi)

/-- **Compression does not increase the number of integer points in the interior.** -/
theorem ncard_integerPoints_interior_compress_le (h : i ≠ j) (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    (integerPoints (interior (compress h K))).ncard ≤ (integerPoints (interior K)).ncard := by
  rw [← ncard_integerPoints_addCoord_image h (interior K),
    ← ncard_integerPoints_addCoord_image h (interior (compress h K)), ← interior_addCoord_image,
    ← interior_addCoord_image, addCoord_image_compress]
  refine ncard_integerPoints_interior_shake_le
    (isCompact_addCoord_image h hc)
    (hK.linear_image (addCoord h).toLinearMap) ?_
  rw [interior_addCoord_image]; exact hi.image _

/-- **The compression of an anti-blocking body is an anti-blocking body.** -/
theorem IsAntiBlocking.compress (hB : IsAntiBlocking B) (h : i ≠ j) :
    IsAntiBlocking (compress h B) := by
  refine isAntiBlocking_of_isDownClosed (convex_compress h hB.convex)
    (isCompact_compress h hB.isCompact)
    (interior_compress_nonempty h hB.isCompact hB.convex hB.interior_nonempty) fun k x hx => ?_
  rw [mem_compress_iff] at hx
  obtain ⟨hxj, t, hp, hq⟩ := hx
  have hp0 := hB.nonneg _ hp
  have hq0 := hB.nonneg _ hq
  have ht : 0 ≤ t := by simpa [h.symm] using hp0 j
  have hxt : t ≤ x i := by simpa using hq0 i
  have hx0 (l : ι) : 0 ≤ x l := by
    by_cases hl : l = i
    · subst hl; linarith
    · by_cases hl' : l = j
      · subst hl'; exact hxj
      · simpa [hl, hl'] using hp0 l
  refine ⟨hx0 k, fun s hs hsx => ?_⟩
  rw [mem_compress_iff]
  -- a point below a given one
  have key {y : ι → ℝ} (hy : y ∈ B) {z : ι → ℝ} (hz : ∀ l, 0 ≤ z l ∧ z l ≤ y l) : z ∈ B :=
    hB.mem_of_le y hy z (fun l => (hz l).1) fun l => (hz l).2
  by_cases hk : k = j
  · subst hk
    refine ⟨by simpa using hs, t, key hp fun l => ?_, key hq fun l => ?_⟩
    all_goals
      by_cases hl : l = i
      · subst hl; simp only [update_self, ne_eq, h, not_false_eq_true, update_of_ne]
        constructor <;> linarith
      · by_cases hl' : l = k
        · subst hl'
          simp only [ne_eq, h.symm, not_false_eq_true, update_of_ne, update_self]
          constructor <;> linarith
        · simp [hl, hl', hx0 l]
  by_cases hk' : k = i
  · subst hk'
    refine ⟨by simpa [h.symm] using hxj, max 0 (t - (x k - s)), key hp fun l => ?_,
      key hq fun l => ?_⟩
    all_goals
      by_cases hl : l = k
      · subst hl; simp only [update_self, ne_eq, h.symm, not_false_eq_true, update_of_ne]
        constructor <;> rcases max_cases 0 (t - (x l - s)) with h1 | h1 <;> linarith
      · by_cases hl' : l = j
        · subst hl'
          simp only [ne_eq, hl, not_false_eq_true, update_of_ne, update_self]
          constructor <;> rcases max_cases 0 (t - (x k - s)) with h1 | h1 <;> linarith
        · simp [hl, hl', hx0 l]
  · refine ⟨by simpa [Ne.symm hk] using hxj, t, key hp fun l => ?_, key hq fun l => ?_⟩
    all_goals
      by_cases hl : l = i
      · subst hl
        simp only [update_self, ne_eq, Ne.symm hk, Ne.symm hk', not_false_eq_true, update_of_ne]
        constructor <;> linarith
      · by_cases hl' : l = j
        · subst hl'
          simp only [ne_eq, hl, Ne.symm hk, not_false_eq_true, update_of_ne, update_self]
          constructor <;> linarith
        · by_cases hl'' : l = k
          · subst hl''; simp [hl, hl', hs, hsx]
          · simp [hl, hl', hl'', hx0 l]

/-! ### Intercepts -/

/-- The `i`-th intercept of the compression is the largest value of `x i + x j` on `B`. -/
theorem IsAntiBlocking.isGreatest_intercept_compress (hB : IsAntiBlocking B) (h : i ≠ j) :
    IsGreatest ((fun x : ι → ℝ => x i + x j) '' B)
        (intercept (GeometryOfNumbers.compress h B) i) := by
  have hC := hB.compress h
  have h1 := hC.isGreatest_intercept i
  constructor
  · obtain ⟨-, t, hp, -⟩ := (mem_compress_iff h).1 h1.1.2
    refine ⟨_, hp, ?_⟩
    simp [h.symm]
  · rintro _ ⟨x, hx, rfl⟩
    have hi : 0 ≤ x i := hB.nonneg x hx i
    have hj : 0 ≤ x j := hB.nonneg x hx j
    refine h1.2 ⟨add_nonneg hi hj, (mem_compress_iff h).2 ⟨by simp [h.symm], x j, ?_⟩⟩
    have h2 : update (update (Pi.single i (x i + x j) : ι → ℝ) j (x j)) i (x i) ∈ B := by
      refine hB.mem_of_le x hx _ (fun l => ?_) fun l => ?_
      all_goals
        by_cases hl : l = i
        · subst hl; simp [hi]
        · by_cases hl' : l = j
          · subst hl'; simp [hl, hj]
          · have h3 : 0 ≤ x l := hB.nonneg x hx l
            simp [hl, hl', h3]
    simpa [h.symm] using h2

/-- The `i`-th intercept of the compression is at least the `i`-th and the `j`-th one of `B`. -/
theorem IsAntiBlocking.max_le_intercept_compress (hB : IsAntiBlocking B) (h : i ≠ j) :
    max (intercept B i) (intercept B j) ≤ intercept (GeometryOfNumbers.compress h B) i := by
  have h1 := (hB.isGreatest_intercept_compress h).2
  refine max_le (h1 ⟨_, (hB.isGreatest_intercept i).1.2, by simp [h.symm]⟩)
    (h1 ⟨_, (hB.isGreatest_intercept j).1.2, by simp [h]⟩)

omit [Fintype ι] in
private theorem single_mem_compress_iff (hB : IsAntiBlocking B) (h : i ≠ j) {k : ι} (hk : k ≠ i)
    {r : ℝ} (hr : 0 ≤ r) : Pi.single k r ∈ compress h B ↔
      Pi.single k r ∈ B ∧ (k = j → Pi.single i r ∈ B) := by
  have h1 : update (Pi.single k r : ι → ℝ) i 0 = Pi.single k r := by
    have : (Pi.single k r : ι → ℝ) i = 0 := by simp [hk.symm]
    rw [← this, update_eq_self]
  rw [mem_compress_iff]
  by_cases hkj : k = j
  · subst hkj
    have h2 : update (Pi.single k r : ι → ℝ) k 0 = 0 := by
      simp [Pi.single]
    have h5 : update (update (Pi.single k r : ι → ℝ) k r) i 0 = Pi.single k r := by
      have : update (Pi.single k r : ι → ℝ) k r = Pi.single k r := by simp [Pi.single]
      rw [this, h1]
    have h6 : update (0 : ι → ℝ) i r = Pi.single i r := rfl
    constructor
    · rintro ⟨-, t, hp, hq⟩
      have h3 : 0 ≤ t := by simpa [h.symm] using hB.nonneg _ hp k
      have h4 : t ≤ 0 := by simpa [h] using hB.nonneg _ hq i
      obtain rfl := le_antisymm h4 h3
      refine ⟨by simpa [h, h5] using hq, fun _ => ?_⟩
      rw [h2] at hp
      simpa [h, h6] using hp
    · rintro ⟨h3, h4⟩
      refine ⟨by simpa, 0, ?_, by simpa [h, h5] using h3⟩
      rw [h2]
      simpa [h, h6] using h4 rfl
  · have h2 : update (Pi.single k r : ι → ℝ) j 0 = Pi.single k r := by
      have : (Pi.single k r : ι → ℝ) j = 0 := by simp [Ne.symm hkj]
      rw [← this, update_eq_self]
    constructor
    · rintro ⟨-, t, hp, hq⟩
      have h3 : 0 ≤ t := by simpa [h.symm] using hB.nonneg _ hp j
      have h4 : t ≤ 0 := by simpa [hk.symm] using hB.nonneg _ hq i
      obtain rfl := le_antisymm h4 h3
      exact ⟨by simpa [hk.symm, Ne.symm hkj, h1, h2] using hp, fun h => absurd h hkj⟩
    · rintro ⟨h3, -⟩
      exact ⟨by simp [Ne.symm hkj], 0, by simpa [hk.symm, Ne.symm hkj, h1, h2] using h3,
        by simpa [hk.symm, Ne.symm hkj, h1, h2] using h3⟩

/-- The `j`-th intercept of the compression is the smaller one of the `i`-th and the `j`-th
intercept of `B`. -/
theorem IsAntiBlocking.intercept_compress_right (hB : IsAntiBlocking B) (h : i ≠ j) :
    intercept (GeometryOfNumbers.compress h B) j = min (intercept B i) (intercept B j) := by
  have hC := hB.compress h
  refine eq_of_forall_le_iff fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · exact iff_of_true (hr.le.trans (hC.intercept_nonneg j))
      (hr.le.trans (le_min (hB.intercept_nonneg i) (hB.intercept_nonneg j)))
  · rw [← hC.single_mem_iff hr, single_mem_compress_iff hB h h.symm hr, le_min_iff,
      hB.single_mem_iff hr, hB.single_mem_iff hr]
    simp [and_comm]

/-- The compression does not change the other intercepts. -/
theorem IsAntiBlocking.intercept_compress_of_ne (hB : IsAntiBlocking B) (h : i ≠ j) {k : ι}
    (hki : k ≠ i) (hkj : k ≠ j) : intercept (GeometryOfNumbers.compress h B) k = intercept B k := by
  have hC := hB.compress h
  refine eq_of_forall_le_iff fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · exact iff_of_true (hr.le.trans (hC.intercept_nonneg k)) (hr.le.trans (hB.intercept_nonneg k))
  · rw [← hC.single_mem_iff hr, single_mem_compress_iff hB h hki hr, hB.single_mem_iff hr]
    simp [hkj]

end Fintype

end TopComb.GeometryOfNumbers
