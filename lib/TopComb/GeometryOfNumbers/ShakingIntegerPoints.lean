module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Set.OrdConnectedLinear
public import TopComb.GeometryOfNumbers.CoordinateShaking

/-!
# Shaking and the number of integer points

Shaking a compact convex set along a coordinate does not decrease the number of integer points, and
it does not increase the number of integer points in the interior. Both comparisons are made on
every line in the direction of the coordinate: `[a, b]` has at most as many integers as
`[0, b - a]`, and `(a, b)` has at least as many as `(0, b - a)`.

* `integerPoints`: the integer points of a subset of `ℝ^ι`;
* `ncard_integerPoints_le_shake`, `ncard_integerPoints_interior_shake_le`: the two comparisons;
* `ncard_coordFiber_eq_of_ncard_eq`: if the numbers of integer points of `K` and `shake i K` are
  equal, then they are equal on every line;
* `Ioo_subset_coordFiber_interior`: a line that meets the interior of the shaken set meets the
  interior of `K` in the interior of its intersection with `K`.

## References

* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatsh. Math. 198 (2022), 717–740, Lemma 3.2.
-/

@[expose] public section

open Set Function

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} {i : ι} {K L : Set (ι → ℝ)} {x : ι → ℝ}

/-- The integer points of `K`. -/
def integerPoints (K : Set (ι → ℝ)) : Set (ι → ℤ) := {z | (fun k => (z k : ℝ)) ∈ K}

theorem mem_integerPoints {z : ι → ℤ} : z ∈ integerPoints K ↔ (fun k => (z k : ℝ)) ∈ K := Iff.rfl

theorem integerPoints_mono (h : K ⊆ L) : integerPoints K ⊆ integerPoints L := fun _ hz => h hz

/-- A bounded set has finitely many integer points. -/
theorem finite_integerPoints [Fintype ι] (hK : Bornology.IsBounded K) :
    (integerPoints K).Finite := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (Set.Finite.pi' fun _ : ι => finite_Icc (-⌈R⌉) ⌈R⌉).subset fun z hz k => ?_
  have h1 := abs_le.1 ((norm_le_pi_norm _ k).trans (hR _ hz))
  have h2 := Int.le_ceil R
  have h3 : ((-⌈R⌉ : ℤ) : ℝ) ≤ z k := by push_cast; linarith [h1.1]
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h1.2.trans h2⟩

/-! ### Counting along lines -/

section Fibers

variable [DecidableEq ι]

/-- The integers `t` such that the point with the `i`-th coordinate `t` and the other coordinates of
`z` lies in `A`. -/
def intFiber (i : ι) (A : Set (ι → ℤ)) (z : ι → ℤ) : Set ℤ := {t | update z i t ∈ A}

private theorem ncard_eq_sum {A : Set (ι → ℤ)} (hA : A.Finite) {W : Finset (ι → ℤ)}
    (hW : ∀ z ∈ A, update z i 0 ∈ W) (hW' : ∀ w ∈ W, w i = 0) :
    A.ncard = ∑ w ∈ W, (intFiber i A w).ncard := by
  classical
  rw [ncard_eq_toFinset_card A hA, Finset.card_eq_sum_card_fiberwise (f := fun z => update z i 0)
    (t := W) fun z hz => hW z (hA.mem_toFinset.1 hz)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← ncard_coe_finset]
  symm
  refine ncard_congr (fun t _ => update w i t) (fun t ht => ?_) (fun s t _ _ h => ?_) fun z hz => ?_
  · have h : update w i 0 = w := by rw [← hW' w hw, update_eq_self]
    have h' : update w i t ∈ A := ht
    simpa [h] using h'
  · simpa using congrFun h i
  · simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at hz
    have h : update w i (z i) = z := by rw [← hz.2]; simp
    exact ⟨z i, by simpa [intFiber, h] using hz.1, h⟩

private theorem finite_intFiber {A : Set (ι → ℤ)} (hA : A.Finite) (z : ι → ℤ) :
    (intFiber i A z).Finite :=
  hA.preimage (update_injective z i).injOn

/-- Finite sets of integer points are compared along the lines in one direction; if the numbers of
points are equal, then they are equal on every line. -/
theorem ncard_le_of_intFibers {A B : Set (ι → ℤ)} (hA : A.Finite) (hB : B.Finite) (i : ι)
    (h : ∀ z, (intFiber i A z).ncard ≤ (intFiber i B z).ncard) :
    A.ncard ≤ B.ncard ∧
      (A.ncard = B.ncard → ∀ z, (intFiber i A z).ncard = (intFiber i B z).ncard) := by
  classical
  let W := (hA.union hB).toFinset.image fun z => update z i 0
  have hWA (z) (hz : z ∈ A) : update z i 0 ∈ W :=
    Finset.mem_image_of_mem _ (by simp [hz])
  have hWB (z) (hz : z ∈ B) : update z i 0 ∈ W :=
    Finset.mem_image_of_mem _ (by simp [hz])
  have hW (w) (hw : w ∈ W) : w i = 0 := by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hw
    simp
  rw [ncard_eq_sum hA hWA hW, ncard_eq_sum hB hWB hW]
  refine ⟨Finset.sum_le_sum fun w _ => h w, fun he z => ?_⟩
  have h1 := (Finset.sum_eq_sum_iff_of_le fun w _ => h w).1 he
  have h2 (A : Set (ι → ℤ)) : intFiber i A (update z i 0) = intFiber i A z := by
    ext t; simp [intFiber]
  by_cases hz : update z i 0 ∈ W
  · simpa only [h2] using h1 _ hz
  · have h3 {C : Set (ι → ℤ)} (hC : ∀ z ∈ C, update z i 0 ∈ W) : intFiber i C z = ∅ :=
      eq_empty_of_forall_notMem fun t ht => hz (by simpa using hC _ ht)
    rw [h3 hWA, h3 hWB]

theorem intFiber_integerPoints (z : ι → ℤ) : intFiber i (integerPoints K) z =
    (fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i K fun k => z k := by
  ext t
  simp only [intFiber, integerPoints, coordFiber, mem_ofPred_eq, mem_preimage]
  refine iff_of_eq (congrArg (· ∈ K) ?_)
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-! ### Integers in an interval -/

private theorem ncard_Icc (a b : ℤ) : (Icc a b).ncard = (b + 1 - a).toNat := by
  rw [← Int.card_Icc, ← ncard_coe_finset, Finset.coe_Icc]

private theorem ncard_Ioo (a b : ℤ) : (Ioo a b).ncard = (b - a - 1).toNat := by
  rw [← Int.card_Ioo, ← ncard_coe_finset, Finset.coe_Ioo]

/-- `[a, b]` has at most as many integers as `[0, b - a]`. -/
theorem ncard_preimage_Icc_le (a b : ℝ) :
    ((fun t : ℤ => (t : ℝ)) ⁻¹' Icc a b).ncard ≤
      ((fun t : ℤ => (t : ℝ)) ⁻¹' Icc 0 (b - a)).ncard := by
  have h : ⌊b⌋ - ⌈a⌉ ≤ ⌊b - a⌋ := Int.le_floor.2 (by
    push_cast; linarith [Int.floor_le b, Int.le_ceil a])
  rw [Int.preimage_Icc, Int.preimage_Icc, ncard_Icc, ncard_Icc, Int.ceil_zero]
  omega

/-- If the length of `[a, b]` is a natural number `m` and `[a, b]` has as many integers as `[0, m]`,
then `a` is an integer. -/
theorem exists_int_eq_of_ncard_eq {a b : ℝ} {m : ℕ} (h : b - a = m)
    (hc : ((fun t : ℤ => (t : ℝ)) ⁻¹' Icc a b).ncard =
      ((fun t : ℤ => (t : ℝ)) ⁻¹' Icc 0 (b - a)).ncard) : ∃ k : ℤ, a = k := by
  rw [Int.preimage_Icc, Int.preimage_Icc, ncard_Icc, ncard_Icc, Int.ceil_zero, h,
    Int.floor_natCast] at hc
  have h1 : ⌈a⌉ + m ≤ ⌊b⌋ := by omega
  have h2 : ((⌈a⌉ + m : ℤ) : ℝ) ≤ b := Int.le_floor.1 h1
  push_cast at h2
  exact ⟨⌈a⌉, le_antisymm (Int.le_ceil a) (by linarith)⟩

/-- `(a, b)` has at least as many integers as `(0, b - a)`. -/
theorem ncard_preimage_Ioo_le (a b : ℝ) :
    ((fun t : ℤ => (t : ℝ)) ⁻¹' Ioo 0 (b - a)).ncard ≤
      ((fun t : ℤ => (t : ℝ)) ⁻¹' Ioo a b).ncard := by
  have h : ⌈b - a⌉ ≤ ⌈b⌉ - ⌊a⌋ := Int.ceil_le.2 (by
    push_cast; linarith [Int.floor_le a, Int.le_ceil b])
  rw [Int.preimage_Ioo, Int.preimage_Ioo, ncard_Ioo, ncard_Ioo, Int.floor_zero]
  omega

/-! ### Integer points of the shaken set -/

private theorem ncard_coordFiber_le (hc : IsCompact K) (hK : Convex ℝ K) (x : ι → ℝ) :
    ((fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i K x).ncard ≤
      ((fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i (shake i K) x).ncard := by
  rcases coordFiber_cases hc hK i x with ⟨h1, h2⟩ | ⟨a, b, -, h1, h2⟩ <;> rw [h1, h2]
  exact ncard_preimage_Icc_le a b

variable [Fintype ι]

/-- **Shaking does not decrease the number of integer points** of a compact convex set. -/
theorem ncard_integerPoints_le_shake (hc : IsCompact K) (hK : Convex ℝ K) :
    (integerPoints K).ncard ≤ (integerPoints (shake i K)).ncard := by
  refine (ncard_le_of_intFibers (finite_integerPoints hc.isBounded)
    (finite_integerPoints (isCompact_shake hc).isBounded) i fun z => ?_).1
  rw [intFiber_integerPoints, intFiber_integerPoints]
  exact ncard_coordFiber_le hc hK _

/-- If a compact convex set and the shaken set have the same number of integer points, then this
holds on every line through an integer point in the direction of the shaking. -/
theorem ncard_coordFiber_eq_of_ncard_eq (hc : IsCompact K) (hK : Convex ℝ K)
    (h : (integerPoints K).ncard = (integerPoints (shake i K)).ncard) (z : ι → ℤ) :
    ((fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i K fun k => z k).ncard =
      ((fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i (shake i K) fun k => z k).ncard := by
  rw [← intFiber_integerPoints, ← intFiber_integerPoints]
  refine (ncard_le_of_intFibers (finite_integerPoints hc.isBounded)
    (finite_integerPoints (isCompact_shake hc).isBounded) i fun z => ?_).2 h z
  rw [intFiber_integerPoints, intFiber_integerPoints]
  exact ncard_coordFiber_le hc hK _

omit [Fintype ι] in
/-- Let `x` be an interior point of the shaken set, and let `[a, b]` be the intersection of `K` with
the line through `x`. Then the points of the line strictly between `a` and `b` are interior points
of `K`. -/
theorem Ioo_subset_coordFiber_interior (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    (hx : x ∈ interior (shake i K)) {a b : ℝ} (hab : coordFiber i K x = Icc a b) :
    Ioo a b ⊆ coordFiber i (interior K) x := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨v, hv⟩ : ∃ v, update x i v ∈ interior K := by
    have h1 : Filter.Tendsto (fun ε : ℝ => x - ε • (c - x)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine (Continuous.tendsto' ?_ 0 x (by simp))
      fun_prop
    obtain ⟨ε, ⟨-, u, hu, -⟩, hε⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hx)).and
      self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε
    have h2 := hK.combo_self_interior_mem_interior hu hc (a := 1 / (1 + ε)) (b := ε / (1 + ε))
      (by positivity) (by positivity) (by field_simp)
    refine ⟨1 / (1 + ε) * u + ε / (1 + ε) * c i, ?_⟩
    convert h2 using 1
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp only [ne_eq, hk, not_false_eq_true, update_of_ne, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  have h2 {s t : ℝ} (hs : update x i s ∈ K) (ht : t ∈ openSegment ℝ s v) :
      t ∈ coordFiber i (interior K) x := by
    obtain ⟨α, β, hα, hβ, h, rfl⟩ := ht
    have h3 := hK.combo_self_interior_mem_interior hs hv hα.le hβ h
    rw [mem_coordFiber]
    convert h3 using 1
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, ← add_mul, h]
  intro t ht
  have hle : a ≤ b := (ht.1.trans ht.2).le
  have ha : update x i a ∈ K := by
    rw [← mem_coordFiber, hab]; exact left_mem_Icc.2 hle
  have hb : update x i b ∈ K := by
    rw [← mem_coordFiber, hab]; exact right_mem_Icc.2 hle
  rcases lt_trichotomy t v with h | rfl | h
  · exact h2 ha (by rw [openSegment_eq_Ioo (ht.1.trans h)]; exact ⟨ht.1, h⟩)
  · exact hv
  · exact h2 hb (by rw [openSegment_symm, openSegment_eq_Ioo (h.trans ht.2)]; exact ⟨h, ht.2⟩)

omit [Fintype ι] in
/-- An interior point has an interior coordinate. -/
theorem coordFiber_interior_subset (i : ι) (L : Set (ι → ℝ)) (x : ι → ℝ) :
    coordFiber i (interior L) x ⊆ interior (coordFiber i L x) :=
  interior_maximal (fun _ ht => interior_subset (s := L) ht)
    (isOpen_interior.preimage (f := fun t => update x i t)
      (continuous_const.update i continuous_id))

/-- **Shaking does not increase the number of integer points in the interior** of a compact convex
set with interior points. -/
theorem ncard_integerPoints_interior_shake_le (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    (integerPoints (interior (shake i K))).ncard ≤ (integerPoints (interior K)).ncard := by
  have hf {L : Set (ι → ℝ)} (hL : IsCompact L) : (integerPoints (interior L)).Finite :=
    finite_integerPoints (hL.isBounded.subset interior_subset)
  refine (ncard_le_of_intFibers (hf (isCompact_shake hc)) (hf hc) i fun z => ?_).1
  rcases (intFiber i (integerPoints (interior (shake i K))) z).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  rw [intFiber_integerPoints] at hs
  have hs' : update (fun k => (z k : ℝ)) i s ∈ interior (shake i K) := hs
  rw [intFiber_integerPoints, intFiber_integerPoints]
  have h1 := coordFiber_interior_subset i (shake i K) fun k => (z k : ℝ)
  rcases coordFiber_cases hc hK i fun k => (z k : ℝ) with ⟨-, h2⟩ | ⟨a, b, -, h2, h3⟩
  · rw [h2] at h1
    exact absurd (h1 hs) (by simp)
  · have h4 := Ioo_subset_coordFiber_interior hK hi hs' (a := a) (b := b) (by simpa using h2)
    rw [coordFiber_update] at h4
    rw [h3, interior_Icc] at h1
    have h5 : ((fun t : ℤ => (t : ℝ)) ⁻¹' coordFiber i (interior K) fun k => (z k : ℝ)).Finite := by
      rw [← intFiber_integerPoints]; exact finite_intFiber (hf hc) z
    exact ((ncard_le_ncard (preimage_mono h1)
        (by rw [Int.preimage_Ioo]; exact finite_Ioo _ _)).trans
      (ncard_preimage_Ioo_le a b)).trans (ncard_le_ncard (preimage_mono h4) h5)

end Fibers

end TopComb.GeometryOfNumbers
