module

public import TopComb.Subdivisions.SecondaryPolytope
public import TopComb.Polytopes.TightFaces

/-!
# Points on a line

Let `a 0 < a 1 < ⋯ < a (m + 1)` be real numbers. A subdivision `S` of this configuration is
determined by the part that the `m` interior points play: a point `a i` is a breakpoint of `S` if
`{i}` is a cell, it is unused if `i` belongs to no cell, or it is neither of the two. `lineSigns S`
records the breakpoints and the unused points.

* `le_iff_lineSigns`: the refinement order in terms of these data.
* `lineSigns_regularSubdivision`: every choice of disjoint sets of breakpoints and unused
  points is realized by a regular subdivision; hence all subdivisions of points on a line are
  regular (`isRegular_of_strictMono`).
* `tightSystem_cube`: the faces of the cube `[0, 1]ᵐ`, in terms of the inequalities `0 ≤ x i` and
  `x i ≤ 1`.
* `secondaryLineOrderIso`: **the secondary polytope of `m + 2` points on a line has the face poset
  of the cube of dimension `m`.** Since the secondary polytope is the fiber polytope of a simplex,
  this says that the monotone path polytope of a simplex is combinatorially a cube.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
-/

@[expose] public section

open MeasureTheory Finset Module TopComb.Polytopes
open Set (range)

namespace TopComb.Subdivisions

variable {m : ℕ} {a : Fin (m + 2) → ℝ} {S T : Subdivision a} {C F : Finset (Fin (m + 2))}

/-- The label of an interior point. -/
def interiorLabel (i : Fin m) : Fin (m + 2) := i.succ.castSucc

theorem interiorLabel_injective : Function.Injective (interiorLabel (m := m)) := fun i j h => by
  simpa [interiorLabel] using h

theorem interiorLabel_ne_zero (i : Fin m) : interiorLabel i ≠ 0 := by
  simp [interiorLabel, Fin.ext_iff]

theorem interiorLabel_ne_last (i : Fin m) : interiorLabel i ≠ Fin.last (m + 1) := by
  have := i.2
  simp only [interiorLabel, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  omega

theorem eq_interiorLabel {j : Fin (m + 2)} (h0 : j ≠ 0) (h1 : j ≠ Fin.last (m + 1)) :
    ∃ i, interiorLabel i = j := by
  have hj := j.2
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last] at h0 h1
  exact ⟨⟨j - 1, by omega⟩, by
    simp only [interiorLabel, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega⟩

/-- A point at which a linear function has its strict minimum is a vertex of every subdivision. -/
private theorem singleton_mem_of_min (T : Subdivision a) {j : Fin (m + 2)} {σ : ℝ}
    (hj : ∀ k, k ≠ j → 0 < σ * (a k - a j)) : {j} ∈ T.cells := by
  obtain ⟨C, hC, hjC⟩ := T.exists_mem (subset_convexHull ℝ _ (Set.mem_range_self j))
  obtain ⟨F, w, hF, hw, hwF⟩ := exists_carrier hjC
  have h1 : ∑ k, w k * (σ * (a k - a j)) = 0 := by
    have h2 : ∑ k, w k * a k = a j := by simpa using hw.sum_smul
    calc ∑ k, w k * (σ * (a k - a j)) = σ * (∑ k, w k * a k - (∑ k, w k) * a j) := by
          rw [sum_mul, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, hw.sum_eq]; ring
  have h2 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw.nonneg k) (by
    by_cases h : k = j
    · simp [h]
    · exact (hj k h).le)).1 h1
  have hFj : F ⊆ {j} := fun k hk => by
    rw [mem_singleton]
    by_contra h
    exact (mul_ne_zero ((hwF k).2 hk) (hj k h).ne') (h2 k (mem_univ k))
  have hne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hw.exists_ne_zero
    exact ⟨i, (hwF i).1 hi⟩
  rw [← (Finset.subset_singleton_iff.1 hFj).resolve_left hne.ne_empty]
  exact T.mem_of_isCellFace hC hF hne

theorem singleton_zero_mem (ha : StrictMono a) (T : Subdivision a) : {0} ∈ T.cells :=
  singleton_mem_of_min T (σ := 1) fun k hk => by
    have := ha (Fin.pos_iff_ne_zero.2 hk)
    linarith

theorem singleton_last_mem (ha : StrictMono a) (T : Subdivision a) : {Fin.last (m + 1)} ∈ T.cells :=
  singleton_mem_of_min T (σ := -1) fun k hk => by
    have := ha (Fin.lt_last_iff_ne_last.2 hk)
    linarith

open scoped Classical in
/-- The breakpoints (marked by `true`) and the unused points (marked by `false`) of a subdivision of
points on a line. -/
noncomputable def lineSigns (S : Subdivision a) : Finset (Fin m × Bool) :=
  {p | if p.2 then {interiorLabel p.1} ∈ S.cells else ∀ C ∈ S.cells, interiorLabel p.1 ∉ C}

@[simp] theorem mem_lineSigns_true {i : Fin m} :
    (i, true) ∈ lineSigns S ↔ {interiorLabel i} ∈ S.cells := by simp [lineSigns]

@[simp] theorem mem_lineSigns_false {i : Fin m} :
    (i, false) ∈ lineSigns S ↔ ∀ C ∈ S.cells, interiorLabel i ∉ C := by simp [lineSigns]

/-- The sets of signs in which no point has both signs. -/
def signVectors (m : ℕ) : Set (Finset (Fin m × Bool)) := {N | ∀ i, (i, true) ∈ N → (i, false) ∉ N}

theorem lineSigns_mem (S : Subdivision a) : lineSigns S ∈ signVectors m := fun _ h h' =>
  mem_lineSigns_false.1 h' _ (mem_lineSigns_true.1 h) (mem_singleton_self _)

/-- The step of the comparison in which a point of a cell `C` of `S` lies beyond a cell `F` of `T`
that meets the relative interior of `C`. -/
private theorem not_beyond (ha : Function.Injective a) (hv : ∀ j, {j} ∈ T.cells → {j} ∈ S.cells)
    (hC : C ∈ S.cells) (hF : F ∈ T.cells) {x : ℝ} {w w' : Fin (m + 2) → ℝ} (hw : IsRep a w x)
    (hwC : ∀ i, w i ≠ 0 ↔ i ∈ C) (hw' : IsRep a w' x) (hwF : ∀ i, w' i ≠ 0 ↔ i ∈ F) {σ : ℝ}
    (hσ : σ ≠ 0) {c : Fin (m + 2)} (hc : c ∈ C) : ∃ k ∈ F, σ * a c ≤ σ * a k := by
  by_contra H
  push Not at H
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image (fun k => σ * a k) (T.nonempty hF)
  have hjT : {j} ∈ T.cells := by
    refine T.mem_of_isCellFace hF ⟨σ • (AffineMap.const ℝ ℝ (a j) - AffineMap.id ℝ ℝ), fun k hk => ?_,
      fun k => ?_⟩ (singleton_nonempty j)
    · have := hmax k hk
      change 0 ≤ σ * (a j - a k)
      linarith
    · change _ ↔ k ∈ F ∧ σ * (a j - a k) = 0
      rw [mem_singleton, mul_eq_zero, or_iff_right hσ, sub_eq_zero, ha.eq_iff]
      exact ⟨fun h => ⟨h ▸ hj, h.symm⟩, fun h => h.2.symm⟩
  have hx : σ * x ≤ σ * a j := by
    have h1 : x = ∑ k, w' k * a k := by simpa using hw'.sum_smul.symm
    calc σ * x = ∑ k, w' k * (σ * a k) := by
          rw [h1, mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k, w' k * (σ * a j) := by
          refine sum_le_sum fun k _ => ?_
          by_cases hk : w' k = 0
          · simp [hk]
          · exact mul_le_mul_of_nonneg_left (hmax k ((hwF k).1 hk)) (hw'.nonneg k)
      _ = σ * a j := by rw [← sum_mul, hw'.sum_eq, one_mul]
  have hjc := H j hj
  set s := (σ * a c - σ * a j) / (σ * a c - σ * x) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hsx : s * x + (1 - s) * a c = a j := by
    have h1 : s * (σ * a c - σ * x) = σ * a c - σ * a j := div_mul_cancel₀ _ (by linarith)
    have h2 : σ * (s * x + (1 - s) * a c) = σ * a j := by linarith
    exact mul_left_cancel₀ hσ h2
  have hrep : IsRep a (fun k => s * w k + (1 - s) * (Pi.single c 1 : Fin (m + 2) → ℝ) k) (a j) := by
    refine ⟨fun k => add_nonneg (mul_nonneg hs0.le (hw.nonneg k))
      (mul_nonneg (by linarith) ((isRep_single a c).nonneg k)), ?_, ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.sum_eq, (isRep_single a c).sum_eq]; ring
    · simp_rw [add_smul, mul_smul, sum_add_distrib, ← smul_sum]
      rw [hw.sum_smul, (isRep_single a c).sum_smul]
      exact hsx
  have hsupp : ∀ k, s * w k + (1 - s) * (Pi.single c 1 : Fin (m + 2) → ℝ) k ≠ 0 ↔ k ∈ C := by
    intro k
    constructor
    · intro h
      by_contra hk
      have h1 : w k = 0 := not_not.1 (mt (hwC k).1 hk)
      have h2 : k ≠ c := by rintro rfl; exact hk hc
      exact h (by simp [h1, h2])
    · intro hk
      have h1 : 0 < w k := lt_of_le_of_ne (hw.nonneg k) ((hwC k).2 hk).symm
      exact (add_pos_of_pos_of_nonneg (mul_pos hs0 h1)
        (mul_nonneg (by linarith) ((isRep_single a c).nonneg k))).ne'
  have hsj : ∀ k, (Pi.single j 1 : Fin (m + 2) → ℝ) k ≠ 0 ↔ k ∈ ({j} : Finset _) := fun k => by
    by_cases h : k = j
    · simp [h]
    · simp [h]
  have hCj := Subdivision.eq_of_pos hC (hv j hjT) hrep hsupp (isRep_single a j) hsj
  rw [hCj, mem_singleton] at hc
  rw [hc] at hjc
  exact lt_irrefl _ hjc

/-- **The refinement order of the subdivisions of points on a line** in terms of breakpoints and
unused points. -/
theorem le_iff_lineSigns (ha : StrictMono a) : S ≤ T ↔ lineSigns T ⊆ lineSigns S := by
  constructor
  · rintro h ⟨i, b⟩ hp
    cases b
    · rw [mem_lineSigns_false] at hp ⊢
      intro C hC hi
      obtain ⟨D, hD, hCD⟩ := h C hC
      exact hp D hD (hCD hi)
    · rw [mem_lineSigns_true] at hp ⊢
      exact Subdivision.singleton_mem_of_le h hp
  · intro h C hC
    have hv (j : Fin (m + 2)) (hj : {j} ∈ T.cells) : {j} ∈ S.cells := by
      by_cases h0 : j = 0
      · exact h0 ▸ singleton_zero_mem ha S
      by_cases h1 : j = Fin.last (m + 1)
      · exact h1 ▸ singleton_last_mem ha S
      obtain ⟨i, rfl⟩ := eq_interiorLabel h0 h1
      exact mem_lineSigns_true.1 (h (mem_lineSigns_true.2 hj))
    have hm (j : Fin (m + 2)) (hj : j ∈ C) : ∃ D ∈ T.cells, j ∈ D := by
      by_cases h0 : j = 0
      · exact ⟨_, singleton_zero_mem ha T, by simp [h0]⟩
      by_cases h1 : j = Fin.last (m + 1)
      · exact ⟨_, singleton_last_mem ha T, by simp [h1]⟩
      obtain ⟨i, rfl⟩ := eq_interiorLabel h0 h1
      by_contra H
      push Not at H
      exact mem_lineSigns_false.1 (h (mem_lineSigns_false.2 H)) C hC hj
    obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
    obtain ⟨D, hD, hxD⟩ := T.exists_mem (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    obtain ⟨F, w', hF, hw', hwF⟩ := exists_carrier hxD
    have hne : F.Nonempty := by
      obtain ⟨i, hi⟩ := hw'.exists_ne_zero
      exact ⟨i, (hwF i).1 hi⟩
    have hFT := T.mem_of_isCellFace hD hF hne
    refine ⟨F, hFT, fun c hc => ?_⟩
    obtain ⟨k, hk, h1⟩ := not_beyond ha.injective hv hC hFT hw hwC hw' hwF one_ne_zero hc
    obtain ⟨l, hl, h2⟩ := not_beyond ha.injective hv hC hFT hw hwC hw' hwF
      (neg_ne_zero.2 one_ne_zero) hc
    obtain ⟨D', hD', hcD'⟩ := hm c hc
    refine Subdivision.mem_of_mem_convexHull hD' hFT hcD' ?_
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_image_of_mem a hl))
      (subset_convexHull ℝ _ (Set.mem_image_of_mem a hk)) ?_
    rw [segment_eq_Icc (by linarith)]
    constructor <;> linarith

/-! ### Realization of all signs -/

/-- The labels of the breakpoints, with the two outer points. -/
noncomputable def breakLabels (N : Finset (Fin m × Bool)) : Finset (Fin (m + 2)) :=
  open scoped Classical in {j | j = 0 ∨ j = Fin.last (m + 1) ∨ ∃ i, (i, true) ∈ N ∧ interiorLabel i = j}

/-- The heights that realize the signs `N`. -/
noncomputable def lineHeight (a : Fin (m + 2) → ℝ) (N : Finset (Fin m × Bool)) (j : Fin (m + 2)) : ℝ :=
  open scoped Classical in
  ∑ b ∈ breakLabels N, |a j - a b| + if ∃ i, (i, false) ∈ N ∧ interiorLabel i = j then 1 else 0

theorem interiorLabel_mem_breakLabels {N : Finset (Fin m × Bool)} {i : Fin m} :
    interiorLabel i ∈ breakLabels N ↔ (i, true) ∈ N := by
  simp only [breakLabels, mem_filter, mem_univ, true_and, interiorLabel_ne_zero, interiorLabel_ne_last,
    false_or]
  exact ⟨fun ⟨k, hk, h⟩ => interiorLabel_injective h ▸ hk, fun h => ⟨i, h, rfl⟩⟩

variable {N : Finset (Fin m × Bool)}

private theorem unused_iff {i : Fin m} :
    (∃ k, (k, false) ∈ N ∧ interiorLabel k = interiorLabel i) ↔ (i, false) ∈ N :=
  ⟨fun ⟨_, hk, h⟩ => interiorLabel_injective h ▸ hk, fun h => ⟨i, h, rfl⟩⟩

private theorem lineHeight_break (hN : N ∈ signVectors m) {j : Fin (m + 2)} (hj : j ∈ breakLabels N) :
    lineHeight a N j = ∑ b ∈ breakLabels N, |a j - a b| := by
  classical
  rw [lineHeight, ite_eq_right, add_zero]
  rintro ⟨i, hi, rfl⟩
  exact hN i (interiorLabel_mem_breakLabels.1 hj) hi

private theorem le_lineHeight (j : Fin (m + 2)) :
    ∑ b ∈ breakLabels N, |a j - a b| ≤ lineHeight a N j := by
  classical
  rw [lineHeight]
  split_ifs <;> linarith

/-- An affine function that supports the sum of distances at `a j`, strictly if `j` is a breakpoint.
-/
private theorem exists_support (a : Fin (m + 2) → ℝ) (B : Finset (Fin (m + 2))) (j : Fin (m + 2)) :
    ∃ ℓ : ℝ →ᵃ[ℝ] ℝ, ℓ (a j) = ∑ b ∈ B, |a j - a b| ∧ (∀ t, ℓ t ≤ ∑ b ∈ B, |t - a b|) ∧
      (j ∈ B → ∀ t, ℓ t + |t - a j| ≤ ∑ b ∈ B, |t - a b|) := by
  let ε : Fin (m + 2) → ℝ := fun b => if a b ≤ a j then 1 else -1
  have h1 (b : Fin (m + 2)) (t : ℝ) : ε b * (t - a b) ≤ |t - a b| := by
    simp only [ε]
    split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h2 (b : Fin (m + 2)) : ε b * (a j - a b) = |a j - a b| := by
    simp only [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [neg_one_mul, abs_of_nonpos (by linarith)]
  let ℓ : ℝ →ᵃ[ℝ] ℝ := (∑ b ∈ B.erase j, ε b) • AffineMap.id ℝ ℝ -
    AffineMap.const ℝ ℝ (∑ b ∈ B.erase j, ε b * a b)
  have hℓ (t : ℝ) : ℓ t = ∑ b ∈ B.erase j, ε b * (t - a b) := by
    change (∑ b ∈ B.erase j, ε b) * t - ∑ b ∈ B.erase j, ε b * a b = _
    simp_rw [mul_sub, sum_sub_distrib, sum_mul]
  have h3 (t : ℝ) : ℓ t ≤ ∑ b ∈ B.erase j, |t - a b| := by
    rw [hℓ]
    exact sum_le_sum fun b _ => h1 b t
  refine ⟨ℓ, ?_, fun t => (h3 t).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun _ _ _ => abs_nonneg _), fun hj t => ?_⟩
  · rw [hℓ]
    simp_rw [h2]
    exact sum_erase _ (by simp)
  · rw [← add_sum_erase _ _ hj]
    linarith [h3 t]

/-- An affine function below the heights that touches the heights at a point that is not a
breakpoint touches them at two neighboring breakpoints, and the point is not an unused point. -/
private theorem touch (ha : StrictMono a) (hN : N ∈ signVectors m) {j : Fin (m + 2)}
    (hj : j ∉ breakLabels N) {ℓ : ℝ →ᵃ[ℝ] ℝ} (hℓ : ∀ k, ℓ (a k) ≤ lineHeight a N k)
    (hjℓ : ℓ (a j) = lineHeight a N j) :
    lineHeight a N j = ∑ b ∈ breakLabels N, |a j - a b| ∧ ∃ k, k ≠ j ∧ ℓ (a k) = lineHeight a N k := by
  classical
  have h0 : 0 ∈ breakLabels N := by simp [breakLabels]
  have h1 : Fin.last (m + 1) ∈ breakLabels N := by simp [breakLabels]
  have hj0 : 0 < j := Fin.pos_iff_ne_zero.2 fun h => hj (h ▸ h0)
  have hj1 : j < Fin.last (m + 1) := Fin.lt_last_iff_ne_last.2 fun h => hj (h ▸ h1)
  obtain ⟨p, hp, hpmax⟩ := ({b ∈ breakLabels N | b < j}).exists_max_image id ⟨0, by simp [h0, hj0]⟩
  obtain ⟨q, hq, hqmin⟩ := ({b ∈ breakLabels N | j < b}).exists_min_image id
    ⟨Fin.last (m + 1), by simp [h1, hj1]⟩
  simp only [mem_filter, id_eq] at hp hq hpmax hqmin
  have hpj := ha hp.2
  have hjq := ha hq.2
  set s := (a q - a j) / (a q - a p) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hjs : a j = s * a p + (1 - s) * a q := by
    have : s * (a q - a p) = a q - a j := div_mul_cancel₀ _ (by linarith)
    linarith
  have hg : ∑ b ∈ breakLabels N, |a j - a b| = s * ∑ b ∈ breakLabels N, |a p - a b| +
      (1 - s) * ∑ b ∈ breakLabels N, |a q - a b| := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rcases lt_trichotomy b j with h | h | h
    · have := ha.monotone (hpmax b ⟨hb, h⟩)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), hjs]
      ring
    · exact (hj (h ▸ hb)).elim
    · have := ha.monotone (hqmin b ⟨hb, h⟩)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), hjs]
      ring
  have hℓj : ℓ (a j) = s * ℓ (a p) + (1 - s) * ℓ (a q) := by
    have := Convex.combo_affine_apply (f := ℓ) (x := a p) (y := a q) (by ring : s + (1 - s) = 1)
    simpa [← hjs] using this
  have h2 := hℓ p
  have h3 := hℓ q
  rw [lineHeight_break hN hp.1] at h2
  rw [lineHeight_break hN hq.1] at h3
  have h4 := le_lineHeight (a := a) (N := N) j
  have h5 := mul_le_mul_of_nonneg_left h2 hs0.le
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - s)
  refine ⟨by linarith, p, (ne_of_lt hp.2), ?_⟩
  rw [lineHeight_break hN hp.1]
  refine le_antisymm h2 ?_
  by_contra H
  push Not at H
  have := mul_lt_mul_of_pos_left H hs0
  linarith

/-- **Every choice of breakpoints and unused points is realized by a regular subdivision.** -/
theorem lineSigns_regularSubdivision (ha : StrictMono a) (hN : N ∈ signVectors m) :
    lineSigns (regularSubdivision a (lineHeight a N)) = N := by
  classical
  ext ⟨i, b⟩
  set j := interiorLabel i with hj
  obtain ⟨ℓ, hℓj, hℓ, hℓB⟩ := exists_support a (breakLabels N) j
  cases b
  · rw [mem_lineSigns_false]
    constructor
    · intro H
      by_contra hi
      have hval : lineHeight a N j = ∑ b ∈ breakLabels N, |a j - a b| := by
        rw [lineHeight, ite_eq_right, add_zero]
        rwa [hj, unused_iff]
      refine H {k | ℓ (a k) = lineHeight a N k} (mem_regularSubdivision_iff.2
        ⟨⟨j, by simp [hℓj, hval]⟩, ℓ, fun k => (hℓ _).trans (le_lineHeight k), by simp⟩) ?_
      simp [← hj, hℓj, hval]
    · intro hi C hC hjC
      obtain ⟨-, ℓ, hℓ, hC⟩ := mem_regularSubdivision_iff.1 hC
      have hjB : j ∉ breakLabels N := fun h => hN i (interiorLabel_mem_breakLabels.1 h) hi
      have h1 := (touch ha hN hjB hℓ ((hC j).1 hjC)).1
      rw [lineHeight, ite_eq_left (unused_iff.2 hi)] at h1
      linarith
  · rw [mem_lineSigns_true, ← interiorLabel_mem_breakLabels, ← hj]
    constructor
    · intro H
      by_contra hjB
      obtain ⟨-, ℓ, hℓ, hC⟩ := mem_regularSubdivision_iff.1 H
      obtain ⟨-, k, hk, hk'⟩ := touch ha hN hjB hℓ ((hC j).1 (mem_singleton_self j))
      exact hk (mem_singleton.1 ((hC k).2 hk'))
    · intro hjB
      refine mem_regularSubdivision_iff.2 ⟨singleton_nonempty j, ℓ,
        fun k => (hℓ _).trans (le_lineHeight k), fun k => ?_⟩
      rw [mem_singleton]
      constructor
      · rintro rfl
        rw [hℓj, lineHeight_break hN hjB]
      · intro hk
        by_contra hkj
        have h1 : 0 < |a k - a j| := abs_pos.2 (sub_ne_zero.2 (ha.injective.ne hkj))
        have h2 := hℓB hjB (a k)
        have h3 := le_lineHeight (a := a) (N := N) k
        linarith

/-- **All subdivisions of points on a line are regular.** -/
theorem isRegular_of_strictMono (ha : StrictMono a) (S : Subdivision a) : S.IsRegular :=
  ⟨lineHeight a (lineSigns S), le_antisymm
    ((le_iff_lineSigns ha).2 (lineSigns_regularSubdivision ha (lineSigns_mem S)).ge)
    ((le_iff_lineSigns ha).2 (lineSigns_regularSubdivision ha (lineSigns_mem S)).le)⟩

/-- The subdivisions of `m + 2` points on a line are the sign vectors of length `m`, with the
opposite order. -/
noncomputable def lineSignsOrderIso (ha : StrictMono a) :
    {S : Subdivision a // S.IsRegular} ≃o (↥(signVectors m))ᵒᵈ where
  toEquiv := Equiv.ofBijective (fun S => OrderDual.toDual ⟨lineSigns S.1, lineSigns_mem S.1⟩)
    ⟨fun S T h => by
      have h : lineSigns S.1 = lineSigns T.1 := congrArg (fun N => (OrderDual.ofDual N).1) h
      exact Subtype.ext (le_antisymm ((le_iff_lineSigns ha).2 h.ge) ((le_iff_lineSigns ha).2 h.le)),
    fun N => ⟨⟨regularSubdivision a (lineHeight a (OrderDual.ofDual N).1), _, rfl⟩,
      congrArg OrderDual.toDual
        (Subtype.ext (lineSigns_regularSubdivision ha (OrderDual.ofDual N).2))⟩⟩
  map_rel_iff' {_ _} := (le_iff_lineSigns ha).symm

/-! ### The cube -/

/-- The cube `[0, 1]ᵐ` is a polytope. The model `[-1, 1]ᵐ` is `TopComb.Polytope.cube m`; the two are
compared in `TopComb.Polytope.CubeComparison`. -/
theorem isPolytope_cube (m : ℕ) : Convex.IsPolytope (Set.Icc (0 : Fin m → ℝ) 1) := by
  classical
  have h : (Set.univ.pi fun _ : Fin m => ({0, 1} : Set ℝ)).Finite :=
      Set.Finite.pi fun _ => Set.toFinite _
  refine ⟨h.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, convexHull_pi, ← Set.pi_univ_Icc]
  refine Set.pi_congr rfl fun i _ => ?_
  rw [convexHull_pair, segment_eq_Icc zero_le_one]
  rfl

/-- The functionals `x i` and `- x i` of the inequalities `0 ≤ x i` and `-1 ≤ - x i` of the cube. -/
def cubeFunctional (p : Fin m × Bool) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  if p.2 then LinearMap.proj p.1 else -LinearMap.proj p.1

/-- **The faces of the cube** `[0, 1]ᵐ` correspond to the sign vectors. -/
theorem tightSystem_cube (m : ℕ) :
    TightSystem (Set.Icc (0 : Fin m → ℝ) 1) (cubeFunctional (m := m))
      (fun p => if p.2 then 0 else -1) (signVectors m) := by
  classical
  have key (N : Finset (Fin m × Bool)) (hN : N ∈ signVectors m) :
      (fun i => if (i, true) ∈ N then (0 : ℝ) else if (i, false) ∈ N then 1 else 1 / 2) ∈
        tightFace (Set.Icc (0 : Fin m → ℝ) 1) (cubeFunctional (m := m))
          (fun p => if p.2 then 0 else -1) N := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply]; split_ifs <;> norm_num
    · simp only [Pi.one_apply]; split_ifs <;> norm_num
    · rintro ⟨i, b⟩ hp
      cases b
      · have : (i, true) ∉ N := fun h => hN i h hp
        simp [cubeFunctional, this, hp]
      · simp [cubeFunctional, hp]
  refine ⟨isPolytope_cube m, ?_, fun N hN => ⟨_, key N hN⟩, ?_, fun l => ?_⟩
  · rintro ⟨i, b⟩ x hx
    cases b
    · simpa [cubeFunctional] using hx.2 i
    · simpa [cubeFunctional] using hx.1 i
  · rintro N hN ⟨i, b⟩ hp
    refine ⟨_, key N hN, ?_⟩
    cases b
    · by_cases h : (i, true) ∈ N <;> simp [cubeFunctional, h, hp]
    · by_cases h : (i, false) ∈ N <;> simp [cubeFunctional, h, hp]
  · let c : Fin m → ℝ := fun i => l (Pi.single i 1)
    let ν : Fin m × Bool → ℝ := fun p => if p.2 then -c p.1 else c p.1
    refine ⟨univ.filter fun p => 0 < ν p, fun i hi hi' => ?_, ν, 0, fun p hp => by simpa using hp,
        fun x _ => ?_⟩
    · simp only [mem_filter, mem_univ, true_and, ν, ite_true] at hi hi'
      simp at hi'
      linarith
    · have h1 : l x = ∑ i, c i * x i := by
        conv_lhs => rw [← univ_sum_single x, map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_comm, ← smul_eq_mul, ← map_smul]
        congr 1
        ext k
        simp [Pi.single_apply]
      rw [h1, sum_filter, Fintype.sum_prod_type, zero_sub, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (c i) 0 with h | h | h
      · simp [ν, cubeFunctional, h, not_lt.2 h.le]
      · simp [ν, h]
      · simp [ν, cubeFunctional, h, not_lt.2 h.le]

theorem affineSpan_eq_top_of_strictMono (ha : StrictMono a) : affineSpan ℝ (range a) = ⊤ := by
  refine eq_top_iff.2 fun t _ => ?_
  have h01 : a 0 < a (Fin.last (m + 1)) := ha (Fin.last_pos)
  have h := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) ((t - a 0) / (a (Fin.last (m + 1)) - a 0))
    (a 0) (a (Fin.last (m + 1)))
  have h2 : AffineMap.lineMap (k := ℝ) (a 0) (a (Fin.last (m + 1)))
      ((t - a 0) / (a (Fin.last (m + 1)) - a 0)) = t := by
    rw [AffineMap.lineMap_apply_module', smul_eq_mul, div_mul_cancel₀ _ (by linarith)]
    ring
  rw [h2] at h
  exact affineSpan_mono ℝ (Set.pair_subset (Set.mem_range_self _) (Set.mem_range_self _)) h

/-- **The secondary polytope of `m + 2` points on a line is combinatorially a cube of dimension
`m`**: the two polytopes have isomorphic face posets. -/
noncomputable def secondaryLineOrderIso (ha : StrictMono a) :
    {F : Set (Fin (m + 2) → ℝ) // F ∈ PaperLib.polytopeFaces (secondaryPolytope volume a)} ≃o
      {F : Set (Fin m → ℝ) // F ∈ PaperLib.polytopeFaces (Set.Icc (0 : Fin m → ℝ) 1)} :=
  (secondaryFaceOrderIso volume (affineSpan_eq_top_of_strictMono ha)).symm.trans
    ((lineSignsOrderIso ha).trans (tightSystem_cube m).orderIso)

end TopComb.Subdivisions
