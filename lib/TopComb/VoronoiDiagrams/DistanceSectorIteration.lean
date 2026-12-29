module

public import TopComb.VoronoiDiagrams.DistanceSectors
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Gradations by iteration

K. Imai, A. Kawamura, J. Matoušek, D. Reem and T. Tokuyama, *Distance k-sectors exist*,
arXiv:0912.4164, Section 4. Let `P` and `Q` be disjoint nonempty closed sets in a finite-dimensional
strictly convex normed space, and let `F` be the map with
`F((Rᵢ, Sᵢ)ᵢ) = (dom(Rᵢ₋₁, Sᵢ₊₁), dom(Sᵢ₊₁, Rᵢ₋₁))ᵢ` (`gradationStep`). The iteration of `F`,
started from a tuple with `R⁰ᵢ ∪ S⁰ᵢ = ℝᵈ` that is at most its image, is monotone, and the closures
of the unions of the sets `Rⁿᵢ` with the intersections of the sets `Sⁿᵢ` form a `k`-gradation
(`isGradation_iterate`). An initial tuple is `R⁰ᵢ = P`, `S⁰ᵢ = ℝᵈ` (`isStart_least`).

In a strictly convex space `dom(Y, X)` is the closure of the complement of `dom(X, Y)` for disjoint
closed sets (`dominanceRegion_eq_closure_compl`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace TopComb.DistanceSectors

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dominance regions in strictly convex spaces** (Lemma 6): for disjoint nonempty closed sets
`X` and `Y`, the region `dom(Y, X)` is the closure of the complement of `dom(X, Y)`. -/
theorem dominanceRegion_eq_closure_compl [StrictConvexSpace ℝ E] [ProperSpace E] {X Y : Set E}
    (hX : IsClosed X) (hY : IsClosed Y) (hX0 : X.Nonempty) (hY0 : Y.Nonempty)
    (hXY : Disjoint X Y) : dominanceRegion Y X = closure (dominanceRegion X Y)ᶜ := by
  refine Subset.antisymm (fun z hz => ?_) (closure_minimal
    (fun z hz => mem_dominanceRegion_of_notMem hz) (isClosed_dominanceRegion _ _))
  obtain ⟨y, hy, h1⟩ := hY.exists_infDist_eq_dist hY0 z
  rw [mem_dominanceRegion_iff hY0 hX0, h1] at hz
  have hcont : Tendsto (fun t : ℝ => AffineMap.lineMap z y t) (𝓝[>] 0) (𝓝 z) := by
    have h2 : Continuous fun t : ℝ => (AffineMap.lineMap z y t : E) :=
      AffineMap.lineMap_continuous
    have h3 := h2.tendsto 0
    rw [AffineMap.lineMap_apply_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hcont ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht hmem
  set w : E := AffineMap.lineMap z y t with hw
  rw [mem_dominanceRegion_iff hX0 hY0] at hmem
  obtain ⟨x, hx, h2⟩ := hX.exists_infDist_eq_dist hX0 w
  have hzw : dist z w = t * dist z y := by
    rw [hw, dist_left_lineMap, Real.norm_of_nonneg ht.1.le]
  have hwy : dist w y = (1 - t) * dist z y := by
    rw [hw, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  have h3 : dist w x ≤ dist w y := h2 ▸ hmem.trans (infDist_le_dist_of_mem hy)
  have h4 : dist z y ≤ dist z x := hz.trans (infDist_le_dist_of_mem hx)
  have h5 := dist_triangle z w x
  have h6 : dist z x = dist z y := by linarith
  have h7 : dist z w + dist w x = dist z x := by linarith
  have h8 : Wbtw ℝ z w x := dist_add_dist_eq_iff.1 h7
  obtain ⟨s, hs, hsw⟩ := h8
  have hxy : x = y := by
    rcases (dist_nonneg (x := z) (y := y)).eq_or_lt with h0 | h0
    · rw [← h0] at h6
      rw [← dist_eq_zero.1 h6, ← dist_eq_zero.1 h0.symm]
    · have h9 : dist z w = s * dist z x := by
        rw [← hsw, dist_left_lineMap, Real.norm_of_nonneg hs.1]
      have h10 : s = t := by
        rw [h6, hzw] at h9
        exact (mul_right_cancel₀ h0.ne' h9).symm
      rw [h10, hw, AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hsw
      simpa [ht.1.ne'] using hsw
  exact Set.disjoint_left.1 hXY hx (hxy ▸ hy)

end StrictConvex

section Iteration

variable {M : Type*} [MetricSpace M]

/-- The assumptions on the initial tuple of the iteration: `R₀ = P`, `Sₖ = Q`, and for
`0 < i < k` the sets satisfy `P ⊆ Rᵢ`, `Q ⊆ Sᵢ`, `Rᵢ ∪ Sᵢ = M`; and the tuple is at most its image
under the map `gradationStep`. -/
structure IsStart (k : ℕ) (P Q : Set M) (A : (ℕ → Set M) × (ℕ → Set M)) : Prop where
  zero : A.1 0 = P
  last : A.2 k = Q
  left_subset : ∀ i < k, P ⊆ A.1 i
  right_subset : ∀ i, 0 < i → i ≤ k → Q ⊆ A.2 i
  union : ∀ i, 0 < i → i < k → A.1 i ∪ A.2 i = univ
  left_le : ∀ i, 0 < i → i < k → A.1 i ⊆ (gradationStep k P Q A).1 i
  right_le : ∀ i, 0 < i → i < k → (gradationStep k P Q A).2 i ⊆ A.2 i

/-- An example of an initial tuple: `Rᵢ = P` and `Sᵢ = M` for `0 < i < k`. -/
theorem isStart_least (k : ℕ) (P Q : Set M) :
    IsStart k P Q (fun _ => P, fun i => if i = k then Q else univ) where
  zero := rfl
  last := by simp
  left_subset _ _ := subset_rfl
  right_subset i _ _ := by
    simp only
    split_ifs
    · exact subset_rfl
    · exact subset_univ _
  union i _ hi := by simp [hi.ne]
  left_le i hi _ := by
    simp only [gradationStep, hi.ne', ite_false]
    exact subset_dominanceRegion _ _
  right_le i _ hi := by simp [hi.ne]

/-- The iteration of the map `gradationStep`. -/
def gradationIterate (k : ℕ) (P Q : Set M) (A : (ℕ → Set M) × (ℕ → Set M)) (n : ℕ) :
    (ℕ → Set M) × (ℕ → Set M) := (gradationStep k P Q)^[n] A

variable {k : ℕ} {P Q : Set M} {A : (ℕ → Set M) × (ℕ → Set M)}

theorem gradationIterate_succ (n : ℕ) : gradationIterate k P Q A (n + 1) =
    gradationStep k P Q (gradationIterate k P Q A n) := Function.iterate_succ_apply' _ _ _

theorem gradationStep_left {i : ℕ} :
    (gradationStep k P Q A).1 (i + 1) = dominanceRegion (A.1 i) (A.2 (i + 2)) := by
  simp [gradationStep]

theorem gradationStep_right {i : ℕ} (hi : i + 1 < k) :
    (gradationStep k P Q A).2 (i + 1) = dominanceRegion (A.2 (i + 2)) (A.1 i) := by
  simp [gradationStep, hi]

namespace IsStart

/-- The image of an initial tuple is an initial tuple. -/
theorem step (h : IsStart k P Q A) : IsStart k P Q (gradationStep k P Q A) where
  zero := by simp [gradationStep]
  last := by simp [gradationStep]
  left_subset i hi := by
    obtain _ | i := i
    · simp [gradationStep]
    · exact (h.left_subset _ hi).trans (h.left_le _ (by omega) hi)
  right_subset i hi hik := by
    rcases hik.eq_or_lt with rfl | hik
    · simp [gradationStep]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [gradationStep_right hik]
      exact (h.right_subset _ (by omega) (by omega)).trans (subset_dominanceRegion _ _)
  union i hi hik := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [gradationStep_left, gradationStep_right hik, dominanceRegion_union]
  left_le i hi hik := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [gradationStep_left, gradationStep_left]
    refine dominanceRegion_mono ?_ ?_
    · obtain _ | i := i
      · simp [gradationStep, h.zero]
      · exact h.left_le _ (by omega) (by omega)
    · rcases (show i + 2 ≤ k by omega).eq_or_lt with h1 | h1
      · simp [gradationStep, h1, h.last]
      · exact h.right_le _ (by omega) h1
  right_le i hi hik := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [gradationStep_right hik, gradationStep_right hik]
    refine dominanceRegion_mono ?_ ?_
    · rcases (show i + 2 ≤ k by omega).eq_or_lt with h1 | h1
      · simp [gradationStep, h1, h.last]
      · exact h.right_le _ (by omega) h1
    · obtain _ | i := i
      · simp [gradationStep, h.zero]
      · exact h.left_le _ (by omega) (by omega)

theorem iterate (h : IsStart k P Q A) (n : ℕ) : IsStart k P Q (gradationIterate k P Q A n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [gradationIterate_succ]
    exact ih.step

theorem monotone_left (h : IsStart k P Q A) {i : ℕ} (hi : i < k) :
    Monotone fun n => (gradationIterate k P Q A n).1 i := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain _ | i := i
  · exact ((h.iterate n).zero.trans (h.iterate (n + 1)).zero.symm).subset
  · rw [gradationIterate_succ]
    exact (h.iterate n).left_le _ (by omega) hi

theorem antitone_right (h : IsStart k P Q A) {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    Antitone fun n => (gradationIterate k P Q A n).2 i := by
  refine antitone_nat_of_succ_le fun n => ?_
  rcases hik.eq_or_lt with rfl | hik
  · exact ((h.iterate (n + 1)).last.trans (h.iterate n).last.symm).subset
  · rw [gradationIterate_succ]
    exact (h.iterate n).right_le _ hi hik

end IsStart

variable (k P Q A) in
/-- The unions of the sets `Rⁿᵢ`. -/
def leftLimit (i : ℕ) : Set M := ⋃ n, (gradationIterate k P Q A n).1 i

variable (k P Q A) in
/-- The intersections of the sets `Sⁿᵢ`. -/
def rightLimit (i : ℕ) : Set M := ⋂ n, (gradationIterate k P Q A n).2 i

theorem isClosed_iterate_succ_right (hQ : IsClosed Q) (n i : ℕ) :
    IsClosed ((gradationIterate k P Q A (n + 1)).2 i) := by
  rw [gradationIterate_succ]
  simp only [gradationStep]
  split_ifs
  · exact hQ
  · exact isClosed_dominanceRegion _ _

variable (h : IsStart k P Q A)

include h

theorem leftLimit_zero : leftLimit k P Q A 0 = P := by
  simp only [leftLimit, (h.iterate _).zero, iUnion_const]

theorem rightLimit_last : rightLimit k P Q A k = Q := by
  simp only [rightLimit, (h.iterate _).last, iInter_const]

theorem subset_rightLimit {i : ℕ} (hi : 0 < i) (hik : i ≤ k) : Q ⊆ rightLimit k P Q A i :=
  subset_iInter fun n => (h.iterate n).right_subset i hi hik

theorem subset_leftLimit {i : ℕ} (hik : i < k) : P ⊆ leftLimit k P Q A i :=
  (h.left_subset i hik).trans (subset_iUnion (fun n => (gradationIterate k P Q A n).1 i) 0)

theorem rightLimit_eq_iInter_succ {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    rightLimit k P Q A i = ⋂ n, (gradationIterate k P Q A (n + 1)).2 i :=
  Subset.antisymm (subset_iInter fun n => iInter_subset _ (n + 1))
    (iInter_mono fun n => h.antitone_right hi hik (Nat.le_succ n))

theorem isClosed_rightLimit (hQ : IsClosed Q) {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    IsClosed (rightLimit k P Q A i) := by
  rw [rightLimit_eq_iInter_succ h hi hik]
  exact isClosed_iInter fun n => isClosed_iterate_succ_right hQ n i

omit h in
theorem leftLimit_subset_succ (i : ℕ) :
    leftLimit k P Q A i ⊆ leftLimit k P Q A (i + 1) := by
  refine iUnion_subset fun n => ?_
  refine Subset.trans ?_ (subset_iUnion (fun n => (gradationIterate k P Q A n).1 (i + 1)) (n + 1))
  simp only [gradationIterate_succ, gradationStep_left]
  exact subset_dominanceRegion _ _

theorem rightLimit_succ_subset {i : ℕ} (hi : 0 < i) (hik : i < k) :
    rightLimit k P Q A (i + 1) ⊆ rightLimit k P Q A i := by
  rw [rightLimit_eq_iInter_succ h hi hik.le]
  refine subset_iInter fun n => (iInter_subset _ n).trans ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [gradationIterate_succ, gradationStep_right hik]
  exact subset_dominanceRegion _ _

omit h in
theorem leftLimit_subset {i j : ℕ} (hij : i ≤ j) :
    leftLimit k P Q A i ⊆ leftLimit k P Q A j := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact ih.trans (leftLimit_subset_succ j)

theorem rightLimit_subset {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ k) :
    rightLimit k P Q A j ⊆ rightLimit k P Q A i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact (rightLimit_succ_subset h (by omega) hj).trans (ih (by omega))

/-- Descent for the first sets. -/
theorem mem_closure_leftLimit_of_succ {i : ℕ} (hi : i + 1 < k) {a : M}
    (ha : a ∈ closure (leftLimit k P Q A (i + 1))) (haS : a ∈ rightLimit k P Q A (i + 2)) :
    a ∈ closure (leftLimit k P Q A i) := by
  rw [Metric.mem_closure_iff] at ha ⊢
  intro ε hε
  obtain ⟨r, hr, h1⟩ := ha (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hr
  have hr' := h.monotone_left hi (Nat.le_succ n) hn
  simp only [gradationIterate_succ, gradationStep_left] at hr'
  have hPn := (h.iterate n).left_subset i (by omega)
  have hne : ((gradationIterate k P Q A n).1 i).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h2 : infEDist r ((gradationIterate k P Q A n).1 i) ≤ _ := hr'
    rw [h0, infEDist_empty, top_le_iff] at h2
    exact infEDist_ne_top ⟨a, mem_iInter.1 haS n⟩ h2
  rw [mem_dominanceRegion_iff hne ⟨a, mem_iInter.1 haS n⟩] at hr'
  have h2 : infDist r ((gradationIterate k P Q A n).1 i) < ε / 2 :=
    (hr'.trans (infDist_le_dist_of_mem (mem_iInter.1 haS n))).trans_lt (by rwa [dist_comm])
  obtain ⟨p, hp, h3⟩ := (infDist_lt_iff hne).1 h2
  exact ⟨p, mem_iUnion.2 ⟨n, hp⟩, (dist_triangle a r p).trans_lt (by linarith)⟩

/-- Ascent for the second sets. -/
theorem mem_rightLimit_succ (hQ : IsClosed Q) (hQ0 : Q.Nonempty) {i : ℕ} (hi : i + 1 < k) {a : M}
    (ha : a ∈ closure (leftLimit k P Q A i)) (haS : a ∈ rightLimit k P Q A (i + 1)) :
    a ∈ rightLimit k P Q A (i + 2) := by
  rw [rightLimit_eq_iInter_succ h (by omega) (by omega)]
  refine mem_iInter.2 fun m => ?_
  have hSm := (h.iterate (m + 1)).right_subset (i + 2) (by omega) (by omega)
  rw [← (isClosed_iterate_succ_right hQ m _).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, h1⟩ := Metric.mem_closure_iff.1 ha ε hε
  obtain ⟨n, hn⟩ := mem_iUnion.1 hr
  set l := max n (m + 1) with hl
  have h2 := mem_iInter.1 haS (l + 1)
  rw [gradationIterate_succ, gradationStep_right hi] at h2
  have hr' := h.monotone_left (show i < k by omega) (le_max_left n (m + 1)) hn
  have hSl := (h.iterate l).right_subset (i + 2) (by omega) (by omega)
  rw [mem_dominanceRegion_iff (hQ0.mono hSl) ⟨r, hr'⟩] at h2
  obtain ⟨s, hs, h3⟩ := (infDist_lt_iff (hQ0.mono hSl)).1
    ((h2.trans (infDist_le_dist_of_mem hr')).trans_lt h1)
  exact ⟨s, h.antitone_right (by omega) (by omega) (le_max_right n (m + 1)) hs, h3⟩

/-- The closures of the sets `R^∞ᵢ` are disjoint from the sets `S^∞ⱼ` for `i < j` (Lemma 7). -/
theorem disjoint_closure_leftLimit_rightLimit (hP : IsClosed P) (hQ : IsClosed Q)
    (hQ0 : Q.Nonempty) (hPQ : Disjoint P Q) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    Disjoint (closure (leftLimit k P Q A i)) (rightLimit k P Q A j) := by
  rw [Set.disjoint_left]
  intro a hai haj
  have h1 : a ∈ P := by
    clear hQ0 hQ
    induction i with
    | zero => rwa [leftLimit_zero h, hP.closure_eq] at hai
    | succ i ih =>
      exact ih (by omega) (mem_closure_leftLimit_of_succ h (by omega) hai
        (rightLimit_subset h (by omega) (by omega) hj haj))
  have h2 : ∀ m, j + m ≤ k → a ∈ rightLimit k P Q A (j + m) := by
    intro m
    induction m with
    | zero => exact fun _ => haj
    | succ m ih =>
      intro hm
      have h3 := ih (by omega)
      obtain ⟨l, hl⟩ : ∃ l, j + m = l + 1 := ⟨j + m - 1, by omega⟩
      rw [show j + (m + 1) = l + 2 by omega]
      rw [hl] at h3
      exact mem_rightLimit_succ h hQ hQ0 (by omega)
        (closure_mono (leftLimit_subset (show i ≤ l by omega)) hai) h3
  have h3 := h2 (k - j) (by omega)
  rw [Nat.add_sub_cancel' hj, rightLimit_last h] at h3
  exact Set.disjoint_left.1 hPQ h1 h3

/-- The sets `S^∞ᵢ` satisfy the equation of a gradation, in every proper metric space. -/
theorem rightLimit_eq_dominanceRegion [ProperSpace M] (hQ : IsClosed Q) (hQ0 : Q.Nonempty) {i : ℕ}
    (hi : i + 1 < k) : rightLimit k P Q A (i + 1) =
      dominanceRegion (rightLimit k P Q A (i + 2)) (closure (leftLimit k P Q A i)) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · change infEDist x _ ≤ infEDist x _
    rw [infEDist_closure]
    refine le_infEDist.2 fun r hr => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 hr
    -- the sets of the points of `Sⁿᵢ₊₂` with distance at most `dist x r` to `x` are compact
    have h1 : ∀ n, ((gradationIterate k P Q A (m + n + 1)).2 (i + 2) ∩
        closedBall x (dist x r)).Nonempty := by
      intro n
      have hr' := h.monotone_left (show i < k by omega) (show m ≤ m + n + 1 by omega) hm
      have h2 := mem_iInter.1 hx (m + n + 1 + 1)
      rw [gradationIterate_succ, gradationStep_right hi] at h2
      have hne := hQ0.mono ((h.iterate (m + n + 1)).right_subset (i + 2) (by omega) (by omega))
      rw [mem_dominanceRegion_iff hne ⟨r, hr'⟩] at h2
      obtain ⟨s, hs, h3⟩ := (isClosed_iterate_succ_right (k := k) (P := P) (A := A) hQ (m + n)
        (i + 2)).exists_infDist_eq_dist hne x
      refine ⟨s, hs, ?_⟩
      rw [mem_closedBall, dist_comm, ← h3]
      exact h2.trans (infDist_le_dist_of_mem hr')
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (gradationIterate k P Q A (m + n + 1)).2 (i + 2) ∩ closedBall x (dist x r))
      (fun n => inter_subset_inter_left _ (h.antitone_right (by omega) (by omega) (by omega))) h1
      ((isCompact_closedBall x _).inter_left (isClosed_iterate_succ_right hQ _ _))
      fun n => (isClosed_iterate_succ_right hQ _ _).inter isClosed_closedBall
    have hsS : s ∈ rightLimit k P Q A (i + 2) := mem_iInter.2 fun n =>
      h.antitone_right (by omega) (by omega) (show n ≤ m + n + 1 by omega) (mem_iInter.1 hs n).1
    refine (infEDist_le_edist_of_mem hsS).trans ?_
    rw [edist_dist, edist_dist, dist_comm x s]
    exact ENNReal.ofReal_le_ofReal (mem_iInter.1 hs 0).2
  · rw [rightLimit_eq_iInter_succ h (by omega) hi.le]
    refine subset_iInter fun n => ?_
    rw [gradationIterate_succ, gradationStep_right hi]
    exact dominanceRegion_mono (iInter_subset _ n) ((subset_iUnion
      (fun n => (gradationIterate k P Q A n).1 i) n).trans subset_closure)

end Iteration

/-- **Gradations by iteration** (Proposition 5 of K. Imai, A. Kawamura, J. Matoušek, D. Reem and
T. Tokuyama, arXiv:0912.4164). Let `P` and `Q` be disjoint nonempty closed sets in a
finite-dimensional strictly convex normed space, and let `(R⁰ᵢ, S⁰ᵢ)ᵢ` be a tuple with `P ⊆ R⁰ᵢ`,
`Q ⊆ S⁰ᵢ`, `R⁰ᵢ ∪ S⁰ᵢ = ℝᵈ` that is at most its image under the map `F` whose fixed points are the
gradations. For the iterates `(Rⁿᵢ, Sⁿᵢ)ᵢ` of this tuple under `F`, the closures of the sets
`⋃ₙ Rⁿᵢ` and the sets `⋂ₙ Sⁿᵢ` form a `k`-gradation between `P` and `Q`. -/
theorem isGradation_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E] {k : ℕ} {P Q : Set E} (hP : IsClosed P)
    (hQ : IsClosed Q) (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) (hPQ : Disjoint P Q)
    {A : (ℕ → Set E) × (ℕ → Set E)} (h : IsStart k P Q A) :
    IsGradation k P Q (fun i => closure (⋃ n, ((gradationStep k P Q)^[n] A).1 i))
      (fun i => ⋂ n, ((gradationStep k P Q)^[n] A).2 i) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  change IsGradation k P Q (fun i => closure (leftLimit k P Q A i)) (rightLimit k P Q A)
  refine ⟨?_, rightLimit_last h, fun i hi => ?_,
    fun i hi => rightLimit_eq_dominanceRegion h hQ hQ0 hi⟩
  · rw [leftLimit_zero h, hP.closure_eq]
  · refine Subset.antisymm (closure_minimal (iUnion_subset fun n => ?_)
      (isClosed_dominanceRegion _ _)) ?_
    · refine (h.monotone_left hi (Nat.le_succ n)).trans ?_
      simp only [gradationIterate_succ, gradationStep_left]
      exact dominanceRegion_mono ((subset_iUnion
        (fun n => (gradationIterate k P Q A n).1 i) n).trans subset_closure) (iInter_subset _ n)
    · rw [dominanceRegion_eq_closure_compl (isClosed_rightLimit h hQ (by omega) (by omega))
        isClosed_closure (hQ0.mono (subset_rightLimit h (by omega) (by omega)))
        (hP0.mono ((subset_leftLimit h (by omega)).trans subset_closure))
        (disjoint_closure_leftLimit_rightLimit h hP hQ hQ0 hPQ (by omega) (by omega)).symm,
        ← rightLimit_eq_dominanceRegion h hQ hQ0 hi]
      refine closure_mono fun x hx => ?_
      obtain ⟨n, hn⟩ : ∃ n, x ∉ (gradationIterate k P Q A n).2 (i + 1) := by
        simpa [rightLimit] using hx
      have h1 : x ∈ (gradationIterate k P Q A n).1 (i + 1) ∪
          (gradationIterate k P Q A n).2 (i + 1) :=
        (h.iterate n).union (i + 1) (by omega) hi ▸ mem_univ x
      exact mem_iUnion.2 ⟨n, h1.resolve_right hn⟩

end TopComb.DistanceSectors
