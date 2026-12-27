module

public import TopComb.SegmentDivision.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sequences

/-!
# Weight functions for preferences of divisions of a segment

Let `A 1, …, A n` be the preference sets of one person (`IsSegmentPreference`). They are
approximated by continuous functions that satisfy the relations of pseudo-equivariance. The distance
to `A i` does not satisfy these relations, because a point of `A i` near `x` may have small positive
coordinates where `x` has zeros. Here a point `y` of `A i` contributes to the weight of `x` only if
the coordinates of `y` are at most `1 + δ` times those of `x`. Then `y` has zeros where `x` has
zeros, and every permutation that keeps the order of the positive coordinates of `x` does so for
`y`.

* `coordinateMargin δ y x`: the least of the numbers `(1 + δ) x_i - y_i` over all `i` with
  `y_i ≠ 0`, cut off below at zero;
* `divisionWeight δ B x`: the supremum of `coordinateMargin δ y x` over all `y` in `B` and in the
  simplex;
* `continuous_divisionWeight`, `divisionWeight_pos_of_mem`;
* `isPseudoEquivariantOn_divisionWeight`: the weights of the sets of a person form a
  pseudo-equivariant map;
* `mem_of_frequently_divisionWeight_pos`: limits for `δ → 0` lie in the closed set.

These functions replace the functions on an enlarged simplex in S. Avvakumov, R. Karasev, *Envy-free
division using mapping degree*, arXiv:1907.11183.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace TopComb.SegmentDivision

variable {n : ℕ} {δ : ℝ}

/-- The least of the numbers `(1 + δ) x_i - y_i` over all `i` with `y_i ≠ 0`, cut off below at zero.
Coordinates with `y_i = 0` enter with the constant `1`. -/
def coordinateMargin (δ : ℝ) (y x : Fin n → ℝ) : ℝ :=
  max 0 (⨅ i, if y i = 0 then 1 else (1 + δ) * x i - y i)

/-- The weight of a division `x` for the set `B`: the supremum over the divisions `y` in `B` of the
margins `coordinateMargin δ y x`. -/
def divisionWeight (δ : ℝ) (B : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ⨆ y : ↥(B ∩ simplex (Fin n)), coordinateMargin δ (y : Fin n → ℝ) x

theorem coordinateMargin_nonneg (y x : Fin n → ℝ) : 0 ≤ coordinateMargin δ y x := le_max_left _ _

theorem divisionWeight_nonneg (B : Set (Fin n → ℝ)) (x : Fin n → ℝ) : 0 ≤ divisionWeight δ B x :=
  Real.iSup_nonneg fun y => coordinateMargin_nonneg y.1 x

theorem coordinateMargin_comp (π : Equiv.Perm (Fin n)) (y x : Fin n → ℝ) :
    coordinateMargin δ (y ∘ π) (x ∘ π) = coordinateMargin δ y x := by
  unfold coordinateMargin
  congr 1
  exact Equiv.iInf_comp (g := fun i => if y i = 0 then 1 else (1 + δ) * x i - y i) π

theorem lt_of_coordinateMargin_pos {y x : Fin n → ℝ} (h : 0 < coordinateMargin δ y x) {i : Fin n}
    (hi : y i ≠ 0) : y i < (1 + δ) * x i := by
  have h₁ := (lt_max_iff.1 h).resolve_left (lt_irrefl 0)
  have h₂ := h₁.trans_le (ciInf_le (finite_range _).bddBelow i)
  rw [ite_eq_right hi] at h₂
  linarith

theorem coordinateMargin_self_pos (hδ : 0 < δ) {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) :
    0 < coordinateMargin δ x x := by
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hx.2
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
    (f := fun i => if x i = 0 then 1 else (1 + δ) * x i - x i)
  refine lt_max_of_lt_right ?_
  rw [← hi]
  split_ifs with h
  · exact one_pos
  · have := mul_pos hδ (lt_of_le_of_ne (hx.1 i) (Ne.symm h))
    linarith

theorem coordinateMargin_le_add (hδ : 0 ≤ δ) (y x x' : Fin n → ℝ) :
    coordinateMargin δ y x ≤ coordinateMargin δ y x' + (1 + δ) * dist x x' := by
  have hd : 0 ≤ (1 + δ) * dist x x' := by positivity
  refine max_le (add_nonneg (coordinateMargin_nonneg _ _) hd) ?_
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simpa using hd
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun i => ?_
  rw [sub_le_iff_le_add]
  refine (ciInf_le (finite_range _).bddBelow i).trans ?_
  split_ifs with h
  · linarith
  · have h₁ : x i - x' i ≤ dist x x' := (le_abs_self _).trans (dist_le_pi_dist x x' i)
    nlinarith

theorem bddAbove_range_coordinateMargin (hδ : 0 ≤ δ) (B : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    BddAbove (range fun y : ↥(B ∩ simplex (Fin n)) => coordinateMargin δ (y : Fin n → ℝ) x) := by
  refine ⟨(1 + δ) * dist x 0, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h : coordinateMargin δ y.1 0 = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (coordinateMargin_nonneg (δ := δ) y.1 0) (Ne.symm hne)
    have h0 : ∀ i, y.1 i = 0 := fun i => by
      by_contra hi
      have := lt_of_coordinateMargin_pos hpos hi
      have := y.2.2.1 i
      simp only [Pi.zero_apply, mul_zero] at *
      linarith
    have := y.2.2.2
    simp [h0] at this
  simpa [h] using coordinateMargin_le_add hδ y.1 x 0

theorem continuous_divisionWeight (hδ : 0 ≤ δ) (B : Set (Fin n → ℝ)) :
    Continuous (divisionWeight δ B) := by
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal (1 + δ)) fun x x' => ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases isEmpty_or_nonempty ↥(B ∩ simplex (Fin n)) with _ | _
  · simp only [divisionWeight, Real.iSup_of_isEmpty, zero_add]
    positivity
  · refine ciSup_le fun y => (coordinateMargin_le_add hδ y.1 x x').trans ?_
    exact add_le_add_left (le_ciSup (bddAbove_range_coordinateMargin hδ B x') y) _

theorem divisionWeight_pos_of_mem (hδ : 0 < δ) {B : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ B)
    (hxs : x ∈ simplex (Fin n)) : 0 < divisionWeight δ B x :=
  (coordinateMargin_self_pos hδ hxs).trans_le
    (le_ciSup (bddAbove_range_coordinateMargin hδ.le B x) ⟨x, hx, hxs⟩)

theorem exists_mem_forall_le_of_divisionWeight_pos (hδ : 0 ≤ δ) {B : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) (h : 0 < divisionWeight δ B x) :
    ∃ y ∈ B ∩ simplex (Fin n), ∀ i, y i ≤ (1 + δ) * x i := by
  rcases isEmpty_or_nonempty ↥(B ∩ simplex (Fin n)) with _ | _
  · simp [divisionWeight] at h
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup h
  refine ⟨y, y.2, fun i => ?_⟩
  by_cases hi : y.1 i = 0
  · rw [hi]
    exact mul_nonneg (by positivity) (hx.1 i)
  · exact (lt_of_coordinateMargin_pos hy hi).le

/-- If `x_m → p` and `δ_m → 0`, and infinitely many of the weights of `x_m` for the closed set `B`
are positive, then `p` lies in `B`. -/
theorem mem_of_frequently_divisionWeight_pos {B : Set (Fin n → ℝ)} (hB : IsClosed B) {d : ℕ → ℝ}
    (hd : ∀ m, 0 ≤ d m) (hd0 : Tendsto d atTop (𝓝 0)) {x : ℕ → Fin n → ℝ} {p : Fin n → ℝ}
    (hx : ∀ m, x m ∈ simplex (Fin n)) (hxp : Tendsto x atTop (𝓝 p))
    (h : ∃ᶠ m in atTop, 0 < divisionWeight (d m) B (x m)) : p ∈ B := by
  obtain ⟨φ, hφ, hpos⟩ := extraction_of_frequently_atTop h
  choose y hy hle using fun m =>
    exists_mem_forall_le_of_divisionWeight_pos (hd (φ m)) (hx (φ m)) (hpos m)
  obtain ⟨q, hq, ψ, hψ, hlim⟩ :=
    ((compact_simplex (Fin n)).inter_left hB).tendsto_subseq hy
  have hp : p ∈ simplex (Fin n) := (closed_simplex _).mem_of_tendsto hxp (Eventually.of_forall hx)
  have hsub := (hφ.comp hψ).tendsto_atTop
  have hqp : ∀ i, q i ≤ p i := fun i => by
    have h₁ : Tendsto (fun m => (1 + d (φ (ψ m))) * x (φ (ψ m)) i) atTop (𝓝 ((1 + 0) * p i)) :=
      ((hd0.comp hsub).const_add 1).mul (((tendsto_pi_nhds.1 hxp) i).comp hsub)
    rw [add_zero, one_mul] at h₁
    exact le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.1 hlim) i) h₁ fun m => hle (ψ m) i
  have : q = p := by
    funext i
    exact (Finset.sum_eq_sum_iff_of_le fun i _ => hqp i).1 (hq.2.2.trans hp.2.symm) i
      (Finset.mem_univ i)
  exact this ▸ hq.1

/-! ### The relations -/

theorem comp_symm_mem_simplex {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n))
    (π : Equiv.Perm (Fin n)) : x ∘ π.symm ∈ simplex (Fin n) :=
  ⟨fun _ => hx.1 _, (Equiv.sum_comp π.symm x).trans hx.2⟩

/-- If a permutation keeps the order of the positive coordinates of `x`, then the inverse
permutation keeps the order of the positive coordinates of the permuted point. -/
theorem strictMonoOn_symm {π : Equiv.Perm (Fin n)} {x : Fin n → ℝ}
    (hπ : StrictMonoOn π {i | x i ≠ 0}) : StrictMonoOn π.symm {i | (x ∘ π.symm) i ≠ 0} :=
  fun s hs t ht hst => (hπ.lt_iff_lt hs ht).1 (by simpa using hst)

private theorem divisionWeight_le (hδ : 0 ≤ δ) {A : Fin n → Set (Fin n → ℝ)}
    (hA : IsSegmentPreference A) (π : Equiv.Perm (Fin n)) {x : Fin n → ℝ}
    (hπ : StrictMonoOn π {i | x i ≠ 0}) (i : Fin n) :
    divisionWeight δ (A i) x ≤ divisionWeight δ (A (π i)) (x ∘ π.symm) := by
  rcases isEmpty_or_nonempty ↥(A i ∩ simplex (Fin n)) with _ | _
  · rw [divisionWeight, Real.iSup_of_isEmpty]
    exact divisionWeight_nonneg _ _
  refine ciSup_le fun y => ?_
  rcases (coordinateMargin_nonneg (δ := δ) y.1 x).eq_or_lt with h | h
  · rw [← h]
    exact divisionWeight_nonneg _ _
  have hsupp : {i | y.1 i ≠ 0} ⊆ {i | x i ≠ 0} := fun k hk hk0 => by
    have := lt_of_coordinateMargin_pos h hk
    rw [hk0, mul_zero] at this
    exact this.not_ge (y.2.2.1 k)
  have hy : y.1 ∘ π.symm ∈ A (π i) ∩ simplex (Fin n) :=
    ⟨hA.mem_of_strictMonoOn π y.1 y.2.2 (hπ.mono hsupp) i y.2.1, comp_symm_mem_simplex y.2.2 π⟩
  rw [← coordinateMargin_comp π.symm]
  exact le_ciSup (bddAbove_range_coordinateMargin hδ _ (x ∘ π.symm)) ⟨_, hy⟩

/-- The weights of the preference sets of one person form a pseudo-equivariant map. -/
theorem isPseudoEquivariantOn_divisionWeight (hδ : 0 ≤ δ) {A : Fin n → Set (Fin n → ℝ)}
    (hA : IsSegmentPreference A) :
    IsPseudoEquivariantOn (fun x i => divisionWeight δ (A i) x) (simplex (Fin n)) := by
  intro π x hx hπ
  funext i
  have h₁ := divisionWeight_le hδ hA π hπ (π.symm i)
  have h₂ := divisionWeight_le hδ hA π.symm (strictMonoOn_symm hπ) i
  have h₃ : (x ∘ π.symm) ∘ π.symm.symm = x := by
    funext k
    simp
  rw [h₃] at h₂
  rw [Equiv.apply_symm_apply] at h₁
  exact le_antisymm h₂ h₁

end TopComb.SegmentDivision
