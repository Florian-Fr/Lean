module

public import TopComb.Basic.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# The staircase triangulation of a deleted product

For `A : Fin r → Fin (N + 1) → ℝ` put `ℓ_i(v) = ∑_{u < v} A i u`, `u_i(v) = ∑_{u ≤ v} A i u`, and
for `w : Fin r → Fin (N + 1)`
`Θ(A)(w) = (min_i u_i(w i) - max_i ℓ_i(w i))₊`.
For `A ≥ 0` with equal row sums these are the coordinates of `A` in the staircase triangulation
of the product `(Δ_N)^r`: the `w` with `Θ(A)(w) > 0` form a chain for the componentwise order,
and `∑_w Θ(A)(w)` is the common row sum.

On the deleted product `X r N k` the support of `Θ(x)` is a face of the *deleted staircase
complex* `faces r N` (nonempty chains whose coordinate projections are pairwise disjoint), on
which `𝔖_r` acts freely (`IsFace.eq_one_of_map_eq`). So `Θ` is a continuous `𝔖_r`-map from the
deleted product to the realization of a free simplicial complex (`Theta_mem_realization`,
`Theta_tupAct_apply`).

The construction follows the staircase coordinates of `papers/2612.02152` (Blueprint Lemmas 4.2
and 6.2–6.3 there), without the dimension bound on faces.

* `Theta`, `continuous_Theta`, `Theta_tupAct`, `sum_Theta`, `isChain_Theta_pos`;
* `faces`, `IsFace.mono`, `IsFace.map`, `IsFace.eq_one_of_map_eq`;
* `Theta_mem_realization`, `Theta_tupAct_apply`.
-/

noncomputable section

open Finset MeasureTheory

namespace TopComb.Staircase

variable {r N : ℕ}

/-- The lower partial sum `ℓ(v) = ∑_{u < v} a u` of a row `a`. -/
def stairLo (a : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : ℝ :=
  ∑ u ∈ Iio v, a u

/-- The upper partial sum `u(v) = ∑_{u ≤ v} a u` of a row `a`. -/
def stairUp (a : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : ℝ :=
  ∑ u ∈ Iic v, a u

/-- `Θ(A)(w) = (min_i u_i(w i) - max_i ℓ_i(w i))₊`, and `0` if `r = 0`. -/
def Theta (A : Fin r → Fin (N + 1) → ℝ) (w : Fin r → Fin (N + 1)) : ℝ :=
  if h : (univ : Finset (Fin r)).Nonempty then
    max (univ.inf' h (fun i => stairUp (A i) (w i)) -
      univ.sup' h (fun i => stairLo (A i) (w i))) 0
  else 0

/-- The cell `E_w = ⋂_i [ℓ_i(w i), u_i(w i))`, of length `Θ(A)(w)`. -/
def stairCell (A : Fin r → Fin (N + 1) → ℝ) (w : Fin r → Fin (N + 1)) : Set ℝ :=
  ⋂ i, Set.Ico (stairLo (A i) (w i)) (stairUp (A i) (w i))

/-! ### Partial sums of one row -/

section Row

variable {a : Fin (N + 1) → ℝ} {v v' : Fin (N + 1)} {c : ℝ}

theorem stairUp_eq_stairLo_add (a : Fin (N + 1) → ℝ) (v : Fin (N + 1)) :
    stairUp a v = stairLo a v + a v := by
  rw [stairUp, stairLo, ← insert_Iio, sum_insert notMem_Iio_self, add_comm]

theorem stairLo_nonneg (ha : ∀ v, 0 ≤ a v) (v : Fin (N + 1)) : 0 ≤ stairLo a v :=
  sum_nonneg fun u _ => ha u

theorem stairUp_le_sum (ha : ∀ v, 0 ≤ a v) (v : Fin (N + 1)) : stairUp a v ≤ ∑ u, a u :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => ha u

theorem stairUp_last (a : Fin (N + 1) → ℝ) : stairUp a (Fin.last N) = ∑ u, a u := by
  rw [stairUp]
  congr 1
  ext u
  simp [Fin.le_last]

/-- For `a ≥ 0`, `v < v'` implies `u(v) ≤ ℓ(v')`. -/
theorem stairUp_le_stairLo (ha : ∀ v, 0 ≤ a v) (h : v < v') : stairUp a v ≤ stairLo a v' :=
  sum_le_sum_of_subset_of_nonneg (fun _ hu => mem_Iio.2 ((mem_Iic.1 hu).trans_lt h))
    fun u _ _ => ha u

/-- For `a ≥ 0` the intervals `[ℓ(v), u(v))` are pairwise disjoint. -/
theorem eq_of_mem_stair (ha : ∀ v, 0 ≤ a v) (hv : c ∈ Set.Ico (stairLo a v) (stairUp a v))
    (hv' : c ∈ Set.Ico (stairLo a v') (stairUp a v')) : v = v' := by
  rcases lt_trichotomy v v' with h | h | h
  · exact absurd ((hv.2.trans_le (stairUp_le_stairLo ha h)).trans_le hv'.1) (lt_irrefl c)
  · exact h
  · exact absurd ((hv'.2.trans_le (stairUp_le_stairLo ha h)).trans_le hv.1) (lt_irrefl c)

/-- The intervals `[ℓ(v), u(v))` cover `[0, ∑ a)`. -/
theorem exists_mem_stair (hc : c ∈ Set.Ico 0 (∑ u, a u)) :
    ∃ v, c ∈ Set.Ico (stairLo a v) (stairUp a v) := by
  set s := univ.filter (fun v => c < stairUp a v)
  have hs : s.Nonempty := ⟨Fin.last N, by simpa [s, stairUp_last] using hc.2⟩
  refine ⟨s.min' hs, ?_, (mem_filter.1 (s.min'_mem hs)).2⟩
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have hne : (Iio (s.min' hs)).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [stairLo, h0, sum_empty] at hlt
    exact hlt.not_ge hc.1
  set u := (Iio (s.min' hs)).max' hne
  have hu : u < s.min' hs := mem_Iio.1 ((Iio (s.min' hs)).max'_mem hne)
  have hIic : Iic u = Iio (s.min' hs) := by
    ext x
    simp only [mem_Iic, mem_Iio]
    exact ⟨fun hx => hx.trans_lt hu, fun hx => (Iio (s.min' hs)).le_max' x (mem_Iio.2 hx)⟩
  have hus : u ∈ s := mem_filter.2 ⟨mem_univ _, by rw [stairUp, hIic]; exact hlt⟩
  exact (s.min'_le u hus).not_gt hu

end Row

/-! ### `Θ` as the length of the cell `E_w` -/

section Cell

variable {A : Fin r → Fin (N + 1) → ℝ} {w : Fin r → Fin (N + 1)}

theorem mem_stairCell {c : ℝ} : c ∈ stairCell A w ↔
    ∀ i, stairLo (A i) (w i) ≤ c ∧ c < stairUp (A i) (w i) := by
  simp [stairCell]

theorem stairCell_eq_Ico (h : (univ : Finset (Fin r)).Nonempty) :
    stairCell A w = Set.Ico (univ.sup' h (fun i => stairLo (A i) (w i)))
      (univ.inf' h (fun i => stairUp (A i) (w i))) := by
  ext c
  simp only [mem_stairCell, Set.mem_Ico, sup'_le_iff, lt_inf'_iff, mem_univ, true_imp_iff]
  exact forall_and

theorem Theta_of_nonempty (h : (univ : Finset (Fin r)).Nonempty) :
    Theta A w = max (univ.inf' h (fun i => stairUp (A i) (w i)) -
      univ.sup' h (fun i => stairLo (A i) (w i))) 0 := by
  simp [Theta, h]

theorem Theta_eq_volume (hr : 0 < r) : Theta A w = volume.real (stairCell A w) := by
  have h : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  rw [Theta_of_nonempty h, stairCell_eq_Ico h, Real.volume_real_Ico]

theorem Theta_nonneg : 0 ≤ Theta A w := by
  unfold Theta
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem stairCell_nonempty_of_Theta_pos (h : 0 < Theta A w) : (stairCell A w).Nonempty := by
  have hr : (univ : Finset (Fin r)).Nonempty := by
    by_contra h'
    simp [Theta, h'] at h
  rw [Theta_eq_volume (Fin.pos_iff_nonempty.2 ⟨hr.choose⟩), stairCell_eq_Ico hr,
    Real.volume_real_Ico] at h
  rw [stairCell_eq_Ico hr, Set.nonempty_Ico]
  simpa using h

end Cell

/-! ### Continuity, homogeneity, equivariance -/

theorem continuous_stairLo (i : Fin r) (v : Fin (N + 1)) :
    Continuous fun A : Fin r → Fin (N + 1) → ℝ => stairLo (A i) v :=
  continuous_finsetSum _ fun u _ => (continuous_apply u).comp (continuous_apply i)

theorem continuous_stairUp (i : Fin r) (v : Fin (N + 1)) :
    Continuous fun A : Fin r → Fin (N + 1) → ℝ => stairUp (A i) v :=
  continuous_finsetSum _ fun u _ => (continuous_apply u).comp (continuous_apply i)

/-- `Θ(·)(w)` is continuous on the whole ambient space. -/
theorem continuous_Theta (w : Fin r → Fin (N + 1)) :
    Continuous fun A : Fin r → Fin (N + 1) → ℝ => Theta A w := by
  unfold Theta
  split_ifs with h
  · exact ((Continuous.finset_inf'_apply h fun i _ => continuous_stairUp i (w i)).sub
      (Continuous.finset_sup'_apply h fun i _ => continuous_stairLo i (w i))).max
      continuous_const
  · exact continuous_const

private theorem inf'_univ_perm {α : Type*} [LinearOrder α]
    (h : (univ : Finset (Fin r)).Nonempty) (π : Equiv.Perm (Fin r)) (g : Fin r → α) :
    univ.inf' h (fun i => g (π.symm i)) = univ.inf' h g := by
  refine eq_of_forall_le_iff fun c => ?_
  simp only [le_inf'_iff, mem_univ, true_imp_iff]
  exact (π.forall_congr_left (p := fun i => c ≤ g i)).symm

private theorem sup'_univ_perm {α : Type*} [LinearOrder α]
    (h : (univ : Finset (Fin r)).Nonempty) (π : Equiv.Perm (Fin r)) (g : Fin r → α) :
    univ.sup' h (fun i => g (π.symm i)) = univ.sup' h g := by
  refine eq_of_forall_ge_iff fun c => ?_
  simp only [sup'_le_iff, mem_univ, true_imp_iff]
  exact (π.forall_congr_left (p := fun i => g i ≤ c)).symm

/-- `Θ(π • A)(π • w) = Θ(A)(w)`. -/
theorem Theta_tupAct (π : Equiv.Perm (Fin r)) (A : Fin r → Fin (N + 1) → ℝ)
    (w : Fin r → Fin (N + 1)) : Theta (tupAct π A) (tupAct π w) = Theta A w := by
  unfold Theta
  split_ifs with h
  · simp only [tupAct_apply]
    rw [inf'_univ_perm h π (fun i => stairUp (A i) (w i)),
      sup'_univ_perm h π (fun i => stairLo (A i) (w i))]
  · rfl

/-- `Θ(π • A) = π • Θ(A)` for the action `(π • p)(w) = p(π⁻¹ • w)` on `ℝ^U`. -/
theorem Theta_tupAct_apply (π : Equiv.Perm (Fin r)) (A : Fin r → Fin (N + 1) → ℝ)
    (w : Fin r → Fin (N + 1)) : Theta (tupAct π A) w = Theta A (tupAct π⁻¹ w) := by
  rw [← Theta_tupAct π A (tupAct π⁻¹ w), tupAct_tupAct_inv]

/-! ### Supports and sums -/

variable {A : Fin r → Fin (N + 1) → ℝ}

/-- `Θ(A)(w) > 0` implies `A i (w i) > 0` for all `i`. -/
theorem pos_of_Theta_pos {w : Fin r → Fin (N + 1)} (h : 0 < Theta A w) (i : Fin r) :
    0 < A i (w i) := by
  obtain ⟨c, hc⟩ := stairCell_nonempty_of_Theta_pos h
  have := mem_stairCell.1 hc i
  have := this.1.trans_lt this.2
  rwa [stairUp_eq_stairLo_add, lt_add_iff_pos_right] at this

theorem le_of_mem_stairCell (hA : ∀ i v, 0 ≤ A i v) {w w' : Fin r → Fin (N + 1)} {c c' : ℝ}
    (hc : c ∈ stairCell A w) (hc' : c' ∈ stairCell A w') (hcc' : c ≤ c') : w ≤ w' := by
  intro i
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have h1 := (mem_stairCell.1 hc i).1
  have h2 := (mem_stairCell.1 hc' i).2
  exact (((stairUp_le_stairLo (hA i) hlt).trans h1).trans hcc').not_gt h2

/-- For `A ≥ 0`, the `w` with `Θ(A)(w) > 0` form a chain for the componentwise order. -/
theorem isChain_Theta_pos (hA : ∀ i v, 0 ≤ A i v) :
    IsChain (· ≤ ·) {w : Fin r → Fin (N + 1) | 0 < Theta A w} := by
  intro w hw w' hw' _
  obtain ⟨c, hc⟩ := stairCell_nonempty_of_Theta_pos hw
  obtain ⟨c', hc'⟩ := stairCell_nonempty_of_Theta_pos hw'
  rcases le_total c c' with h | h
  · exact Or.inl (le_of_mem_stairCell hA hc hc' h)
  · exact Or.inr (le_of_mem_stairCell hA hc' hc h)

/-- If `A ≥ 0` and every row sums to `T`, then `∑_w Θ(A)(w) = T`: the cells tile `[0, T)`. -/
theorem sum_Theta (hr : 0 < r) (hA : ∀ i v, 0 ≤ A i v) {T : ℝ} (hT : ∀ i, ∑ v, A i v = T) :
    ∑ w, Theta A w = T := by
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  simp_rw [Theta_eq_volume hr]
  rw [← measureReal_biUnion_finset (f := stairCell A) (h := fun w _ => by
    rw [stairCell_eq_Ico hne]; exact measure_Ico_lt_top.ne)]
  · have hU : (⋃ w ∈ (univ : Finset (Fin r → Fin (N + 1))), stairCell A w) = Set.Ico 0 T := by
      ext c
      simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_Ico]
      constructor
      · rintro ⟨w, hc⟩
        have hc0 := mem_stairCell.1 hc ⟨0, hr⟩
        exact ⟨(stairLo_nonneg (hA _) _).trans hc0.1,
          hc0.2.trans_le ((stairUp_le_sum (hA _) _).trans (hT _).le)⟩
      · rintro ⟨hc0, hcT⟩
        choose w hw using fun i => exists_mem_stair (a := A i) ⟨hc0, (hT i).symm ▸ hcT⟩
        exact ⟨w, mem_stairCell.2 hw⟩
    have hT0 : 0 ≤ T := hT ⟨0, hr⟩ ▸ sum_nonneg fun v _ => hA _ v
    rw [hU, Real.volume_real_Ico_of_le hT0, sub_zero]
  · intro w _ w' _ hww'
    refine Set.disjoint_left.2 fun c hc hc' => hww' (funext fun i => ?_)
    exact eq_of_mem_stair (hA i) (mem_stairCell.1 hc i) (mem_stairCell.1 hc' i)
  · intro w _
    rw [stairCell_eq_Ico hne]
    exact measurableSet_Ico

/-! ### The deleted staircase complex -/

/-- The projection `c_i = {w i | w ∈ c}` of a finite set of vertices. -/
def proj (c : Finset (Fin r → Fin (N + 1))) (i : Fin r) : Finset (Fin (N + 1)) :=
  c.image fun w => w i

/-- A face of the deleted staircase complex: a nonempty chain for the componentwise order whose
projections are pairwise disjoint. -/
def IsFace (c : Finset (Fin r → Fin (N + 1))) : Prop :=
  c.Nonempty ∧ (∀ w ∈ c, ∀ w' ∈ c, w ≤ w' ∨ w' ≤ w) ∧
    ∀ i j, i ≠ j → Disjoint (proj c i) (proj c j)

/-- The deleted staircase complex on the vertex set `Fin r → Fin (N + 1)`, as its set of
faces. -/
def faces (r N : ℕ) : Set (Finset (Fin r → Fin (N + 1))) :=
  {c | IsFace c}

section Faces

variable {c c' : Finset (Fin r → Fin (N + 1))}

theorem mem_proj {i : Fin r} {v : Fin (N + 1)} : v ∈ proj c i ↔ ∃ w ∈ c, w i = v := by
  simp [proj]

theorem apply_mem_proj {w : Fin r → Fin (N + 1)} (hw : w ∈ c) (i : Fin r) : w i ∈ proj c i :=
  mem_image_of_mem _ hw

theorem proj_mono (h : c' ⊆ c) (i : Fin r) : proj c' i ⊆ proj c i :=
  image_subset_image h

theorem proj_map (π : Equiv.Perm (Fin r)) (c : Finset (Fin r → Fin (N + 1))) (i : Fin r) :
    proj (c.map (tupActEquiv π).toEmbedding) i = proj c (π.symm i) := by
  rw [proj, map_eq_image, image_image]
  rfl

/-- Faces are closed under nonempty subsets. -/
theorem IsFace.mono (hc : IsFace c) (h : c' ⊆ c) (hne : c'.Nonempty) : IsFace c' :=
  ⟨hne, fun w hw w' hw' => hc.2.1 w (h hw) w' (h hw'),
    fun i j hij => (hc.2.2 i j hij).mono (proj_mono h i) (proj_mono h j)⟩

/-- The complex is `𝔖_r`-invariant. -/
theorem IsFace.map (hc : IsFace c) (π : Equiv.Perm (Fin r)) :
    IsFace (c.map (tupActEquiv π).toEmbedding) := by
  refine ⟨hc.1.map, ?_, fun i j hij => ?_⟩
  · intro w hw w' hw'
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
    obtain ⟨u', hu', rfl⟩ := mem_map.1 hw'
    rcases hc.2.1 u hu u' hu' with h | h
    · exact Or.inl fun i => h (π.symm i)
    · exact Or.inr fun i => h (π.symm i)
  · rw [proj_map, proj_map]
    exact hc.2.2 _ _ fun h => hij (π.symm.injective h)

/-- The vertices of a face have pairwise distinct entries. -/
theorem IsFace.injective (hc : IsFace c) {w : Fin r → Fin (N + 1)} (hw : w ∈ c) :
    Function.Injective w := by
  intro i j hij
  by_contra hne
  refine disjoint_left.1 (hc.2.2 i j hne) (apply_mem_proj hw i) ?_
  rw [hij]
  exact apply_mem_proj hw j

/-- A face contains at most one point of each orbit. -/
theorem IsFace.tupAct_eq (hc : IsFace c) {w : Fin r → Fin (N + 1)} (hw : w ∈ c)
    {π : Equiv.Perm (Fin r)} (hπw : tupAct π w ∈ c) : tupAct π w = w := by
  have hsum : ∑ i, ((tupAct π w i : Fin (N + 1)) : ℕ) = ∑ i, (w i : ℕ) :=
    sum_tupAct π (fun i => (w i : ℕ))
  funext i
  rcases hc.2.1 _ hπw _ hw with h | h
  · exact Fin.ext ((sum_eq_sum_iff_of_le fun j _ => Fin.le_iff_val_le_val.1 (h j)).1 hsum i
      (mem_univ i))
  · exact Fin.ext ((sum_eq_sum_iff_of_le fun j _ => Fin.le_iff_val_le_val.1 (h j)).1 hsum.symm i
      (mem_univ i)).symm

/-- The action is free: only `π = 1` maps a face onto itself. -/
theorem IsFace.eq_one_of_map_eq (hc : IsFace c) {π : Equiv.Perm (Fin r)}
    (h : c.map (tupActEquiv π).toEmbedding = c) : π = 1 := by
  obtain ⟨w, hw⟩ := hc.1
  have hπw : tupAct π w ∈ c := by
    rw [← h]
    exact mem_map_of_mem _ hw
  have hfix := hc.tupAct_eq hw hπw
  have h1 : ∀ i, π.symm i = i := fun i => hc.injective hw (congrFun hfix i)
  refine Equiv.ext fun i => ?_
  have := h1 (π i)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- **Dimension bound.** A face of the deleted staircase complex of `(Δ_N)^r` has at most
`N + 2 - r` vertices: along the chain each step adds a new value to some projection, and the
projections are disjoint subsets of `Fin (N + 1)`. -/
theorem IsFace.card_add_le (hc : IsFace c) : c.card + r ≤ N + 2 := by
  classical
  let φ : (Fin r → Fin (N + 1)) → ℕ := fun w => ∑ i, ((proj c i).filter (· ≤ w i)).card
  have hlo : ∀ w ∈ c, r ≤ φ w := fun w hw => by
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ φ w := Finset.sum_le_sum fun i _ =>
        Finset.card_pos.2 ⟨w i, mem_filter.2 ⟨apply_mem_proj hw i, le_rfl⟩⟩
  have hup : ∀ w, φ w ≤ N + 1 := fun w => by
    calc φ w ≤ ∑ i, (proj c i).card := Finset.sum_le_sum fun i _ => card_filter_le _ _
      _ = (univ.biUnion (proj c)).card :=
        (card_biUnion fun i _ j _ hij => hc.2.2 i j hij).symm
      _ ≤ N + 1 := by simpa using card_le_univ (univ.biUnion (proj c))
  have hlt : ∀ w ∈ c, ∀ w' ∈ c, w ≤ w' → w ≠ w' → φ w < φ w' := by
    intro w hw w' hw' hle hne
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hsub : ∀ j, (proj c j).filter (· ≤ w j) ⊆ (proj c j).filter (· ≤ w' j) := by
      intro j v hv
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.trans (hle j)⟩
    refine Finset.sum_lt_sum (fun j _ => card_le_card (hsub j)) ⟨i, mem_univ _, card_lt_card ?_⟩
    refine (Finset.ssubset_iff_of_subset (hsub i)).2 ⟨w' i, ?_, fun h => ?_⟩
    · exact mem_filter.2 ⟨apply_mem_proj hw' i, le_rfl⟩
    · exact absurd (le_antisymm (hle i) (mem_filter.1 h).2) hi
  have hinj : Set.InjOn φ c := by
    intro w hw w' hw' h
    by_contra hne
    rcases hc.2.1 w hw w' hw' with hle | hle
    · exact (hlt w hw w' hw' hle hne).ne h
    · exact (hlt w' hw' w hw hle (Ne.symm hne)).ne h.symm
  have hcard := Finset.card_le_card_of_injOn φ (t := Icc r (N + 1))
    (fun w hw => mem_Icc.2 ⟨hlo w hw, hup w⟩) hinj
  obtain ⟨w, hw⟩ := hc.1
  have := hlo w hw
  have := hup w
  rw [Nat.card_Icc] at hcard
  omega

end Faces

/-- On the deleted product, `Θ(x)` lies in the realization of the deleted staircase complex. -/
theorem Theta_mem_realization (hr : 0 < r) {k : ℕ} {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ X r N k) : (fun w => Theta x w) ∈ Realization (faces r N) := by
  have hx0 : ∀ i v, 0 ≤ x i v := fun i v => (hx.1 i).1.1 v
  have hsum : ∑ w, Theta x w = 1 := sum_Theta hr hx0 fun i => (hx.1 i).1.2
  have hpos : ∀ w ∈ supp (fun w => Theta x w), 0 < Theta x w := fun w hw =>
    lt_of_le_of_ne Theta_nonneg (Ne.symm (mem_supp.1 hw))
  have hproj : ∀ i, proj (supp (fun w => Theta x w)) i ⊆ supp (x i) := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := mem_proj.1 hv
    exact mem_supp.2 (pos_of_Theta_pos (hpos w hw) i).ne'
  refine ⟨fun w => Theta_nonneg, hsum, ?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun w => Theta x w)
      (by rw [hsum]; exact one_ne_zero)
    exact ⟨w, mem_supp.2 hw⟩
  · intro w hw w' hw'
    by_cases heq : w = w'
    · exact Or.inl heq.le
    · exact isChain_Theta_pos hx0 (hpos w hw) (hpos w' hw') heq
  · exact (hx.2 i j hij).mono (hproj i) (hproj j)

end TopComb.Staircase

end
