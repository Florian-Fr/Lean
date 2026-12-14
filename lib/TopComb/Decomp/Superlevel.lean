module

public import TopComb.Basic.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# The superlevel decomposition `λ_S` (Blueprint Lemma 4.1)

For `z : E → ℝ` and `S : Finset E` put `a_S(z) = max ({0} ∪ {z v | v ∉ S})`,
`b_S(z) = min_{v ∈ S} z v` and `λ_S(z) = |S| (b_S(z) - a_S(z))₊`. For `z ≥ 0` these are the
coordinates of `z` in the barycentric subdivision: the sets `S` with `λ_S(z) > 0` form a chain of
superlevel sets of `z`, and `∑_S λ_S(z) = ∑_v z v`.

The formulas are global: `λ_S` is continuous on all of `ℝ^E`. For `S = ∅` we put
`b_∅ = 0`; this is harmless since `λ_∅ = 0` because of the factor `|S|`.

The sum formula (d) is proved with Lebesgue measure: `λ_S(z) = |S| μ[a_S, b_S)`, the intervals
`[a_S, b_S)` are pairwise disjoint, and those with `v ∈ S` tile `[0, z v)`.
-/

noncomputable section

open Finset MeasureTheory

namespace TopComb

variable {E F : Type*}

/-- `b_S(z) = min_{v ∈ S} z v`, with the convention `b_∅(z) = 0` (Blueprint Lemma 4.1). -/
def bS (z : E → ℝ) (S : Finset E) : ℝ :=
  if h : S.Nonempty then S.inf' h z else 0

section bS

variable {z : E → ℝ} {S : Finset E} {c : ℝ} {v : E}

theorem bS_of_nonempty (hS : S.Nonempty) : bS z S = S.inf' hS z := by
  simp [bS, hS]

theorem le_bS_iff (hS : S.Nonempty) : c ≤ bS z S ↔ ∀ v ∈ S, c ≤ z v := by
  rw [bS_of_nonempty hS, le_inf'_iff]

theorem lt_bS_iff (hS : S.Nonempty) : c < bS z S ↔ ∀ v ∈ S, c < z v := by
  rw [bS_of_nonempty hS, lt_inf'_iff]

theorem bS_le (hv : v ∈ S) : bS z S ≤ z v :=
  (le_bS_iff ⟨v, hv⟩).1 le_rfl v hv

theorem continuous_bS (S : Finset E) : Continuous fun z : E → ℝ => bS z S := by
  unfold bS
  split_ifs with hS
  · exact Continuous.finset_inf'_apply hS fun v _ => continuous_apply v
  · exact continuous_const

theorem bS_smul (hc : 0 ≤ c) (z : E → ℝ) (S : Finset E) : bS (c • z) S = c * bS z S := by
  unfold bS
  split_ifs with hS
  · rw [apply_inf'_eq_inf'_comp hS (c * ·) fun x y => mul_min_of_nonneg x y hc]
    rfl
  · simp

theorem bS_relabel (e : E ≃ F) (z : E → ℝ) (S : Finset E) :
    bS (z ∘ e.symm) (S.map e.toEmbedding) = bS z S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [bS]
  refine eq_of_forall_le_iff fun c => ?_
  rw [le_bS_iff hS, le_bS_iff hS.map]
  simp only [mem_map_equiv, Function.comp_apply]
  exact (e.forall_congr_left (p := fun v => v ∈ S → c ≤ z v)).symm

end bS

variable [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- `a_S(z) = max ({0} ∪ {z v | v ∉ S})` (Blueprint Lemma 4.1). -/
def aS (z : E → ℝ) (S : Finset E) : ℝ :=
  Sᶜ.fold max 0 z

/-- `λ_S(z) = |S| (b_S(z) - a_S(z))₊` (Blueprint Lemma 4.1). -/
def lam (z : E → ℝ) (S : Finset E) : ℝ :=
  S.card * max (bS z S - aS z S) 0

variable {z : E → ℝ} {S T : Finset E} {c : ℝ} {v : E}

/-! ### Basic API for `a_S` and `b_S` -/

theorem aS_le_iff : aS z S ≤ c ↔ 0 ≤ c ∧ ∀ v ∉ S, z v ≤ c := by
  simp [aS, fold_max_le]

theorem aS_nonneg : 0 ≤ aS z S :=
  (aS_le_iff.1 le_rfl).1

theorem le_aS (hv : v ∉ S) : z v ≤ aS z S :=
  (aS_le_iff.1 le_rfl).2 v hv

/-! ### Basic API for `λ_S` -/

theorem lam_nonneg : 0 ≤ lam z S :=
  mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

@[simp] theorem lam_empty : lam z ∅ = 0 := by
  simp [lam]

theorem lam_pos_iff : 0 < lam z S ↔ S.Nonempty ∧ aS z S < bS z S := by
  simp [lam, mul_pos_iff, card_pos, sub_pos]

theorem lam_eq_volume : lam z S = S.card * volume.real (Set.Ico (aS z S) (bS z S)) := by
  rw [Real.volume_real_Ico, lam]

/-! ### (a) Continuity, homogeneity, relabeling -/

/-- A finite `max`-fold of continuous functions is continuous. -/
private theorem continuous_fold_max {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (b : ℝ)
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x => s.fold max b (f · x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih => simpa only [fold_insert ha] using (hf a).max ih

theorem continuous_aS (S : Finset E) : Continuous fun z : E → ℝ => aS z S :=
  continuous_fold_max Sᶜ 0 fun v => continuous_apply v

/-- Blueprint Lemma 4.1(a): `λ_S` is continuous on `ℝ^E`. -/
theorem continuous_lam (S : Finset E) : Continuous fun z : E → ℝ => lam z S :=
  continuous_const.mul (((continuous_bS S).sub (continuous_aS S)).max continuous_const)

theorem aS_smul (hc : 0 ≤ c) (z : E → ℝ) (S : Finset E) : aS (c • z) S = c * aS z S := by
  have h := fold_hom (s := Sᶜ) (op := max) (op' := max) (b := 0) (f := z) (m := (c * ·))
    fun x y => mul_max_of_nonneg x y hc
  simpa [aS] using h

/-- Blueprint Lemma 4.1(a): `λ_S` is positively homogeneous. -/
theorem lam_smul (hc : 0 ≤ c) (z : E → ℝ) (S : Finset E) : lam (c • z) S = c * lam z S := by
  rw [lam, lam, aS_smul hc, bS_smul hc, ← mul_sub, ← mul_zero c, ← mul_max_of_nonneg _ _ hc,
    mul_zero]
  ring

theorem aS_relabel (e : E ≃ F) (z : E → ℝ) (S : Finset E) :
    aS (z ∘ e.symm) (S.map e.toEmbedding) = aS z S := by
  refine eq_of_forall_ge_iff fun c => ?_
  simp only [aS_le_iff, mem_map_equiv, Function.comp_apply]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => h _ hv⟩
  simpa using h (e v) (by simpa using hv)

/-- Blueprint Lemma 4.1(a): relabeling the ground set permutes the `λ_S`. -/
theorem lam_relabel (e : E ≃ F) (z : E → ℝ) (S : Finset E) :
    lam (z ∘ e.symm) (S.map e.toEmbedding) = lam z S := by
  rw [lam, lam, aS_relabel, bS_relabel, card_map]

/-! ### The key claim: `[a_S, b_S)` consists of the levels `c` with `{z > c} = S` -/

/-- Blueprint Lemma 4.1(b) and the key claim (⇒): if `c ∈ [a_S, b_S)`, then
`S = {v | z v > c}`. This holds for every `z` and `S`; when `λ_S(z) = 0` it is vacuous. -/
theorem superlevel_eq_of_mem_Ico (hc : c ∈ Set.Ico (aS z S) (bS z S)) :
    univ.filter (fun v => c < z v) = S := by
  ext v
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hv => ?_, fun hv => hc.2.trans_le (bS_le hv)⟩
  by_contra hvS
  exact (le_aS hvS).not_gt (hc.1.trans_lt hv)

theorem mem_Ico_of_superlevel_eq (hc : 0 ≤ c) (hS : S.Nonempty)
    (h : univ.filter (fun v => c < z v) = S) : c ∈ Set.Ico (aS z S) (bS z S) := by
  refine ⟨aS_le_iff.2 ⟨hc, fun v hv => ?_⟩, (lt_bS_iff hS).2 fun v hv => ?_⟩
  · by_contra hlt
    exact hv (h ▸ by simpa using lt_of_not_ge hlt)
  · rw [← h] at hv
    simpa using hv

/-- The key claim of Blueprint Lemma 4.1: for `c ≥ 0` and `S ≠ ∅`,
`c ∈ [a_S, b_S) ↔ {v | z v > c} = S`. -/
theorem mem_Ico_iff_superlevel_eq (hc : 0 ≤ c) (hS : S.Nonempty) :
    c ∈ Set.Ico (aS z S) (bS z S) ↔ univ.filter (fun v => c < z v) = S :=
  ⟨superlevel_eq_of_mem_Ico, mem_Ico_of_superlevel_eq hc hS⟩

/-! ### (b), (c), (e) -/

/-- The sets with `λ_S(z) > 0` are exactly the nonempty superlevel sets `{z > c}`, `c ≥ 0`. -/
theorem lam_pos_iff_exists :
    0 < lam z S ↔ S.Nonempty ∧ ∃ c, 0 ≤ c ∧ univ.filter (fun v => c < z v) = S := by
  refine ⟨fun h => ⟨(lam_pos_iff.1 h).1, aS z S, aS_nonneg,
    superlevel_eq_of_mem_Ico ⟨le_rfl, (lam_pos_iff.1 h).2⟩⟩, fun ⟨hS, c, hc, h⟩ => ?_⟩
  have hc' := mem_Ico_of_superlevel_eq hc hS h
  exact lam_pos_iff.2 ⟨hS, hc'.1.trans_lt hc'.2⟩

/-- Blueprint Lemma 4.1(b): if `λ_S(z) > 0`, then `S ⊆ supp z` (for every `z`). -/
theorem subset_supp_of_lam_pos (h : 0 < lam z S) : S ⊆ supp z := by
  obtain ⟨hS, hab⟩ := lam_pos_iff.1 h
  intro v hv
  rw [mem_supp]
  exact ((aS_nonneg.trans_lt hab).trans_le (bS_le hv)).ne'

/-- Blueprint Lemma 4.1(c): the sets `S` with `λ_S(z) > 0` form a chain under inclusion. -/
theorem isChain_lam_pos (z : E → ℝ) : IsChain (· ⊆ ·) {S : Finset E | 0 < lam z S} := by
  intro S hS T hT _
  have hS' := superlevel_eq_of_mem_Ico (z := z) ⟨le_rfl, (lam_pos_iff.1 hS).2⟩
  have hT' := superlevel_eq_of_mem_Ico (z := z) ⟨le_rfl, (lam_pos_iff.1 hT).2⟩
  rcases le_total (aS z S) (aS z T) with h | h
  · right
    rw [← hS', ← hT']
    exact monotone_filter_right _ fun v _ hv => h.trans_lt hv
  · left
    rw [← hS', ← hT']
    exact monotone_filter_right _ fun v _ hv => h.trans_lt hv

/-- Blueprint Lemma 4.1(e): for `z ≥ 0`, `z ≠ 0`, the support carries positive weight. -/
theorem lam_supp_pos (hz : ∀ v, 0 ≤ z v) (hz0 : z ≠ 0) : 0 < lam z (supp z) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hz0
  have hS : (supp z).Nonempty := ⟨v, mem_supp.2 hv⟩
  have ha : aS z (supp z) = 0 :=
    le_antisymm (aS_le_iff.2 ⟨le_rfl, fun u hu => (notMem_supp.1 hu).le⟩) aS_nonneg
  refine lam_pos_iff.2 ⟨hS, ha ▸ (lt_bS_iff hS).2 fun u hu => ?_⟩
  exact (hz u).lt_of_ne (mem_supp.1 hu).symm

/-! ### (d) The sum formula -/

/-- For `z ≥ 0` and each `v`, the intervals `[a_S, b_S)` with `v ∈ S` tile `[0, z v)`. -/
theorem sum_volume_Ico_aS_bS (hz : ∀ v, 0 ≤ z v) (v : E) :
    ∑ S ∈ univ.filter (fun S : Finset E => v ∈ S), volume.real (Set.Ico (aS z S) (bS z S)) =
      z v := by
  rw [← measureReal_biUnion_finset (f := fun S => Set.Ico (aS z S) (bS z S))
    (h := fun _ _ => measure_Ico_lt_top.ne)]
  · have hU : (⋃ S ∈ univ.filter (fun S : Finset E => v ∈ S), Set.Ico (aS z S) (bS z S)) =
        Set.Ico 0 (z v) := by
      ext c
      simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨S, hvS, hc⟩
        exact ⟨aS_nonneg.trans hc.1, hc.2.trans_le (bS_le hvS)⟩
      · rintro ⟨hc0, hcv⟩
        have hv : v ∈ univ.filter (fun u => c < z u) := by simpa using hcv
        exact ⟨_, hv, mem_Ico_of_superlevel_eq hc0 ⟨v, hv⟩ rfl⟩
    rw [hU, Real.volume_real_Ico_of_le (hz v), sub_zero]
  · intro S _ T _ hST
    exact Set.disjoint_left.2 fun c hcS hcT =>
      hST ((superlevel_eq_of_mem_Ico hcS).symm.trans (superlevel_eq_of_mem_Ico hcT))
  · exact fun _ _ => measurableSet_Ico

/-- Blueprint Lemma 4.1(d): for `z ≥ 0`, `∑_S λ_S(z) = ∑_v z v`. -/
theorem sum_lam (hz : ∀ v, 0 ≤ z v) : ∑ S, lam z S = ∑ v, z v := by
  have h1 : ∀ S : Finset E, lam z S =
      ∑ v, if v ∈ S then volume.real (Set.Ico (aS z S) (bS z S)) else 0 := by
    intro S
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, lam_eq_volume]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_volume_Ico_aS_bS hz v, sum_filter]

/-- The barycentric identity `z = ∑_S λ_S(z) 𝟙_S / |S|` of Blueprint Lemma 4.1, at `v`. -/
theorem sum_lam_div_card (hz : ∀ v, 0 ≤ z v) (v : E) :
    ∑ S ∈ univ.filter (fun S : Finset E => v ∈ S), lam z S / S.card = z v := by
  rw [← sum_volume_Ico_aS_bS hz v]
  refine sum_congr rfl fun S hS => ?_
  have hS : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.1 hS).2)
  rw [lam_eq_volume, mul_div_cancel_left₀ _ hS]

/-- Blueprint Lemma 4.1(d), summing over nonempty `S` only. -/
theorem sum_lam_nonempty (hz : ∀ v, 0 ≤ z v) :
    ∑ S ∈ univ.filter (fun S : Finset E => S.Nonempty), lam z S = ∑ v, z v := by
  rw [← sum_lam hz, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · rfl
  · rw [not_nonempty_iff_eq_empty.1 hS, lam_empty]

end TopComb

end
