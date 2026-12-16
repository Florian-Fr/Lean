module

public import TopComb.Dimension.FreeAction
public import Mathlib.Topology.Algebra.Monoid

/-!
# The genus of a free action on a space of finite covering dimension

`TopComb.GroupGenus.genusLE_succ_of_coveringDimLE`: a free continuous action of a finite group on a
paracompact Hausdorff space of covering dimension at most `n` is covered by the translates of
`n + 1` open slices. See `TopComb.Dimension.FreeAction` for the outline; this file contains the
colouring by an invariant partition of unity (`genusLE_of_invariant_cover`) and the assembly.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb.GroupGenus

variable {G : Type*} [Group G] [Finite G] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- **Colouring an invariant cover.** If an invariant, locally finite open cover `W` of a
paracompact Hausdorff space has order at most `n + 1` and every `W s` lies in the saturation of an
open slice `v s`, then the space is covered by the translates of `n + 1` open slices. -/
theorem genusLE_of_invariant_cover [ParacompactSpace Y] [T2Space Y] {n : ℕ} {S : Type*}
    (v : S → Set Y) (hv : ∀ s, IsOpenSlice G (v s)) (W : S → Set Y) (hWo : ∀ s, IsOpen (W s))
    (hWi : ∀ s, IsInv G (W s)) (hWv : ∀ s, W s ⊆ sat G (v s)) (hWlf : LocallyFinite W)
    (hWc : ⋃ s, W s = univ) (hWord : ∀ y, {s | y ∈ W s}.encard ≤ n + 1) :
    GenusLE G Y (n + 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (by rw [hWc])
  -- an invariant partition of unity, up to the factor `|G|`
  let φ : S → Y → ℝ := fun s y => ∑ g : G, f s (g • y)
  have hφc : ∀ s, Continuous (φ s) := fun s =>
    continuous_finsetSum _ fun g _ => (f s).continuous.comp (continuous_const_smul g)
  have hφinv : ∀ s (h : G) y, φ s (h • y) = φ s y := fun s h y => by
    simp only [φ, ← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl
  have hφW : ∀ s y, φ s y ≠ 0 → y ∈ W s := fun s y hne => by
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hWi s).smul_mem_iff g |>.1 (hf s (subset_tsupport _ hg))
  have hφpos : ∀ y, ∃ s, 0 < φ s y := fun y => by
    obtain ⟨s, hs⟩ := f.exists_pos (mem_univ y)
    refine ⟨s, lt_of_lt_of_le (by simpa using hs) (Finset.single_le_sum
      (f := fun g : G => f s (g • y)) (fun g _ => f.nonneg s (g • y)) (Finset.mem_univ 1))⟩
  -- the sets `O σ`
  let O : Finset S → Set Y := fun σ =>
    {y | ∀ j ∈ σ, 0 < φ j y ∧ ∀ k, k ∉ σ → φ k y < φ j y}
  have hOinv : ∀ σ, IsInv G (O σ) := fun σ g y hy j hj => by
    simp only [O, mem_ofPred_eq, hφinv] at hy ⊢
    exact hy j hj
  have hOW : ∀ σ j, j ∈ σ → O σ ⊆ W j := fun σ j hj y hy => hφW j y (hy j hj).1.ne'
  have hOdisj : ∀ σ σ' : Finset S, σ.card = σ'.card → ∀ y, y ∈ O σ → y ∈ O σ' → σ = σ' := by
    intro σ σ' hc y hy hy'
    by_contra hne
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ σ, j ∉ σ' := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_of_subset_of_card_le h hc.ge)
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ σ', k ∉ σ := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_of_subset_of_card_le h hc.le).symm
    exact lt_asymm ((hy j hj).2 k hk') ((hy' k hk).2 j hj')
  have hOopen : ∀ σ, IsOpen (O σ) := fun σ => isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨N, hN, hfin⟩ := hWlf y
    let T := hfin.toFinset
    have key : N ∩ ⋂ j ∈ σ, ({z | 0 < φ j z} ∩
        ⋂ k ∈ T, {z | k ∈ σ ∨ φ k z < φ j z}) ∈ 𝓝 y := by
      refine inter_mem hN ((biInter_finset_mem σ).2 fun j hj => inter_mem
        ((isOpen_lt continuous_const (hφc j)).mem_nhds (hy j hj).1)
        ((biInter_finset_mem T).2 fun k _ => ?_))
      by_cases hkσ : k ∈ σ
      · simp [hkσ]
      · have : {z | k ∈ σ ∨ φ k z < φ j z} = {z | φ k z < φ j z} := by simp [hkσ]
        rw [this]
        exact (isOpen_lt (hφc k) (hφc j)).mem_nhds ((hy j hj).2 k hkσ)
    refine mem_of_superset key fun z hz j hj => ⟨?_, fun k hk => ?_⟩
    · exact (mem_iInter₂.1 hz.2 j hj).1
    · by_cases hkT : k ∈ T
      · exact ((mem_iInter₂.1 (mem_iInter₂.1 hz.2 j hj).2 k hkT)).resolve_left hk
      · have h0 : φ k z = 0 := by
          by_contra h0
          exact hkT (hfin.mem_toFinset.2 ⟨z, hφW k z h0, hz.1⟩)
        rw [h0]
        exact (mem_iInter₂.1 hz.2 j hj).1
  have hOcov : ∀ y, ∃ σ : Finset S, 1 ≤ σ.card ∧ σ.card ≤ n + 1 ∧ y ∈ O σ := by
    intro y
    obtain ⟨N, hN, hfin⟩ := hWlf y
    have hfy : {s | φ s y ≠ 0}.Finite :=
      hfin.subset fun s hs => ⟨y, hφW s y hs, mem_of_mem_nhds hN⟩
    let Tf := hfy.toFinset
    obtain ⟨s₀, hs₀⟩ := hφpos y
    have hs₀T : s₀ ∈ Tf := hfy.mem_toFinset.2 hs₀.ne'
    have hne : Tf.Nonempty := ⟨s₀, hs₀T⟩
    let M := Tf.sup' hne fun s => φ s y
    have hMpos : 0 < M := lt_of_lt_of_le hs₀ (Finset.le_sup' (fun s => φ s y) hs₀T)
    let σ := Tf.filter fun s => φ s y = M
    obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup' hne fun s => φ s y
    have hiσ : i ∈ σ := Finset.mem_filter.2 ⟨hi, hiM.symm⟩
    have hyO : y ∈ O σ := by
      intro j hj
      have hjM : φ j y = M := (Finset.mem_filter.1 hj).2
      refine ⟨hjM ▸ hMpos, fun k hk => ?_⟩
      rw [hjM]
      by_cases hkT : k ∈ Tf
      · refine lt_of_le_of_ne (Finset.le_sup' (fun s => φ s y) hkT) fun h => hk ?_
        exact Finset.mem_filter.2 ⟨hkT, h⟩
      · have : φ k y = 0 := by
          by_contra h0
          exact hkT (hfy.mem_toFinset.2 h0)
        rw [this]
        exact hMpos
    refine ⟨σ, Finset.card_pos.2 ⟨i, hiσ⟩, ?_, hyO⟩
    have hsub : (σ : Set S) ⊆ {s | y ∈ W s} := fun j hj => hOW σ j hj hyO
    have := (encard_le_encard hsub).trans (hWord y)
    rw [encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  -- the slices
  let pick : ∀ σ : Finset S, σ.Nonempty → S := fun σ h => Classical.choose h
  have hpick : ∀ σ h, pick σ h ∈ σ := fun σ h => Classical.choose_spec h
  let Sl : Fin (n + 1) → Set Y := fun c =>
    ⋃ (σ : Finset S) (h : σ.card = c.1 + 1),
      v (pick σ (Finset.card_pos.1 (by omega))) ∩ O σ
  refine ⟨Sl, fun c => ⟨isOpen_iUnion fun σ => isOpen_iUnion fun h =>
    (hv _).1.inter (hOopen σ), fun g y hy hgy => ?_⟩, fun x => ?_⟩
  · obtain ⟨σ, h, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨σ', h', hgy⟩ := mem_iUnion₂.1 hgy
    have hyO' : y ∈ O σ' := (hOinv σ').smul_mem_iff g |>.1 hgy.2
    obtain rfl := hOdisj σ σ' (h.trans h'.symm) y hy.2 hyO'
    exact (hv _).2 g y hy.1 hgy.1
  · obtain ⟨σ, h1, hcard, hx⟩ := hOcov x
    have hσ : σ.Nonempty := Finset.card_pos.1 h1
    obtain ⟨g, hg⟩ := mem_sat.1 (hWv _ (hOW σ (pick σ hσ) (hpick σ hσ) hx))
    refine ⟨⟨σ.card - 1, by omega⟩, g, mem_iUnion₂.2 ⟨σ, by simp only; omega, hg, ?_⟩⟩
    exact hOinv σ g x hx

/-- **The genus of a free action on a space of finite covering dimension.** A free continuous
action of a finite group on a paracompact Hausdorff space `Y` with `dim Y ≤ n` is covered by the
translates of `n + 1` open slices. -/
theorem genusLE_succ_of_coveringDimLE [ParacompactSpace Y] [T2Space Y]
    (hfree : IsFreeAction G Y) {n : ℕ} (hdim : CoveringDimLE Y n) : GenusLE G Y (n + 1) := by
  classical
  -- a locally finite cover by open slices
  choose V₀ hV₀ hyV₀ using exists_isOpenSlice_mem hfree
  obtain ⟨v, hvo, hvc, hvlf, hvsub⟩ := precise_refinement V₀ (fun y => (hV₀ y).1)
    (eq_univ_of_forall fun y => mem_iUnion.2 ⟨y, hyV₀ y⟩)
  have hv : ∀ s, IsOpenSlice G (v s) := fun s =>
    ⟨hvo s, fun g y hy hgy => (hV₀ s).2 g y (hvsub s hy) (hvsub s hgy)⟩
  let U : Y → Set Y := fun s => sat G (v s)
  have hUlf : LocallyFinite U := locallyFinite_sat hvlf
  have hUo : ∀ s, IsOpen (U s) := fun s => isOpen_sat (hvo s)
  have hUi : ∀ s, IsInv G (U s) := fun s g y hy => smul_mem_sat g hy
  have hUc : ⋃ s, U s = univ := eq_univ_of_subset (iUnion_mono fun s => subset_sat (v s)) hvc
  -- small open sets, each meeting finitely many `U s` and contained in some `v s`
  have hsmall : ∀ y, ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ {s | (U s ∩ N).Nonempty}.Finite ∧
      ∃ s, N ⊆ v s := fun y => by
    obtain ⟨N, hN, hfin⟩ := hUlf y
    obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.1 hN
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hvc ▸ mem_univ y)
    exact ⟨N' ∩ v s, hN'o.inter (hvo s), ⟨hyN', hs⟩,
      hfin.subset fun t ⟨z, hz, hzN⟩ => ⟨z, hz, hN'N hzN.1⟩, s, inter_subset_right⟩
  choose N hNo hyN hNfin s₀ hNs₀ using hsmall
  obtain ⟨v', hv'o, hv'c, hv'lf, hv'sub⟩ := precise_refinement N hNo
    (eq_univ_of_forall fun y => mem_iUnion.2 ⟨y, hyN y⟩)
  obtain ⟨C, hCc, hCcl, hCsub⟩ := exists_subset_iUnion_closed_subset isClosed_univ hv'o
    (fun y _ => hv'lf.point_finite y) (by rw [hv'c])
  have hCs : ∀ t (g : G) c, c ∈ C t → g • c ∈ C t → g = 1 := fun t g c hc hgc =>
    (hv (s₀ t)).2 g c (hNs₀ t (hv'sub t (hCsub t hc))) (hNs₀ t (hv'sub t (hCsub t hgc)))
  let D : Y → Set Y := fun t => sat G (C t)
  have hDlf : LocallyFinite D :=
    (locallyFinite_sat hv'lf).subset fun t => iUnion_mono fun g => preimage_mono (hCsub t)
  have hDc : ⋃ t, D t = univ :=
    eq_univ_of_subset (iUnion_mono fun t => subset_sat (C t)) (univ_subset_iff.1 hCc)
  obtain ⟨W, hWo, hWU, hWi, hWc, hWord⟩ := exists_shrinking_of_locallyFinite_steps U hUo hUc D
    hDlf hDc (IsInv G) hUi
    (fun A B hA hB g y hy => ⟨hA g y hy.1, fun h => hy.2 (hB.smul_mem_iff g |>.1 h)⟩)
    (fun A hA g y hy => by
      obtain ⟨t, ht⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨t, hA t g y ht⟩)
    (fun g y hy => hy.elim) (n + 1)
    (fun t U' hU'o hU'U hU'i hU'c => exists_invariant_step hdim (hCcl t) (hCs t) U' hU'o hU'i
      hU'c ((hNfin t).subset fun s ⟨z, hz, hzC⟩ =>
        ⟨z, hU'U s hz, hv'sub t (hCsub t hzC)⟩))
  exact genusLE_of_invariant_cover v hv W hWo hWi hWU (hUlf.subset hWU) hWc hWord

end TopComb.GroupGenus
