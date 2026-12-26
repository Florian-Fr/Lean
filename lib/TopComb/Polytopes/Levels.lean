module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Pi

/-!
# Level sets of functions on finite sets

For `c : ι → ℝ` on a finite set, `levels c` is the chain of the sets `{i | c i ≤ t}` that are neither
empty nor everything. The function is a constant minus a combination of the indicator functions of
these sets with positive coefficients (`TopComb.Polytopes.exists_levels_decomposition`); the same for linear functionals on `ι → ℝ` is
`TopComb.Polytopes.exists_levels_functional`.
-/

@[expose] public section

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sets `{i | c i ≤ t}` other than the empty set and the whole set. -/
noncomputable def levels (c : ι → ℝ) : Finset (Finset ι) :=
  Finset.univ.filter fun A => A.Nonempty ∧ A ≠ Finset.univ ∧ ∀ i ∈ A, ∀ j ∉ A, c i < c j

theorem mem_levels {c : ι → ℝ} {A : Finset ι} :
    A ∈ levels c ↔ A.Nonempty ∧ A ≠ Finset.univ ∧ ∀ i ∈ A, ∀ j ∉ A, c i < c j := by
  simp [levels]

/-- The level sets form a chain. -/
theorem isChain_levels (c : ι → ℝ) : IsChain (· ⊆ ·) (levels c : Set (Finset ι)) := by
  intro A hA B hB _
  by_contra h
  rw [not_or, Finset.not_subset, Finset.not_subset] at h
  obtain ⟨⟨i, hiA, hiB⟩, j, hjB, hjA⟩ := h
  exact ((mem_levels.1 hA).2.2 i hiA j hjA).asymm ((mem_levels.1 hB).2.2 j hjB i hiB)

/-- **A function on a finite set is a constant minus a positive combination of the indicator functions
of its level sets.** -/
theorem exists_levels_decomposition (c : ι → ℝ) :
    ∃ (r : ℝ) (μ : Finset ι → ℝ), (∀ A ∈ levels c, 0 < μ A) ∧
      ∀ i, c i = r - ∑ A ∈ levels c, if i ∈ A then μ A else 0 := by
  induction hn : (levels c).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rcases (levels c).eq_empty_or_nonempty with h0 | hne
    · rcases isEmpty_or_nonempty ι with hι | hι
      · exact ⟨0, 0, by simp [h0], fun i => isEmptyElim i⟩
      · obtain ⟨m, -, hm⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
        refine ⟨c m, 0, by simp [h0], fun i => ?_⟩
        rw [h0, Finset.sum_empty, sub_zero]
        by_contra hi
        refine Finset.notMem_empty (Finset.univ.filter fun j => c j ≤ c m) (h0 ▸ mem_levels.2 ?_)
        refine ⟨⟨m, by simp⟩, fun h => hi (le_antisymm ?_ (hm i (Finset.mem_univ i))), ?_⟩
        · exact (Finset.mem_filter.1 (h.symm ▸ Finset.mem_univ i :
            i ∈ Finset.univ.filter fun j => c j ≤ c m)).2
        · intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hb
          exact ha.trans_lt hb
    · obtain ⟨A, hA, hmax⟩ := (levels c).exists_max_image Finset.card hne
      obtain ⟨hAne, hAu, hAlt⟩ := mem_levels.1 hA
      have hsub : ∀ B ∈ levels c, B ⊆ A := fun B hB => by
        rcases (isChain_levels c).total hB hA with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hmax B hB)).ge
      obtain ⟨a, ha, hamax⟩ := A.exists_max_image c hAne
      obtain ⟨b, hb, hbmin⟩ := (Finset.univ \ A).exists_min_image c (by
        rw [Finset.sdiff_nonempty]
        exact fun h => hAu (Finset.univ_subset_iff.1 h))
      have hbA : b ∉ A := (Finset.mem_sdiff.1 hb).2
      have hbmin' : ∀ j ∉ A, c b ≤ c j := fun j hj =>
        hbmin j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩)
      have hd : 0 < c b - c a := sub_pos.2 (hAlt a ha b hbA)
      have hconst : ∀ j ∉ A, c j = c b := by
        intro j hj
        by_contra hjb
        have hlt : c b < c j := lt_of_le_of_ne (hbmin' j hj) (Ne.symm hjb)
        have hB : Finset.univ.filter (fun i => c i ≤ c b) ∈ levels c := by
          refine mem_levels.2 ⟨⟨b, by simp⟩, fun h => ?_, ?_⟩
          · exact hlt.not_ge (Finset.mem_filter.1 (h.symm ▸ Finset.mem_univ j :
              j ∈ Finset.univ.filter fun i => c i ≤ c b)).2
          · intro i hi k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
            exact hi.trans_lt hk
        exact hbA (hsub _ hB (by simp))
      let c' : ι → ℝ := fun i => c i + if i ∈ A then c b - c a else 0
      have hcA : ∀ i ∈ A, c' i = c i + (c b - c a) := fun i hi => by simp [c', hi]
      have hcA' : ∀ i ∉ A, c' i = c i := fun i hi => by simp [c', hi]
      have hlev : levels c' = (levels c).erase A := by
        ext B
        rw [Finset.mem_erase, mem_levels, mem_levels]
        constructor
        · rintro ⟨hBne, hBu, hB⟩
          have hBA : B ⊆ A := by
            intro i hi
            by_contra hiA
            refine hBu (Finset.eq_univ_iff_forall.2 fun j => ?_)
            by_contra hj
            have h1 := hB i hi j hj
            rw [hcA' i hiA, hconst i hiA] at h1
            by_cases hjA : j ∈ A
            · rw [hcA j hjA] at h1
              linarith [hamax j hjA]
            · rw [hcA' j hjA, hconst j hjA] at h1
              exact h1.false
          refine ⟨?_, hBne, hBu, fun i hi j hj => ?_⟩
          · rintro rfl
            have h1 := hB a ha b hbA
            rw [hcA a ha, hcA' b hbA] at h1
            linarith
          · by_cases hjA : j ∈ A
            · have h1 := hB i hi j hj
              rw [hcA i (hBA hi), hcA j hjA] at h1
              linarith
            · exact hAlt i (hBA hi) j hjA
        · rintro ⟨hBA, hBne, hBu, hB⟩
          have hBs := hsub B (mem_levels.2 ⟨hBne, hBu, hB⟩)
          refine ⟨hBne, hBu, fun i hi j hj => ?_⟩
          by_cases hjA : j ∈ A
          · rw [hcA i (hBs hi), hcA j hjA]
            linarith [hB i hi j hj]
          · rw [hcA i (hBs hi), hcA' j hjA, hconst j hjA]
            obtain ⟨k, hkA, hkB⟩ := Finset.not_subset.1 fun h => hBA (Finset.Subset.antisymm hBs h)
            linarith [hB i hi k hkB, hamax k hkA]
      obtain ⟨r, μ, hμ, hc⟩ := ih _ (by
        rw [← hn, hlev]
        exact Finset.card_erase_lt_of_mem hA) c' rfl
      refine ⟨r, Function.update μ A (c b - c a), fun B hB => ?_, fun i => ?_⟩
      · by_cases hBA : B = A
        · rw [hBA, Function.update_self]
          exact hd
        · rw [Function.update_of_ne hBA]
          exact hμ B (hlev ▸ Finset.mem_erase.2 ⟨hBA, hB⟩)
      · have h1 := hc i
        rw [hlev] at h1
        rw [← Finset.add_sum_erase _ _ hA, Function.update_self]
        have h2 : ∑ B ∈ (levels c).erase A, (if i ∈ B then Function.update μ A (c b - c a) B else 0) =
            ∑ B ∈ (levels c).erase A, if i ∈ B then μ B else 0 :=
          Finset.sum_congr rfl fun B hB => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hB)]
        rw [h2]
        have h3 : c' i = c i + if i ∈ A then c b - c a else 0 := rfl
        linarith

/-- **Linear functionals and level sets**: with `c i = l (e_i)`, a linear functional `l` on `ι → ℝ` is a
multiple of the sum of the coordinates minus a positive combination of the sums over the level sets
of `c`. -/
theorem exists_levels_functional (l : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (r : ℝ) (μ : Finset ι → ℝ), (∀ A ∈ levels fun i => l (Pi.single i 1), 0 < μ A) ∧
      ∀ x, l x = r * ∑ i, x i - ∑ A ∈ levels fun i => l (Pi.single i 1), μ A * ∑ i ∈ A, x i := by
  obtain ⟨r, μ, hμ, hc⟩ := exists_levels_decomposition fun i => l (Pi.single i 1)
  refine ⟨r, μ, hμ, fun x => ?_⟩
  have h1 : l x = ∑ i, x i * l (Pi.single i 1) := by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ l x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have h2 : ∀ i, l (Pi.single i 1) =
      r - ∑ A ∈ levels fun i => l (Pi.single i 1), if i ∈ A then μ A else 0 := hc
  rw [h1, Finset.sum_congr rfl fun i _ => by rw [h2 i, mul_sub, Finset.mul_sum],
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end TopComb.Polytopes
