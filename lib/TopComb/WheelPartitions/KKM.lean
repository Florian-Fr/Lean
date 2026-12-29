module

public import TopComb.FairDivision.KKM

/-!
# Prescribed masses by KKM

Sections 2 and 3 of McCourt, McGinnis and Zerbib, arXiv:2612.18899.
Closing the sets where individual masses reach their targets permits
working directly on the open simplex. At a boundary point only the
mass of a vanishing coordinate needs to be controlled.
-/

@[expose] public section

open Set Filter TopComb.FairDivision
open scoped Topology

namespace TopComb.WheelPartitions

/-- Positive mass vectors summing to one. -/
def positive (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem cover_point (C : ι → Set (ι → ℝ)) (hc : ∀ i, IsClosed (C i))
    (hcov : ∀ x ∈ simplex ι, ∃ i, x ∈ C i ∧ 0 < x i) :
    ∃ x ∈ simplex ι, ∀ i, x ∈ C i := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e := Fintype.equivFinOfCardEq hn
  let g (y : Fin (n + 1) → ℝ) : ι → ℝ := fun i => y (e i)
  have hg : Continuous g := continuous_pi fun i => continuous_apply (e i)
  have hmem : ∀ y ∈ simplex (Fin (n + 1)), g y ∈ simplex ι :=
    fun y hy => ⟨fun i => hy.1 _, (e.sum_comp y).trans hy.2⟩
  let B (j : Fin (n + 1)) := g ⁻¹' C (e.symm j)
  have hb : IsKKMCover B := by
    apply (isKKMCover_iff _).mpr
    refine ⟨fun j => (hc _).preimage hg, fun y hy => ?_⟩
    obtain ⟨i, hi, hp⟩ := hcov _ (hmem y hy)
    exact ⟨e i, by simpa [B] using hi, hp⟩
  obtain ⟨y, hy, p, h⟩ := colorful_kkm (fun _ => B) fun _ => hb
  refine ⟨g y, hmem _ hy, fun i => ?_⟩
  simpa [B] using h (p.symm (e i))

omit [Nonempty ι] in
theorem closure_positive {a x : ι → ℝ} (ha : a ∈ positive ι) (hx : x ∈ simplex ι) :
    x ∈ closure (positive ι) := by
  let f := fun t : ℝ => (1 - t) • x + t • a
  have h : Continuous f := by unfold f; fun_prop
  have he : f 0 = x := by simp [f]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := f)
    (he ▸ h.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t < 1 := ht'
  have hm := convex_simplex ι hx (show a ∈ simplex ι from
    ⟨fun i => (ha.1 i).le, ha.2⟩) (sub_nonneg.mpr ht₁.le) ht₀.le (sub_add_cancel _ _)
  exact ⟨fun i => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁.le) (hx.1 i))
    (mul_pos ht₀ (ha.1 i)), hm.2⟩

/-- The KKM step of Theorems 1.2 and 1.3 of arXiv:2612.18899. -/
theorem prescribe (f : (ι → ℝ) → ι → ℝ) (hcont : ContinuousOn f (positive ι))
    (hsum : ∀ x ∈ positive ι, ∑ i, f x i = 1) (a : ι → ℝ) (ha : a ∈ positive ι)
    (hsmall : ∀ i x, x ∈ simplex ι → x i = 0 → ∀ᶠ y in 𝓝[positive ι] x, f y i < a i) :
    ∃ x ∈ positive ι, f x = a := by
  let C := fun i => closure {y ∈ positive ι | a i ≤ f y i}
  have hit (i : ι) (x : ι → ℝ) (hx : x ∈ C i)
      (he : ∀ᶠ y in 𝓝[positive ι] x, f y i < a i) : False := by
    have hf := mem_closure_iff_frequently.mp hx
    obtain ⟨_, ⟨hy, hle⟩, hlt⟩ := (hf.and_eventually (eventually_nhdsWithin_iff.mp he)).exists
    exact hle.not_gt (hlt hy)
  have hp (x : ι → ℝ) (hx : x ∈ simplex ι) (i : ι) (hi : x ∈ C i) : 0 < x i :=
    lt_of_le_of_ne (hx.1 i) fun he => hit i x hi (hsmall i x hx he.symm)
  have hc : positive ι ⊆ ⋃ i, C i := by
    intro y hy
    have : ∃ i, a i ≤ f y i := by
      by_contra! hn
      exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)).ne
        ((hsum y hy).trans ha.2.symm)
    obtain ⟨i, hi⟩ := this
    exact mem_iUnion.mpr ⟨i, subset_closure ⟨hy, hi⟩⟩
  obtain ⟨x, hx, hall⟩ := cover_point C (fun _ => isClosed_closure) (by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (closure_minimal hc (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
        (closure_positive ha hx))
    exact ⟨i, hi, hp x hx i hi⟩)
  have hx' : x ∈ positive ι := ⟨fun i => hp x hx i (hall i), hx.2⟩
  have hle (i : ι) : a i ≤ f x i := by
    by_contra! hlt
    exact hit i x (hall i) ((continuousOn_pi.mp hcont i x hx').eventually
      (gt_mem_nhds hlt))
  refine ⟨x, hx', funext fun i => (hle i).eq_or_lt.elim Eq.symm fun hlt => ?_⟩
  exact ((Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩).ne
    (ha.2.trans (hsum x hx').symm)).elim

end TopComb.WheelPartitions
