module

public import TopComb.AntichainCutsets.MaximalChains

/-!
# Antichain cutsets of strongly connected posets

An *antichain cutset* of a poset is a set that meets each maximal chain in exactly one element. A
poset is *strongly connected* if any two maximal chains are joined by a finite sequence of maximal
chains in which the symmetric difference of neighbours has two elements, and *pairwise-locally
strongly connected* if any two elements lie in a strongly connected interval.

* `IsStronglyConnected.eq_or_disjoint`: **two distinct antichain cutsets of a strongly connected
  poset are disjoint** (S. Foldes and R. Woodroofe).
* `IsPairwiseLocallyStronglyConnected.eq_or_disjoint`: the same for pairwise-locally strongly
  connected posets.
* `IsGrading`: gradings with values in a total order `R`; `IsLevelSet`: the level sets.
* `IsStronglyConnected.isAntichainCutset_iff`,
  `IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff`: **if such a poset has a grading, its
  antichain cutsets are exactly the level sets.**

## References

* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
* I. Rival, N. Zaguia, *Antichain cutsets*, Order 1 (1985), 235–247.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {P R : Type*} [PartialOrder P] [LinearOrder R] {A B : Set P}

/-! ### Definitions -/

/-- **Antichain cutsets**: sets that meet each maximal chain in exactly one element. -/
def IsAntichainCutset (A : Set P) : Prop :=
  ∀ c : Set P, IsMaxChain (· ≤ ·) c → ∃! x, x ∈ c ∧ x ∈ A

variable (P) in
/-- **Strongly connected posets.** Any two maximal chains are joined by a finite sequence of maximal
chains in which the symmetric difference of neighbours has cardinality two. -/
def IsStronglyConnected : Prop :=
  IsExchangeConnected {c : Set P | IsMaxChain (· ≤ ·) c}

variable (P) in
/-- Posets in which every interval `[a, b]` is strongly connected. -/
def IsLocallyStronglyConnected : Prop :=
  ∀ a b : P, a ≤ b → IsStronglyConnected (Icc a b)

variable (P) in
/-- **Pairwise-locally strongly connected posets**: any two elements lie in a strongly connected
interval. -/
def IsPairwiseLocallyStronglyConnected : Prop :=
  ∀ x y : P, ∃ a b, x ∈ Icc a b ∧ y ∈ Icc a b ∧ IsStronglyConnected (Icc a b)

/-- **`R`-gradings.** A map to a total order `R` that restricts to an isomorphism onto `R` on every
maximal chain. -/
def IsGrading (ρ : P → R) : Prop :=
  ∀ c : Set P, IsMaxChain (· ≤ ·) c → StrictMonoOn ρ c ∧ ρ '' c = univ

/-- **Level sets** of a grading: the nonempty sets `{x | ρ x = r}`. -/
def IsLevelSet (ρ : P → R) (A : Set P) : Prop :=
  A.Nonempty ∧ ∃ r, A = {x | ρ x = r}

/-! ### Intervals -/

/-- Strong connectivity of a subset in terms of its maximal chains as subsets of the poset. -/
theorem isStronglyConnected_coe_iff {S : Set P} :
    IsStronglyConnected S ↔ IsExchangeConnected (maxChainsIn S) := by
  rw [IsStronglyConnected, ← isExchangeConnected_image_iff Subtype.val_injective]
  suffices h : (Subtype.val '' ·) '' {c : Set S | IsMaxChain (· ≤ ·) c} = maxChainsIn S by rw [h]
  ext c
  exact mem_maxChainsIn_iff_subtype.symm

theorem isStronglyConnected_iff :
    IsStronglyConnected P ↔ IsExchangeConnected (maxChainsIn (univ : Set P)) := by
  have h : maxChainsIn univ = {c : Set P | IsMaxChain (· ≤ ·) c} :=
    Set.ext fun _ => mem_maxChainsIn_univ
  rw [IsStronglyConnected, h]

theorem isPairwiseLocallyStronglyConnected_of_isLocallyStronglyConnected
    (h : IsLocallyStronglyConnected P) (hl : ∀ x y : P, ∃ a, a ≤ x ∧ a ≤ y)
    (hu : ∀ x y : P, ∃ b, x ≤ b ∧ y ≤ b) : IsPairwiseLocallyStronglyConnected P := by
  intro x y
  obtain ⟨a, h₁, h₂⟩ := hl x y
  obtain ⟨b, h₃, h₄⟩ := hu x y
  exact ⟨a, b, ⟨h₁, h₃⟩, ⟨h₂, h₄⟩, h a b (h₁.trans h₃)⟩

/-! ### Antichain cutsets are disjoint -/

theorem IsAntichainCutset.eq_of_le (hA : IsAntichainCutset A) {x y : P} (hx : x ∈ A) (hy : y ∈ A)
    (h : x ≤ y) : x = y := by
  obtain ⟨c, hc, hxc, hyc⟩ := exists_maxChainsIn_pair h (mem_univ x) (mem_univ y)
  exact (hA c (mem_maxChainsIn_univ.1 hc)).unique ⟨hxc, hx⟩ ⟨hyc, hy⟩

/-- If an antichain cutset meets an interval, it is an exact transversal of the maximal chains of
the interval. -/
theorem IsAntichainCutset.isExactTransversal_Icc (hA : IsAntichainCutset A) {a b y : P}
    (hy : y ∈ A) (hy' : y ∈ Icc a b) : IsExactTransversal (maxChainsIn (Icc a b)) A := by
  intro c hc
  obtain ⟨d, hd, hcd⟩ := exists_subset_maxChainsIn hc.2.1 (subset_univ c)
  obtain ⟨x, ⟨hx, hxA⟩, h⟩ := hA d (mem_maxChainsIn_univ.1 hd)
  have hab := hy'.1.trans hy'.2
  refine ⟨x, ⟨?_, hxA⟩, fun z hz => h z ⟨hcd hz.1, hz.2⟩⟩
  have h₁ : a ≤ x := (hd.2.1.total hx (hcd (left_mem_of_maxChainsIn_Icc hab hc))).elim
    (fun h => (hA.eq_of_le hxA hy (h.trans hy'.1)).symm ▸ hy'.1) id
  have h₂ : x ≤ b := (hd.2.1.total hx (hcd (right_mem_of_maxChainsIn_Icc hab hc))).elim id
    fun h => hA.eq_of_le hy hxA (hy'.2.trans h) ▸ hy'.2
  exact hc.2.2 x ⟨h₁, h₂⟩ fun z hz => hd.2.1.total hx (hcd hz)

/-- **Antichain cutsets of strongly connected posets.** Two antichain cutsets of a strongly
connected poset are equal or disjoint. Theorem 1 of arXiv:1109.5705. -/
theorem IsStronglyConnected.eq_or_disjoint (h : IsStronglyConnected P) (hA : IsAntichainCutset A)
    (hB : IsAntichainCutset B) : A = B ∨ Disjoint A B := by
  refine or_iff_not_imp_right.2 fun hAB => ?_
  obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.1 hAB
  have key (z : P) : ∃ c ∈ {c : Set P | IsMaxChain (· ≤ ·) c}, z ∈ c := by
    obtain ⟨c, hc, hzc, -⟩ := exists_maxChainsIn_pair (le_refl z) (mem_univ z) (mem_univ z)
    exact ⟨c, mem_maxChainsIn_univ.1 hc, hzc⟩
  obtain ⟨c, hc, hxc⟩ := key x
  ext z
  obtain ⟨d, hd, hzd⟩ := key z
  exact h.mem_iff_mem hA hB hc hd hxc hxA hxB hzd

/-- **Antichain cutsets of pairwise-locally strongly connected posets.** Two antichain cutsets of a
pairwise-locally strongly connected poset are equal or disjoint. Theorem 5 of arXiv:1109.5705, for
distinct antichain cutsets. -/
theorem IsPairwiseLocallyStronglyConnected.eq_or_disjoint
    (h : IsPairwiseLocallyStronglyConnected P) (hA : IsAntichainCutset A)
    (hB : IsAntichainCutset B) : A = B ∨ Disjoint A B := by
  refine or_iff_not_imp_right.2 fun hAB => ?_
  obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.1 hAB
  ext z
  obtain ⟨a, b, hx, hz, h'⟩ := h x z
  obtain ⟨c, hc, hxc, -⟩ := exists_maxChainsIn_pair (le_refl x) hx hx
  obtain ⟨d, hd, hzd, -⟩ := exists_maxChainsIn_pair (le_refl z) hz hz
  exact (isStronglyConnected_coe_iff.1 h').mem_iff_mem (hA.isExactTransversal_Icc hxA hx)
    (hB.isExactTransversal_Icc hxB hx) hc hd hxc hxA hxB hzd

/-! ### Level sets -/

theorem injOn_of_strictMonoOn {ρ : P → R} {c : Set P} (hc : IsChain (· ≤ ·) c)
    (hρ : StrictMonoOn ρ c) : InjOn ρ c := by
  intro x hx y hy hxy
  by_contra hne
  rcases hc.total hx hy with h | h
  · exact (hρ hx hy (lt_of_le_of_ne h hne)).ne hxy
  · exact (hρ hy hx (lt_of_le_of_ne h (Ne.symm hne))).ne hxy.symm

theorem IsLevelSet.isAntichainCutset {ρ : P → R} (hρ : IsGrading ρ) (hA : IsLevelSet ρ A) :
    IsAntichainCutset A := by
  obtain ⟨-, r, rfl⟩ := hA
  intro c hc
  obtain ⟨h₁, h₂⟩ := hρ c hc
  obtain ⟨x, hx, hxr⟩ := h₂.symm ▸ mem_univ r
  exact ⟨x, ⟨hx, hxr⟩, fun _ h => injOn_of_strictMonoOn hc.isChain h₁ h.1 hx (h.2.trans hxr.symm)⟩

/-- If distinct antichain cutsets are disjoint and there is a grading, the antichain cutsets are
exactly the level sets. -/
theorem isAntichainCutset_iff_isLevelSet_of_disjoint {ρ : P → R} (hρ : IsGrading ρ)
    (h : ∀ A B : Set P, IsAntichainCutset A → IsAntichainCutset B → A = B ∨ Disjoint A B) :
    IsAntichainCutset A ↔ IsLevelSet ρ A := by
  refine ⟨fun hA => ?_, IsLevelSet.isAntichainCutset hρ⟩
  obtain ⟨c, hc, -⟩ := exists_subset_maxChainsIn (P := P) IsChain.empty (empty_subset univ)
  obtain ⟨x, -, hx⟩ := (hA c (mem_maxChainsIn_univ.1 hc)).exists
  have hL : IsLevelSet ρ {y | ρ y = ρ x} := ⟨⟨x, rfl⟩, _, rfl⟩
  exact (h A _ hA (hL.isAntichainCutset hρ)).resolve_right
    (not_disjoint_iff.2 ⟨x, hx, rfl⟩) ▸ hL

/-- **Antichain cutsets and level sets.** The antichain cutsets of a pairwise-locally strongly
connected poset with an `R`-grading are exactly the level sets. Theorem 6 of arXiv:1109.5705. -/
theorem IsPairwiseLocallyStronglyConnected.isAntichainCutset_iff
    (h : IsPairwiseLocallyStronglyConnected P) {ρ : P → R} (hρ : IsGrading ρ) :
    IsAntichainCutset A ↔ IsLevelSet ρ A :=
  isAntichainCutset_iff_isLevelSet_of_disjoint hρ fun _ _ => h.eq_or_disjoint

/-- The antichain cutsets of a strongly connected poset with an `R`-grading are exactly the level
sets. -/
theorem IsStronglyConnected.isAntichainCutset_iff (h : IsStronglyConnected P) {ρ : P → R}
    (hρ : IsGrading ρ) : IsAntichainCutset A ↔ IsLevelSet ρ A :=
  isAntichainCutset_iff_isLevelSet_of_disjoint hρ fun _ _ => h.eq_or_disjoint

end TopComb.AntichainCutsets
