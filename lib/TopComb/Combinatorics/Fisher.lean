module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# A nonuniform Fisher inequality

A finite family of distinct subsets of a finite set, any two of which intersect in exactly
one point, has at most as many members as the ground set. The proof separates a common-point
family from the nondegenerate incidence configuration and applies de Bruijn–Erdős in the latter
case. This is the distinct-trace form of Theorem 4.4 of arXiv:1608.04279.
-/

noncomputable section

open Finset

namespace TopComb

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

private theorem card_le_of_pairwise_pencil (F : ι → Finset α) (W : Finset α)
    (hsub : ∀ i, F i ⊆ W) (hinj : Function.Injective F)
    (hpair : ∀ i j, i ≠ j → (F i ∩ F j).card = 1)
    (w : α) (hw : ∀ i, w ∈ F i) : Fintype.card ι ≤ W.card := by
  classical
  have hrep : ∀ i, ∃ x, x ∈ F i ∧ (x = w → F i = {w}) := by
    intro i
    by_cases hi : F i = {w}
    · exact ⟨w, hw i, fun _ => hi⟩
    · have hn : ¬ F i ⊆ {w} := by
        intro h
        exact hi (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (hw i)))
      obtain ⟨x, hx, hxw⟩ := Finset.not_subset.mp hn
      refine ⟨x, hx, fun h => ?_⟩
      exact (hxw (by simpa only [Finset.mem_singleton] using h)).elim
  choose f hf hf' using hrep
  let g : ι → W := fun i => ⟨f i, hsub i (hf i)⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have heq : f i = f j := congrArg Subtype.val hij
    have hcommon : f i ∈ F i ∩ F j := Finset.mem_inter.mpr ⟨hf i, heq ▸ hf j⟩
    have hwi : f i = w := Finset.card_le_one.mp (hpair i j hne).le
      (f i) hcommon w (Finset.mem_inter.mpr ⟨hw i, hw j⟩)
    exact hne (hinj ((hf' i hwi).trans (hf' j (heq.symm.trans hwi)).symm))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

/-- The nonuniform Fisher inequality for distinct finite sets meeting pairwise in one point;
the distinct-trace form of Theorem 4.4 of arXiv:1608.04279. -/
theorem card_le_of_injective_pairwise_inter [Nontrivial ι] (F : ι → Finset α)
    (W : Finset α) (hsub : ∀ i, F i ⊆ W) (hinj : Function.Injective F)
    (hpair : ∀ i j, i ≠ j → (F i ∩ F j).card = 1) :
    Fintype.card ι ≤ W.card := by
  classical
  by_cases hc : ∃ w ∈ W, ∀ i, w ∈ F i
  · obtain ⟨w, _, hw⟩ := hc
    exact card_le_of_pairwise_pencil F W hsub hinj hpair w hw
  have hmiss : ∀ w ∈ W, ∃ i, w ∉ F i := by
    simpa only [not_exists, not_and, not_forall] using hc
  let L := {w : W // ∃ i j : ι, i ≠ j ∧ (w : α) ∈ F i ∧ (w : α) ∈ F j}
  let : Fintype L := inferInstance
  let : Membership ι L := ⟨fun l i => (l.val : α) ∈ F i⟩
  have hline : ∀ i j : ι, i ≠ j → ∃ l : L, i ∈ l ∧ j ∈ l := by
    intro i j hij
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hpair i j hij]; omega)
    have hwi := (Finset.mem_inter.mp hw).1
    have hwj := (Finset.mem_inter.mp hw).2
    exact ⟨⟨⟨w, hsub i hwi⟩, i, j, hij, hwi, hwj⟩, hwi, hwj⟩
  have heq : ∀ {i j : ι} {a b : L}, i ≠ j → i ∈ a → j ∈ a → i ∈ b → j ∈ b →
      a = b := by
    intro i j a b hij hia hja hib hjb
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.card_le_one.mp (hpair i j hij).le (a.val : α)
      (Finset.mem_inter.mpr ⟨hia, hja⟩) (b.val : α) (Finset.mem_inter.mpr ⟨hib, hjb⟩)
  let : Configuration.HasLines ι L :=
    { exists_point := fun l => hmiss (l.val : α) l.val.property
      exists_line := by
        intro i
        obtain ⟨j, hji⟩ := exists_ne i
        obtain ⟨a, hia, hja⟩ := hline i j hji.symm
        obtain ⟨k, hka⟩ := hmiss (a.val : α) a.val.property
        have hjk : j ≠ k := by
          intro h
          subst k
          exact hka hja
        obtain ⟨b, hjb, hkb⟩ := hline j k hjk
        refine ⟨b, fun hib => ?_⟩
        have hab := heq hji.symm hia hja hib hjb
        exact hka (hab ▸ hkb)
      eq_or_eq := by
        intro i j a b hia hja hib hjb
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr (heq hij hia hja hib hjb)
      mkLine := fun {i j} hij => Classical.choose (hline i j hij)
      mkLine_ax := fun {i j} hij => Classical.choose_spec (hline i j hij) }
  calc
    Fintype.card ι ≤ Fintype.card L := Configuration.HasLines.card_le ι L
    _ ≤ Fintype.card W := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = W.card := Fintype.card_coe W

/-- Distinct traces on a finite transversal satisfy the nonuniform Fisher inequality
(Theorem 4.4 of arXiv:1608.04279, with distinct traces). -/
theorem card_le_of_distinct_traces [Nontrivial ι] (C : ι → Set α) (W : Finset α)
    (hpair : ∀ i j, i ≠ j → (C i ∩ C j ∩ (W : Set α)).ncard = 1)
    (hdist : Function.Injective (fun i => C i ∩ (W : Set α))) :
    Fintype.card ι ≤ W.card := by
  classical
  let F : ι → Finset α := fun i => W.filter (· ∈ C i)
  have hF : ∀ i, (F i : Set α) = C i ∩ (W : Set α) := by
    intro i
    ext x
    simp [F, and_comm]
  apply card_le_of_injective_pairwise_inter F W
  · exact fun i => Finset.filter_subset _ _
  · intro i j hij
    apply hdist
    change C i ∩ (W : Set α) = C j ∩ (W : Set α)
    rw [← hF i, ← hF j, hij]
  · intro i j hij
    have hset : ((F i ∩ F j : Finset α) : Set α) = C i ∩ C j ∩ (W : Set α) := by
      ext x
      simp [F, and_assoc, and_left_comm, and_comm]
    simpa only [← hset, Set.ncard_coe_finset] using hpair i j hij

end TopComb
