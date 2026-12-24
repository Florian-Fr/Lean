module

public import TopComb.Combinatorics.MatchingWidth
public import Mathlib.Data.Finset.Sum

/-!
# The deficiency form of the matching-width theorem

Adjoin the same `d` singleton edges on fresh vertices to every family. The matching
width of every nonempty union increases by at least `d`, and at most `d` colors can
use one of the extra edges in a system of disjoint representatives.
-/

@[expose] public section

open Finset

namespace TopComb.MatchingWidth

variable {α ι : Type} [DecidableEq α]

/-- An edge with at most `r` vertices can meet at most `r` edges of a matching. -/
theorem of_matching_card {H M : Finset (Finset α)} {k r : ℕ} (hM : M ⊆ H)
    (hp : (M : Set (Finset α)).Pairwise Disjoint) (hsize : ∀ B ∈ H, B.card ≤ r)
    (hc : ∀ t < k, t * r < M.card) : MatchingWidthGE H k := by
  refine ⟨M, hM, hp, fun T hT htk => ?_⟩
  by_contra hn
  push Not at hn
  have hex : ∀ A : M, ∃ x ∈ A.1, x ∈ T.biUnion id := by
    intro A
    obtain ⟨B, hb, hnd⟩ := hn A.1 A.2
    obtain ⟨x, hx, hxB⟩ := Finset.not_disjoint_iff.mp hnd
    exact ⟨x, hx, mem_biUnion.mpr ⟨B, hb, hxB⟩⟩
  choose f hf hmem using hex
  have hle : M.card ≤ T.card * r := by
    calc
      M.card = (univ : Finset ↥M).card := by rw [card_univ, Fintype.card_coe]
      _ ≤ (T.biUnion id).card := by
        refine card_le_card_of_injOn f (fun A _ => hmem A) ?_
        intro A _ B _ he
        by_contra hne
        exact Finset.disjoint_left.mp
          (hp A.2 B.2 (fun eq => hne (Subtype.ext eq))) (hf A) (he.symm ▸ hf B)
      _ ≤ ∑ B ∈ T, (id B).card := card_biUnion_le
      _ ≤ ∑ _B ∈ T, r := sum_le_sum fun B hb => hsize B (hT hb)
      _ = T.card * r := by rw [sum_const, Nat.nsmul_eq_mul]
  exact (hc _ htk).not_ge hle

/-- A matching of size at least `2k - 1` in a graph gives matching width at least `k`. -/
theorem of_large_matching {H M : Finset (Finset α)} {k : ℕ} (hM : M ⊆ H)
    (hp : (M : Set (Finset α)).Pairwise Disjoint) (hsize : ∀ B ∈ H, B.card ≤ 2)
    (hc : 2 * k ≤ M.card + 1) : MatchingWidthGE H k :=
  of_matching_card hM hp hsize (fun t ht => by omega)

namespace Padding

/-- The `d` singleton edges on the right. -/
def extra (α : Type) [DecidableEq α] (d : ℕ) : Finset (Finset (α ⊕ Fin d)) :=
  univ.image fun t : Fin d => {Sum.inr t}

/-- Edges from `H` on the left, together with the extra singletons on the right. -/
def pad (d : ℕ) (H : Finset (Finset α)) : Finset (Finset (α ⊕ Fin d)) :=
  (H.image fun A => A.disjSum ∅) ∪ extra α d

variable {d : ℕ} {H : Finset (Finset α)} {A B : Finset (α ⊕ Fin d)}

theorem card_extra (α : Type) [DecidableEq α] (d : ℕ) : (extra α d).card = d := by
  have hinj : Function.Injective (fun t : Fin d => ({Sum.inr t} : Finset (α ⊕ Fin d))) := by
    intro i j h
    simpa using h
  rw [extra, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem extra_nonempty (h : A ∈ extra α d) : A.Nonempty := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp h
  exact singleton_nonempty _

theorem extra_disjoint (ha : A ∈ extra α d) (hb : B ∈ pad d H) (hne : A ≠ B) :
    Disjoint A B := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  refine Finset.disjoint_left.mpr fun x hx hxB => ?_
  rw [mem_singleton] at hx
  subst x
  rcases mem_union.mp hb with h | h
  · obtain ⟨T, -, rfl⟩ := mem_image.mp h
    exact notMem_empty _ (inr_mem_disjSum.mp hxB)
  · obtain ⟨j, -, rfl⟩ := mem_image.mp h
    exact hne (congrArg (fun x : α ⊕ Fin d => ({x} : Finset _)) (mem_singleton.mp hxB))

theorem left_mem (ha : A ∈ pad d H) (hx : A ∉ extra α d) : A.toLeft ∈ H := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_right hx)
  rwa [toLeft_disjSum]

theorem disjoint_of_left (ha : A ∈ pad d H) (hx : A ∉ extra α d)
    (hd : Disjoint A.toLeft B.toLeft) : Disjoint A B := by
  obtain ⟨T, -, rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_right hx)
  rw [toLeft_disjSum] at hd
  refine Finset.disjoint_left.mpr fun x hxT hxB => ?_
  cases x with
  | inl x => exact Finset.disjoint_left.mp hd (inl_mem_disjSum.mp hxT) (mem_toLeft.mpr hxB)
  | inr x => exact notMem_empty _ (inr_mem_disjSum.mp hxT)

theorem pad_mono (d : ℕ) {M : Finset (Finset α)} (hM : M ⊆ H) : pad d M ⊆ pad d H :=
  union_subset_union (Finset.image_mono _ hM) subset_rfl

theorem pad_matching {M : Finset (Finset α)}
    (hp : (M : Set (Finset α)).Pairwise Disjoint) :
    (pad d M : Set (Finset (α ⊕ Fin d))).Pairwise Disjoint := by
  intro A ha B hb hne
  by_cases hx : A ∈ extra α d
  · exact extra_disjoint hx hb hne
  by_cases hy : B ∈ extra α d
  · exact (extra_disjoint hy ha hne.symm).symm
  refine disjoint_of_left ha hx (hp (left_mem ha hx) (left_mem hb hy) ?_)
  obtain ⟨T, -, rfl⟩ := mem_image.mp ((mem_union.mp ha).resolve_right hx)
  obtain ⟨U, -, rfl⟩ := mem_image.mp ((mem_union.mp hb).resolve_right hy)
  rw [toLeft_disjSum, toLeft_disjSum]
  exact fun e => hne (by rw [e])

/-- A family meeting the padded matching contains every extra singleton. Its other
members project to a family meeting the original matching. -/
theorem pad_width (d : ℕ) {k : ℕ} (hw : MatchingWidthGE H (k - d)) :
    MatchingWidthGE (pad d H) k := by
  obtain ⟨M, hM, hp, hhit⟩ := hw
  refine ⟨pad d M, pad_mono d hM, pad_matching hp, ?_⟩
  intro T hT hc
  by_cases hsub : extra α d ⊆ T
  · have hsmall : ((T \ extra α d).image Finset.toLeft).card < k - d := by
      have hcard := card_sdiff_add_card_eq_card hsub
      rw [card_extra] at hcard
      exact card_image_le.trans_lt (by omega)
    have hleft : (T \ extra α d).image Finset.toLeft ⊆ H := by
      intro U hU
      obtain ⟨A, ha, rfl⟩ := mem_image.mp hU
      exact left_mem (hT (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2
    obtain ⟨A, ha, hA⟩ := hhit _ hleft hsmall
    have hr : A.disjSum ∅ ∈ pad d M := mem_union_left _ (mem_image_of_mem _ ha)
    refine ⟨_, hr, fun B hb => ?_⟩
    by_cases hx : B ∈ extra α d
    · refine (extra_disjoint hx hr ?_).symm
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      intro heq
      have hi : (Sum.inr i : α ⊕ Fin d) ∈ A.disjSum ∅ := heq ▸ mem_singleton_self _
      exact notMem_empty _ (inr_mem_disjSum.mp hi)
    · refine (disjoint_of_left (hT hb) hx ?_).symm
      rw [toLeft_disjSum]
      exact (hA _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hb, hx⟩))).symm
  · obtain ⟨A, ha, hno⟩ := Finset.not_subset.mp hsub
    exact ⟨A, mem_union_right _ ha, fun B hb =>
      extra_disjoint ha (hT hb) (fun eq => hno (eq.symm ▸ hb))⟩

theorem biUnion_pad (d : ℕ) (F : ι → Finset (Finset α)) {I : Finset ι} (hi : I.Nonempty) :
    (I.biUnion fun i => pad d (F i)) = pad d (I.biUnion F) := by
  ext A
  rw [mem_biUnion]
  change _ ↔ A ∈ ((I.biUnion F).image fun T => T.disjSum ∅) ∪ extra α d
  rw [mem_union]
  constructor
  · rintro ⟨i, hiI, hA⟩
    rcases mem_union.mp hA with h | h
    · obtain ⟨T, ht, rfl⟩ := mem_image.mp h
      exact Or.inl (mem_image_of_mem _ (mem_biUnion.mpr ⟨i, hiI, ht⟩))
    · exact Or.inr h
  · rintro (h | h)
    · obtain ⟨T, ht, rfl⟩ := mem_image.mp h
      obtain ⟨i, hiI, hiT⟩ := mem_biUnion.mp ht
      exact ⟨i, hiI, mem_union_left _ (mem_image_of_mem _ hiT)⟩
    · obtain ⟨i, hiI⟩ := hi
      exact ⟨i, hiI, mem_union_right _ h⟩

end Padding

open Padding

/-- If every union of families has matching width at least its number of colors minus
`d`, all but at most `d` of the colors have disjoint representatives. -/
theorem exists_partial_representatives [Fintype ι] (F : ι → Finset (Finset α)) (d : ℕ)
    (hw : ∀ I : Finset ι, I.Nonempty → MatchingWidthGE (I.biUnion F) (I.card - d)) :
    ∃ S : Finset ι, Fintype.card ι ≤ S.card + d ∧
      ∃ A : ι → Finset α, (∀ i ∈ S, A i ∈ F i) ∧
        (S : Set ι).Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  obtain ⟨R, hr, hd⟩ := exists_disjoint_representatives (fun i => pad d (F i))
    (fun I hi => Or.inl (by rw [biUnion_pad d F hi]; exact pad_width d (hw I hi)))
  let D := univ.filter fun i => R i ∈ extra α d
  have hdcard : D.card ≤ d := by
    rw [← card_extra α d]
    refine card_le_card_of_injOn R (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi j _ heq
    by_contra hij
    have h : Disjoint (R i) (R j) := hd hij
    rw [← heq] at h
    exact (extra_nonempty (mem_filter.mp hi).2).ne_empty (disjoint_self.mp h)
  refine ⟨univ \ D, ?_, fun i => (R i).toLeft, ?_, ?_⟩
  · have hcard := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ] at hcard
    omega
  · intro i hi
    exact left_mem (hr i) fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (hd hij) (mem_toLeft.mp hx) (mem_toLeft.mp hy)

end TopComb.MatchingWidth
