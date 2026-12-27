module

public import TopComb.AbstractConvexity.PartitionNumber

/-!
# The Helly number of a convexity space

The *Helly number* of a convexity space is the least `h` such that every finite family of convex
sets with empty intersection contains at most `h` sets whose intersection is empty.

* `TopComb.AbstractConvexity.HellyBound`: the Helly number is at most `h`.
  `TopComb.AbstractConvexity.HellyBound.biInter_nonempty` is the corresponding statement for indexed
  families, in which sets may be repeated.
* `TopComb.AbstractConvexity.hellyNumber`: the Helly number, in `ℕ∞`.
* `TopComb.AbstractConvexity.hellyBound_of_radonNumber_le`,
  `TopComb.AbstractConvexity.hellyNumber_add_one_le`: **Levi's inequality**: the Helly number is
  smaller than the Radon number.

## References

* F. W. Levi, *On Helly's theorem and the axioms of convexity*, J. Indian Math. Soc. 15 (1951),
  65–76.
* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X ι : Type*} {C : Convex.ClosureSpace X} {h h' : ℕ}

variable (C) in
/-- `HellyBound C h`: the Helly number of the convexity space is at most `h`. If any at most `h`
members of a finite family of convex sets have a common point, then all members have a common
point. -/
def HellyBound (h : ℕ) : Prop :=
  ∀ F : Finset (Set X), (∀ A ∈ F, A ∈ C.sets) →
    (∀ G ⊆ F, #G ≤ h → (⋂₀ (G : Set (Set X))).Nonempty) → (⋂₀ (F : Set (Set X))).Nonempty

/-- `HellyBound C h` means that every finite family of convex sets with empty intersection has a
subfamily of at most `h` members with empty intersection. -/
theorem hellyBound_iff : HellyBound C h ↔ ∀ F : Finset (Set X), (∀ A ∈ F, A ∈ C.sets) →
    ⋂₀ (F : Set (Set X)) = ∅ → ∃ G ⊆ F, #G ≤ h ∧ ⋂₀ (G : Set (Set X)) = ∅ := by
  refine forall₂_congr fun F _ => ?_
  rw [← not_imp_not]
  simp only [Set.not_nonempty_iff_eq_empty, not_forall, exists_prop]

/-- `HellyBound C h` is monotone in `h`. -/
theorem HellyBound.mono (hh : HellyBound C h) (hle : h ≤ h') : HellyBound C h' := fun F hF H =>
  hh F hF fun G hG hGh => H G hG (hGh.trans hle)

/-- **The Helly property for indexed families**: if any at most `h` members of a finite family of
convex sets have a common point, then all members have a common point. -/
theorem HellyBound.biInter_nonempty (hh : HellyBound C h) {U : ι → Set X} {s : Finset ι}
    (hU : ∀ i ∈ s, U i ∈ C.sets) (H : ∀ t ⊆ s, #t ≤ h → (⋂ i ∈ t, U i).Nonempty) :
    (⋂ i ∈ s, U i).Nonempty := by
  classical
  have hF := hh (s.image U) (fun A hA => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hA
    exact hU i hi) fun G hG hGh => by
      obtain ⟨t, hts, hinj, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (s := (s : Set ι)) G
        fun A hA => mem_image.1 (hG hA)
      rw [card_image_of_injOn hinj] at hGh
      simpa using H t hts hGh
  simpa using hF

/-- The Helly property for families with at least `h` members: it is enough that any `h` members
have a common point. -/
theorem HellyBound.biInter_nonempty_of_card_eq (hh : HellyBound C h) {U : ι → Set X} {s : Finset ι}
    (hs : h ≤ #s) (hU : ∀ i ∈ s, U i ∈ C.sets)
    (H : ∀ t ⊆ s, #t = h → (⋂ i ∈ t, U i).Nonempty) : (⋂ i ∈ s, U i).Nonempty := by
  refine hh.biInter_nonempty hU fun t hts ht => ?_
  obtain ⟨t', htt', ht's, hc⟩ := exists_subsuperset_card_eq hts ht hs
  exact (H t' ht's hc).mono (Set.biInter_subset_biInter_left htt')

/-- If the members of a finite family of convex sets have no common point, then there are `h`
members, possibly repeated, without a common point. -/
theorem HellyBound.exists_iInter_eq_empty (hh : HellyBound C h) [Finite ι]
    [Nonempty X] {U : ι → Set X} (hU : ∀ i, U i ∈ C.sets) (H : ⋂ i, U i = ∅) :
    ∃ g : Fin h → ι, ⋂ c, U (g c) = ∅ := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hg
  have hne : (⋂ i ∈ (univ : Finset ι), U i).Nonempty :=
    hh.biInter_nonempty (fun i _ => hU i) fun t _ ht => by
      rcases t.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
      · simp
      · obtain ⟨g, hgt⟩ : ∃ g : Fin h → ι, ∀ i ∈ t, ∃ c, g c = i := by
          let e := t.equivFin
          refine ⟨fun c => if hc : (c : ℕ) < #t then e.symm ⟨c, hc⟩ else i₀, fun i hi => ?_⟩
          exact ⟨⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2.trans_le ht⟩, by simp⟩
        obtain ⟨x, hx⟩ := hg g
        refine ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
        obtain ⟨c, rfl⟩ := hgt i hi
        exact Set.mem_iInter.1 hx c
  simp [H] at hne

/-! ### Levi's inequality -/

/-- **Levi's inequality** for the partition property: if any `r` points, which may coincide, can be
divided into two parts whose hulls meet, then the Helly number is at most `r - 1`. -/
theorem PartitionBound.hellyBound {r : ℕ} (hr : PartitionBound C 2 r) : HellyBound C (r - 1) := by
  classical
  intro F
  induction hn : #F using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  subst hn
  intro hF H
  rcases le_or_gt #F (r - 1) with hc | hc
  · exact H F subset_rfl hc
  -- for each member `A` a common point of the other members
  have hA (A : Set X) : ∃ x, A ∈ F → ∀ B ∈ F, B ≠ A → x ∈ B := by
    by_cases hA : A ∈ F
    · obtain ⟨x, hx⟩ := ih #(F.erase A) (card_erase_lt_of_mem hA) (F.erase A) rfl
        (fun B hB => hF B (mem_of_mem_erase hB))
        fun G hG => H G (hG.trans (erase_subset A F))
      exact ⟨x, fun _ B hB hne => hx B (mem_coe.2 (mem_erase.2 ⟨hne, hB⟩))⟩
    · obtain ⟨x, -⟩ := H ∅ (empty_subset F) (by simp)
      exact ⟨x, fun h => (hA h).elim⟩
  choose x hx using hA
  obtain ⟨π, z, hz⟩ := hr.exists_of_le_card two_pos (s := F) (by omega) x
  refine ⟨z, fun A hA => ?_⟩
  -- the part that does not contain `A` consists of points of `A`
  obtain ⟨j, hj⟩ : ∃ j, j ≠ π A := exists_ne _
  refine image_hull_subset C (hF A hA) ?_ (hz j)
  rintro B ⟨hB, rfl⟩
  refine hx B hB A hA ?_
  rintro rfl
  exact hj rfl

/-- **Levi's inequality** (F. W. Levi 1951; Lemma 2.2 of arXiv:1903.01068): if the Radon number is
at most `r`, then the Helly number is at most `r - 1`. -/
theorem hellyBound_of_radonNumber_le {r : ℕ} (hr : C.radonNumber 2 ≤ r) : HellyBound C (r - 1) :=
  (partitionBound_two_iff.2 hr).hellyBound

/-! ### The Helly number -/

variable (C) in
/-- The *Helly number* of a convexity space: the least `h` such that every finite family of convex
sets with empty intersection has a subfamily of at most `h` members with empty intersection; it is
`⊤` if there is no such `h`. -/
noncomputable def hellyNumber : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HellyBound C h), (h : ℕ∞)

/-- `hellyNumber C ≤ h` means that `h` has the Helly property. -/
theorem hellyNumber_le_iff : hellyNumber C ≤ h ↔ HellyBound C h := by
  refine ⟨fun hh => ?_, fun hh => iInf₂_le h hh⟩
  by_contra hn
  have h1 : ((h + 1 : ℕ) : ℕ∞) ≤ hellyNumber C := le_iInf₂ fun m hm => by
    rw [Nat.cast_le]
    by_contra! hlt
    exact hn (hm.mono (by omega))
  have h2 := h1.trans hh
  rw [Nat.cast_le] at h2
  omega

variable (C) in
/-- **Levi's inequality** (F. W. Levi 1951; Lemma 2.2 of arXiv:1903.01068): the Helly number plus
one is at most the Radon number. -/
theorem hellyNumber_add_one_le : hellyNumber C + 1 ≤ C.radonNumber 2 := by
  rcases eq_or_ne (C.radonNumber 2) ⊤ with ht | ht
  · rw [ht]
    exact le_top
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ht
    have h1 : 1 ≤ r := by
      have := C.one_le_radonNumber (k := 2) one_le_two
      rw [← hr] at this
      exact_mod_cast this
    calc hellyNumber C + 1 ≤ ((r - 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add_left (hellyNumber_le_iff.2 (hellyBound_of_radonNumber_le hr.ge)) 1
      _ = C.radonNumber 2 := by
          rw [← hr]
          exact_mod_cast Nat.sub_add_cancel h1

end TopComb.AbstractConvexity
