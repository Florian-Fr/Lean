module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import TopComb.Por.Ramsey

/-!
# Systems of arcs on a circle

A circle that is cut at one point is a linear order `Ω` with the least element `⊥`. An arc of the
circle is a set such that the set itself, if it does not contain `⊥`, or its complement, if it
contains `⊥`, is an interval of `Ω`. The arcs `I i j` for `i ≠ j` form an arc system if `⊥` never
belongs to both `I i j` and `I j i`, and the arcs `I i j`, `I i l` always have a common point. Every
sufficiently large arc system contains `k` indices such that for each of them, say `i`, the arcs
`I i j` for all other ones `j` have a common point.

By Ramsey's theorem one can assume that `⊥` belongs to all `I i j` with `j < i` and to no `I i j`
with `i < j`, or conversely, or to none of the arcs, and that for `j < i < l` the arc `I i l` always
contains points on the same side of the complement of `I i j`. Then the claim follows from Helly's
theorem for intervals.

## Main results

* `TopComb.ConvexPosition.exists_mem_of_ordConnected`: Helly's theorem for intervals in a linear
  order.
* `TopComb.ConvexPosition.IsArcSystem.exists_common_points`: common points in large arc systems.
-/

@[expose] public section

open Finset

namespace TopComb.ConvexPosition

/-- **Helly's theorem for intervals.** If any two of finitely many order-connected sets in a linear
order have a common point, then all of them have a common point. -/
theorem exists_mem_of_ordConnected {ι Ω : Type*} [LinearOrder Ω] [Nonempty Ω] {s : Finset ι}
    {I : ι → Set Ω} (h : ∀ i ∈ s, (I i).OrdConnected)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, (I i ∩ I j).Nonempty) : ∃ x, ∀ i ∈ s, x ∈ I i := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact ⟨Classical.arbitrary Ω, by simp⟩
  have h3 (i j : ι) : ∃ x, i ∈ s → j ∈ s → x ∈ I i ∧ x ∈ I j := by
    by_cases hij : i ∈ s ∧ j ∈ s
    · obtain ⟨x, hx⟩ := h2 i hij.1 j hij.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨Classical.arbitrary Ω, fun hi hj => (hij ⟨hi, hj⟩).elim⟩
  choose p hp using h3
  have h4 (i : ι) : ∃ j ∈ s, ∀ l ∈ s, p i j ≤ p i l := s.exists_min_image (p i) hs
  choose m hm hmin using h4
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => p i (m i)) hs
  refine ⟨p i₀ (m i₀), fun i hi => ?_⟩
  exact (h i hi).out (hp i (m i) hi (hm i)).1 (hp i₀ i hi₀ hi).2 ⟨hmax i hi, hmin i₀ i hi⟩

variable {Ω : Type*} [LinearOrder Ω]

/-- The conditions on the arcs `I i j`, where the circle is cut at `⊥`: two arcs `I i j`, `I i l`
intersect, an arc or its complement is an interval, and `⊥` does not belong to `I i j` and `I j i`.
-/
def IsArcSystem [OrderBot Ω] {n : ℕ} (I : Fin n → Fin n → Set Ω) : Prop :=
  (∀ i j l, j ≠ i → l ≠ i → (I i j ∩ I i l).Nonempty) ∧
  (∀ i j, j ≠ i → ⊥ ∉ I i j → (I i j).OrdConnected) ∧
  (∀ i j, j ≠ i → ⊥ ∈ I i j → ((I i j)ᶜ).OrdConnected) ∧
  ∀ i j, j ≠ i → ⊥ ∈ I i j → ⊥ ∉ I j i

theorem IsArcSystem.comp [OrderBot Ω] {n m : ℕ} {I : Fin n → Fin n → Set Ω}
    (h : IsArcSystem I) {e : Fin m → Fin n} (he : Function.Injective e) :
    IsArcSystem fun i j => I (e i) (e j) :=
  ⟨fun _ _ _ hj hl => h.1 _ _ _ (he.ne hj) (he.ne hl), fun _ _ hj => h.2.1 _ _ (he.ne hj),
    fun _ _ hj => h.2.2.1 _ _ (he.ne hj), fun _ _ hj => h.2.2.2 _ _ (he.ne hj)⟩

/-- Some point of `K` lies in `J` and before all points outside `J`. -/
private def MeetsBefore (J K : Set Ω) : Prop := ∃ ω ∈ K, ∀ ω' ∉ J, ω < ω'

/-- Some point of `K` lies in `J` and after all points outside `J`. -/
private def MeetsAfter (J K : Set Ω) : Prop := ∃ ω ∈ K, ∀ ω' ∉ J, ω' < ω

private theorem meetsBefore_or_meetsAfter {J K : Set Ω} (h : (J ∩ K).Nonempty)
    (hJ : (Jᶜ).OrdConnected) : MeetsBefore J K ∨ MeetsAfter J K := by
  obtain ⟨ω, hω, hωK⟩ := h
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  unfold MeetsBefore at h1
  unfold MeetsAfter at h2
  push Not at h1 h2
  obtain ⟨a, ha, ha'⟩ := h1 ω hωK
  obtain ⟨b, hb, hb'⟩ := h2 ω hωK
  exact hJ.out ha hb ⟨ha', hb'⟩ hω

/-- The case that `⊥` belongs to `I i j` for `j < i`. -/
private theorem exists_mem_of_ascending [OrderBot Ω] {k : ℕ} {I : Fin (k + 1) → Fin (k + 1) → Set Ω}
    (h : IsArcSystem I) (h1 : ∀ i j, i < j → ⊥ ∈ I j i)
    (h2 : (∀ j i l, j < i → i < l → MeetsBefore (I i j) (I i l)) ∨
      ∀ j i l, j < i → i < l → MeetsAfter (I i j) (I i l)) (i : Fin k) :
    ∃ ω, ∀ j : Fin k, j ≠ i → ω ∈ I i.castSucc j.castSucc := by
  classical
  have hlast : i.castSucc < Fin.last k := Fin.castSucc_lt_last i
  suffices H : ∀ Λ : Fin (k + 1) → Set Ω, (∀ j < i.castSucc, Λ j ⊆ I i.castSucc j) →
      (∀ j < i.castSucc, (Λ j).OrdConnected) →
      (∀ j < i.castSucc, ∀ j' < i.castSucc, (Λ j ∩ Λ j').Nonempty) →
      (∀ j < i.castSucc, ∀ l > i.castSucc, (Λ j ∩ I i.castSucc l).Nonempty) →
      ∃ ω, ∀ j : Fin k, j ≠ i → ω ∈ I i.castSucc j.castSucc by
    rcases h2 with h2 | h2
    · refine H (fun j => {ω | ∀ ω' ∉ I i.castSucc j, ω < ω'}) (fun j _ ω hω => ?_) (fun j _ => ?_)
        (fun j hj j' hj' => ⟨⊥, ?_, ?_⟩) fun j hj l hl => ?_
      · by_contra hc
        exact (hω ω hc).false
      · exact ⟨fun a _ b hb c hc ω' hω' => hc.2.trans_lt (hb ω' hω')⟩
      · exact fun ω' hω' => bot_lt_iff_ne_bot.2 fun h0 => hω' (h0 ▸ h1 _ _ hj)
      · exact fun ω' hω' => bot_lt_iff_ne_bot.2 fun h0 => hω' (h0 ▸ h1 _ _ hj')
      · obtain ⟨ω, hω, hω'⟩ := h2 j _ l hj hl
        exact ⟨ω, hω', hω⟩
    · refine H (fun j => {ω | ∀ ω' ∉ I i.castSucc j, ω' < ω}) (fun j _ ω hω => ?_) (fun j _ => ?_)
        (fun j hj j' hj' => ?_) fun j hj l hl => ?_
      · by_contra hc
        exact (hω ω hc).false
      · exact ⟨fun a ha b _ c hc ω' hω' => (ha ω' hω').trans_le hc.1⟩
      · obtain ⟨a, -, ha⟩ := h2 j _ _ hj hlast
        obtain ⟨b, -, hb⟩ := h2 j' _ _ hj' hlast
        exact ⟨max a b, fun ω' hω' => (ha ω' hω').trans_le (le_max_left _ _),
          fun ω' hω' => (hb ω' hω').trans_le (le_max_right _ _)⟩
      · obtain ⟨ω, hω, hω'⟩ := h2 j _ l hj hl
        exact ⟨ω, hω', hω⟩
  intro Λ hΛ hc hΛΛ hΛI
  obtain ⟨ω, hω⟩ := exists_mem_of_ordConnected (s := univ.erase i.castSucc)
    (I := fun j => if j < i.castSucc then Λ j else I i.castSucc j) (fun j hj => by
      have hj := ne_of_mem_erase hj
      split_ifs with h3
      · exact hc j h3
      · have h4 : i.castSucc < j := lt_of_le_of_ne (not_lt.1 h3) hj.symm
        exact h.2.1 _ _ hj (h.2.2.2 _ _ hj.symm (h1 _ _ h4)))
    fun j hj l hl => by
      have hj := ne_of_mem_erase hj
      have hl := ne_of_mem_erase hl
      split_ifs with h3 h4 h4
      · exact hΛΛ j h3 l h4
      · exact hΛI j h3 l (lt_of_le_of_ne (not_lt.1 h4) hl.symm)
      · rw [Set.inter_comm]
        exact hΛI l h4 j (lt_of_le_of_ne (not_lt.1 h3) hj.symm)
      · exact h.1 _ _ _ hj hl
  refine ⟨ω, fun j hj => ?_⟩
  have h3 := hω j.castSucc (mem_erase.2 ⟨fun h0 => hj (Fin.castSucc_injective _ h0), mem_univ _⟩)
  split_ifs at h3 with h4
  exacts [hΛ _ h4 h3, h3]

/-- **The combinatorial part.** Every sufficiently large system of arcs contains `k` indices such
that for each of them the arcs that belong to the other ones have a common point. -/
theorem IsArcSystem.exists_common_points (k : ℕ) :
    ∃ N : ℕ, ∀ (Ω : Type) [LinearOrder Ω] [OrderBot Ω] (n : ℕ)
      (I : Fin n → Fin n → Set Ω), N ≤ n → IsArcSystem I →
      ∃ e : Fin k → Fin n, Function.Injective e ∧
        ∀ i, ∃ ω, ∀ j, j ≠ i → ω ∈ I (e i) (e j) := by
  classical
  obtain ⟨N, hN⟩ := ramsey_fin 3 (Prop × Prop × Prop × Prop) (k + 2)
  refine ⟨N, fun Ω _ _ n I hn hI => ?_⟩
  obtain ⟨g, ⟨c1, c2, c3, c4⟩, hc⟩ := hN n hn fun s =>
    (⊥ ∈ I (s 0) (s 1), ⊥ ∈ I (s 1) (s 0), MeetsBefore (I (s 1) (s 0)) (I (s 1) (s 2)),
      MeetsBefore (I (s 1) (s 2)) (I (s 1) (s 0)))
  have hc' (i j l : Fin (k + 2)) (hij : i < j) (hjl : j < l) :
      (⊥ ∈ I (g i) (g j) ↔ c1) ∧ (⊥ ∈ I (g j) (g i) ↔ c2) ∧
      (MeetsBefore (I (g j) (g i)) (I (g j) (g l)) ↔ c3) ∧
      (MeetsBefore (I (g j) (g l)) (I (g j) (g i)) ↔ c4) := by
    have h1 := hc (OrderEmbedding.ofStrictMono ![i, j, l] (by
      rw [Fin.strictMono_iff_lt_succ]
      intro a
      fin_cases a
      exacts [hij, hjl]))
    simp only [Prod.mk.injEq, eq_iff_iff] at h1
    exact h1
  -- the last index is only used for the relations between two indices
  let e : Fin (k + 1) → Fin n := g ∘ Fin.castSucc
  have he : Function.Injective e := g.injective.comp (Fin.castSucc_injective _)
  have h12 (i j : Fin (k + 1)) (hij : i < j) :
      (⊥ ∈ I (e i) (e j) ↔ c1) ∧ (⊥ ∈ I (e j) (e i) ↔ c2) :=
    have h := hc' i.castSucc j.castSucc (Fin.last _) hij (Fin.castSucc_lt_last _)
    ⟨h.1, h.2.1⟩
  have h34 (i j l : Fin (k + 1)) (hij : i < j) (hjl : j < l) :
      (MeetsBefore (I (e j) (e i)) (I (e j) (e l)) ↔ c3) ∧
      (MeetsBefore (I (e j) (e l)) (I (e j) (e i)) ↔ c4) :=
    (hc' i.castSucc j.castSucc l.castSucc hij hjl).2.2
  have hE := hI.comp he
  by_cases h2 : c2
  · -- `⊥` belongs to `I i j` for `j < i`
    refine ⟨e ∘ Fin.castSucc, he.comp (Fin.castSucc_injective _),
      exists_mem_of_ascending hE (fun i j hij => (h12 i j hij).2.2 h2) ?_⟩
    by_cases h3 : c3
    · exact Or.inl fun j i l hj hl => (h34 j i l hj hl).1.2 h3
    · refine Or.inr fun j i l hj hl => (meetsBefore_or_meetsAfter (hE.1 _ _ _ hj.ne hl.ne')
        (hE.2.2.1 _ _ hj.ne ((h12 j i hj).2.2 h2))).resolve_left fun h => ?_
      exact h3 ((h34 j i l hj hl).1.1 h)
  by_cases h1 : c1
  · -- `⊥` belongs to `I i j` for `i < j`
    have hE' := hE.comp Fin.rev_injective
    have h1' (i j : Fin (k + 1)) (hij : i < j) : ⊥ ∈ I (e j.rev) (e i.rev) :=
      (h12 _ _ (Fin.rev_lt_rev.2 hij)).1.2 h1
    refine ⟨e ∘ Fin.rev ∘ Fin.castSucc,
      he.comp (Fin.rev_injective.comp (Fin.castSucc_injective _)),
      exists_mem_of_ascending hE' h1' ?_⟩
    by_cases h4 : c4
    · exact Or.inl fun j i l hj hl =>
        (h34 _ _ _ (Fin.rev_lt_rev.2 hl) (Fin.rev_lt_rev.2 hj)).2.2 h4
    · refine Or.inr fun j i l hj hl => (meetsBefore_or_meetsAfter (hE'.1 _ _ _ hj.ne hl.ne')
        (hE'.2.2.1 _ _ hj.ne (h1' _ _ hj))).resolve_left fun h => ?_
      exact h4 ((h34 _ _ _ (Fin.rev_lt_rev.2 hl) (Fin.rev_lt_rev.2 hj)).2.1 h)
  · -- `⊥` belongs to none of the arcs
    refine ⟨e ∘ Fin.castSucc, he.comp (Fin.castSucc_injective _), fun i => ?_⟩
    have hE' := hE.comp (Fin.castSucc_injective k)
    obtain ⟨ω, hω⟩ := exists_mem_of_ordConnected (s := univ.erase i)
      (I := fun j => I (e i.castSucc) (e j.castSucc)) (fun j hj => by
        have hj := ne_of_mem_erase hj
        refine hE'.2.1 i j hj fun h => ?_
        rcases hj.lt_or_gt with h3 | h3
        · exact h2 ((h12 _ _ (Fin.castSucc_lt_castSucc_iff.2 h3)).2.1 h)
        · exact h1 ((h12 _ _ (Fin.castSucc_lt_castSucc_iff.2 h3)).1.1 h))
      fun j hj l hl => hE'.1 i j l (ne_of_mem_erase hj) (ne_of_mem_erase hl)
    exact ⟨ω, fun j hj => hω j (mem_erase.2 ⟨hj, mem_univ _⟩)⟩

end TopComb.ConvexPosition
