module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.IntermediateValue
public import TopComb.DavenportSchinzel.Basic

/-!
# Lower envelopes and Davenport–Schinzel sequences

Let `f i`, `i ∈ ι`, be functions on a linearly ordered set that are defined on the sets `D i`, for
example on intervals of the real line. If one follows the graph of the pointwise minimum from left
to right and writes down the indices of the functions that occur on it, then one obtains a word. In
order to avoid breakpoints, this is expressed by witness points: a word `i_1 i_2 … i_ℓ` without
equal adjacent letters is read along the lower envelope if there are points `x_1 < x_2 < … < x_ℓ`
such that `f i_k` is the only function with the least value at `x_k`. The number of pieces of the
lower envelope is the largest length of such a word.

If any two of the functions are defined everywhere, continuous and have at most `s` common points,
then these words are Davenport–Schinzel sequences of order `s`. If the functions are defined on
intervals, then the order is `s + 2`.

## Main definitions

* `TopComb.LowerEnvelopes.IsLowestAt D f i x`: at `x` the function `f i` is defined and all other
  functions that are defined there have larger values.
* `TopComb.LowerEnvelopes.IsEnvelopeWord D f w`: the word `w` is read along the lower envelope.
* `TopComb.LowerEnvelopes.Alternates g h S k`: there are `k` points of `S` at which `g < h` and
  `h < g` hold alternately.

## Main results

* `TopComb.LowerEnvelopes.IsEnvelopeWord.isDavenportSchinzel_of_not_alternates` and
  `TopComb.LowerEnvelopes.IsEnvelopeWord.isDavenportSchinzel_add_two_of_not_alternates`: the
  combinatorial forms for functions that are defined everywhere and for functions on intervals.
* `TopComb.LowerEnvelopes.IsEnvelopeWord.isDavenportSchinzel` and
  `TopComb.LowerEnvelopes.IsEnvelopeWord.isDavenportSchinzel_add_two`: the forms for continuous
  functions two of which have at most `s` common points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.1.
-/

@[expose] public section

open List TopComb.DavenportSchinzel

namespace TopComb.LowerEnvelopes

variable {ι α β : Type*}

/-! ### Words with witness points -/

/-- The letters of the word `w` have the property `P` at the points of an increasing sequence. -/
def HasWitnesses [Preorder α] (P : ι → α → Prop) (w : List ι) : Prop :=
  ∃ x : Fin w.length → α, StrictMono x ∧ ∀ k, P (w.get k) (x k)

section Witnesses

variable [Preorder α] {P Q : ι → α → Prop} {v w : List ι}

theorem HasWitnesses.nil : HasWitnesses P ([] : List ι) :=
  ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩

theorem HasWitnesses.imp (h : HasWitnesses P w) (hPQ : ∀ i x, P i x → Q i x) : HasWitnesses Q w :=
  Exists.imp (fun _ h => ⟨h.1, fun k => hPQ _ _ (h.2 k)⟩) h

theorem HasWitnesses.sublist (h : HasWitnesses P w) (hv : v <+ w) : HasWitnesses P v := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨e, he⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.1 hv
  exact ⟨x ∘ e, hx.comp e.strictMono, fun k => he k ▸ h (e k)⟩

/-- Words with witness points as lists of points. -/
theorem hasWitnesses_iff_exists_forall₂ : HasWitnesses P w ↔
    ∃ l : List α, l.Pairwise (· < ·) ∧ Forall₂ P w l := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨ofFn x, pairwise_ofFn.2 fun i j hij => hx hij, forall₂_iff_get.2 ⟨by simp, ?_⟩⟩
    intro i h1 h2
    simpa using h ⟨i, h1⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨h1, h2⟩ := forall₂_iff_get.1 h
    refine ⟨fun k => l.get (Fin.cast h1 k), fun i j hij => ?_, fun k => ?_⟩
    · exact pairwise_iff_get.1 hl _ _ (by simpa using hij)
    · exact h2 k k.2 (h1 ▸ k.2)

/-- The witness points of an alternating word. -/
theorem HasWitnesses.exists_of_alternating {a b : ι} {k : ℕ}
    (h : HasWitnesses P (alternating a b k)) :
    ∃ y : Fin k → α, StrictMono y ∧ ∀ i : Fin k, P (if Even (i : ℕ) then a else b) (y i) := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨fun i => x (Fin.cast (length_alternating a b k).symm i), fun i j hij => hx (by
    simpa using hij), fun i => ?_⟩
  have := h (Fin.cast (length_alternating a b k).symm i)
  rwa [get_eq_getElem, getElem_alternating] at this

end Witnesses

/-! ### The lower envelope -/

/-- **The lowest function at a point**: `f i` is defined at `x`, and every other function that is
defined at `x` has a larger value there. -/
def IsLowestAt [LT β] (D : ι → Set α) (f : ι → α → β) (i : ι) (x : α) : Prop :=
  x ∈ D i ∧ ∀ j, j ≠ i → x ∈ D j → f i x < f j x

/-- **The words along the lower envelope** of the functions `f i`, defined on `D i`: adjacent
letters are different, and there are points `x_1 < … < x_ℓ` such that at `x_k` the `k`-th letter
is the index of the lowest function. The number of pieces of the lower envelope is the largest
length of such a word. -/
def IsEnvelopeWord [Preorder α] [LT β] (D : ι → Set α) (f : ι → α → β) (w : List ι) : Prop :=
  w.IsChain (· ≠ ·) ∧ HasWitnesses (IsLowestAt D f) w

theorem isEnvelopeWord_iff [Preorder α] [LT β] {D : ι → Set α} {f : ι → α → β} {w : List ι} :
    IsEnvelopeWord D f w ↔ w.IsChain (· ≠ ·) ∧ ∃ x : Fin w.length → α, StrictMono x ∧
      ∀ k, x k ∈ D (w.get k) ∧ ∀ j, j ≠ w.get k → x k ∈ D j → f (w.get k) (x k) < f j (x k) :=
  Iff.rfl

/-- There are `k` points of `S` in increasing order at which `g < h` and `h < g` hold
alternately. -/
def Alternates [Preorder α] [LT β] (g h : α → β) (S : Set α) (k : ℕ) : Prop :=
  ∃ y : Fin k → α, StrictMono y ∧
    ∀ i : Fin k, y i ∈ S ∧ if Even (i : ℕ) then g (y i) < h (y i) else h (y i) < g (y i)

section Transfer

variable [LinearOrder α] [Preorder β] {D : ι → Set α} {f : ι → α → β} {s : ℕ} {w : List ι}

/-- **Envelopes of functions that are defined everywhere.** If for no two of the functions there are
`s + 2` points at which `f a < f b` and `f b < f a` hold alternately, then the words along the lower
envelope are Davenport–Schinzel sequences of order `s`. -/
theorem IsEnvelopeWord.isDavenportSchinzel_of_not_alternates
    (hw : IsEnvelopeWord (fun _ => Set.univ) f w)
    (h : ∀ a b, a ≠ b → ¬ Alternates (f a) (f b) Set.univ (s + 2)) : IsDavenportSchinzel s w := by
  refine ⟨hw.1, fun a b hab hs => h a b hab ?_⟩
  obtain ⟨y, hy, hy'⟩ := (hw.2.sublist hs).exists_of_alternating
  refine ⟨y, hy, fun i => ⟨Set.mem_univ _, ?_⟩⟩
  have h1 := (hy' i).2
  split_ifs with hi
  · rw [ite_eq_left hi] at h1
    exact h1 b hab.symm (Set.mem_univ _)
  · rw [ite_eq_right hi] at h1
    exact h1 a hab (Set.mem_univ _)

/-- **Envelopes of functions that are defined on intervals.** If for no two of the functions there
are `s + 2` points in the common part of the intervals at which `f a < f b` and `f b < f a` hold
alternately, then the words along the lower envelope are Davenport–Schinzel sequences of order
`s + 2`. -/
theorem IsEnvelopeWord.isDavenportSchinzel_add_two_of_not_alternates (hw : IsEnvelopeWord D f w)
    (hD : ∀ i, (D i).OrdConnected)
    (h : ∀ a b, a ≠ b → ¬ Alternates (f a) (f b) (D a ∩ D b) (s + 2)) :
    IsDavenportSchinzel (s + 2) w := by
  refine ⟨hw.1, fun a b hab hs => h b a hab.symm ?_⟩
  obtain ⟨y, hy, hy'⟩ := (hw.2.sublist hs).exists_of_alternating
  -- both functions are defined at all points except the first and the last one
  have ha : ∀ i : Fin (s + 2 + 2), Even (i : ℕ) → y i ∈ D a := fun i hi => by
    have := (hy' i).1
    rwa [ite_eq_left hi] at this
  have hb : ∀ i : Fin (s + 2 + 2), ¬ Even (i : ℕ) → y i ∈ D b := fun i hi => by
    have := (hy' i).1
    rwa [ite_eq_right hi] at this
  have hmem : ∀ i : Fin (s + 2), y i.succ.castSucc ∈ D a ∧ y i.succ.castSucc ∈ D b := by
    intro i
    have h0 : y 0 ∈ D a := ha 0 (by simp)
    have h1 : y 1 ∈ D b := hb 1 (by simp)
    have h2 : y 0 ≤ y i.succ.castSucc := hy.monotone (Fin.zero_le _)
    have h3 : y 1 ≤ y i.succ.castSucc := hy.monotone (by
      rw [Fin.le_def]
      simp)
    have h4 : y i.succ.castSucc ≤ y i.succ.succ := hy.monotone (by
      rw [Fin.le_def]
      simp)
    by_cases hi : Even ((i : ℕ) + 1)
    · refine ⟨ha _ (by simpa using hi), (hD b).out h1 (hb i.succ.succ ?_) ⟨h3, h4⟩⟩
      simpa [Nat.even_add_one (n := (i : ℕ) + 1)] using hi
    · refine ⟨(hD a).out h0 (ha i.succ.succ ?_) ⟨h2, h4⟩, hb _ (by simpa using hi)⟩
      simpa [Nat.even_add_one (n := (i : ℕ) + 1)] using hi
  refine ⟨fun i => y i.succ.castSucc, fun i j hij => hy (by simpa using hij),
    fun i => ⟨(hmem i).symm, ?_⟩⟩
  have h1 := (hy' i.succ.castSucc).2
  have h2 : Even ((i.succ.castSucc : Fin (s + 2 + 2)) : ℕ) ↔ ¬ Even (i : ℕ) := by
    simp [Nat.even_add_one]
  by_cases hi : Even (i : ℕ)
  · rw [ite_eq_right (h2.not.2 (not_not.2 hi))] at h1
    rw [ite_eq_left hi]
    exact h1 a hab (hmem i).1
  · rw [ite_eq_left (h2.2 hi)] at h1
    rw [ite_eq_right hi]
    exact h1 b hab.symm (hmem i).2

end Transfer

/-! ### Continuous functions with few common points -/

section Continuous

variable [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
  {D : ι → Set α} {f : ι → α → β} {s : ℕ} {w : List ι}

/-- If `g < h` and `h < g` hold alternately at `k + 1` points of an interval on which both functions
are continuous, then `g` and `h` have at least `k` common points in the interval. -/
theorem Alternates.le_encard {g h : α → β} {S : Set α} {k : ℕ} (hA : Alternates g h S (k + 1))
    (hS : S.OrdConnected) (hg : ContinuousOn g S) (hh : ContinuousOn h S) :
    (k : ℕ∞) ≤ {x ∈ S | g x = h x}.encard := by
  obtain ⟨y, hy, h1⟩ := hA
  have key : ∀ i : Fin k, ∃ z ∈ Set.Ioo (y i.castSucc) (y i.succ), z ∈ S ∧ g z = h z := by
    intro i
    have hlt : y i.castSucc < y i.succ := hy (Fin.castSucc_lt_succ)
    have hsub : Set.Icc (y i.castSucc) (y i.succ) ⊆ S := hS.out (h1 _).1 (h1 _).1
    have ha := (h1 i.castSucc).2
    have hb := (h1 i.succ).2
    have hpar : Even ((i.succ : Fin (k + 1)) : ℕ) ↔ ¬ Even (i : ℕ) := by simp [Nat.even_add_one]
    rw [Fin.val_castSucc] at ha
    have hz : ∃ z ∈ Set.Icc (y i.castSucc) (y i.succ), g z = h z := by
      by_cases hi : Even (i : ℕ)
      · rw [ite_eq_left hi] at ha
        rw [ite_eq_right (hpar.not.2 (not_not.2 hi))] at hb
        exact isPreconnected_Icc.intermediate_value₂ (Set.left_mem_Icc.2 hlt.le)
          (Set.right_mem_Icc.2 hlt.le) (hg.mono hsub) (hh.mono hsub) ha.le hb.le
      · rw [ite_eq_right hi] at ha
        rw [ite_eq_left (hpar.2 hi)] at hb
        obtain ⟨z, hz, h2⟩ := isPreconnected_Icc.intermediate_value₂ (Set.left_mem_Icc.2 hlt.le)
          (Set.right_mem_Icc.2 hlt.le) (hh.mono hsub) (hg.mono hsub) ha.le hb.le
        exact ⟨z, hz, h2.symm⟩
    obtain ⟨z, hz, h2⟩ := hz
    refine ⟨z, ⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩, hsub hz, h2⟩
    · rintro rfl
      split_ifs at ha
      exacts [ha.ne h2, ha.ne h2.symm]
    · rintro rfl
      split_ifs at hb
      exacts [hb.ne h2, hb.ne h2.symm]
  choose z hz hz' using key
  have hmono : StrictMono z := by
    intro i j hij
    refine (hz i).2.trans_le ((hy.monotone ?_).trans (hz j).1.le)
    rw [Fin.le_def]
    simpa using hij
  calc (k : ℕ∞) = (Set.range z).encard := by
        rw [← Set.image_univ, hmono.injective.encard_image, Set.encard_univ]
        simp
    _ ≤ _ := Set.encard_le_encard (by
        rintro _ ⟨i, rfl⟩
        exact hz' i)

/-- **Envelopes and Davenport–Schinzel sequences.** If the functions are continuous and any two of
them have at most `s` common points, then the words along the lower envelope are Davenport–Schinzel
sequences of order `s`. -/
theorem IsEnvelopeWord.isDavenportSchinzel (hw : IsEnvelopeWord (fun _ => Set.univ) f w)
    (hf : ∀ i, Continuous (f i)) (h : ∀ a b, a ≠ b → {x | f a x = f b x}.encard ≤ s) :
    IsDavenportSchinzel s w := by
  refine hw.isDavenportSchinzel_of_not_alternates fun a b hab hA => ?_
  have h1 := hA.le_encard (k := s + 1) Set.ordConnected_univ (hf a).continuousOn
    (hf b).continuousOn
  simp only [Set.mem_univ, true_and] at h1
  exact absurd (h1.trans (h a b hab)) (by exact_mod_cast Nat.not_succ_le_self s)

/-- **Envelopes of partially defined functions.** If the functions are continuous on intervals and
any two of them have at most `s` common points, then the words along the lower envelope are
Davenport–Schinzel sequences of order `s + 2`. -/
theorem IsEnvelopeWord.isDavenportSchinzel_add_two (hw : IsEnvelopeWord D f w)
    (hD : ∀ i, (D i).OrdConnected) (hf : ∀ i, ContinuousOn (f i) (D i))
    (h : ∀ a b, a ≠ b → {x ∈ D a ∩ D b | f a x = f b x}.encard ≤ s) :
    IsDavenportSchinzel (s + 2) w := by
  refine hw.isDavenportSchinzel_add_two_of_not_alternates hD fun a b hab hA => ?_
  have h1 := hA.le_encard (k := s + 1) ((hD a).inter (hD b))
    ((hf a).mono Set.inter_subset_left) ((hf b).mono Set.inter_subset_right)
  exact absurd (h1.trans (h a b hab)) (by exact_mod_cast Nat.not_succ_le_self s)

end Continuous

end TopComb.LowerEnvelopes
