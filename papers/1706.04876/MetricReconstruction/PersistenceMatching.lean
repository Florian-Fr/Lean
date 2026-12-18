module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Matching finite families by ordered prefixes

The multiplicity inequalities for a monomorphism of interval sums compare
births among intervals with the same death. This module constructs the
matching from those inequalities. Its order of matching is by increasing
birth, with any order among bars born at the same point.
-/

public section

open Set

namespace MetricReconstruction

section Prefix

variable {A B C : Type*} [LinearOrder C]

/-- Number of tags in a finite family with birth at most the given cut. -/
@[expose] def persistencePrefixCount (birth : A → C) (S : Finset A) (cut : C) : ℕ :=
  (S.filter (fun i => birth i ≤ cut)).card

private theorem prefixCount_pos_of_mem {birth : A → C} {S : Finset A} {cut : C}
    {i : A} (hi : i ∈ S) (hcut : birth i ≤ cut) :
    0 < persistencePrefixCount birth S cut :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hcut⟩⟩

private theorem prefixCount_eq_zero_of_lt_min {birth : A → C} {S : Finset A} {cut : C}
    (h : ∀ i ∈ S, cut < birth i) : persistencePrefixCount birth S cut = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  exact fun i hi hle => (h i hi).not_ge hle

private theorem prefixCount_erase_of_mem [DecidableEq A] {birth : A → C}
    {S : Finset A} {i : A} {cut : C} (hi : i ∈ S) (hcut : birth i ≤ cut) :
    persistencePrefixCount birth (S.erase i) cut = persistencePrefixCount birth S cut - 1 := by
  rw [persistencePrefixCount, persistencePrefixCount, Finset.filter_erase,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, hcut⟩)]

/-- Match a finite source family into a finite target family by increasing birth. The first
prefix inequality gives a target birth at most the source birth. The reverse prefix inequality
at the cuts in `Q` controls how far the source birth can lie above its match. Every target
tag whose birth lies in `Q` is matched. -/
theorem exists_embedding_of_persistencePrefixCounts
    (birthA : A → C) (birthB : B → C) {Q : Set C}
    (shift : C → C) (hshift : Monotone shift) (S : Finset A) (T : Finset B) :
    (∀ x, persistencePrefixCount birthA S x ≤ persistencePrefixCount birthB T x) →
    (∀ x ∈ Q, persistencePrefixCount birthB T x ≤ persistencePrefixCount birthA S (shift x)) →
    (∀ i ∈ S, ∀ j ∈ T, birthB j ∉ Q → birthA i ≤ shift (birthB j)) →
    ∃ e : S ↪ T,
      (∀ i : S, birthB (e i) ≤ birthA i ∧ birthA i ≤ shift (birthB (e i))) ∧
      (∀ j : T, j ∉ Set.range e → birthB j ∉ Q) := by
  classical
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    intro hforw hback hlate
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha, hminA⟩ := Finset.exists_min_image S birthA hs
      have ht : T.Nonempty := by
        have hp : 0 < persistencePrefixCount birthB T (birthA a) :=
          (prefixCount_pos_of_mem ha le_rfl).trans_le (hforw _)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
        exact ⟨j, (Finset.mem_filter.mp hj).1⟩
      obtain ⟨b, hb, hminB⟩ := Finset.exists_min_image T birthB ht
      have hab : birthB b ≤ birthA a := by
        have hp : 0 < persistencePrefixCount birthB T (birthA a) :=
          (prefixCount_pos_of_mem ha le_rfl).trans_le (hforw _)
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
        have hj' := Finset.mem_filter.mp hj
        exact (hminB j hj'.1).trans hj'.2
      have hba : birthA a ≤ shift (birthB b) := by
        by_cases h : birthB b ∈ Q
        · have hp : 0 < persistencePrefixCount birthA S (shift (birthB b)) :=
            (prefixCount_pos_of_mem hb le_rfl).trans_le (hback _ h)
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
          have hi' := Finset.mem_filter.mp hi
          exact (hminA i hi'.1).trans hi'.2
        · exact hlate a ha b hb h
      have hforw' (x : C) : persistencePrefixCount birthA (S.erase a) x ≤
          persistencePrefixCount birthB (T.erase b) x := by
        by_cases hx : birthA a ≤ x
        · rw [prefixCount_erase_of_mem ha hx, prefixCount_erase_of_mem hb (hab.trans hx)]
          exact Nat.sub_le_sub_right (hforw x) 1
        · rw [prefixCount_eq_zero_of_lt_min (fun i hi =>
            (lt_of_not_ge hx).trans_le (hminA i (Finset.mem_of_mem_erase hi)))]
          exact Nat.zero_le _
      have hback' (x : C) (hx : x ∈ Q) : persistencePrefixCount birthB (T.erase b) x ≤
          persistencePrefixCount birthA (S.erase a) (shift x) := by
        by_cases hx' : birthB b ≤ x
        · rw [prefixCount_erase_of_mem hb hx',
            prefixCount_erase_of_mem ha (hba.trans (hshift hx'))]
          exact Nat.sub_le_sub_right (hback x hx) 1
        · rw [prefixCount_eq_zero_of_lt_min (fun j hj =>
            (lt_of_not_ge hx').trans_le (hminB j (Finset.mem_of_mem_erase hj)))]
          exact Nat.zero_le _
      obtain ⟨e', hpair', hunmatched'⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
        (T.erase b) hforw' hback' (fun i hi j hj =>
          hlate i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
      let rest (i : S) (hi : (i : A) ≠ a) : T.erase b :=
        e' ⟨i, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
      let f (i : S) : T := if hi : (i : A) = a then ⟨b, hb⟩
        else ⟨rest i hi, Finset.mem_of_mem_erase (rest i hi).2⟩
      have hf_a {i : S} (hi : (i : A) = a) : (f i : B) = b := by simp [f, hi]
      have hf_ne {i : S} (hi : (i : A) ≠ a) : (f i : B) = (rest i hi : B) := by
        simp [f, hi]
      have hf_ne_b {i : S} (hi : (i : A) ≠ a) : (f i : B) ≠ b :=
        hf_ne hi ▸ (Finset.mem_erase.mp (rest i hi).2).1
      have hfi : Function.Injective f := by
        intro i j hij
        have he := congrArg Subtype.val hij
        by_cases hi : (i : A) = a
        · by_cases hj : (j : A) = a
          · exact Subtype.ext (hi.trans hj.symm)
          · exact (hf_ne_b hj (he.symm.trans (hf_a hi))).elim
        · by_cases hj : (j : A) = a
          · exact (hf_ne_b hi (he.trans (hf_a hj))).elim
          · have hr : rest i hi = rest j hj :=
              Subtype.ext ((hf_ne hi).symm.trans (he.trans (hf_ne hj)))
            exact Subtype.ext (congrArg (fun q : S.erase a => (q : A)) (e'.injective hr))
      refine ⟨⟨f, hfi⟩, ?_, ?_⟩
      · intro i
        change birthB (f i : B) ≤ birthA i ∧ birthA i ≤ shift (birthB (f i : B))
        by_cases hi : (i : A) = a
        · rw [hf_a hi, hi]
          exact ⟨hab, hba⟩
        · rw [hf_ne hi]
          exact hpair' ⟨i, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
      · intro j hj
        have hjb : (j : B) ≠ b := by
          intro h
          apply hj
          exact ⟨⟨a, ha⟩, Subtype.ext ((hf_a rfl).trans h.symm)⟩
        let j' : T.erase b := ⟨j, Finset.mem_erase.mpr ⟨hjb, j.2⟩⟩
        apply hunmatched' j'
        rintro ⟨i', hi'⟩
        apply hj
        let i : S := ⟨i', Finset.mem_of_mem_erase i'.2⟩
        have hia : (i : A) ≠ a := (Finset.mem_erase.mp i'.2).1
        refine ⟨i, Subtype.ext ((hf_ne hia).trans ?_)⟩
        exact congrArg Subtype.val hi'
    · have he (i : S) : False := hs ⟨i, i.2⟩
      refine ⟨⟨fun i => (he i).elim, fun i _ _ => (he i).elim⟩,
        fun i => (he i).elim, ?_⟩
      intro j _ h
      have hp := hback (birthB j) h
      have hzero : persistencePrefixCount birthA S (shift (birthB j)) = 0 :=
        prefixCount_eq_zero_of_lt_min (fun i hi => (hs ⟨i, hi⟩).elim)
      rw [hzero] at hp
      exact (prefixCount_pos_of_mem j.2 le_rfl).not_ge hp

end Prefix

section Death

variable {A B C D : Type*} [Fintype A] [Fintype B] [LinearOrder C] [DecidableEq D]

/-- The tags whose right endpoint is the specified death. -/
def persistenceDeathFiber {T : Type*} [Fintype T] (death : T → D) (d : D) : Finset T :=
  Finset.univ.filter (fun i => death i = d)

@[simp] theorem mem_persistenceDeathFiber {T : Type*} [Fintype T] (death : T → D)
    (d : D) (i : T) : i ∈ persistenceDeathFiber death d ↔ death i = d := by
  simp [persistenceDeathFiber]

/-- Match finite families of bars while preserving the right endpoint. The prefix
conditions apply separately at each death. Target tags whose births lie in the tested
set for their death are included in the matching. -/
theorem exists_deathPreservingEmbedding_of_persistencePrefixCounts
    (birthA : A → C) (birthB : B → C) (deathA : A → D) (deathB : B → D)
    (Q : D → Set C) (shift : C → C) (hshift : Monotone shift)
    (hforw : ∀ d x,
      persistencePrefixCount birthA (persistenceDeathFiber deathA d) x ≤
        persistencePrefixCount birthB (persistenceDeathFiber deathB d) x)
    (hback : ∀ d x, x ∈ Q d →
      persistencePrefixCount birthB (persistenceDeathFiber deathB d) x ≤
        persistencePrefixCount birthA (persistenceDeathFiber deathA d) (shift x))
    (hlate : ∀ i j, deathA i = deathB j → birthB j ∉ Q (deathB j) →
      birthA i ≤ shift (birthB j)) :
    ∃ e : A ↪ B,
      (∀ i, deathB (e i) = deathA i ∧ birthB (e i) ≤ birthA i ∧
        birthA i ≤ shift (birthB (e i))) ∧
      (∀ j, j ∉ Set.range e → birthB j ∉ Q (deathB j)) := by
  classical
  let SA (d : D) := persistenceDeathFiber deathA d
  let SB (d : D) := persistenceDeathFiber deathB d
  have hmatch (d : D) := exists_embedding_of_persistencePrefixCounts birthA birthB
    (Q := Q d) shift hshift (SA d) (SB d) (hforw d) (hback d) (by
      intro i hi j hj hq
      have hi' := (mem_persistenceDeathFiber deathA d i).mp hi
      have hj' := (mem_persistenceDeathFiber deathB d j).mp hj
      exact hlate i j (hi'.trans hj'.symm) (hj'.symm ▸ hq))
  let g (d : D) : SA d ↪ SB d := (hmatch d).choose
  let iAt (i : A) {d : D} (hi : deathA i = d) : SA d :=
    ⟨i, (mem_persistenceDeathFiber deathA d i).mpr hi⟩
  let f (i : A) : B := g (deathA i) (iAt i rfl)
  have hf_at (i : A) {d : D} (hi : deathA i = d) :
      f i = (g d (iAt i hi) : B) := by
    subst d
    rfl
  have hdeath (i : A) : deathB (f i) = deathA i :=
    (mem_persistenceDeathFiber deathB (deathA i) (f i)).mp (g _ _).property
  have hfi : Function.Injective f := by
    intro i j he
    have hij : deathA i = deathA j := by rw [← hdeath i, ← hdeath j, he]
    have hg : g (deathA j) (iAt i hij) = g (deathA j) (iAt j rfl) :=
      Subtype.ext ((hf_at i hij).symm.trans he)
    exact congrArg (fun q : SA (deathA j) => (q : A)) ((g _).injective hg)
  refine ⟨⟨f, hfi⟩, ?_, ?_⟩
  · intro i
    exact ⟨hdeath i, (hmatch (deathA i)).choose_spec.1 (iAt i rfl)⟩
  · intro j hj
    let j' : SB (deathB j) := ⟨j, (mem_persistenceDeathFiber deathB _ _).mpr rfl⟩
    apply (hmatch (deathB j)).choose_spec.2 j'
    rintro ⟨i, hi⟩
    apply hj
    have hid : deathA i = deathB j := (mem_persistenceDeathFiber deathA _ _).mp i.property
    exact ⟨i, (hf_at i hid).trans (congrArg (fun q : SB (deathB j) => (q : B)) hi)⟩

end Death

end MetricReconstruction
