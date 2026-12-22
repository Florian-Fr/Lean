module

public import NeuralCodes.LinkPredicates

/-!
# Verifying the collapse certificate of a single link

The first cursor names the missing face. The two other cursors visit input and
certificate rows. Selection by the tag of the missing face restricts both occurrence
and order tests to the appropriate link. A finite family of masks enumerates all
subfaces required by the coverage condition.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert Stack

private theorem group_iff {p : BitPair} {w : Word} {s : List Bool} :
    p ∈ group s (pairs w) ↔
      ∃ t : Word, t <:+ w ∧ pairRow t ∧ key (tracks t) = s ∧ clean (tracks t) = p := by
  simp only [group, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_pairs_iff]
  constructor
  · rintro ⟨q, ⟨⟨t, ht, hp, rfl⟩, hk⟩, he⟩
    exact ⟨t, ht, hp, hk, he⟩
  · rintro ⟨t, ht, hp, hk, he⟩
    exact ⟨_, ⟨⟨t, ht, hp, rfl⟩, hk⟩, he⟩

private theorem all_rows (P : BitPair → Prop) (w : Word) (s : List Bool) :
    (∀ t : Word, t <:+ w → pairRow t → key (tracks t) = s → P (clean (tracks t))) ↔
      ∀ p ∈ group s (pairs w), P p := by
  constructor
  · intro h p hp
    obtain ⟨t, ht, hr, hk, rfl⟩ := group_iff.mp hp
    exact h t ht hr hk
  · intro h t ht hr hk
    exact h _ (group_iff.mpr ⟨t, ht, hr, hk, rfl⟩)

private theorem some_row (P : BitPair → Prop) (w : Word) (s : List Bool) :
    (∃ t : Word, t <:+ w ∧ pairRow t ∧ key (tracks t) = s ∧ P (clean (tracks t))) ↔
      ∃ p ∈ group s (pairs w), P p := by
  constructor
  · rintro ⟨t, ht, hr, hk, hp⟩
    exact ⟨_, group_iff.mpr ⟨t, ht, hr, hk, rfl⟩, hp⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨t, ht, hr, hk, rfl⟩ := group_iff.mp hp
    exact ⟨t, ht, hr, hk, he⟩

private theorem masks (k : ℕ) (w v : Word) (s : List Bool) (P : List Bool → Prop) :
    (∀ b : Fin k → Bool, ∀ t : Word, t <:+ w → inputRow t →
      Fits v s (read (.mask (List.ofFn b)) t) → P (read (.mask (List.ofFn b)) t)) ↔
      ∀ r, Face k w r → Fits v s r → P r := by
  constructor
  · rintro h _ ⟨-, l, ⟨t, ht, hr, rfl⟩, b, rfl⟩ hf
    exact h b t ht hr hf
  · intro h b t ht hr hf
    exact h _ ⟨hf.1, _, ⟨t, ht, hr, rfl⟩, b, rfl⟩ hf

private def ordered (s : List Bool) (w v : Word) : Prop :=
  ∀ p : Word, p <:+ w → pairRow p → ∀ q : Word, q <:+ v → pairRow q →
    q.length < p.length → key (tracks p) = s → key (tracks q) = s →
      bitBefore (clean (tracks p)) (clean (tracks q))

private theorem ordered_iff (s : List Bool) (w : Word) :
    ordered s w w ↔ (group s (pairs w)).Pairwise bitBefore := by
  simp only [group, List.pairwise_map, List.pairwise_filter, pairwise_pairs_iff, decide_eq_true_eq]
  rfl

private theorem reserve {P : Env → Prop} (h : Tests (fun _ => False) P) : Tests (R 2) P :=
  h.mono (fun _ hf => hf.elim)

private theorem inner_le : ∀ i, i = 1 ∨ R 2 i → R 1 i := by
  rintro i (rfl | h)
  · exact le_rfl
  exact Nat.le_trans (by decide : 1 ≤ 2) h

private theorem last_le : ∀ i, i = 2 ∨ False → R 2 i := by
  rintro i (rfl | h)
  · exact le_rfl
  exact h.elim

private theorem test_end (a : View) :
    Tests (R 1) (fun x : Env => ∃ p ∈ group (read a (x 0)) (pairs (x 1)), p.1 = p.2) := by
  have ht := (test_pair 1).conj ((test_eq 1 0 .tag a).conj (test_eq 1 1 .lower .upper))
  apply ((reserve ht).exSuffix 1 (by unfold R; decide)).mono inner_le |>.of_iff
  intro x
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  exact some_row (fun p => p.1 = p.2) _ _

private theorem order_test (a : View) :
    Tests (R 1) (fun x : Env => ordered (read a (x 0)) (x 1) (x 2)) := by
  have hb := (test_eq (I := Fin 3) 1 1 .lower .upper).neg.conj
    ((test_sub 1 2 .lower .lower).neg.conj (test_sub 1 2 .lower .upper).neg)
  have htag := (test_eq 1 0 .tag a).imp ((test_eq 2 0 .tag a).imp hb)
  have hi := ((test_pair 2).imp (test_length.imp htag)).allSuffix 2 id
  have ht := (reserve (test_pair 1)).imp (hi.mono last_le)
  apply (ht.allSuffix 1 (by unfold R; decide)).mono inner_le |>.of_iff
  intro x
  simp [Function.update, ordered, bitBefore, read]

private theorem appears_in_group (a b : View) :
    Tests (R 2) (fun x : Env => ∃ p ∈ group (read a (x 0)) (pairs (x 2)),
        read b (x 1) = p.1 ∨ read b (x 1) = p.2) := by
  have ht := (test_pair 2).conj ((test_eq 2 0 .tag a).conj
    ((test_eq 1 2 b .lower).disj (test_eq 1 2 b .upper)))
  apply (ht.exSuffix 2 id).mono last_le |>.of_iff
  intro x
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  exact some_row (fun p => read b (x 1) = p.1 ∨ read b (x 1) = p.2) _ _

private theorem cover_test (k : ℕ) (a : View) :
    Tests (R 1) (fun x : Env => ∀ r, Face k (x 1) r → Fits (x 2) (read a (x 0)) r →
      ∃ p ∈ group (read a (x 0)) (pairs (x 2)), r = p.1 ∨ r = p.2) := by
  let P := fun (x : Env) r =>
    ∃ p ∈ group (read a (x 0)) (pairs (x 2)), r = p.1 ∨ r = p.2
  let Q := fun (x : Env) (b : Fin k → Bool) => ∀ t : Word, t <:+ x 1 → inputRow t →
    Fits (x 2) (read a (x 0)) (read (.mask (List.ofFn b)) t) →
      P x (read (.mask (List.ofFn b)) t)
  have ht (b : Fin k → Bool) : Tests (R 1) (fun x => Q x b) := by
    let v := View.mask (List.ofFn b)
    have hi := (reserve (test_data 1)).imp ((test_Fits a v).imp (appears_in_group a v))
    apply (hi.allSuffix 1 (by unfold R; decide)).mono inner_le |>.of_iff
    intro x
    simp [P, Q, v, Function.update]
  exact (test_all (P := Q) ht).of_iff (fun x => masks k _ _ _ (P x))

private theorem rows_test (a : View) :
    Tests (R 1) (fun x : Env => ∀ p ∈ group (read a (x 0)) (pairs (x 1)),
      bitOK p ∧ Fits (x 2) (read a (x 0)) p.1 ∧ Fits (x 2) (read a (x 0)) p.2) := by
  have he := test_eq (I := Fin 3) 1 1 .lower .upper
  have hb := ((test_sub 1 1 .lower .upper).conj he.neg).disj (he.conj (test_one 1 .lower))
  have hr := (reserve hb).conj ((test_Fits a .lower).conj (test_Fits a .upper))
  have hi := (reserve (test_pair 1)).imp ((reserve (test_eq 1 0 .tag a)).imp hr)
  apply (hi.allSuffix 1 (by unfold R; decide)).mono inner_le |>.of_iff
  intro x
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  exact all_rows (fun p => bitOK p ∧ Fits (x 2) (read a (x 0)) p.1 ∧
    Fits (x 2) (read a (x 0)) p.2) _ _

/-- The two free cursors must start on copies of the same word. The first cursor
already holds the row selecting the missing face. -/
theorem test_Good (k : ℕ) (a : View) :
    ∃ F : Env → Prop, Tests (R 1) F ∧ ∀ x : Env, x 1 = x 2 →
      (F x ↔ Good k (x 1) (read a (x 0)) (group (read a (x 0)) (pairs (x 1)))) := by
  have h := (rows_test a).conj ((cover_test k a).conj ((test_end a).conj (order_test a)))
  refine ⟨_, h, ?_⟩
  intro x hx
  simp only [← hx, ordered_iff, Good]

end NeuralCodes.LinkCert
