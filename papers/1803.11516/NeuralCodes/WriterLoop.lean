module

public import NeuralCodes.Writer

/-!
# Printing over suffixes

A loop traverses the successive suffixes of a cursor, including the empty suffix. Each
iteration appends a block of output by pushing it onto the output stack in reverse order.
The loop restores the cursor by rewinding the prefix stack.
-/

@[expose] public section

namespace NeuralCodes.Stack

open Function

namespace WriterLoop

variable {A S I : Type} [DecidableEq I] (P : Program A (Option (Keys I)) S) (i : I)

/-- After the body returns, advance to the next suffix or rewind the entire prefix. -/
private def loop : Program A (Option (Keys I)) (S ⊕ Bool) where
  start := .inl P.start
  step
    | .inl s, v =>
      let t := P.step s v
      (.inl (t.1.elim Sum.inl (fun _ => .inr false)), t.2)
    | .inr false, v =>
      match v (some (i, none)) with
      | some a => (.inl (.inl P.start), fun k =>
          if k = some (i, none) then .pop else if k = some (i, some true) then .push a
          else .stay)
      | none => (.inl (.inr true), fun _ => .stay)
    | .inr true, v =>
      match v (some (i, some true)) with
      | some a => (.inl (.inr true), fun k =>
          if k = some (i, some true) then .pop else if k = some (i, none) then .push a
          else .stay)
      | none => (.inr true, fun _ => .stay)

private theorem tick_inner (s : S) (x : Option (Keys I) → List A) :
    (loop P i).tick (.inl s) x =
      (.inl ((P.tick s x).1.elim Sum.inl
        (fun _ => .inr false)), (P.tick s x).2) := rfl

private theorem inner {s x n b y m c z} (h : P.Run s x n b y)
    (hr : (loop P i).Run (.inr false) y m c z) :
    (loop P i).Run (.inl s) x (m + n) c z := by
  induction h with
  | last he => exact .more (by rw [tick_inner, he]; rfl) hr
  | more he _ ih => exact .more (by rw [tick_inner, he]; rfl) (ih hr)

variable (x u : I → List A)

private def atSuffix (l r : List A) := outBuf (update x i l) (update u i r)

private theorem advance (a : A) (l r z : List A) :
    (loop P i).tick (.inr false) (atSuffix i x u (a :: l) r z) =
      (.inl (.inl P.start), atSuffix i x u l (a :: r) z) := by
  simp only [Program.tick, loop, atSuffix, outBuf, buf, update_self, List.head?_cons]
  congr 1
  funext k
  rcases k with _ | ⟨j, k⟩
  · rfl
  by_cases h : j = i
  · subst j
    rcases k with _ | (_ | _) <;> simp [Op.act, outBuf, buf]
  · rcases k with _ | (_ | _) <;> simp [Op.act, outBuf, buf, h]

private theorem back (a : A) (l r z : List A) :
    (loop P i).tick (.inr true) (atSuffix i x u l (a :: r) z) =
      (.inl (.inr true), atSuffix i x u (a :: l) r z) := by
  simp only [Program.tick, loop, atSuffix, outBuf, buf, update_self, List.head?_cons]
  congr 1
  funext k
  rcases k with _ | ⟨j, k⟩
  · rfl
  by_cases h : j = i
  · subst j
    rcases k with _ | (_ | _) <;> simp [Op.act, outBuf, buf]
  · rcases k with _ | (_ | _) <;> simp [Op.act, outBuf, buf, h]

private theorem rewind (l r z : List A) :
    (loop P i).Run (.inr true) (atSuffix i x u l r z) (r.length + 1) true
      (atSuffix i x u (r.reverse ++ l) [] z) := by
  induction r generalizing l with
  | nil =>
    apply Program.Run.last
    simp [Program.tick, loop, atSuffix, outBuf, buf, Op.act]
    rfl
  | cons a r ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .more (back P i x u a l r z) (ih _)

private theorem exhausted (r z : List A) :
    (loop P i).Run (.inr false) (atSuffix i x u [] r z) (r.length + 2) true
      (atSuffix i x u (r.reverse ++ []) [] z) := by
  refine .more ?_ (rewind P i x u [] r z)
  simp [Program.tick, loop, atSuffix, outBuf, buf, Op.act]
  rfl

private theorem loop_run {f : (I → List A) → List A} (d : ℕ) (l r z : List A)
    (h : ∀ t : List A, t <:+ l → ∀ v w, ∃ n b, n ≤ d ∧
      P.Run P.start (atSuffix i x u t v w) n b
        (atSuffix i x u t v ((f (update x i t)).reverse ++ w))) :
    ∃ n, n ≤ (l.length + 1) * (d + 2) + r.length ∧
      (loop P i).Run (.inl P.start) (atSuffix i x u l r z) n true
        (atSuffix i x u (r.reverse ++ l) []
          ((l.tails.flatMap fun t => f (update x i t)).reverse ++ z)) := by
  induction l generalizing r z with
  | nil =>
    obtain ⟨n, b, hn, hr⟩ := h [] List.suffix_rfl r z
    rw [show ([] : List A).tails = [[]] by rfl, List.flatMap_singleton]
    refine ⟨_, ?_, inner P i hr (exhausted P i x u r _)⟩
    simp only [List.length_nil, zero_add, one_mul]
    omega
  | cons a l ih =>
    obtain ⟨n, b, hn, hr⟩ := h (a :: l) List.suffix_rfl r z
    obtain ⟨m, hm, ht⟩ :=
      ih (a :: r) ((f (update x i (a :: l))).reverse ++ z)
        fun t hs => h t (hs.trans (List.suffix_cons a l))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at ht
    rw [List.tails_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
    refine ⟨_, ?_, inner P i hr (.more (advance P i x u a l r _) ht)⟩
    rw [List.length_cons, Nat.succ_mul]
    rw [List.length_cons] at hm
    omega

end WriterLoop

open WriterLoop Polynomial

/-- Print one block for each suffix, longest first, including the empty suffix.
A body of time bound `p(m)` gives a loop of time bound `(m + 1)(p(m) + 2)`. -/
theorem Prints.forSuffix {A I : Type} [DecidableEq I] {R : I → Prop}
    {f : (I → List A) → List A} (h : Prints R f) (i : I) (hi : ¬ R i) :
    Prints (fun j => j = i ∨ R j)
      (fun x => (x i).tails.flatMap fun t => f (update x i t)) := by
  obtain ⟨S, hS, P, p, hp⟩ := h
  refine ⟨S ⊕ Bool, inferInstance, loop P i, (X + 1) * (p + C 2), ?_⟩
  intro x u m hu hx z
  have hu' := hu i (Or.inl rfl)
  have hu0 : update u i [] = u := by rw [← hu', update_eq_self]
  have run := loop_run P i x u (f := f) (p.eval m) (x i) [] z (by
    intro t ht v w
    apply hp
    · intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      rw [update_of_ne hji]
      exact hu _ (Or.inr hj)
    · intro j
      by_cases hji : j = i
      · subst j
        rw [update_self]
        exact ht.length_le.trans (hx _)
      · rw [update_of_ne hji]
        exact hx _)
  obtain ⟨n, hn, hrun⟩ := run
  refine ⟨n, true, ?_, ?_⟩
  · simp only [eval_mul, eval_add, eval_X, eval_one, eval_C]
    simpa using hn.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (p.eval m + 2) (Nat.add_le_add_right (hx i) 1)) 0)
  · change (loop P i).Run (.inl P.start) _ _ _ _
    simpa only [atSuffix, update_eq_self, hu0, List.reverse_nil, List.nil_append] using hrun

end NeuralCodes.Stack
