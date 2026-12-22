module

public import NeuralCodes.CounterCmd

/-!
# Bounded loops and copying counter registers

The invariant of a bounded loop is indexed by the number of iterations already
performed. The body must leave the decremented loop counter unchanged.
Copying a register first counts its contents into two counters and then restores
the source from one of them.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function

/-- A loop of exactly `n` iterations, with invariant `P`. -/
theorem exec_loop {s : Store} {i n : ℕ} {body : Cmd} (P : ℕ → Store → Prop)
    (hi : s i = n) (hs : P 0 s)
    (hstep : ∀ j u, j < n → u i = n - j → P j u →
      ∃ v, Exec body (update u i (u i - 1)) v ∧ v i = n - (j + 1) ∧ P (j + 1) v) :
    ∃ t, Exec (.loop i body) s t ∧ t i = 0 ∧ P n t := by
  have aux (m : ℕ) : ∀ j u, j + m = n → u i = m → P j u →
      ∃ t, Exec (.loop i body) u t ∧ t i = 0 ∧ P n t := by
    induction m with
    | zero =>
      intro j u hj hu hp
      exact ⟨u, .zero hu, hu, (show j = n by omega) ▸ hp⟩
    | succ m ih =>
      intro j u hj hu hp
      obtain ⟨v, he, hv, hq⟩ := hstep j u (by omega) (by omega) hp
      obtain ⟨t, ht, hz, hr⟩ := ih (j + 1) v (by omega) (by omega) hq
      exact ⟨t, .step (by omega) he ht, hz, hr⟩
  exact aux n 0 s (Nat.zero_add _) hi hs

/-- Clear a register by exhausting it. -/
def clear (i : ℕ) : Cmd := .loop i .skip

theorem exec_clear (s : Store) (i : ℕ) : Exec (clear i) s (update s i 0) := by
  have h : ∀ m, Exec (clear i) (update s i m) (update s i 0) := by
    intro m
    induction m with
    | zero => exact .zero (update_self _ _ _)
    | succ m ih =>
      refine .step (by simp) (.skip _) ?_
      simpa [clear] using ih
  simpa using h (s i)

/-- Copy register `i` to `k`, using `l` as a temporary counter. -/
def copy (i k l : ℕ) : Cmd :=
  .seq (clear k) (.seq (clear l)
    (.seq (.loop i (.seq (.inc k) (.inc l))) (.loop l (.inc i))))

private theorem split_count (s : Store) {i k l : ℕ}
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    Exec (.loop i (.seq (.inc k) (.inc l))) (update (update s k 0) l 0)
      (update (update (update s i 0) k (s i)) l (s i)) := by
  let P (j : ℕ) (u : Store) := u = update (update (update s i (s i - j)) k j) l j
  have hi : (update (update s k 0) l 0) i = s i := by simp [hik, hil]
  obtain ⟨v, hv, -, hp⟩ := exec_loop (body := .seq (.inc k) (.inc l)) P hi
    (by simp [P]) (by
      intro j u hj hu hp
      subst u
      refine ⟨_, .seq (.inc _ _) (.inc _ _), ?_, ?_⟩
      · simp [hik, hil, Nat.sub_sub]
      · unfold P
        funext a
        by_cases ai : a = i
        · subst a; simp [hik, hil, Nat.sub_sub]
        by_cases ak : a = k
        · subst a; simp [hik.symm, hkl]
        by_cases al : a = l
        · subst a; simp [hil.symm, hkl.symm]
        simp [ai, ak, al])
  simpa [hp, P] using hv

/-- Copying preserves the source and every register other than the destination and
the scratch register, and returns the scratch register to zero. -/
theorem exec_copy (s : Store) {i k l : ℕ} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    Exec (copy i k l) s (update (update s k (s i)) l 0) := by
  refine .seq (exec_clear _ _) (.seq (exec_clear _ _) (.seq (split_count s hik hil hkl) ?_))
  let P (j : ℕ) (u : Store) := u = update (update (update s i j) k (s i)) l (s i - j)
  have hz : (update (update (update s i 0) k (s i)) l (s i)) l = s i := by simp
  obtain ⟨v, hv, -, hp⟩ := exec_loop (body := .inc i) P hz rfl (by
    intro j u hj hu h
    subst u
    refine ⟨_, .inc _ _, ?_, ?_⟩
    · simp [hil.symm, Nat.sub_sub]
    · unfold P
      funext a
      by_cases ai : a = i
      · subst a; simp [hik, hil]
      by_cases al : a = l
      · subst a; simp [hil.symm, Nat.sub_sub]
      by_cases ak : a = k
      · subst a; simp [hik.symm, hkl]
      simp [ai, al, ak])
  simpa [hp, P] using hv

end NeuralCodes.Counter
