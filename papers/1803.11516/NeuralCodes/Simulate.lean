module

public import NeuralCodes.Checker
public import NeuralCodes.SimulateSize
import Mathlib.Data.Fintype.Sigma

/-!
# Simulation of a polynomial time verifier by synchronous stack operations

Each label of a TM2 machine contains a statement of bounded depth. The finite controller
retains the current substatement and the TM2 register. Executing one constructor at a
time makes each transition perform at most one stack operation. A final transition reads
the answer off the output stack. Both possible answers persist, so a rejecting computation
cannot have accepted at any time.
-/

@[expose] public section

open Turing Turing.TM2 Turing.TM2.Stmt

namespace NeuralCodes.Cook
namespace Simulate

noncomputable section

variable (M : FinTM2)

/-- The disjoint union tags each stack symbol by its stack index. -/
private abbrev Letter := Sigma M.Γ

private abbrev State := (Code M × M.σ) ⊕ Option Bool
private abbrev Memory := M.K → List (Letter M)
private abbrev Heads := M.K → Option (Letter M)
private abbrev Ops := M.K → Stack.Op (Letter M)
private abbrev Storage := ∀ k, List (M.Γ k)

private def inject (s : Storage M) : Memory M :=
  fun k => (s k).map (Sigma.mk k)

private def read (k : M.K) : Option (Letter M) → Option (M.Γ k)
  | none => none
  | some ⟨j, a⟩ => if e : j = k then some (e ▸ a) else none

private def heads (s : Storage M) : Heads M := fun k => (inject M s k).head?

private theorem read_heads (s : Storage M) (k : M.K) :
    read M k (heads M s k) = (s k).head? := by
  simp only [heads, inject, List.head?_map]
  cases (s k).head? <;> simp [read]

private def stay : Ops M := fun _ => .stay

private def single (k : M.K) (o : Stack.Op (Letter M)) : Ops M :=
  fun j => if j = k then o else .stay

private def act (o : Ops M) (s : Storage M) : Memory M :=
  fun k => (o k).act (inject M s k)

private theorem act_push (k : M.K) (a : M.Γ k) (s : Storage M) :
    act M (single M k (.push ⟨k, a⟩)) s =
      inject M (Function.update s k (a :: s k)) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [single, act, inject, Stack.Op.act]
  simp [single, act, inject, Stack.Op.act, h]

private theorem act_pop (k : M.K) (s : Storage M) :
    act M (single M k .pop) s = inject M (Function.update s k (s k).tail) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [single, act, inject, Stack.Op.act]
  simp [single, act, inject, Stack.Op.act, h]

private def enter (q : M.Stmt) (v : M.σ) : State M := .inl (code M q, v)

private def micro (v : M.σ) (t : Heads M) : M.Stmt → State M × Ops M
  | push k f q => (enter M q v, single M k (.push ⟨k, f v⟩))
  | peek k f q => (enter M q (f v (read M k (t k))), stay M)
  | pop k f q => (enter M q (f v (read M k (t k))), single M k .pop)
  | load f q => (enter M q (f v), stay M)
  | branch f q q' => (enter M (cond (f v) q q') v, stay M)
  | goto f => (enter M (M.m (f v)) v, stay M)
  | halt => (.inr none, stay M)

variable (i : Option Bool → M.Γ M.k₀) (r : M.Γ M.k₁ → Bool)

private def checker : Checker (Letter M) M.K (State M) where
  input := M.k₀
  symbol b := ⟨M.k₀, i b⟩
  start := enter M (M.m M.main) M.initialState
  accept z := z = .inr (some true)
  step s t := match s with
    | .inl (q, v) => micro M v t q.val
    | .inr none => (.inr ((read M M.k₁ (t M.k₁)).map r), stay M)
    | .inr (some b) => (.inr (some b), stay M)

private def running (q : M.Stmt) (v : M.σ) (s : Storage M) : State M × Memory M :=
  (enter M q v, inject M s)

private def lift (c : M.Cfg) : State M × Memory M :=
  match c.l with
  | some l => running M (M.m l) c.var c.stk
  | none => (.inr none, inject M c.stk)

private theorem tick_running {q : M.Stmt} (h : Valid M q) (v : M.σ) (s : Storage M) :
    (checker M i r).tick (running M q v s) =
      ((micro M v (heads M s) q).1, act M (micro M v (heads M s) q).2 s) := by
  change ((micro M v (heads M s) (code M q).val).1,
    act M (micro M v (heads M s) (code M q).val).2 s) = _
  rw [val_code M h]

private theorem statement (q : M.Stmt) (v : M.σ) (s : Storage M) (h : Valid M q) :
    ∃ t ≤ depth q, (checker M i r).tick^[t] (running M q v s) = lift M (stepAux q v s) := by
  classical
  induction q generalizing v s with
  | push k f q ih =>
    have hq : Valid M q := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem stmts₁_self)
    obtain ⟨t, ht, hr⟩ := ih v (Function.update s k (f v :: s k)) hq
    refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
    rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux]
    simp only [act_push]
    exact hr
  | peek k f q ih =>
    have hq : Valid M q := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem stmts₁_self)
    obtain ⟨t, ht, hr⟩ := ih (f v (s k).head?) s hq
    refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
    rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux, read_heads]
    exact hr
  | pop k f q ih =>
    have hq : Valid M q := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem stmts₁_self)
    obtain ⟨t, ht, hr⟩ := ih (f v (s k).head?) (Function.update s k (s k).tail) hq
    refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
    rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux, read_heads]
    simp only [act_pop]
    exact hr
  | load f q ih =>
    have hq : Valid M q := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem stmts₁_self)
    obtain ⟨t, ht, hr⟩ := ih (f v) s hq
    refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
    rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux]
    exact hr
  | branch f p q ihp ihq =>
    have hp : Valid M p := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ stmts₁_self))
    have hq : Valid M q := valid_sub h (by
      rw [stmts₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ stmts₁_self))
    cases he : f v
    · obtain ⟨t, ht, hr⟩ := ihq v s hq
      refine ⟨t + 1, Nat.succ_le_succ (ht.trans (le_max_right _ _)), ?_⟩
      rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux, he]
      exact hr
    · obtain ⟨t, ht, hr⟩ := ihp v s hp
      refine ⟨t + 1, Nat.succ_le_succ (ht.trans (le_max_left _ _)), ?_⟩
      rw [Function.iterate_succ_apply, tick_running M i r h, micro, stepAux, he]
      exact hr
  | goto f | halt =>
    refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one, tick_running M i r h, micro, stepAux]
    rfl

private theorem simulation (n : ℕ) (c d : M.Cfg)
    (h : (flip bind M.step)^[n] (some c) = some d) :
    ∃ t ≤ bound M * n, (checker M i r).tick^[t] (lift M c) = lift M d := by
  induction n generalizing c with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨0, Nat.zero_le _, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨_ | l, v, s⟩ := c
    · have hn : (flip bind M.step)^[n] none = none :=
        Function.iterate_fixed (f := flip bind M.step) (x := none) rfl n
      exact absurd (hn.symm.trans h) (by simp)
    obtain ⟨t, ht, hr⟩ := statement M i r (M.m l) v s (valid_label M l)
    obtain ⟨u, hu, hs⟩ := ih (stepAux (M.m l) v s) h
    refine ⟨u + t, by rw [Nat.mul_succ]; exact Nat.add_le_add hu (ht.trans (le_bound M l)), ?_⟩
    rw [Function.iterate_add_apply]
    exact (congrArg ((checker M i r).tick^[u]) hr).trans hs

private theorem init (u : Tape) :
    lift M (initList M (u.map i)) =
      ((checker M i r).start, Stack.single M.k₀ (u.map (checker M i r).symbol)) := by
  refine Prod.ext rfl ?_
  change inject M (initList M (u.map i)).stk = _
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [inject, initList, Stack.single, List.map_map]
    intro _ _
    rfl
  simp [inject, initList, Stack.single, h]

private theorem halt (a : M.Γ M.k₁) :
    ((checker M i r).tick (lift M (haltList M [a]))).1 = .inr (some (r a)) := by
  change Sum.inr ((read M M.k₁ (heads M (haltList M [a]).stk M.k₁)).map r) = _
  rw [read_heads]
  simp [haltList]

private theorem freeze (u : Tape) {t : ℕ} {b : Bool}
    (ht : ((checker M i r).run u t).1 = .inr (some b)) (n : ℕ) :
    ((checker M i r).run u (n + t)).1 = .inr (some b) := by
  have hfix : (checker M i r).tick ((checker M i r).run u t) = (checker M i r).run u t := by
    generalize (checker M i r).run u t = c at *
    obtain ⟨s, v⟩ := c
    change s = _ at ht
    subst s
    rfl
  rw [Checker.run, Function.iterate_add_apply]
  exact (congrArg Prod.fst (Function.iterate_fixed hfix n)).trans ht

private theorem unique (u : Tape) {s t : ℕ} {a b : Bool}
    (hs : ((checker M i r).run u s).1 = .inr (some a))
    (ht : ((checker M i r).run u t).1 = .inr (some b)) : a = b := by
  have hs' := freeze M i r u hs t
  rw [Nat.add_comm] at hs'
  exact Option.some.inj (Sum.inr.inj (hs'.symm.trans (freeze M i r u ht s)))

end
end Simulate

open Simulate

/-- A polynomial time TM2 verifier with finite alphabets yields a synchronous verifier.
Its time polynomial is multiplied by the maximum statement depth, with one further step
to read the answer. -/
theorem tm_checked {f : Tape → Bool}
    (M : TM2ComputableInPolyTime id id (fun u => [f u])) (hM : ∀ k, Finite (M.tm.Γ k)) :
    Checked f := by
  let _ := M.tm.kFin
  let _ := M.tm.σFin
  let _ (k) := hM k
  let _ (k) := Fintype.ofFinite (M.tm.Γ k)
  let P := checker M.tm M.inputAlphabet.invFun M.outputAlphabet
  let p := Polynomial.C (bound M.tm) * M.time + 1
  have run (u : Tape) : ∃ t ≤ p.eval u.length, (P.run u t).1 = .inr (some (f u)) := by
    have h := M.outputsFun u
    let a := M.outputAlphabet.invFun (f u)
    obtain ⟨t, ht, hr⟩ := simulation M.tm M.inputAlphabet.invFun M.outputAlphabet h.steps
      (initList M.tm (u.map M.inputAlphabet.invFun)) (haltList M.tm [a]) h.evals_in_steps
    refine ⟨t + 1, ?_, ?_⟩
    · simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one]
      exact Nat.succ_le_succ (ht.trans (Nat.mul_le_mul_left _ h.steps_le_m))
    rw [init M.tm M.inputAlphabet.invFun M.outputAlphabet] at hr
    rw [Checker.run, Function.iterate_succ_apply']
    change (P.tick (P.tick^[t] (P.start, Stack.single M.tm.k₀ (u.map P.symbol)))).1 = _
    rw [hr, Simulate.halt]
    simp [a]
  refine ⟨Letter M.tm, M.tm.K, State M.tm, inferInstance, inferInstance, inferInstance,
    inferInstance, P, p, ?_, ?_⟩
  · intro u t ht
    obtain ⟨s, -, hs⟩ := run u
    exact unique M.tm M.inputAlphabet.invFun M.outputAlphabet u hs ht
  intro u hu
  obtain ⟨s, hs, h⟩ := run u
  rw [hu] at h
  exact ⟨s, hs, h⟩

end NeuralCodes.Cook
