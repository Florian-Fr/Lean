module

public import NeuralCodes.CounterPrim
public import Mathlib.Computability.Halting

/-!
# A universal halting test by counter programs

Register zero stores a program index. Register one counts the successive bounds
for the primitive recursive evaluator, starting at zero. A positive value in
register two requests another trial. It becomes zero when the evaluation succeeds.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function Nat.Partrec Nat.Partrec.Code

private def flag (n k : ℕ) : ℕ :=
  bif (evaln k (Denumerable.ofNat Code n) 0).isSome then 0 else 1

private theorem flag_prim :
    Nat.Primrec' (fun v : List.Vector ℕ 2 => flag (v.get 0) (v.get 1)) := by
  have hp (i : Fin 2) : Primrec (fun v : List.Vector ℕ 2 => v.get i) :=
    Primrec.vector_get.comp .id (.const i)
  have h := primrec_evaln.comp (((hp 1).pair ((Primrec.ofNat Code).comp (hp 0))).pair
    (.const 0))
  exact Nat.Primrec'.of_prim ((Primrec.option_isSome.comp h).cond (.const 0) (.const 1))

private theorem flag_zero (n k : ℕ) :
    flag n k = 0 ↔ ∃ x, x ∈ evaln k (Denumerable.ofNat Code n) 0 := by
  unfold flag
  cases evaln k (Denumerable.ofNat Code n) 0 <;> simp

private def Trial (c : Cmd) : Prop :=
  ∀ s : Store, ∃ t : Store, Exec c (update s 2 (s 2 - 1)) t ∧
    t 0 = s 0 ∧ t 1 = s 1 + 1 ∧ t 2 = flag (s 0) (s 1)

variable {c : Cmd}

private theorem search_sound (hc : Trial c) {s u : Store}
    (h : Exec (.loop 2 c) s u) (hp : 0 < s 2) :
    (eval (Denumerable.ofNat Code (s 0)) 0).Dom := by
  generalize he : Cmd.loop 2 c = p at h
  induction h with
  | skip | inc | seq => contradiction
  | zero hz =>
    cases he
    omega
  | @step i b s t u _ hstep _ _ ih =>
    cases he
    obtain ⟨v, hv, heq, -, hf⟩ := hc s
    obtain rfl := hstep.unique hv
    by_cases hz : t 2 = 0
    · obtain ⟨x, hx⟩ := (flag_zero _ _).mp (hf.symm.trans hz)
      exact Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩
    rw [← heq]
    exact ih (by omega) rfl

private theorem search_complete (hc : Trial c) (d : ℕ) (s : Store) {x : ℕ}
    (hx : x ∈ evaln (s 1 + d) (Denumerable.ofNat Code (s 0)) 0) :
    ∃ t, Exec (.loop 2 c) s t := by
  induction d generalizing s with
  | zero =>
    by_cases h : s 2 = 0
    · exact ⟨_, .zero h⟩
    obtain ⟨v, hv, -, -, hf⟩ := hc s
    exact ⟨v, .step (by omega) hv (.zero (hf.trans ((flag_zero _ _).mpr ⟨x, hx⟩)))⟩
  | succ d ih =>
    by_cases h : s 2 = 0
    · exact ⟨_, .zero h⟩
    obtain ⟨v, hv, h₀, h₁, -⟩ := hc s
    obtain ⟨u, hu⟩ := ih v (by rw [h₀, h₁, Nat.add_right_comm]; exact hx)
    exact ⟨u, .step (by omega) hv hu⟩

private theorem search (hc : Trial c) (n : ℕ) :
    (∃ t, Exec (.seq (.inc 2) (.loop 2 c)) (input n) t) ↔
      (eval (Denumerable.ofNat Code n) 0).Dom := by
  let v : Store := update (input n) 2 (input n 2 + 1)
  have h₀ : v 0 = n := by simp [v, input]
  have h₁ : v 1 = 0 := by simp [v, input]
  have h₂ : 0 < v 2 := by simp [v]
  constructor
  · rintro ⟨t, he⟩
    cases he with
    | seq hi hl =>
      cases hi
      rw [← h₀]
      exact search_sound hc hl h₂
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := evaln_complete.mp hx
    obtain ⟨u, hu⟩ := search_complete hc k v (x := x) (by simpa [h₀, h₁] using hk)
    exact ⟨u, .seq (.inc _ _) hu⟩

private theorem compiled_trial (a : Cmd)
    (ha : ∀ s : Store, ∃ t : Store, Exec a s t ∧
      (∀ i, i < 2 → t i = s i) ∧ t 2 = flag (s 0) (s 1)) :
    Trial (.seq a (.inc 1)) := by
  intro s
  obtain ⟨t, ht, h, he⟩ := ha (update s 2 (s 2 - 1))
  refine ⟨_, .seq ht (.inc 1 _), ?_, ?_, ?_⟩
  · simpa using h 0 (by decide)
  · simp [h 1 (by decide)]
  · simpa using he

/-- One fixed counter program halts on input `n` precisely when the partial
recursive program with index `n` halts on input zero. -/
theorem universal : ∃ c : Cmd, ∀ n : ℕ,
    (∃ t, Exec c (input n) t) ↔ (eval (Denumerable.ofNat Code n) 0).Dom := by
  obtain ⟨a, ha⟩ := compile flag_prim Fin.val 2 (fun i => i.isLt)
  have ht := compiled_trial a (by simpa using ha)
  exact ⟨_, search ht⟩

/-- No algorithm decides termination at the initial store of a fixed universal program. -/
theorem not_computable_of_universal
    (h : ∀ n, (∃ t, Exec c (input n) t) ↔ (eval (Denumerable.ofNat Code n) 0).Dom) :
    ¬ ComputablePred (fun n => ∃ t, Exec c (input n) t) := by
  intro hp
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp hp
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp Computable.encode, ?_⟩
  funext a
  have hx := h (Encodable.encode a)
  rw [Denumerable.ofNat_encode] at hx
  exact (propext hx.symm).trans (congrFun he _)

/-- The halting set of a single finite program is undecidable. -/
theorem fixed_halting : ∃ c : Cmd, ¬ ComputablePred (fun n => ∃ t, Exec c (input n) t) := by
  obtain ⟨c, hc⟩ := universal
  exact ⟨c, not_computable_of_universal hc⟩

end NeuralCodes.Counter
