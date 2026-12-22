module

public import NeuralCodes.CounterCopy

/-!
# Primitive recursion with counter programs

The argument registers lie below the output register. They need not be distinct.
A program may use any register above its output without assuming initial values for
those registers. Composition writes intermediate values consecutively. A primitive
recursion maintains an accumulator, an iteration index and a decreasing counter.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function List.Vector

variable {m n : ℕ}

private def Implements (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (r : Fin n → ℕ) (k : ℕ), (∀ i, r i < k) →
    ∃ c : Cmd, ∀ s : Store, ∃ t : Store, Exec c s t ∧
      (∀ i, i < k → t i = s i) ∧ t k = f (ofFn fun i => s (r i))

private theorem read_eq (r : Fin n → ℕ) {k : ℕ} (hr : ∀ i, r i < k)
    {s t : Store} (h : ∀ i, i < k → t i = s i) :
    (ofFn fun i => t (r i)) = (ofFn fun i => s (r i)) :=
  congrArg ofFn (funext fun i => h _ (hr i))

/-- Compute a vector of intermediate values starting at register `k`. -/
private theorem fill (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Implements (g i))
    (r : Fin m → ℕ) (k : ℕ) (hr : ∀ i, r i < k) :
    ∃ c : Cmd, ∀ s : Store, ∃ t : Store, Exec c s t ∧ (∀ i, i < k → t i = s i) ∧
      ∀ j, t (k + j.val) = g j (ofFn fun i => s (r i)) := by
  induction n with
  | zero => exact ⟨.skip, fun s => ⟨s, .skip _, fun _ _ => rfl, fun j => Fin.elim0 j⟩⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
    obtain ⟨b, hb⟩ := hg (Fin.last n) r (k + n) (fun i => by have := hr i; omega)
    refine ⟨.seq a b, fun s => ?_⟩
    obtain ⟨t, ht, ht₀, ht₁⟩ := ha s
    obtain ⟨u, hu, hu₀, hu₁⟩ := hb t
    refine ⟨u, .seq ht hu, fun i hi => (hu₀ i (by omega)).trans (ht₀ i hi), ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [read_eq r hr ht₀] at hu₁
      exact hu₁
    · exact (hu₀ _ (Nat.add_lt_add_left i.isLt k)).trans (ht₁ i)

/-- Reading the iteration number and accumulator before the original parameters. -/
private def stepRegs (r : Fin n → ℕ) (k : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons (k + 1) (Fin.cons k r)

private theorem stepRegs_lt (r : Fin n → ℕ) {k : ℕ} (hr : ∀ i, r i < k) :
    ∀ i, stepRegs r k i < k + 3 := by
  intro i
  refine Fin.cases (by simp [stepRegs]) (fun j => ?_) i
  refine Fin.cases (by simp [stepRegs]) (fun j => ?_) j
  simp only [stepRegs, Fin.cons_succ]
  have := hr j
  omega

private theorem read_step (r : Fin n → ℕ) (k : ℕ) (t : Store) :
    (ofFn fun i => t (stepRegs r k i)) =
      t (k + 1) ::ᵥ t k ::ᵥ (ofFn fun i => t (r i)) := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [stepRegs]
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [get_ofFn, get_cons_succ, get_cons_zero, stepRegs, Fin.cons_succ, Fin.cons_zero]

private theorem projection (i : Fin n) : Implements (fun v => v.get i) := by
  intro r k hr
  have := hr i
  refine ⟨copy (r i) k (k + 1), fun s =>
    ⟨_, exec_copy s (by omega) (by omega) (by omega), ?_, ?_⟩⟩
  · intro j hj
    simp [show j ≠ k + 1 by omega, hj.ne]
  · simp

private theorem compose {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Implements f) (hg : ∀ i, Implements (g i)) :
    Implements (fun v => f (ofFn fun i => g i v)) := by
  intro r k hr
  obtain ⟨a, ha⟩ := fill g hg r k hr
  obtain ⟨b, hb⟩ := hf (fun i => k + i.val) (k + n + 1)
    (fun i => by have := i.isLt; omega)
  refine ⟨.seq a (.seq b (copy (k + n + 1) k (k + n + 2))), ?_⟩
  intro s
  obtain ⟨t, ht, ht₀, ht₁⟩ := ha s
  obtain ⟨u, hu, hu₀, hu₁⟩ := hb t
  refine ⟨_, .seq ht (.seq hu (exec_copy u (by omega) (by omega) (by omega))), ?_, ?_⟩
  · intro i hi
    simp only [update_of_ne (show i ≠ k + n + 2 by omega), update_of_ne hi.ne]
    exact (hu₀ i (by omega)).trans (ht₀ i hi)
  · simp only [update_of_ne (show k ≠ k + n + 2 by omega), update_self, hu₁]
    exact congrArg f (congrArg ofFn (funext ht₁))

/-- The accumulator is at `k`, the iteration number at `k + 1`, and the remaining
number of iterations at `k + 2`. The next value is first computed at `k + 3`. -/
private theorem recursion {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Implements f) (hg : Implements g) :
    Implements (fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun j y => g (j ::ᵥ y ::ᵥ v.tail)) := by
  intro r k hr
  let R := fun i : Fin n => r i.succ
  have hR : ∀ i, R i < k := fun i => hr i.succ
  obtain ⟨a, ha⟩ := hf R k hR
  obtain ⟨b, hb⟩ := hg (stepRegs R k) (k + 3) (stepRegs_lt R hR)
  let init : Cmd := .seq a (.seq (clear (k + 1)) (copy (r 0) (k + 2) (k + 3)))
  let body : Cmd := .seq b (.seq (copy (k + 3) k (k + 4)) (.inc (k + 1)))
  refine ⟨.seq init (.loop (k + 2) body), fun s => ?_⟩
  let v := ofFn (fun i => s (R i))
  let F : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f v) fun j y => g (j ::ᵥ y ::ᵥ v)
  let P := fun (j : ℕ) (u : Store) =>
    (∀ i, i < k → u i = s i) ∧ u (k + 1) = j ∧ u k = F j
  obtain ⟨t, ht, ht₀, ht₁⟩ := ha s
  let t' := update t (k + 1) 0
  let u := update (update t' (k + 2) (t' (r 0))) (k + 3) 0
  have hr₀ := hr 0
  have hu : Exec init s u := .seq ht (.seq (exec_clear _ _)
    (exec_copy t' (by omega) (by omega) (by omega)))
  have hc : u (k + 2) = s (r 0) := by
    simp [u, t', show r 0 ≠ k + 1 by omega, ht₀ _ hr₀]
  have hinit : P 0 u := by
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · simp [u, t', show i ≠ k + 3 by omega, show i ≠ k + 2 by omega,
        show i ≠ k + 1 by omega, ht₀ i hi]
    · simp [u, t']
    · simpa [u, t', F] using ht₁
  have hstep (j : ℕ) (x : Store) (_ : j < s (r 0)) (hx : x (k + 2) = s (r 0) - j)
      (hp : P j x) : ∃ z, Exec body (update x (k + 2) (x (k + 2) - 1)) z ∧
        z (k + 2) = s (r 0) - (j + 1) ∧ P (j + 1) z := by
    let y := update x (k + 2) (x (k + 2) - 1)
    obtain ⟨z, hz, hz₀, hz₁⟩ := hb y
    have hy : ∀ i, i < k → y i = s i := by
      intro i hi
      rw [show y i = x i from update_of_ne (by omega) _ _]
      exact hp.1 i hi
    have hidx : y (k + 1) = j := by simp [y, hp.2.1]
    have hacc : y k = F j := by simp [y, hp.2.2]
    have hnext : z (k + 3) = F (j + 1) := by
      rw [hz₁, read_step, read_eq R hR hy, hidx, hacc]
    refine ⟨_, .seq hz (.seq (exec_copy z (by omega) (by omega) (by omega)) (.inc _ _)),
      ?_, fun i hi => ?_, ?_, ?_⟩
    · simp [hz₀ (k + 2) (by omega), y, hx, Nat.sub_sub]
    · simp [show i ≠ k + 4 by omega, show i ≠ k + 1 by omega, hi.ne, hz₀ i (by omega), hy i hi]
    · simp [hz₀ (k + 1) (by omega), hidx]
    · simp [hnext]
  obtain ⟨z, hz, -, hz₀, -, hz₁⟩ := exec_loop P hc hinit hstep
  refine ⟨z, .seq hu hz, hz₀, ?_⟩
  simp only [head_ofFn, tail_ofFn]
  exact hz₁

private theorem implements {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Implements f := by
  induction hf with
  | zero =>
    intro r k _
    refine ⟨clear k, fun s => ⟨_, exec_clear _ _, fun i hi => ?_, ?_⟩⟩
    · exact update_of_ne hi.ne _ _
    · exact update_self _ _ _
  | succ =>
    intro r k hr
    obtain ⟨a, ha⟩ := projection (0 : Fin 1) r k hr
    refine ⟨.seq a (.inc k), fun s => ?_⟩
    obtain ⟨t, ht, ht₀, ht₁⟩ := ha s
    refine ⟨_, .seq ht (.inc _ _), fun i hi => ?_, ?_⟩
    · rw [update_of_ne hi.ne, ht₀ i hi]
    · simp only [update_self, ht₁, get_ofFn, head_ofFn]
  | get i => exact projection i
  | comp g _ _ hf hg => exact compose g hf hg
  | prec _ _ hf hg => exact recursion hf hg

/-- Every primitive recursive function is computed by a counter program. The result
is stored at `k`, all registers below `k` are preserved, and the scratch registers
may start with arbitrary contents. -/
theorem compile {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f)
    (r : Fin n → ℕ) (k : ℕ) (hr : ∀ i, r i < k) :
    ∃ c : Cmd, ∀ s : Store, ∃ t : Store, Exec c s t ∧
      (∀ i, i < k → t i = s i) ∧ t k = f (ofFn fun i => s (r i)) :=
  implements hf r k hr

end NeuralCodes.Counter
