module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import TopComb.TropicalConvexity.ColorfulProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Tropical linear programs with coefficients and variables in `{-∞, 0}`

A tropical `{-∞, 0}`-program is a finite system of inequalities between tropical linear forms (with
constant term) whose coefficients are `0` or `-∞`; its solutions are vectors with entries in
`{-∞, 0}`. A form is given by its constant term and the list of the variables with coefficient `0`.

* `zeroTropicalPrograms_mem_P`: the feasibility of these programs is decidable in polynomial time.
* `computableInPolyTime_greatestZeroSet`, `isSolution_greatestZeroSet`, `IsSolution.le_zeroVector`:
  the greatest solution of a feasible program is computable in polynomial time.
* `exists_isSolution_ofMatrix_iff`: the programs `A ⊙ x ⊕ a ≤ B ⊙ x ⊕ b` in matrix form.

The programs correspond to formulas whose clauses are implications from a variable to a disjunction
of variables. The algorithm removes variables from the set of the variables with value `0` until all
these implications hold.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262, Theorem 3.1.
-/

@[expose] public section

open Set Cslib.Complexity Turing.MultiTapeTM

namespace TopComb.TropicalConvexity

/-- A tropical linear form with coefficients in `{-∞, 0}`: the constant term is `0` if the first
component is `true` and `-∞` otherwise, and the list contains the variables with coefficient `0`. -/
abbrev ZeroTropicalForm : Type := Bool × List ℕ

/-- A tropical `{-∞, 0}`-program: a list of inequalities, each given by its two sides. -/
abbrev ZeroTropicalProgram : Type := List (ZeroTropicalForm × ZeroTropicalForm)

/-- The encoding of tropical `{-∞, 0}`-programs. -/
def encZeroTropicalProgram : ZeroTropicalProgram ↪ List Bool :=
  encList (encPair (encPair encBool (encList encNat)) (encPair encBool (encList encNat)))

/-- The value of a form. -/
def ZeroTropicalForm.value (s : ZeroTropicalForm) (x : ℕ → WithBot ℝ) : WithBot ℝ :=
  (if s.1 then 0 else ⊥) ⊔ s.2.toFinset.sup x

/-- The solutions of a tropical `{-∞, 0}`-program: the vectors with entries in `{-∞, 0}` that
satisfy all inequalities. -/
structure ZeroTropicalProgram.IsSolution (I : ZeroTropicalProgram) (x : ℕ → WithBot ℝ) : Prop where
  eq_bot_or_eq_zero : ∀ j, x j = ⊥ ∨ x j = 0
  value_le_value : ∀ r ∈ I, r.1.value x ≤ r.2.value x

/-- The vector with entry `0` at the elements of a list and `-∞` elsewhere. -/
def zeroVector (T : List ℕ) (j : ℕ) : WithBot ℝ := if j ∈ T then 0 else ⊥

namespace ZeroTropicalProgram

/-- The test whether the value of a form is `0` if the variables in `T` are `0`. -/
def holds (T : List ℕ) (s : ZeroTropicalForm) : Bool := s.1 || s.2.any fun j => decide (j ∈ T)

/-- The variables of a program. -/
def vars (I : ZeroTropicalProgram) : List ℕ := I.flatMap fun r => r.1.2 ++ r.2.2

/-- The removal of the variables `j` for which there is an inequality with `j` on the left side
whose right side has the value `-∞`. -/
def step (I : ZeroTropicalProgram) (T : List ℕ) : List ℕ :=
  T.filter fun j => I.all fun r => !decide (j ∈ r.1.2) || holds T r.2

/-- The variables of a program with value `0` in the greatest solution. -/
def greatestZeroSet (I : ZeroTropicalProgram) : List ℕ := (step I)^[I.vars.length] I.vars

/-- The test whether the inequalities with constant term `0` on the left side are satisfied by the
vector of the algorithm. -/
def isFeasible (I : ZeroTropicalProgram) : Bool :=
  I.all fun r => !r.1.1 || holds (greatestZeroSet I) r.2

variable {I : ZeroTropicalProgram} {x : ℕ → WithBot ℝ} {T : List ℕ} {s : ZeroTropicalForm}

private theorem value_cases (hx : ∀ j, x j = ⊥ ∨ x j = 0) :
    ((s.1 = true ∨ ∃ j ∈ s.2, x j = 0) ∧ s.value x = 0) ∨
      (¬(s.1 = true ∨ ∃ j ∈ s.2, x j = 0) ∧ s.value x = ⊥) := by
  have hle : s.2.toFinset.sup x ≤ 0 := Finset.sup_le fun j _ => by
    rcases hx j with h | h <;> simp [h]
  by_cases h1 : s.1 = true
  · exact Or.inl ⟨Or.inl h1, by simp [ZeroTropicalForm.value, h1, hle]⟩
  by_cases h2 : ∃ j ∈ s.2, x j = 0
  · obtain ⟨j, hj, hj0⟩ := h2
    refine Or.inl ⟨Or.inr ⟨j, hj, hj0⟩, ?_⟩
    have h3 := Finset.le_sup (f := x) (List.mem_toFinset.2 hj)
    simp [ZeroTropicalForm.value, h1, hle.antisymm (hj0 ▸ h3)]
  · refine Or.inr ⟨not_or.2 ⟨h1, h2⟩, ?_⟩
    simp only [ZeroTropicalForm.value, h1, Bool.false_eq_true, ite_false, bot_sup_eq,
      Finset.sup_eq_bot_iff, List.mem_toFinset]
    exact fun j hj => (hx j).resolve_right fun h => h2 ⟨j, hj, h⟩

private theorem value_le_value_iff (hx : ∀ j, x j = ⊥ ∨ x j = 0) {t : ZeroTropicalForm} :
    s.value x ≤ t.value x ↔
      ((s.1 = true ∨ ∃ j ∈ s.2, x j = 0) → t.1 = true ∨ ∃ j ∈ t.2, x j = 0) := by
  rcases value_cases (s := s) hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases value_cases (s := t) hx with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h1, h2, h3, h4] <;> simp

private theorem holds_iff : holds T s = true ↔ s.1 = true ∨ ∃ j ∈ s.2, zeroVector T j = 0 := by
  simp [holds, zeroVector]

private theorem mem_step {j : ℕ} :
    j ∈ step I T ↔ j ∈ T ∧ ∀ r ∈ I, j ∈ r.1.2 → holds T r.2 = true := by
  simp only [step, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ← imp_iff_not_or]

/-- After as many steps as there are variables, no variable is removed. -/
private theorem step_iterate_eq : ∀ (n : ℕ) (T : List ℕ), T.length ≤ n →
    step I ((step I)^[n] T) = (step I)^[n] T
  | 0, T, h => by
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    rfl
  | n + 1, T, h => by
    by_cases hT : step I T = T
    · rw [Function.iterate_fixed hT, hT]
    · rw [Function.iterate_succ_apply]
      refine step_iterate_eq n _ (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ h))
      exact lt_of_le_of_ne (List.length_filter_le _ _) fun h1 =>
        hT (List.filter_sublist.eq_of_length h1)

/-- The entries of a solution are at most the entries of the vector of the algorithm. -/
theorem IsSolution.le_zeroVector (h : I.IsSolution x) {j : ℕ} (hj : j ∈ I.vars) :
    x j ≤ zeroVector (greatestZeroSet I) j := by
  have key : ∀ n, ∀ j ∈ I.vars, x j = 0 → j ∈ (step I)^[n] I.vars := fun n => by
    induction n with
    | zero => exact fun j hj _ => hj
    | succ n ih =>
      intro j hj hj0
      rw [Function.iterate_succ_apply']
      refine mem_step.2 ⟨ih j hj hj0, fun r hr hjr => holds_iff.2 ?_⟩
      refine ((value_le_value_iff h.1).1 (h.2 r hr) (Or.inr ⟨j, hjr, hj0⟩)).imp_right ?_
      rintro ⟨k, hk, hk0⟩
      have hkI : k ∈ I.vars := List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hk⟩
      exact ⟨k, hk, by simp [zeroVector, ih k hkI hk0]⟩
  rcases h.1 j with h0 | h0
  · simp [h0]
  · simp [zeroVector, greatestZeroSet, key _ j hj h0, h0]

private theorem isSolution_of_isFeasible (h : isFeasible I = true) :
    I.IsSolution (zeroVector (greatestZeroSet I)) := by
  have hx : ∀ j, zeroVector (greatestZeroSet I) j = ⊥ ∨ zeroVector (greatestZeroSet I) j = 0 :=
    fun j => by by_cases hj : j ∈ greatestZeroSet I <;> simp [zeroVector, hj]
  refine ⟨hx, fun r hr => (value_le_value_iff hx).2 ?_⟩
  rw [← holds_iff (s := r.2)]
  rintro (h1 | ⟨j, hj, hj0⟩)
  · have := List.all_eq_true.1 h r hr
    simpa [h1] using this
  · have hj' : j ∈ greatestZeroSet I := by
      by_contra h0
      simp [zeroVector, h0] at hj0
    rw [greatestZeroSet, ← step_iterate_eq _ _ le_rfl] at hj'
    exact (mem_step.1 hj').2 r hr hj

/-- A program is feasible if and only if the vector of the algorithm passes the test. -/
theorem isFeasible_iff : isFeasible I = true ↔ ∃ x, I.IsSolution x := by
  refine ⟨fun h => ⟨_, isSolution_of_isFeasible h⟩, fun ⟨x, hx⟩ => ?_⟩
  refine List.all_eq_true.2 fun r hr => ?_
  cases h1 : r.1.1
  · simp
  refine holds_iff.2 (((value_le_value_iff hx.1).1 (hx.2 r hr) (Or.inl h1)).imp_right ?_)
  rintro ⟨j, hj, hj0⟩
  refine ⟨j, hj, ?_⟩
  have h2 := hx.le_zeroVector (List.mem_flatMap.2 ⟨r, hr, List.mem_append_right _ hj⟩)
  by_contra h3
  have h4 : j ∉ greatestZeroSet I := fun h => h3 (by simp [zeroVector, h])
  simp [zeroVector, h4, hj0] at h2

/-- **The greatest solution.** If a program is feasible, then the vector of the algorithm is a
solution; by `IsSolution.le_zeroVector` it is the greatest one. -/
theorem isSolution_greatestZeroSet (h : ∃ x, I.IsSolution x) :
    I.IsSolution (zeroVector (greatestZeroSet I)) :=
  isSolution_of_isFeasible (isFeasible_iff.2 h)

/-- The greatest solution is computable in polynomial time. -/
theorem computableInPolyTime_greatestZeroSet :
    ComputableInPolyTime greatestZeroSet encZeroTropicalProgram (encList encNat) := by
  have hvars : ComputableInPolyTime vars encZeroTropicalProgram (encList encNat) := by
    fun_prop [vars, encZeroTropicalProgram]
  have hstep : ComputableInPolyTime (fun p : ZeroTropicalProgram × List ℕ => step p.1 p.2)
      (encPair encZeroTropicalProgram (encList encNat)) (encList encNat) := by
    fun_prop [step, holds, encZeroTropicalProgram]
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth (by fun_prop) hvars hstep
    (growth := fun _ => 0) ⟨.const 0, fun I T => ?_⟩
  simpa only [Nat.add_zero, step] using ComputableInDegree.length_encList_filter_le encNat _ T

/-- The feasibility test is computable in polynomial time. -/
theorem computableInPolyTime_isFeasible :
    ComputableInPolyTime isFeasible encZeroTropicalProgram encBool := by
  have := computableInPolyTime_greatestZeroSet
  fun_prop [isFeasible, holds, encZeroTropicalProgram]

end ZeroTropicalProgram

/-- **Tropical `{-∞, 0}`-programs are solvable in polynomial time** (Theorem 3.1 of
arXiv:1912.11262): the feasibility problem for finite systems of inequalities between tropical
linear forms with coefficients in `{-∞, 0}` and variables in `{-∞, 0}` is in P. -/
theorem zeroTropicalPrograms_mem_P :
    {I : ZeroTropicalProgram | ∃ x, I.IsSolution x} ∈ P encZeroTropicalProgram :=
  ⟨_, ZeroTropicalProgram.computableInPolyTime_isFeasible, fun _ =>
    ZeroTropicalProgram.isFeasible_iff.symm⟩

/-! ### Programs in matrix form -/

/-- The coefficient `0` for `true` and `-∞` for `false`. -/
def zeroCoeff (c : Bool) : WithBot ℝ := if c then 0 else ⊥

/-- The program `A ⊙ x ⊕ a ≤ B ⊙ x ⊕ b`. The entries `true` and `false` of the matrices and vectors
stand for `0` and `-∞`. -/
def ZeroTropicalProgram.ofMatrix {d n : ℕ} (A B : Matrix (Fin d) (Fin n) Bool)
    (a b : Fin d → Bool) : ZeroTropicalProgram :=
  List.ofFn fun i => ((a i, ((List.finRange n).filter (A i)).map Fin.val),
    (b i, ((List.finRange n).filter (B i)).map Fin.val))

private theorem value_ofMatrix {d n : ℕ} (A : Matrix (Fin d) (Fin n) Bool) (c : Bool) (i : Fin d)
    (x : ℕ → WithBot ℝ) :
    ZeroTropicalForm.value (c, ((List.finRange n).filter (A i)).map Fin.val) x =
      zeroCoeff c ⊔ tropicalMulVec (A.map zeroCoeff) (fun j => x j) i := by
  refine congrArg (zeroCoeff c ⊔ ·) (le_antisymm (Finset.sup_le fun j hj => ?_)
    (Finset.sup_le fun j _ => ?_))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ k))
    simp [zeroCoeff, (List.mem_filter.1 hk).2]
  · by_cases h : A i j = true
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (b := (j : ℕ)) ?_)
      · simp [zeroCoeff, h]
      · exact List.mem_toFinset.2 (List.mem_map.2 ⟨j, by simpa using h, rfl⟩)
    · simp [zeroCoeff, h]

/-- **Programs in matrix form.** The program of matrices `A`, `B` and vectors `a`, `b` with entries
in `{-∞, 0}` is feasible if and only if there is a vector `x` with entries in `{-∞, 0}` such that
`A ⊙ x ⊕ a ≤ B ⊙ x ⊕ b`. -/
theorem ZeroTropicalProgram.exists_isSolution_ofMatrix_iff {d n : ℕ}
    (A B : Matrix (Fin d) (Fin n) Bool) (a b : Fin d → Bool) :
    (∃ x, (ofMatrix A B a b).IsSolution x) ↔
      ∃ x : Fin n → WithBot ℝ, (∀ j, x j = ⊥ ∨ x j = 0) ∧
        ∀ i, zeroCoeff (a i) ⊔ tropicalMulVec (A.map zeroCoeff) x i ≤
          zeroCoeff (b i) ⊔ tropicalMulVec (B.map zeroCoeff) x i := by
  constructor
  · rintro ⟨x, h1, h2⟩
    refine ⟨fun j => x j, fun j => h1 j, fun i => ?_⟩
    simpa only [value_ofMatrix] using h2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  · rintro ⟨x, h1, h2⟩
    refine ⟨fun j => if h : j < n then x ⟨j, h⟩ else ⊥, fun j => ?_, fun r hr => ?_⟩
    · by_cases h : j < n
      · simpa [h] using h1 ⟨j, h⟩
      · simp [h]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
      simpa only [value_ofMatrix, Fin.is_lt, dite_true] using h2 i

end TopComb.TropicalConvexity
