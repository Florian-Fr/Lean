module

public import TopComb.Evasive.Nonevasive
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Decision trees and evasive families of sets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1, pp. 226–231.

A subset `S` of a set `ι` is not known; it is only possible to ask questions "is `v` in `S`?". A
strategy is a decision tree: a binary tree whose inner nodes carry questions and whose leaves carry
answers.

* `TopComb.DecisionTree ι α`: decision trees with questions in `ι` and answers in `α`; the answer
  `DecisionTree.run T S` for the set `S`, the number `DecisionTree.queries T S` of questions that
  are asked for `S`, and `DecisionTree.depth T`, the length of the longest branch. Trees can be
  composed (`DecisionTree.bind`), and the numbers of questions add up.
* `TopComb.DecidedWithin ask P k`: for objects `x` about which one can ask whether `v ∈ ask x`, some
  strategy decides whether `x` belongs to `P` with at most `k` questions for each `x`. The number of
  questions can also be bounded by the depth (`TopComb.decidedWithin_iff_depth`).
* `TopComb.IsEvasiveProblem ask P`: every strategy needs, in the worst case, at least as many
  questions as `ι` has elements. `TopComb.IsEvasiveFamily 𝒜` is the case of a family `𝒜` of finite
  subsets of `ι`.
* `TopComb.decidedWithin_family_succ`: the recursion for families of sets.
* `TopComb.isNonevasive_iff_decidedWithin`: a simplicial complex on a finite set of points is
  nonevasive if and only if membership is decided with fewer questions than there are points. The
  points need not be vertices of the complex.
* `TopComb.sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily`: if a family is not evasive, it has
  as many members of even as of odd size.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

namespace TopComb

universe u v w

/-- A **decision tree** with questions in `ι` and answers in `α`: either an answer, or a question
`v` together with the trees that are followed if the reply is "no" and if it is "yes". -/
inductive DecisionTree (ι : Type u) (α : Type v) : Type max u v
  /-- No further question; the answer is `a`. -/
  | answer (a : α) : DecisionTree ι α
  /-- Ask whether `v` belongs to the unknown set, and go on with `no` or `yes`. -/
  | query (v : ι) (no yes : DecisionTree ι α) : DecisionTree ι α

namespace DecisionTree

variable {ι : Type u} {α : Type v} {β : Type w}

open Classical in
/-- The answer of the decision tree for the set `S`. -/
noncomputable def run : DecisionTree ι α → Set ι → α
  | answer a, _ => a
  | query v no yes, S => if v ∈ S then yes.run S else no.run S

open Classical in
/-- The number of questions that the decision tree asks for the set `S`. -/
noncomputable def queries : DecisionTree ι α → Set ι → ℕ
  | answer _, _ => 0
  | query v no yes, S => (if v ∈ S then yes.queries S else no.queries S) + 1

/-- The depth of a decision tree: the greatest number of questions on a branch. -/
def depth : DecisionTree ι α → ℕ
  | answer _ => 0
  | query _ no yes => max no.depth yes.depth + 1

/-- Composition of decision trees: `T` is followed by the tree that belongs to its answer. -/
def bind : DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | answer a, f => f a
  | query v no yes, f => query v (no.bind f) (yes.bind f)

variable {S : Set ι} {v : ι} {no yes : DecisionTree ι α}

@[simp] theorem run_answer (a : α) : (answer a : DecisionTree ι α).run S = a := rfl

@[simp] theorem queries_answer (a : α) : (answer a : DecisionTree ι α).queries S = 0 := rfl

theorem run_query_of_mem (h : v ∈ S) : (query v no yes).run S = yes.run S := by
  simp [run, h]

theorem run_query_of_notMem (h : v ∉ S) : (query v no yes).run S = no.run S := by
  simp [run, h]

theorem queries_query_of_mem (h : v ∈ S) :
    (query v no yes).queries S = yes.queries S + 1 := by
  simp [queries, h]

theorem queries_query_of_notMem (h : v ∉ S) :
    (query v no yes).queries S = no.queries S + 1 := by
  simp [queries, h]

/-- No set needs more questions than the depth of the tree. -/
theorem queries_le_depth (T : DecisionTree ι α) (S : Set ι) : T.queries S ≤ T.depth := by
  induction T with
  | answer a => exact le_rfl
  | query v no yes ih₀ ih₁ =>
    by_cases h : v ∈ S
    · rw [queries_query_of_mem h]
      exact Nat.succ_le_succ (ih₁.trans (le_max_right _ _))
    · rw [queries_query_of_notMem h]
      exact Nat.succ_le_succ (ih₀.trans (le_max_left _ _))

/-- If only the sets of a nonempty family are possible, questions whose reply is known can be left
out: the depth of the new tree is at most the number of questions for one of the sets. -/
theorem exists_depth_le_queries (T : DecisionTree ι α) {𝒮 : Set (Set ι)} (h : 𝒮.Nonempty) :
    ∃ T' : DecisionTree ι α, (∀ S ∈ 𝒮, T'.run S = T.run S) ∧ ∃ S ∈ 𝒮, T'.depth ≤ T.queries S := by
  induction T generalizing 𝒮 with
  | answer a =>
    obtain ⟨S, hS⟩ := h
    exact ⟨answer a, fun _ _ => rfl, S, hS, le_rfl⟩
  | query v no yes ih₀ ih₁ =>
    by_cases h₀ : {S ∈ 𝒮 | v ∉ S}.Nonempty <;> by_cases h₁ : {S ∈ 𝒮 | v ∈ S}.Nonempty
    · obtain ⟨T₀, hT₀, S₀, hS₀, hd₀⟩ := ih₀ h₀
      obtain ⟨T₁, hT₁, S₁, hS₁, hd₁⟩ := ih₁ h₁
      refine ⟨query v T₀ T₁, fun S hS => ?_, ?_⟩
      · by_cases hv : v ∈ S
        · rw [run_query_of_mem hv, run_query_of_mem hv, hT₁ S ⟨hS, hv⟩]
        · rw [run_query_of_notMem hv, run_query_of_notMem hv, hT₀ S ⟨hS, hv⟩]
      · rcases le_total T₀.depth T₁.depth with hle | hle
        · refine ⟨S₁, hS₁.1, ?_⟩
          rw [queries_query_of_mem hS₁.2, depth, max_eq_right hle]
          exact Nat.succ_le_succ hd₁
        · refine ⟨S₀, hS₀.1, ?_⟩
          rw [queries_query_of_notMem hS₀.2, depth, max_eq_left hle]
          exact Nat.succ_le_succ hd₀
    · obtain ⟨T₀, hT₀, S₀, hS₀, hd₀⟩ := ih₀ h₀
      refine ⟨T₀, fun S hS => ?_, S₀, hS₀.1, ?_⟩
      · have hv : v ∉ S := fun hv => h₁ ⟨S, hS, hv⟩
        rw [run_query_of_notMem hv, hT₀ S ⟨hS, hv⟩]
      · rw [queries_query_of_notMem hS₀.2]
        exact hd₀.trans (Nat.le_succ _)
    · obtain ⟨T₁, hT₁, S₁, hS₁, hd₁⟩ := ih₁ h₁
      refine ⟨T₁, fun S hS => ?_, S₁, hS₁.1, ?_⟩
      · have hv : v ∈ S := by_contra fun hv => h₀ ⟨S, hS, hv⟩
        rw [run_query_of_mem hv, hT₁ S ⟨hS, hv⟩]
      · rw [queries_query_of_mem hS₁.2]
        exact hd₁.trans (Nat.le_succ _)
    · obtain ⟨S, hS⟩ := h
      by_cases hv : v ∈ S
      exacts [absurd ⟨S, hS, hv⟩ h₁, absurd ⟨S, hS, hv⟩ h₀]

theorem run_bind (T : DecisionTree ι α) (f : α → DecisionTree ι β) (S : Set ι) :
    (T.bind f).run S = (f (T.run S)).run S := by
  induction T with
  | answer a => rfl
  | query v no yes ih₀ ih₁ =>
    by_cases hv : v ∈ S
    · rw [bind, run_query_of_mem hv, run_query_of_mem hv, ih₁]
    · rw [bind, run_query_of_notMem hv, run_query_of_notMem hv, ih₀]

/-- The numbers of questions of a composition add up. -/
theorem queries_bind (T : DecisionTree ι α) (f : α → DecisionTree ι β) (S : Set ι) :
    (T.bind f).queries S = T.queries S + (f (T.run S)).queries S := by
  induction T with
  | answer a => simp [bind]
  | query v no yes ih₀ ih₁ =>
    by_cases hv : v ∈ S
    · rw [bind, queries_query_of_mem hv, queries_query_of_mem hv, run_query_of_mem hv, ih₁]
      omega
    · rw [bind, queries_query_of_notMem hv, queries_query_of_notMem hv,
        run_query_of_notMem hv, ih₀]
      omega

/-- Ask the questions `q a` for all `a` in a list; the answer is the list of the `a` with reply
"yes". -/
def askList (q : α → ι) : List α → DecisionTree ι (List α)
  | [] => answer []
  | a :: l => query (q a) (askList q l) ((askList q l).bind fun m => answer (a :: m))

open Classical in
theorem run_askList (q : α → ι) (l : List α) (S : Set ι) :
    (askList q l).run S = l.filter (fun a => q a ∈ S) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : q a ∈ S
    · rw [askList, run_query_of_mem ha, run_bind, ih, run_answer, List.filter_cons_of_pos]
      simpa using ha
    · rw [askList, run_query_of_notMem ha, ih, List.filter_cons_of_neg]
      simpa using ha

theorem queries_askList (q : α → ι) (l : List α) (S : Set ι) :
    (askList q l).queries S = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : q a ∈ S
    · rw [askList, queries_query_of_mem ha, queries_bind, ih, queries_answer, List.length_cons]
    · rw [askList, queries_query_of_notMem ha, ih, List.length_cons]

/-- Carry out decision trees one after the other, until the answer is "yes" for the first time. -/
def anyOf : List (DecisionTree ι Bool) → DecisionTree ι Bool
  | [] => answer false
  | T :: l => T.bind fun b => if b = true then answer true else anyOf l

theorem run_anyOf (l : List (DecisionTree ι Bool)) (S : Set ι) :
    (anyOf l).run S = true ↔ ∃ T ∈ l, T.run S = true := by
  induction l with
  | nil => simp [anyOf]
  | cons T l ih =>
    rw [anyOf, run_bind]
    by_cases hT : T.run S = true <;> simp [hT, ih]

theorem queries_anyOf_le (l : List (DecisionTree ι Bool)) (S : Set ι) :
    (anyOf l).queries S ≤ (l.map fun T => T.queries S).sum := by
  induction l with
  | nil => simp [anyOf]
  | cons T l ih =>
    rw [anyOf, queries_bind, List.map_cons, List.sum_cons]
    by_cases hT : T.run S = true <;> simp [hT, ih]

open Classical in
/-- The tree in which the reply to the question `v` is fixed in advance. -/
noncomputable def fix (v : ι) (b : Prop) : DecisionTree ι α → DecisionTree ι α
  | answer a => answer a
  | query w no yes => if w = v then (if b then yes.fix v b else no.fix v b)
      else query w (no.fix v b) (yes.fix v b)

theorem depth_fix_le (v : ι) (b : Prop) (T : DecisionTree ι α) : (T.fix v b).depth ≤ T.depth := by
  induction T with
  | answer a => exact le_rfl
  | query w no yes ih₀ ih₁ =>
    unfold fix
    split_ifs
    · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
    · exact Nat.succ_le_succ (max_le_max ih₀ ih₁)

theorem run_fix {v : ι} {b : Prop} {S S' : Set ι} (T : DecisionTree ι α)
    (h : ∀ w, w ≠ v → (w ∈ S' ↔ w ∈ S)) (hv : v ∈ S' ↔ b) : (T.fix v b).run S = T.run S' := by
  induction T with
  | answer a => rfl
  | query w no yes ih₀ ih₁ =>
    unfold fix
    split_ifs with hw hb
    · subst hw
      rw [run_query_of_mem (hv.2 hb), ih₁]
    · subst hw
      rw [run_query_of_notMem (mt hv.1 hb), ih₀]
    · by_cases hS : w ∈ S
      · rw [run_query_of_mem hS, run_query_of_mem ((h w hw).2 hS), ih₁]
      · rw [run_query_of_notMem hS, run_query_of_notMem (mt (h w hw).1 hS), ih₀]

/-- The decision tree `T` **decides** whether an object `x`, about which one can ask questions
"is `v ∈ ask x`?", belongs to `P`. -/
def Decides {X : Type*} (T : DecisionTree ι Bool) (ask : X → Set ι) (P : Set X) : Prop :=
  ∀ x, T.run (ask x) = true ↔ x ∈ P

end DecisionTree

open DecisionTree

/-! ### Problems that are decided with a given number of questions -/

section Problems

variable {ι : Type u} {X : Type*} {Y : Type*} {ask : X → Set ι} {P : Set X} {k l : ℕ}

/-- `DecidedWithin ask P k`: some strategy decides whether `x` belongs to `P` and asks, for each
`x`, at most `k` questions of the form "is `v ∈ ask x`?". -/
def DecidedWithin (ask : X → Set ι) (P : Set X) (k : ℕ) : Prop :=
  ∃ T : DecisionTree ι Bool, T.Decides ask P ∧ ∀ x, T.queries (ask x) ≤ k

/-- **Evasive problems**: every strategy that decides whether `x` belongs to `P` needs, in the worst
case, at least as many questions as there are elements of `ι`. -/
def IsEvasiveProblem (ask : X → Set ι) (P : Set X) : Prop :=
  ∀ T : DecisionTree ι Bool, T.Decides ask P → ∃ x, Nat.card ι ≤ T.queries (ask x)

theorem DecidedWithin.mono (h : DecidedWithin ask P k) (hkl : k ≤ l) : DecidedWithin ask P l :=
  let ⟨T, hT, hk⟩ := h
  ⟨T, hT, fun x => (hk x).trans hkl⟩

/-- The number of questions can be measured by the depth of the tree. -/
theorem decidedWithin_iff_depth :
    DecidedWithin ask P k ↔ ∃ T : DecisionTree ι Bool, T.Decides ask P ∧ T.depth ≤ k := by
  refine ⟨fun ⟨T, hT, hk⟩ => ?_,
    fun ⟨T, hT, hk⟩ => ⟨T, hT, fun x => (T.queries_le_depth _).trans hk⟩⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨answer true, fun x => hX.elim x, Nat.zero_le k⟩
  · obtain ⟨T', hT', _, ⟨x, rfl⟩, hd⟩ := T.exists_depth_le_queries (Set.range_nonempty ask)
    exact ⟨T', fun x => by rw [hT' _ ⟨x, rfl⟩, hT x], hd.trans (hk x)⟩

/-- A problem is evasive if and only if no strategy decides it with fewer questions than there are
elements of `ι`. -/
theorem isEvasiveProblem_iff_forall_lt [Nonempty X] :
    IsEvasiveProblem ask P ↔ ∀ k < Nat.card ι, ¬ DecidedWithin ask P k := by
  constructor
  · rintro h k hk ⟨T, hT, hle⟩
    obtain ⟨x, hx⟩ := h T hT
    exact absurd (hx.trans (hle x)) (Nat.not_le.2 hk)
  · intro h T hT
    by_contra! hlt
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact h (Nat.card ι - 1) (Nat.sub_lt ((Nat.zero_le _).trans_lt (hlt x₀)) one_pos)
      ⟨T, hT, fun x => Nat.le_sub_one_of_lt (hlt x)⟩

theorem isEvasiveProblem_iff [Nonempty X] [Nonempty ι] [Finite ι] :
    IsEvasiveProblem ask P ↔ ¬ DecidedWithin ask P (Nat.card ι - 1) := by
  rw [isEvasiveProblem_iff_forall_lt]
  exact ⟨fun h => h _ (Nat.sub_lt Nat.card_pos one_pos),
    fun h k hk hP => h (hP.mono (Nat.le_sub_one_of_lt hk))⟩

theorem not_isEvasiveProblem_iff [Nonempty X] [Nonempty ι] [Finite ι] :
    ¬ IsEvasiveProblem ask P ↔ DecidedWithin ask P (Nat.card ι - 1) := by
  rw [isEvasiveProblem_iff, not_not]

/-- A problem that is decided with fewer questions than there are elements of `ι` is not
evasive. -/
theorem DecidedWithin.not_isEvasiveProblem (h : DecidedWithin ask P k) (hk : k < Nat.card ι) :
    ¬ IsEvasiveProblem ask P := fun he =>
  let ⟨T, hT, hle⟩ := h
  let ⟨x, hx⟩ := he T hT
  absurd (hx.trans (hle x)) (Nat.not_le.2 hk)

/-- No question is needed if and only if `P` is empty or everything. -/
theorem decidedWithin_zero : DecidedWithin ask P 0 ↔ P = ∅ ∨ P = Set.univ := by
  rw [decidedWithin_iff_depth]
  constructor
  · rintro ⟨T, hT, hd⟩
    cases T with
    | query v no yes => exact absurd hd (Nat.not_succ_le_zero _)
    | answer b =>
      cases b with
      | false => exact Or.inl (Set.eq_empty_of_forall_notMem fun x hx => by simpa using (hT x).2 hx)
      | true => exact Or.inr (Set.eq_univ_of_forall fun x => (hT x).1 rfl)
  · rintro (rfl | rfl)
    exacts [⟨answer false, fun x => by simp, le_rfl⟩, ⟨answer true, fun x => by simp, le_rfl⟩]

/-- Problems that correspond to each other are decided with the same numbers of questions. -/
theorem decidedWithin_preimage_iff {f : Y → X} (hf : Function.Surjective f) :
    DecidedWithin (ask ∘ f) (f ⁻¹' P) k ↔ DecidedWithin ask P k := by
  constructor
  · rintro ⟨T, hT, hk⟩
    exact ⟨T, hf.forall.2 hT, hf.forall.2 hk⟩
  · rintro ⟨T, hT, hk⟩
    exact ⟨T, fun y => hT (f y), fun y => hk (f y)⟩

theorem isEvasiveProblem_preimage_iff {f : Y → X} (hf : Function.Surjective f) :
    IsEvasiveProblem (ask ∘ f) (f ⁻¹' P) ↔ IsEvasiveProblem ask P := by
  constructor
  · intro h T hT
    obtain ⟨y, hy⟩ := h T fun y => hT (f y)
    exact ⟨f y, hy⟩
  · intro h T hT
    obtain ⟨x, hx⟩ := h T (hf.forall.2 hT)
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨y, hx⟩

end Problems

/-! ### Families of finite sets -/

section Families

variable {ι : Type u} {𝒜 : Set (Finset ι)} {k : ℕ}

/-- The oracle for an unknown finite set: the questions are "is `v ∈ S`?". -/
abbrev askFinset (S : Finset ι) : Set ι := (S : Set ι)

/-- **Evasive families of sets**: every strategy that decides whether an unknown finite subset of
`ι` belongs to `𝒜` has to ask, in the worst case, about all elements of `ι`. -/
abbrev IsEvasiveFamily (𝒜 : Set (Finset ι)) : Prop :=
  IsEvasiveProblem askFinset 𝒜

theorem not_isEvasiveFamily_iff [Nonempty ι] [Finite ι] :
    ¬ IsEvasiveFamily 𝒜 ↔ DecidedWithin askFinset 𝒜 (Nat.card ι - 1) :=
  not_isEvasiveProblem_iff

variable [DecidableEq ι]

/-- **The recursion for families of sets.** With `k + 1` questions one decides the families that are
decided with `k` questions, and those for which there is a first question `v` such that both
remaining problems are decided with `k` questions. -/
theorem decidedWithin_family_succ : DecidedWithin askFinset 𝒜 (k + 1) ↔
    DecidedWithin askFinset 𝒜 k ∨ ∃ v, DecidedWithin askFinset {S | S.erase v ∈ 𝒜} k ∧
      DecidedWithin askFinset {S | insert v S ∈ 𝒜} k := by
  simp only [decidedWithin_iff_depth]
  constructor
  · rintro ⟨T, hT, hd⟩
    cases T with
    | answer b => exact Or.inl ⟨answer b, hT, Nat.zero_le k⟩
    | query v no yes =>
      have hd' : max no.depth yes.depth ≤ k := Nat.le_of_succ_le_succ hd
      refine Or.inr ⟨v, ⟨no.fix v False, fun S => ?_,
        (depth_fix_le _ _ _).trans ((le_max_left _ _).trans hd')⟩,
        ⟨yes.fix v True, fun S => ?_, (depth_fix_le _ _ _).trans ((le_max_right _ _).trans hd')⟩⟩
      · have hv : v ∉ askFinset (S.erase v) := by simp [askFinset]
        rw [Set.mem_ofPred_eq, ← hT, run_query_of_notMem hv,
          run_fix (S' := askFinset (S.erase v)) no (fun w hw => by simp [askFinset, hw])
            (iff_false_intro hv)]
      · have hv : v ∈ askFinset (insert v S) := by simp [askFinset]
        rw [Set.mem_ofPred_eq, ← hT, run_query_of_mem hv,
          run_fix (S' := askFinset (insert v S)) yes (fun w hw => by simp [askFinset, hw])
            (iff_true_intro hv)]
  · rintro (⟨T, hT, hd⟩ | ⟨v, ⟨T₀, hT₀, hd₀⟩, ⟨T₁, hT₁, hd₁⟩⟩)
    · exact ⟨T, hT, hd.trans k.le_succ⟩
    · refine ⟨query v T₀ T₁, fun S => ?_, Nat.succ_le_succ (max_le hd₀ hd₁)⟩
      by_cases hv : v ∈ S
      · rw [run_query_of_mem (Finset.mem_coe.2 hv), hT₁, Set.mem_ofPred_eq,
          Finset.insert_eq_of_mem hv]
      · rw [run_query_of_notMem (mt Finset.mem_coe.1 hv), hT₀, Set.mem_ofPred_eq,
          Finset.erase_eq_of_notMem hv]

/-- A family for which only the elements of `U` matter is decided with `|U|` questions. -/
theorem decidedWithin_card_of_inter {U : Finset ι} (h : ∀ S, S ∩ U ∈ 𝒜 ↔ S ∈ 𝒜) :
    DecidedWithin askFinset 𝒜 U.card := by
  induction U using Finset.induction_on generalizing 𝒜 with
  | empty =>
    rw [Finset.card_empty, decidedWithin_zero]
    by_cases h₀ : (∅ : Finset ι) ∈ 𝒜
    · exact Or.inr (Set.eq_univ_of_forall fun S => (h S).1 (by rwa [Finset.inter_empty]))
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun S hS =>
        h₀ (by simpa only [Finset.inter_empty] using (h S).2 hS))
  | insert v U hv ih =>
    rw [Finset.card_insert_of_notMem hv, decidedWithin_family_succ]
    refine Or.inr ⟨v, ih fun S => ?_, ih fun S => ?_⟩
    · change (S ∩ U).erase v ∈ 𝒜 ↔ S.erase v ∈ 𝒜
      rw [← h, ← h (S.erase v)]
      refine iff_of_eq (congrArg (· ∈ 𝒜) ?_)
      ext w
      by_cases hw : w = v <;> simp [hw]
    · change insert v (S ∩ U) ∈ 𝒜 ↔ insert v S ∈ 𝒜
      rw [← h, ← h (insert v S)]
      refine iff_of_eq (congrArg (· ∈ 𝒜) ?_)
      ext w
      by_cases hw : w = v <;> simp [hw]

/-- Every family of subsets of a finite set is decided by asking about all elements. -/
theorem decidedWithin_natCard [Finite ι] (𝒜 : Set (Finset ι)) :
    DecidedWithin askFinset 𝒜 (Nat.card ι) := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact decidedWithin_card_of_inter (U := Finset.univ) fun S => by rw [Finset.inter_univ]

/-! ### The number of members of even and of odd size -/

/-- If a decision tree has depth less than `|U|`, then among the sets `S ∪ W` with `S ⊆ U` that it
accepts there are as many with `|S|` even as with `|S|` odd. -/
theorem sum_powerset_run_eq_zero (T : DecisionTree ι Bool) {U : Finset ι} (hU : T.depth < U.card)
    (W : Finset ι) :
    ∑ S ∈ U.powerset with T.run (askFinset (S ∪ W)) = true, (-1 : ℤ) ^ S.card = 0 := by
  induction T generalizing U W with
  | answer b =>
    have hne : U ≠ ∅ := by
      rintro rfl
      exact absurd hU (Nat.not_lt_zero _)
    cases b
    · simp
    · simp only [run_answer, Finset.filter_true]
      rw [Finset.sum_powerset_neg_one_pow_card, ite_eq_right hne]
  | query v no yes ih₀ ih₁ =>
    have hd₀ : no.depth < U.card - 1 := by
      have := le_max_left no.depth yes.depth
      simp only [depth] at hU
      omega
    have hd₁ : yes.depth < U.card - 1 := by
      have := le_max_right no.depth yes.depth
      simp only [depth] at hU
      omega
    by_cases hW : v ∈ W
    · have hv : ∀ S : Finset ι, v ∈ askFinset (S ∪ W) := fun S => by simp [askFinset, hW]
      simp only [run_query_of_mem (hv _)]
      exact ih₁ (hd₁.trans_le (Nat.sub_le _ _)) W
    by_cases hvU : v ∈ U
    · obtain ⟨U, hvU', rfl⟩ : ∃ U', v ∉ U' ∧ insert v U' = U :=
        ⟨U.erase v, Finset.notMem_erase v U, Finset.insert_erase hvU⟩
      rw [Finset.card_insert_of_notMem hvU', Nat.add_sub_cancel] at hd₀ hd₁
      rw [Finset.sum_filter, Finset.sum_powerset_insert hvU', ← Finset.sum_filter,
        ← Finset.sum_filter]
      have e₀ : ∑ S ∈ U.powerset with (query v no yes).run (askFinset (S ∪ W)) = true,
          (-1 : ℤ) ^ S.card = 0 := by
        rw [← ih₀ hd₀ W]
        refine Finset.sum_congr (Finset.filter_congr fun S hS => ?_) fun _ _ => rfl
        rw [run_query_of_notMem]
        simpa [askFinset, hW] using fun h => hvU' (Finset.mem_powerset.1 hS h)
      have e₁ : ∑ S ∈ U.powerset with (query v no yes).run (askFinset (insert v S ∪ W)) = true,
          (-1 : ℤ) ^ (insert v S).card = 0 := by
        rw [← neg_eq_zero, ← ih₁ hd₁ (insert v W), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr (Finset.filter_congr fun S hS => ?_) fun S hS => ?_
        · rw [run_query_of_mem (by simp [askFinset]), Finset.insert_union, Finset.union_insert]
        · rw [Finset.card_insert_of_notMem fun h => hvU'
            (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 h), pow_succ]
          ring
      rw [e₀, e₁, add_zero]
    · rw [← ih₀ (hd₀.trans_le (Nat.sub_le _ _)) W]
      refine Finset.sum_congr (Finset.filter_congr fun S hS => ?_) fun _ _ => rfl
      rw [run_query_of_notMem]
      simpa [askFinset, hW] using fun h => hvU (Finset.mem_powerset.1 hS h)

/-- If a family of subsets of a nonempty finite set is not evasive, it has as many members of even
as of odd size: its reduced Euler characteristic is `0`. -/
theorem sum_neg_one_pow_card_eq_zero_of_not_isEvasiveFamily [Finite ι] [Nonempty ι]
    {𝒜 : Finset (Finset ι)} (h : ¬ IsEvasiveFamily (𝒜 : Set (Finset ι))) :
    ∑ S ∈ 𝒜, (-1 : ℤ) ^ S.card = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, hd⟩ := decidedWithin_iff_depth.1 (not_isEvasiveFamily_iff.1 h)
  have hU : T.depth < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hd.trans_lt (Nat.sub_lt Nat.card_pos one_pos)
  rw [← sum_powerset_run_eq_zero T hU ∅]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp [hT S]

end Families

/-! ### Comparison with nonevasive complexes -/

section Complexes

variable {ι : Type u} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {k : ℕ}

/-- The simplices of `K` together with the empty set, as a family of sets. -/
def simplexFamily (K : PreAbstractSimplicialComplex ι) : Set (Finset ι) :=
  {S | S = ∅ ∨ S ∈ K}

omit [DecidableEq ι] in
@[simp]
theorem mem_simplexFamily {S : Finset ι} : S ∈ simplexFamily K ↔ S = ∅ ∨ S ∈ K := Iff.rfl

omit [DecidableEq ι] in
private theorem mem_of_insert {v : ι} {S : Finset ι} [DecidableEq ι] (h : insert v S ∈ K) :
    S ∈ simplexFamily K :=
  S.eq_empty_or_nonempty.imp_right fun hS =>
    (K.isRelLowerSet_faces h).2 (Finset.subset_insert v S) hS

private theorem setOf_insert_inter_mem {v : ι} {U : Finset ι} (hv : ({v} : Finset ι) ∈ K)
    (hvU : v ∈ U) : {S : Finset ι | insert v S ∩ U ∈ simplexFamily K} =
      {S | S ∩ U.erase v ∈ simplexFamily (link K {v})} := by
  refine Set.ext fun S => ?_
  change insert v S ∩ U ∈ simplexFamily K ↔ S ∩ U.erase v ∈ simplexFamily (link K {v})
  have e : insert v S ∩ U = insert v (S ∩ U.erase v) := by
    ext w
    by_cases hw : w = v <;> simp [hw, hvU]
  have hvS : v ∉ S ∩ U.erase v := by simp
  rw [e]
  generalize S ∩ U.erase v = R at hvS
  simp only [mem_simplexFamily, mem_link, Finset.disjoint_singleton_right,
    Finset.insert_ne_empty, false_or, Finset.union_comm R, ← Finset.insert_eq]
  constructor
  · exact fun h => (mem_of_insert h).imp_right fun hR => ⟨hR, hvS, h⟩
  · rintro (rfl | h)
    · simpa using hv
    · exact h.2.2

private theorem setOf_erase_inter_mem {v : ι} {U : Finset ι} :
    {S : Finset ι | S.erase v ∩ U ∈ simplexFamily K} =
      {S | S ∩ U.erase v ∈ simplexFamily (deletion K {v})} := by
  refine Set.ext fun S => ?_
  change S.erase v ∩ U ∈ simplexFamily K ↔ S ∩ U.erase v ∈ simplexFamily (deletion K {v})
  have hvS : v ∉ S ∩ U.erase v := by simp
  rw [Finset.erase_inter, ← Finset.inter_erase]
  generalize S ∩ U.erase v = R at hvS
  simp [mem_deletion, hvS]

/-- The full simplex on a nonempty finite set of points, inside `K`, is nonevasive. -/
private theorem isNonevasive_fullSub_of_univ {U : Finset ι} (hU : U.Nonempty)
    (h : ∀ S ⊆ U, S ∈ simplexFamily K) : IsNonevasive (fullSub K (U : Set ι)) := by
  obtain ⟨u, hu⟩ := hU
  have hmem : ∀ S ⊆ U, S.Nonempty → S ∈ fullSub K (U : Set ι) := fun S hS hne =>
    ⟨(h S hS).resolve_left hne.ne_empty, Finset.coe_subset.2 hS⟩
  refine .of_isCone (c := u) ⟨hmem _ (Finset.singleton_subset_iff.2 hu)
    (Finset.singleton_nonempty u), fun S hS => hmem _ (Finset.insert_subset hu
      (Finset.coe_subset.1 hS.2)) (Finset.insert_nonempty _ _)⟩ ?_
  exact U.powerset.finite_toSet.subset fun S hS => Finset.mem_powerset.2 (Finset.coe_subset.1 hS.2)

/-- If it is decided with fewer than `|U|` questions whether `S ∩ U` is a simplex of `K` or empty,
then the full subcomplex of `K` on `U` is nonevasive. -/
theorem isNonevasive_fullSub_of_decidedWithin {U : Finset ι} (hk : k < U.card)
    (h : DecidedWithin askFinset {S | S ∩ U ∈ simplexFamily K} k) :
    IsNonevasive (fullSub K (U : Set ι)) := by
  induction k generalizing K U with
  | zero =>
    rcases decidedWithin_zero.1 h with h | h
    · have : (∅ : Finset ι) ∈ {S | S ∩ U ∈ simplexFamily K} := by simp
      rw [h] at this
      exact this.elim
    · refine isNonevasive_fullSub_of_univ (Finset.card_pos.1 hk) fun S hS => ?_
      have : S ∈ {S | S ∩ U ∈ simplexFamily K} := h ▸ Set.mem_univ S
      rwa [Set.mem_ofPred_eq, Finset.inter_eq_left.2 hS] at this
  | succ k ih =>
    rcases decidedWithin_family_succ.1 h with h | ⟨v, h₀, h₁⟩
    · exact ih (Nat.lt_of_succ_lt hk) h
    by_cases hvU : v ∈ U
    · have hk' : k < (U.erase v).card := by
        rw [Finset.card_erase_of_mem hvU]
        omega
      have hdel : IsNonevasive (fullSub K ((U.erase v : Finset ι) : Set ι)) := by
        refine ih hk' ?_
        convert h₀ using 3 with S
        change S ∩ U.erase v ∈ simplexFamily K ↔ S.erase v ∩ U ∈ simplexFamily K
        rw [Finset.erase_inter, Finset.inter_erase]
      by_cases hv : ({v} : Finset ι) ∈ K
      · refine .of_deletion_link (v := v) ?_ ?_
        · rwa [deletion_fullSub, ← Finset.coe_erase]
        · have e : link (fullSub K (U : Set ι)) {v} =
              fullSub (link K {v}) ((U.erase v : Finset ι) : Set ι) := by
            refine SetLike.ext fun S => ?_
            simp only [mem_link, mem_fullSub, Finset.disjoint_singleton_right, Finset.coe_subset,
              Finset.subset_erase, Finset.union_subset_iff, Finset.singleton_subset_iff]
            tauto
          rw [e]
          refine ih hk' ?_
          rwa [← setOf_insert_inter_mem hv hvU]
      · have e : fullSub K (U : Set ι) = fullSub K ((U.erase v : Finset ι) : Set ι) := by
          refine SetLike.ext fun S => ?_
          simp only [mem_fullSub, Finset.coe_subset, Finset.subset_erase]
          refine and_congr_right fun hS => (and_iff_left fun hvS => hv ?_).symm
          exact (K.isRelLowerSet_faces hS).2 (Finset.singleton_subset_iff.2 hvS)
            (Finset.singleton_nonempty v)
        rwa [e]
    · refine ih (Nat.lt_of_succ_lt hk) ?_
      convert h₀ using 3 with S
      change S ∩ U ∈ simplexFamily K ↔ S.erase v ∩ U ∈ simplexFamily K
      rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun h => hvU (Finset.mem_inter.1 h).2]

/-- If the vertices of a nonevasive complex `K` belong to `U`, it is decided with `|U| - 1`
questions whether `S ∩ U` is a simplex of `K` or empty. -/
theorem IsNonevasive.decidedWithin (h : IsNonevasive K) {U : Finset ι}
    (hU : ∀ v, ({v} : Finset ι) ∈ K → v ∈ U) :
    DecidedWithin askFinset {S | S ∩ U ∈ simplexFamily K} (U.card - 1) := by
  induction h using IsNonevasive.induction generalizing U with
  | point v =>
    have hv : v ∈ U := hU v (mem_point.2 rfl)
    rw [← Finset.card_erase_of_mem hv]
    refine decidedWithin_card_of_inter fun S => ?_
    simp only [Set.mem_ofPred_eq, mem_simplexFamily, mem_point]
    rw [← Finset.subset_singleton_iff, ← Finset.subset_singleton_iff]
    constructor
    · intro h w hw
      by_contra hwv
      exact hwv (h (by simp_all))
    · exact fun h => (Finset.inter_subset_inter_right (Finset.inter_subset_left)).trans h
  | step K v hdel hlink ih₀ ih₁ =>
    have hv := hlink.singleton_mem
    have hvU := hU v hv
    have hU' : ∀ L ≤ deletion K {v}, ∀ w, ({w} : Finset ι) ∈ L → w ∈ U.erase v := by
      intro L hL w hw
      have := mem_deletion.1 (hL hw)
      refine Finset.mem_erase.2 ⟨fun e => this.2 (by rw [e]), hU w this.1⟩
    have h₀ := ih₀ (hU' _ le_rfl)
    have hL := hU' _ (link_le_deletion_of_nonempty (K := K) (Finset.singleton_nonempty v))
    have h₁ := ih₁ hL
    obtain ⟨S, hS⟩ : ∃ w, ({w} : Finset ι) ∈ link K {v} := by
      by_contra! hne
      refine hlink.ne_bot (eq_bot_iff.2 fun S hS => ?_)
      obtain ⟨w, hw⟩ := ((link K {v}).isRelLowerSet_faces hS).1
      exact (hne w (((link K {v}).isRelLowerSet_faces hS).2 (Finset.singleton_subset_iff.2 hw)
        (Finset.singleton_nonempty w))).elim
    have hpos := Finset.card_pos.2 ⟨S, hL S hS⟩
    have hcard := Finset.card_erase_of_mem hvU
    have hk : U.card - 1 = ((U.erase v).card - 1) + 1 := by omega
    rw [hk, decidedWithin_family_succ]
    refine Or.inr ⟨v, ?_, ?_⟩
    · change DecidedWithin askFinset {S | S.erase v ∩ U ∈ simplexFamily K} _
      rwa [setOf_erase_inter_mem]
    · change DecidedWithin askFinset {S | insert v S ∩ U ∈ simplexFamily K} _
      rwa [setOf_insert_inter_mem hv hvU]

/-- **Nonevasive complexes and decision trees.** A complex `K` with vertices in a nonempty finite
set `ι` is nonevasive if and only if there is a strategy that decides whether an unknown subset of
`ι` is a simplex of `K` or empty, and that never asks about all elements of `ι`. The elements of `ι`
need not be vertices of `K`. -/
theorem isNonevasive_iff_decidedWithin [Finite ι] [Nonempty ι] :
    IsNonevasive K ↔ DecidedWithin askFinset (simplexFamily K) (Nat.card ι - 1) := by
  have := Fintype.ofFinite ι
  have hset : {S | S ∩ Finset.univ ∈ simplexFamily K} = simplexFamily K :=
    Set.ext fun S => by simp
  have hK : fullSub K ((Finset.univ : Finset ι) : Set ι) = K :=
    SetLike.ext fun S => by simp
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  constructor
  · intro h
    have := h.decidedWithin (U := Finset.univ) fun v _ => Finset.mem_univ v
    rwa [hset] at this
  · intro h
    rw [← hK]
    exact isNonevasive_fullSub_of_decidedWithin
      (Nat.sub_lt (Finset.card_pos.2 Finset.univ_nonempty) one_pos) (by rwa [hset])

/-- The simplices of `K` and the empty set form an evasive family if and only if `K` is not
nonevasive. -/
theorem isEvasiveFamily_simplexFamily_iff [Finite ι] [Nonempty ι] :
    IsEvasiveFamily (simplexFamily K) ↔ ¬ IsNonevasive K := by
  rw [isNonevasive_iff_decidedWithin, ← not_isEvasiveFamily_iff, not_not]

/-- For a complex `K` with at least one vertex, `K` is evasive if and only if every strategy that
decides whether an unknown set is a simplex of `K` or empty has to ask, in the worst case, about all
points. -/
theorem isEvasive_iff_isEvasiveFamily [Finite ι] (hK : K ≠ ⊥) :
    IsEvasive K ↔ IsEvasiveFamily (simplexFamily K) := by
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    refine hK (eq_bot_iff.2 fun S hS => ?_)
    obtain ⟨w, -⟩ := (K.isRelLowerSet_faces hS).1
    exact hι.elim w
  rw [isEvasiveFamily_simplexFamily_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨Set.toFinite _, hK, h⟩⟩

end Complexes

end TopComb
