module

public import NeuralCodes.GridLists

/-!
# Checking an encoded contraction

The finite grid test uses bounded quantifiers over the grid and time interval.
Its size parameter, the number of vertices and the label table all vary with the input.
-/

@[expose] public section

namespace NeuralCodes.Grid

open Primrec

theorem primrec_tuples : Primrec₂ tuples := by
  have h : Primrec₂ fun (p : ℕ × ℕ) (L : Rows) =>
      L.flatMap fun q => (List.range (p.2 + 1)).map (fun i => i :: q) :=
    list_flatMap snd (list_map (list_range.comp (Primrec.succ.comp (snd.comp (fst.comp fst))))
      (list_cons.comp snd (snd.comp fst)))
  refine (nat_iterate fst (const [[]]) h).of_eq ?_
  rintro ⟨n, m⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', tuples] at *
    rw [ih]

private theorem primrec_support : Primrec support := by
  have h : PrimrecRel fun (i : ℕ) (q : List ℕ) => 0 < q.getD i 0 :=
    nat_lt.comp (const 0) ((list_getD 0).comp snd fst)
  exact h.listFilter.comp (list_range.comp list_length) Primrec.id

private theorem primrec_member : PrimrecRel fun (i : ℕ) (q : List ℕ) => i ∈ q :=
  primrec_mem.of_eq (fun _ _ => List.mem_toFinset)

private theorem primrec_close : PrimrecRel close :=
  (nat_le.comp fst (nat_add.comp snd (const 2))).and
    (nat_le.comp snd (nat_add.comp fst (const 2)))

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem allList {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun x : β × α => p x.2 x.1) :
    PrimrecPred fun x => ∀ i ∈ l x, p x i :=
  hp.primrecRel.forall_mem_list.comp hl Primrec.id

private theorem someList {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun x : β × α => p x.2 x.1) :
    PrimrecPred fun x => ∃ i ∈ l x, p x i :=
  hp.primrecRel.exists_mem_list.comp hl Primrec.id

private theorem allLE {m : α → ℕ} {p : α → ℕ → Prop} (hm : Primrec m)
    (hp : PrimrecPred fun x : ℕ × α => p x.2 x.1) :
    PrimrecPred fun x => ∀ i ≤ m x, p x i := by
  refine (allList (p := p) (list_range.comp (Primrec.succ.comp hm)) hp).of_eq fun _ => ?_
  simp only [List.mem_range, Nat.lt_succ_iff]

private theorem implies {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq (fun _ => imp_iff_not_or.symm)

private theorem primrec_near : PrimrecRel Near := by
  have h : PrimrecRel fun (i : ℕ) (p : List ℕ × List ℕ) =>
      close (p.1.getD i 0) (p.2.getD i 0) :=
    primrec_close.comp ((list_getD 0).comp (fst.comp snd) fst)
      ((list_getD 0).comp (snd.comp snd) fst)
  refine (h.forall_mem_list.comp (list_range.comp (list_length.comp fst)) Primrec.id).of_eq
    fun p => ?_
  simp only [List.mem_range, Near, id_eq]

private theorem check_node {L : α → Rows} {m : α → ℕ} {q : α → List ℕ}
    (hL : Primrec L) (hm : Primrec m) (hq : Primrec q) :
    PrimrecPred fun x => IsNode (L x) (m x) (q x) :=
  (primrec_member.comp hm hq).and
    (primrec_subset.swap.exists_mem_list.comp hL (primrec_support.comp hq))

private theorem lookup_eq (k : List ℕ × ℕ) (l : Table) :
    @List.lookup _ ℕ (instBEqOfDecidableEq (α := List ℕ × ℕ)) k l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.lookup, ih, Bool.beq_eq_decide_eq]

private theorem primrec_label {t : α → Table} {q : α → List ℕ} {i : α → ℕ}
    (ht : Primrec t) (hq : Primrec q) (hi : Primrec i) :
    Primrec fun x => label (t x) (q x) (i x) := by
  refine (option_getD.comp (listLookup.comp (hq.pair hi) ht) (const 0)).of_eq fun _ => ?_
  rw [label, lookup_eq]

/-- The finite witness predicate is primitive recursive in all its arguments. -/
theorem primrec_check : PrimrecPred fun x : Rows × ℕ × ℕ × ℕ × Table =>
    Check x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold Check
  repeat' first
    | apply check_node
    | apply primrec_near.comp
    | apply primrec_close.comp
    | apply PrimrecPred.and
    | apply allList
    | apply someList
    | apply allLE
    | apply implies
    | apply primrec_member.comp
    | apply nat_lt.comp
    | apply Primrec.eq.comp
    | apply primrec_label
    | apply primrec_tuples.comp
    | apply primrec_support.comp
    | exact Primrec.id
    | apply Primrec.fst.comp
    | apply Primrec.snd.comp
    | apply Primrec.const

def nodeTest (L : Rows) (m : ℕ) (q : List ℕ) : Bool :=
  decide (m ∈ q) && L.any (fun σ => decide ((support q).toFinset ⊆ σ.toFinset))

def closeTest (t u : ℕ) : Bool := decide (t ≤ u + 2 ∧ u ≤ t + 2)

def nearTest (q r : List ℕ) : Bool :=
  (List.range q.length).all fun i => closeTest (q.getD i 0) (r.getD i 0)

/-- Check all the grid conditions by enumerating the tuples and times. -/
def checkBool (L : Rows) (n m v : ℕ) (table : Table) : Bool :=
  decide (0 < m) && decide (v < n) && L.any (fun σ => decide (v ∈ σ)) &&
    (tuples n m).all fun q => !nodeTest L m q ||
      (decide (label table q 0 ∈ support q) && decide (label table q m = v) &&
        (List.range (m + 1)).all fun t => decide (label table q t < n) &&
          L.any fun σ => (tuples n m).all fun r => !nodeTest L m r ||
            (List.range (m + 1)).all fun u =>
              !nearTest q r || (!closeTest t u || decide (label table r u ∈ σ)))

/-- The Boolean grid test accepts exactly the tables satisfying the contraction criterion. -/
theorem checkBool_eq_true_iff (L : Rows) (n m v : ℕ) (table : Table) :
    checkBool L n m v table = true ↔ Check L n m v table := by
  simp only [checkBool, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, nodeTest, nearTest, closeTest,
    List.mem_range, Nat.lt_succ_iff, and_assoc, ← imp_iff_not_or, Check, IsNode,
    Near, close]

/-- The executable checker is primitive recursive uniformly in both grid dimensions. -/
theorem primrec_checkBool : Primrec fun x : Rows × ℕ × ℕ × ℕ × Table =>
    checkBool x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  classical
  exact primrec_check.decide.of_eq fun x =>
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (checkBool_eq_true_iff ..).symm)

end NeuralCodes.Grid
