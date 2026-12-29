module

public import TopComb.ConvexPosition.ConvexPolygons
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TopComb.KSets.Planar

/-!
# Certificates for statements on orientations of triples of points

Let `p 0, …, p (n - 1)` be points in the plane, no three on a line. Whether a statement on the
orientations of all triples `p i, p j, p k` holds is a question on finitely many signs, which
satisfy the relations between the signed areas of four or five points. This module contains a
function `TopComb.ConvexPosition.check` that verifies refutations of finite sets of clauses in these
signs, and the proof that the function is correct. The function is evaluated by the kernel.

## The form of the certificates

The *literals* are the statements `0 < signedArea (p i) (p j) (p k)`. Cyclic permutations give the
same literal, and a transposition gives the negation. A literal has a number, `literalIndex`, and a
clause, that is, a disjunction of literals, is the natural number whose binary digits are given by
the numbers of its literals. A certificate is a list of clauses, together with a list of numbers of
earlier clauses for each of them. If all literals of a clause are assumed to be false, then the
earlier clauses give further false literals one after the other, and at the end a contradiction
(*reverse unit propagation*). The last clause is empty.

## Main results

* `TopComb.ConvexPosition.false_of_check`: if the check succeeds, and all clauses at the beginning
  are true, then there is a contradiction.
* `TopComb.ConvexPosition.isTrueClause_clause`: a clause is true if one of its literals is true.
* `TopComb.ConvexPosition.not_sink`, `TopComb.ConvexPosition.not_source`: the relations between
  the signed areas of five points.
* `TopComb.ConvexPosition.isConvexPolygon_five_of_fan`: a pentagon whose vertices are ordered around
  one of them is convex if it has left turns at the others.
-/

@[expose] public section

noncomputable section

open TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Unit propagation for clauses that are given by binary digits -/

/-- A binary tree with a natural number at each node. The number at the root has the position `0`,
the two subtrees contain the numbers with odd positions and with even positions. -/
inductive ClauseTree
  | nil
  | node (C : ℕ) (l r : ClauseTree)

namespace ClauseTree

/-- The number at a position. -/
def get : ClauseTree → ℕ → Option ℕ
  | nil, _ => none
  | node C l r, i => bif i.beq 0 then some C else
      bif (i % 2).beq 1 then l.get (i / 2) else r.get (i / 2 - 1)

/-- The tree with a further number at the first free position on the way to the position `i`. -/
def insert (D : ℕ) : ClauseTree → ℕ → ClauseTree
  | nil, _ => node D nil nil
  | node C l r, i => bif (i % 2).beq 1 then node C (l.insert D (i / 2)) r else
      node C l (r.insert D (i / 2 - 1))

/-- The tree of the numbers in a list, where the first number has the position `i`. -/
def ofList : List ℕ → ℕ → ClauseTree → ClauseTree
  | [], _, T => T
  | C :: L, i, T => ofList L (i + 1) (T.insert C i)

/-- All numbers in the tree have a property. -/
def All (P : ℕ → Prop) : ClauseTree → Prop
  | nil => True
  | node C l r => P C ∧ l.All P ∧ r.All P

variable {P : ℕ → Prop}

theorem All.get {T : ClauseTree} (h : T.All P) {i C : ℕ} (hC : T.get i = some C) : P C := by
  induction T generalizing i with
  | nil => simp [ClauseTree.get] at hC
  | node D l r hl hr =>
    rw [ClauseTree.get] at hC
    cases h1 : i.beq 0 <;> rw [h1] at hC
    · cases h2 : (i % 2).beq 1 <;> rw [h2] at hC
      · exact hr h.2.2 hC
      · exact hl h.2.1 hC
    · exact Option.some.inj hC ▸ h.1

theorem All.insert {T : ClauseTree} (h : T.All P) {D : ℕ} (hD : P D) (i : ℕ) :
    (T.insert D i).All P := by
  induction T generalizing i with
  | nil => exact ⟨hD, trivial, trivial⟩
  | node C l r hl hr =>
    rw [ClauseTree.insert]
    cases (i % 2).beq 1
    · exact ⟨h.1, h.2.1, hr h.2.2 _⟩
    · exact ⟨h.1, hl h.2.1 _, h.2.2⟩

theorem All.ofList {L : List ℕ} (hL : ∀ C ∈ L, P C) {T : ClauseTree} (h : T.All P) (i : ℕ) :
    (ofList L i T).All P := by
  induction L generalizing T i with
  | nil => exact h
  | cons C L ih =>
    exact ih (fun D hD => hL D (List.mem_cons_of_mem _ hD)) (h.insert (hL C List.mem_cons_self) i) _

end ClauseTree

/-- The number whose binary digits are given by a list. -/
def digitSum (L : List ℕ) : ℕ :=
  L.foldr (fun i m => 1 <<< i ||| m) 0

/-- The number of the negation of the literal with the number `i`, where `N` is the number of
triples. -/
def flipIndex (N i : ℕ) : ℕ :=
  bif i.blt N then i + N else i - N

/-- **Unit propagation.** The binary digits of `f` are the literals that are known to be false. The
clauses with the given positions are used one after the other. Each of them has at most one literal
that is not known to be false; if there is one, then it is true, and its negation is false. The
result is `true` if all literals of a clause are false. -/
def propagate (N : ℕ) (T : ClauseTree) : List ℕ → ℕ → Bool
  | [], _ => false
  | h :: H, f =>
    match T.get h with
    | none => false
    | some C =>
      bif (C ^^^ (C &&& f)).beq 0 then true else
        bif (C ^^^ (C &&& f)).beq (1 <<< (C ^^^ (C &&& f)).log2) then
          propagate N T H (f ||| 1 <<< flipIndex N (C ^^^ (C &&& f)).log2) else false

/-- **The verification of a certificate.** The clauses in the list `L` follow one after the other
from the earlier ones by unit propagation. A clause is given by the list of its literals, together
with the positions of the clauses that are used. The binary digits of `f` are literals that are
known to be false. The result is `true` if the empty clause is reached. -/
def check (N f : ℕ) : List (List ℕ × List ℕ) → ℕ → ClauseTree → Bool
  | [], _, _ => false
  | (C, H) :: L, i, T => propagate N T H (f ||| digitSum C) &&
      ((digitSum C).beq 0 || check N f L (i + 1) (T.insert (digitSum C) i))

section Propagation

variable {N : ℕ} {P : ℕ → Prop}

/-- One of the binary digits of `C` is the number of a true literal. -/
def IsTrueClause (P : ℕ → Prop) (C : ℕ) : Prop :=
  ∃ i, C.testBit i ∧ P i

theorem testBit_digitSum {L : List ℕ} {i : ℕ} : (digitSum L).testBit i ↔ i ∈ L := by
  induction L with
  | nil => simp [digitSum]
  | cons j L ih =>
    rw [digitSum, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, ← ih, digitSum,
      Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

theorem not_isTrueClause_zero : ¬ IsTrueClause P 0 := by
  rintro ⟨i, hi, -⟩
  simp at hi

theorem not_propagate (hP : ∀ i, P i → ¬ P (flipIndex N i)) {T : ClauseTree}
    (hT : T.All (IsTrueClause P)) (H : List ℕ) {f : ℕ} (hf : ∀ i, f.testBit i → ¬ P i) :
    propagate N T H f = false := by
  induction H generalizing f with
  | nil => rfl
  | cons h H ih =>
    rw [propagate]
    cases h0 : T.get h with
    | none => rfl
    | some C =>
      obtain ⟨i, hi, hPi⟩ := hT.get h0
      have h1 : (C ^^^ (C &&& f)).testBit i := by
        have h2 : f.testBit i = false := by simpa using fun h => hf i h hPi
        simp [Nat.testBit_xor, Nat.testBit_and, hi, h2]
      dsimp only
      cases h2 : (C ^^^ (C &&& f)).beq 0
      · cases h3 : (C ^^^ (C &&& f)).beq (1 <<< (C ^^^ (C &&& f)).log2)
        · rfl
        · refine ih fun j hj => ?_
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hf j hj
          · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hj
            rw [Nat.eq_of_beq_eq_true h3, Nat.one_shiftLeft, Nat.testBit_two_pow,
              decide_eq_true_eq] at h1
            rw [← hj, h1]
            exact hP i hPi
      · rw [Nat.eq_of_beq_eq_true h2] at h1
        simp at h1

/-- **Correctness of the verification.** Let no literal be true together with its negation. If all
clauses in the tree are true, and the literals in `f` are false, then the verification does not
succeed. -/
theorem false_of_check (hP : ∀ i, P i → ¬ P (flipIndex N i)) {f : ℕ}
    (hf : ∀ i, f.testBit i → ¬ P i) {L : List (List ℕ × List ℕ)} {i : ℕ} {T : ClauseTree}
    (hT : T.All (IsTrueClause P)) (h : check N f L i T = true) : False := by
  induction L generalizing i T with
  | nil => exact absurd h (by simp [check])
  | cons a L ih =>
    obtain ⟨C, H⟩ := a
    rw [check, Bool.and_eq_true, Bool.or_eq_true] at h
    have h1 : IsTrueClause P (digitSum C) := by
      by_contra h2
      rw [IsTrueClause, not_exists] at h2
      refine Bool.false_ne_true ((not_propagate hP hT H fun j hj => ?_).symm.trans h.1)
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      exact hj.elim (hf j) fun hj hPj => h2 j ⟨hj, hPj⟩
    rcases h.2 with h2 | h2
    · exact not_isTrueClause_zero (Nat.eq_of_beq_eq_true h2 ▸ h1)
    · exact ih (hT.insert h1 i) h2

end Propagation

/-! ### The numbers of the literals -/

/-- The number of the triples `a < b < c` of natural numbers with `c < n`. -/
def tripleCount (n : ℕ) : ℕ :=
  n * (n - 1) * (n - 2) / 6

/-- The position of the triple `a < b < c` in the colexicographic order. -/
def tripleIndex (a b c : ℕ) : ℕ :=
  tripleCount c + (b * (b - 1) / 2 + a)

/-- The number of the literal `0 < signedArea (p a) (p b) (p c)` for different `a`, `b`, `c`. The
literals of increasing triples have the numbers below `N`; the number of the negation is larger by
`N`. -/
def literalIndex (N a b c : ℕ) : ℕ :=
  bif a.blt b then
    bif b.blt c then tripleIndex a b c else
      bif a.blt c then N + tripleIndex a c b else tripleIndex c a b
  else
    bif a.blt c then N + tripleIndex b a c else
      bif b.blt c then tripleIndex b c a else N + tripleIndex c b a

theorem tripleCount_eq_choose (n : ℕ) : tripleCount n = n.choose 3 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, tripleCount]
  simp [Nat.descFactorial_succ, Nat.factorial, mul_comm]

private theorem choose_two_succ (b : ℕ) : (b + 1).choose 2 = b + b.choose 2 := by
  rw [Nat.choose_succ_succ' b 1, Nat.choose_one_right]

theorem tripleIndex_lt {a b c n : ℕ} (hab : a < b) (hbc : b < c) (hcn : c < n) :
    tripleIndex a b c < tripleCount n := by
  have h1 := choose_two_succ b
  have h2 : (b + 1).choose 2 ≤ c.choose 2 := Nat.choose_le_choose 2 hbc
  have h3 : c.choose 2 + c.choose 3 ≤ n.choose 3 := by
    rw [← Nat.choose_succ_succ' c 2]
    exact Nat.choose_le_choose 3 hcn
  rw [tripleIndex, tripleCount_eq_choose, tripleCount_eq_choose, ← Nat.choose_two_right]
  omega

theorem tripleIndex_injective {a b c a' b' c' : ℕ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') (h : tripleIndex a b c = tripleIndex a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have key {a b c a' b' c' : ℕ} (hab : a < b) (hbc : b < c)
      (h : tripleIndex a b c = tripleIndex a' b' c') : c' ≤ c := by
    by_contra! h1
    have h2 := tripleIndex_lt hab hbc h1
    rw [h, tripleIndex] at h2
    omega
  obtain rfl : c = c' := le_antisymm (key hab' hbc' h.symm) (key hab hbc h)
  have h0 : b * (b - 1) / 2 + a = b' * (b' - 1) / 2 + a' := by
    unfold tripleIndex at h
    omega
  rw [← Nat.choose_two_right, ← Nat.choose_two_right] at h0
  have key2 {a b a' b' : ℕ} (hab : a < b) (h : b.choose 2 + a = b'.choose 2 + a') : b' ≤ b := by
    by_contra! h1
    have h2 : (b + 1).choose 2 ≤ b'.choose 2 := Nat.choose_le_choose 2 h1
    rw [choose_two_succ] at h2
    omega
  obtain rfl : b = b' := le_antisymm (key2 hab' h0.symm) (key2 hab h0)
  exact ⟨by omega, rfl, rfl⟩

/-- The literal with the number `i` is true for the first `n` points of the sequence `p`. -/
def IsTrueLiteral (p : ℕ → ℝ²) (n i : ℕ) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ c < n ∧ (i = tripleIndex a b c ∧ 0 < signedArea (p a) (p b) (p c) ∨
    i = tripleCount n + tripleIndex a b c ∧ signedArea (p a) (p b) (p c) < 0)

private theorem blt_of_lt {x y : ℕ} (h : x < y) : x.blt y = true := by
  rwa [Nat.blt_eq]

theorem IsTrueLiteral.not_flipIndex {p : ℕ → ℝ²} {n i : ℕ} (h : IsTrueLiteral p n i) :
    ¬ IsTrueLiteral p n (flipIndex (tripleCount n) i) := by
  rintro ⟨a', b', c', hab', hbc', hcn', h'⟩
  obtain ⟨a, b, c, hab, hbc, hcn, h⟩ := h
  have h1 := tripleIndex_lt hab hbc hcn
  have h2 := tripleIndex_lt hab' hbc' hcn'
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have h3 : flipIndex (tripleCount n) (tripleIndex a b c) =
        tripleIndex a b c + tripleCount n := by
      rw [flipIndex, blt_of_lt h1, Bool.cond_true]
    rw [h3] at h'
    rcases h' with ⟨h4, h'⟩ | ⟨h4, h'⟩
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ := tripleIndex_injective hab hbc hab' hbc' (by omega)
      exact lt_asymm h h'
  · have h3 : flipIndex (tripleCount n) (tripleCount n + tripleIndex a b c) =
        tripleIndex a b c := by
      have : (tripleCount n + tripleIndex a b c).blt (tripleCount n) = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]
        omega
      rw [flipIndex, this, Bool.cond_false, Nat.add_sub_cancel_left]
    rw [h3] at h'
    rcases h' with ⟨h4, h'⟩ | ⟨h4, h'⟩
    · obtain ⟨rfl, rfl, rfl⟩ := tripleIndex_injective hab hbc hab' hbc' h4
      exact lt_asymm h h'
    · omega

theorem isTrueLiteral_literalIndex {p : ℕ → ℝ²} {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : 0 < signedArea (p a) (p b) (p c)) :
    IsTrueLiteral p n (literalIndex (tripleCount n) a b c) := by
  have hF {x y : ℕ} (h : ¬ x < y) : x.blt y = false := by rwa [← Bool.not_eq_true, Nat.blt_eq]
  have hT {x y : ℕ} (h : x < y) : x.blt y = true := blt_of_lt h
  unfold literalIndex
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hac.lt_or_gt with h2 | h2 <;>
    rcases hbc.lt_or_gt with h3 | h3 <;> try omega
  · rw [hT h1, hT h3]
    exact ⟨a, b, c, h1, h3, hc, Or.inl ⟨rfl, h⟩⟩
  · rw [hT h1, hF h3.not_gt, hT h2]
    refine ⟨a, c, b, h2, h3, hb, Or.inr ⟨rfl, ?_⟩⟩
    rw [signedArea_swap_right]
    linarith
  · rw [hT h1, hF h3.not_gt, hF h2.not_gt]
    exact ⟨c, a, b, h2, h1, hb, Or.inl ⟨rfl, by rwa [← signedArea_rotate]⟩⟩
  · rw [hF h1.not_gt, hT h2]
    refine ⟨b, a, c, h1, h2, hc, Or.inr ⟨rfl, ?_⟩⟩
    rw [KSets.signedArea_swap]
    linarith
  · rw [hF h1.not_gt, hF h2.not_gt, hT h3]
    exact ⟨b, c, a, h3, h2, ha, Or.inl ⟨rfl, by rwa [signedArea_rotate]⟩⟩
  · rw [hF h1.not_gt, hF h2.not_gt, hF h3.not_gt]
    refine ⟨c, b, a, h3, h1, ha, Or.inr ⟨rfl, ?_⟩⟩
    rw [signedArea_reverse]
    linarith

/-! ### Clauses -/

/-- The three numbers are different and smaller than `n`. -/
def isTriple (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  t.1.blt n && t.2.1.blt n && t.2.2.blt n && !t.1.beq t.2.1 && !t.1.beq t.2.2 && !t.2.1.beq t.2.2

/-- The signed area of a triangle that is given by the numbers of its vertices. -/
def tripleArea (p : ℕ → ℝ²) (t : ℕ × ℕ × ℕ) : ℝ :=
  signedArea (p t.1) (p t.2.1) (p t.2.2)

/-- The number of a clause that is given by a list of triples. -/
def clause (N : ℕ) (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  digitSum (L.map fun t => literalIndex N t.1 t.2.1 t.2.2)

theorem isTriple_iff {n : ℕ} {t : ℕ × ℕ × ℕ} : isTriple n t = true ↔
    t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have h (x y : ℕ) : (!x.beq y) = true ↔ x ≠ y := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  simp only [isTriple, Bool.and_eq_true, Nat.blt_eq, h, and_assoc]

/-- A clause is true if one of its literals is true. -/
theorem isTrueClause_clause {p : ℕ → ℝ²} {n : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hL : ∀ t ∈ L, isTriple n t = true) (h : ∃ t ∈ L, 0 < tripleArea p t) :
    IsTrueClause (IsTrueLiteral p n) (clause (tripleCount n) L) := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isTriple_iff.1 (hL t ht)
  exact ⟨_, testBit_digitSum.2 (List.mem_map.2 ⟨t, ht, rfl⟩),
    isTrueLiteral_literalIndex h1 h2 h3 h4 h5 h6 h⟩

/-! ### Relations between signed areas -/

section Relations

variable {a b c d e : ℝ²}

/-- The three-term relation for the signed areas of the triangles with the vertex `a`. -/
theorem signedArea_three_term (a b c d e : ℝ²) :
    signedArea a b c * signedArea a d e + signedArea a d b * signedArea a c e +
      signedArea a c d * signedArea a b e = 0 := by
  unfold signedArea
  ring

/-- If the point `a` lies in the interior of the triangle `b c d`, then the three vertices are not
all on the right side of a ray that begins at `a`. -/
theorem not_sink (h1 : 0 < signedArea a b c) (h2 : 0 < signedArea a c d)
    (h3 : 0 < signedArea a d b) (h4 : 0 < signedArea a b e) (h5 : 0 < signedArea a c e)
    (h6 : 0 < signedArea a d e) : False := by
  have h := signedArea_three_term a b c d e
  have := mul_pos h1 h6
  have := mul_pos h3 h5
  have := mul_pos h2 h4
  linarith

/-- If the point `a` lies in the interior of the triangle `b c d`, then the three vertices are not
all on the left side of a ray that begins at `a`. -/
theorem not_source (h1 : 0 < signedArea a b c) (h2 : 0 < signedArea a c d)
    (h3 : 0 < signedArea a d b) (h4 : 0 < signedArea a e b) (h5 : 0 < signedArea a e c)
    (h6 : 0 < signedArea a e d) : False := by
  have h : signedArea a b c * signedArea a e d + signedArea a d b * signedArea a e c +
      signedArea a c d * signedArea a e b = 0 := by
    unfold signedArea
    ring
  have := mul_pos h1 h6
  have := mul_pos h3 h5
  have := mul_pos h2 h4
  linarith

/-- The order of the directions from `a` is transitive for points on one side of a line through
`a` and `b`. -/
theorem signedArea_pos_trans (hc : 0 < signedArea a b c) (hd : 0 < signedArea a b d)
    (he : 0 < signedArea a b e) (h1 : 0 < signedArea a c d) (h2 : 0 < signedArea a d e) :
    0 < signedArea a c e := by
  have h : signedArea a b d * signedArea a c e =
      signedArea a b c * signedArea a d e + signedArea a b e * signedArea a c d := by
    unfold signedArea
    ring
  refine pos_of_mul_pos_right (a := signedArea a b d) ?_ hd.le
  rw [h]
  positivity

/-- Let `b`, `c`, `d`, `e` be ordered around `a`. If there are left turns at `c` and at `d`, then
the points `b`, `c`, `d`, `e` are the vertices of a convex quadrilateral. -/
theorem signedArea_pos_of_turns (hbc : 0 < signedArea a b c) (hbd : 0 < signedArea a b d)
    (hcd : 0 < signedArea a c d) (hce : 0 < signedArea a c e) (hde : 0 < signedArea a d e)
    (h1 : 0 < signedArea b c d) (h2 : 0 < signedArea c d e) :
    0 < signedArea b c e ∧ 0 < signedArea b d e := by
  have h3 : signedArea a c d * signedArea b c e =
      signedArea a b c * signedArea c d e + signedArea a c e * signedArea b c d := by
    unfold signedArea
    ring
  have h4 : signedArea a c d * signedArea b d e =
      signedArea a b d * signedArea c d e + signedArea a d e * signedArea b c d := by
    unfold signedArea
    ring
  constructor
  · refine pos_of_mul_pos_right (a := signedArea a c d) ?_ hcd.le
    rw [h3]
    positivity
  · refine pos_of_mul_pos_right (a := signedArea a c d) ?_ hcd.le
    rw [h4]
    positivity

/-- **Convex pentagons.** Let the points `b`, `c`, `d`, `e` be ordered around `a`, on one side of
the line `a b`, with left turns at `c` and `d`. Then the five points are the vertices of a convex
pentagon. -/
theorem isConvexPolygon_five_of_fan (hc : 0 < signedArea a b c) (hd : 0 < signedArea a b d)
    (he : 0 < signedArea a b e) (hcd : 0 < signedArea a c d) (hde : 0 < signedArea a d e)
    (h1 : 0 < signedArea b c d) (h2 : 0 < signedArea c d e) :
    IsConvexPolygon ![a, b, c, d, e] := by
  have hce := signedArea_pos_trans hc hd he hcd hde
  obtain ⟨h3, h4⟩ := signedArea_pos_of_turns hc hd hcd hce hde h1 h2
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (fin_cases k <;> first | exact absurd hjk (by decide) | assumption)

end Relations

end TopComb.ConvexPosition
