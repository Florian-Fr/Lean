module

public import TopComb.Combinatorics.GrayCodeCanonical

/-!
# Four-bit Gray codes and the numbers of equiparting matrices

The machinery for the rows `k = 4` of Table 1 (Remark 4.10) of arXiv:1509.02959
(P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass partitions via relative
equivariant obstruction theory*). A depth-first search lists the canonical Hamiltonian paths of
the cube from `0` (`238` for `k = 4`); the relabellings of their rows give the histogram of the
transition counts of all Gray codes from `0`, from which the counts are kernel computations
(`decide +kernel`).

* `RecList`: list functions written with the recursors, which the kernel evaluates with less
  memory than the structurally recursive library functions, with their agreement with the library
  functions.
* `CanonPath k L`: whenever the path `L` flips bit `r`, every bit below `r` has been `1` before;
  `canonPath_iff_isCanonical`: for a Hamiltonian path of the cube from `0` this says that its code
  is canonical.
* `canonDFS`, `canonLeaves k`: the depth-first search, which only flips the bits `r ≤ m` when
  exactly the bits below `m` have been `1`; `mem_canonLeaves`, `nodup_canonLeaves`, and
  `sum_canonical_eq_sum_canonLeaves`.
* `canonHist k B`, `fullHist k B`: the encoded transition counts of the canonical codes and of all
  codes from `0`, with multiplicities (`tableSum_canonHist`, `tableSum_fullHist`).
* `tableSum_powT_zero`, `tableSum_powT_one`, `eqIndicator_eq_indicator`: the rewriting steps
  before the kernel computation. The values `N(1, 4, 4) = 16` and `N(2, 4, 8) = 37964` of Table 1
  are computed with them in `papers/1509.02959`.
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace TopComb.GrayCode

/-! ### List functions by their recursors

The kernel evaluates these faster than the structurally recursive library functions. -/

namespace RecList

/-- `List.map` by the recursor. -/
noncomputable def map {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => f a :: ih) l

theorem map_eq {α β : Type} (f : α → β) (l : List α) : map f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

/-- `List.append` by the recursor. -/
noncomputable def append {α : Type} (l m : List α) : List α :=
  List.rec (motive := fun _ => List α) m (fun a _ ih => a :: ih) l

theorem append_eq {α : Type} (l m : List α) : append l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- `List.flatMap` by the recursor. -/
noncomputable def flatMap {α β : Type} (f : α → List β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => append (f a) ih) l

theorem flatMap_eq {α β : Type} (f : α → List β) (l : List α) : flatMap f l = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change append (f a) (flatMap f l) = _
    rw [append_eq, ih, List.flatMap_cons]

/-- `List.range` by the recursor. -/
noncomputable def range (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i ih => append ih [i]) n

theorem range_eq (n : ℕ) : range n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change append (range n) [n] = _
    rw [append_eq, ih, List.range_succ]

/-- `List.length` by the recursor. -/
noncomputable def length {α : Type} (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => ih + 1) l

theorem length_eq {α : Type} (l : List α) : length l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (· + 1) ih

/-- Membership test for lists of numbers by the recursor. -/
noncomputable def contains (l : List ℕ) (a : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => Nat.beq a b || ih) l

theorem contains_eq (l : List ℕ) (a : ℕ) : contains l a = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change (Nat.beq a b || contains l a) = _
    rw [ih]
    by_cases h : a = b
    · subst h; simp
    · have hb : Nat.beq a b = false := beq_false_of_ne h
      simp [h, hb]

/-- The first entry of a list of numbers (`0` for the empty list) by the recursor. -/
noncomputable def head (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ _ => a) l

theorem head_eq (l : List ℕ) : head l = l.headD 0 := by
  cases l <;> rfl

/-- `List.reverse` by the recursor. -/
noncomputable def reverse (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc) (fun a _ ih acc => ih (a :: acc))
    l []

theorem reverse_eq (l : List ℕ) : reverse l = l.reverse := by
  suffices ∀ acc, List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
      (fun a _ ih acc => ih (a :: acc)) l acc = l.reverse ++ acc by
    simpa [reverse] using this []
  induction l with
  | nil => intro acc; rfl
  | cons a l ih => intro acc; rw [List.reverse_cons, List.append_assoc]; exact ih (a :: acc)

/-- `(l.map f).sum` by the recursor. -/
noncomputable def sumMap {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => f a + ih) l

theorem sumMap_eq {α : Type} (f : α → ℕ) (l : List α) : sumMap f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (congrArg (f a + ·) ih).trans (by simp)

/-- `tableSum` by the recursor. -/
noncomputable def tableSum (T : List (ℕ × ℕ)) (F : ℕ → ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => p.2 * F p.1 + ih) T

theorem tableSum_eq (T : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum T F = TopComb.GrayCode.tableSum T F := by
  induction T with
  | nil => rfl
  | cons p T ih => exact (congrArg (p.2 * F p.1 + ·) ih).trans (by simp)

/-- The indicator function of a list of numbers by the recursor. -/
noncomputable def indicator (l : List ℕ) (n : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => bif Nat.beq n t then 1 else ih) l

theorem indicator_eq (l : List ℕ) (n : ℕ) : indicator l n = if l.contains n then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change (bif Nat.beq n t then 1 else indicator l n) = _
    rw [ih]
    by_cases h : n = t
    · subst h; simp
    · have hb : Nat.beq n t = false := beq_false_of_ne h
      simp [h, hb]

theorem le_of_blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra h'
  have : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
  rw [this] at h
  exact Bool.noConfusion h

/-- `mergeT` by the recursors. -/
noncomputable def merge (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)) append
    (fun _ ih A B => List.rec (motive := fun _ => List (ℕ × ℕ)) B (fun p A' _ =>
      List.rec (motive := fun _ => List (ℕ × ℕ)) A (fun q B' _ =>
        bif Nat.blt p.1 q.1 then p :: ih A' B
        else bif Nat.blt q.1 p.1 then q :: ih A B' else (p.1, p.2 + q.2) :: ih A' B') B) A) n

theorem tableSum_merge (F : ℕ → ℕ) : ∀ (n : ℕ) (A B : List (ℕ × ℕ)),
    TopComb.GrayCode.tableSum (merge n A B) F =
      TopComb.GrayCode.tableSum A F + TopComb.GrayCode.tableSum B F
  | 0, A, B => by
    change TopComb.GrayCode.tableSum (append A B) F = _
    rw [append_eq, tableSum_append]
  | n + 1, [], B => by
    change TopComb.GrayCode.tableSum B F = _
    simp
  | n + 1, p :: A, [] => by
    change TopComb.GrayCode.tableSum (p :: A) F = _
    simp
  | n + 1, p :: A, q :: B => by
    change TopComb.GrayCode.tableSum (bif Nat.blt p.1 q.1 then p :: merge n A (q :: B)
      else bif Nat.blt q.1 p.1 then q :: merge n (p :: A) B
      else (p.1, p.2 + q.2) :: merge n A B) F = _
    cases h1 : Nat.blt p.1 q.1 <;> cases h2 : Nat.blt q.1 p.1 <;>
      simp only [Bool.cond_true, Bool.cond_false, tableSum_cons, tableSum_merge F n]
    · have : p.1 = q.1 := le_antisymm (le_of_blt_false h2) (le_of_blt_false h1)
      rw [this]; ring
    all_goals ring

/-- The elements at even and at odd positions. -/
noncomputable def split (l : List (ℕ × ℕ)) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) × List (ℕ × ℕ)) ([], [])
    (fun a _ ih => (a :: ih.2, ih.1)) l

theorem tableSum_split (F : ℕ → ℕ) (l : List (ℕ × ℕ)) :
    TopComb.GrayCode.tableSum (split l).1 F + TopComb.GrayCode.tableSum (split l).2 F =
      TopComb.GrayCode.tableSum l F := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change TopComb.GrayCode.tableSum (a :: (split l).2) F +
      TopComb.GrayCode.tableSum (split l).1 F = _
    rw [tableSum_cons, tableSum_cons, ← ih]; ring

/-- Collecting equal keys by repeated splitting and merging (with `n` steps). -/
noncomputable def hist (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun l => l)
    (fun _ ih l => List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a t _ =>
      List.rec (motive := fun _ => List (ℕ × ℕ)) [a] (fun _ _ _ =>
        (fun A B => merge (length A + length B) A B) (ih (split l).1) (ih (split l).2)) t) l) n

theorem tableSum_hist (F : ℕ → ℕ) : ∀ (n : ℕ) (l : List (ℕ × ℕ)),
    TopComb.GrayCode.tableSum (hist n l) F = TopComb.GrayCode.tableSum l F
  | 0, l => rfl
  | n + 1, [] => rfl
  | n + 1, [a] => rfl
  | n + 1, a :: b :: l => by
    change TopComb.GrayCode.tableSum (merge _ (hist n (split (a :: b :: l)).1)
      (hist n (split (a :: b :: l)).2)) F = _
    rw [tableSum_merge, tableSum_hist F n, tableSum_hist F n, tableSum_split]

end RecList

variable {k : ℕ}

/-! ### Bits of flipped numbers -/

theorem natCast_bit_flipBit (v r s : ℕ) :
    ((flipBit v r / 2 ^ s % 2 : ℕ) : ZMod 2) =
      ((v / 2 ^ s % 2 : ℕ) : ZMod 2) + if s = r then 1 else 0 := by
  have hv : v < 2 ^ (v + r + s + 1) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := congrFun (bitsOf_flipBit hv ⟨r, by omega⟩) ⟨s, by omega⟩
  simp only [bitsOf, Pi.add_apply] at this
  rw [this]
  congr 1
  by_cases h : s = r
  · subst h; simp
  · have : (⟨s, by omega⟩ : Fin (v + r + s + 1)) ≠ ⟨r, by omega⟩ := fun e => h (congrArg Fin.val e)
    simp [this, h]

theorem bit_flipBit_of_ne (v : ℕ) {r s : ℕ} (h : s ≠ r) :
    flipBit v r / 2 ^ s % 2 = v / 2 ^ s % 2 := by
  have := natCast_bit_flipBit v r s
  rw [ite_eq_right_iff.2 (fun h' => absurd h' h), add_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod, Nat.mod_mod] at this
  exact this

theorem bit_flipBit_self (v r : ℕ) : flipBit v r / 2 ^ r % 2 ≠ v / 2 ^ r % 2 := by
  intro h
  have := natCast_bit_flipBit v r r
  rw [h, ite_eq_left_iff.2 (fun h' => absurd rfl h')] at this
  exact absurd (add_eq_left.1 this.symm) (by decide)

/-! ### Canonical paths -/

/-- Some entry of `p` has bit `r` equal to `1`. -/
def UsedRow (p : List ℕ) (r : ℕ) : Prop := ∃ x ∈ p, x / 2 ^ r % 2 = 1

theorem usedRow_append_singleton (p : List ℕ) (a r : ℕ) :
    UsedRow (p ++ [a]) r ↔ UsedRow p r ∨ a / 2 ^ r % 2 = 1 := by
  simp [UsedRow, or_and_right, exists_or]

/-- A path is canonical if, whenever it flips bit `r`, the bits below `r` have been `1` before. -/
def CanonPath (k : ℕ) (L : List ℕ) : Prop :=
  ∀ (p : List ℕ) (a : ℕ) (hp : p ≠ []), p ++ [a] <+: L → ∀ r < k,
    a = flipBit (p.getLast hp) r → ∀ r' < r, UsedRow p r'

theorem CanonPath.of_prefix {L M : List ℕ} (h : CanonPath k L) (hM : M <+: L) : CanonPath k M :=
  fun p a hp hpre => h p a hp (hpre.trans hM)

theorem canonPath_append_singleton {L : List ℕ} (hL : L ≠ []) (a : ℕ) :
    CanonPath k (L ++ [a]) ↔ CanonPath k L ∧
      ∀ r < k, a = flipBit (L.getLast hL) r → ∀ r' < r, UsedRow L r' := by
  constructor
  · intro h
    exact ⟨h.of_prefix (List.prefix_append L [a]), h L a hL (List.prefix_refl _)⟩
  · rintro ⟨h, ha⟩ p b hp hpre
    rcases List.prefix_concat_iff.1 hpre with he | he
    · obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at hb
      subst hb
      exact ha
    · exact h p b hp he

/-! ### The depth-first search for canonical paths -/

/-- The reversed canonical paths extending the reversed path `rp` by `n` steps; `m` is the number
of bits that have been `1` along `rp`. Only bits `r ≤ m` may be flipped. -/
noncomputable def canonDFS (k n : ℕ) : List ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → List (List ℕ)) (fun rp _ => [rp])
    (fun _ ih rp m => RecList.flatMap (fun r =>
        (fun w => bif RecList.contains rp w then [] else ih (w :: rp) (max m (r + 1)))
          (flipBit (RecList.head rp) r))
      (RecList.range (min k (m + 1)))) n

theorem canonDFS_zero (rp : List ℕ) (m : ℕ) : canonDFS k 0 rp m = [rp] := rfl

theorem canonDFS_succ (n : ℕ) (rp : List ℕ) (m : ℕ) :
    canonDFS k (n + 1) rp m = (List.range (min k (m + 1))).flatMap fun r =>
      if flipBit (rp.headD 0) r ∈ rp then []
      else canonDFS k n (flipBit (rp.headD 0) r :: rp) (max m (r + 1)) := by
  change RecList.flatMap (fun r => (fun w => bif RecList.contains rp w then []
      else canonDFS k n (w :: rp) (max m (r + 1))) (flipBit (RecList.head rp) r))
    (RecList.range (min k (m + 1))) = _
  rw [RecList.flatMap_eq, RecList.range_eq]
  congr 1
  funext r
  simp only [RecList.contains_eq, RecList.head_eq, Bool.cond_decide]

theorem exists_of_mem_canonDFS : ∀ (n : ℕ) {rp q : List ℕ} {m : ℕ},
    q ∈ canonDFS k n rp m → ∃ s, s.length = n ∧ q = s ++ rp
  | 0, rp, q, m, h => ⟨[], rfl, by simpa [canonDFS_zero] using h⟩
  | n + 1, rp, q, m, h => by
    rw [canonDFS_succ, List.mem_flatMap] at h
    obtain ⟨r, -, hq⟩ := h
    split_ifs at hq with hw
    · simp at hq
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_canonDFS n hq
      exact ⟨s ++ [flipBit (rp.headD 0) r], by simp [hs], by simp⟩

theorem nodup_canonDFS : ∀ (n : ℕ) (rp : List ℕ) (m : ℕ), (canonDFS k n rp m).Nodup
  | 0, rp, m => by simp [canonDFS_zero]
  | n + 1, rp, m => by
    rw [canonDFS_succ, List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · split_ifs
      · exact List.nodup_nil
      · exact nodup_canonDFS n _ _
    refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro q hqa hqb
    split_ifs at hqa hqb
    · simp at hqa
    · simp at hqa
    · simp at hqb
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_canonDFS n hqa
    obtain ⟨s', hs', hq⟩ := exists_of_mem_canonDFS n hqb
    have h2 := (List.append_inj' hq (by simp)).2
    simp only [List.cons.injEq, and_true] at h2
    exact hab (flipBit_injective _ h2)

theorem mem_nextVerts_iff_of_ne_nil {p : List ℕ} (hp : p ≠ []) (a : ℕ) :
    a ∈ nextVerts k p ↔ a ∉ p ∧ ∃ r < k, a = flipBit (p.getLast hp) r := by
  simp only [nextVerts, List.getLast?_eq_some_getLast hp, List.mem_filter, List.mem_map,
    List.mem_range, List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, ha⟩; exact ⟨ha, r, hr, rfl⟩
  · rintro ⟨ha, r, hr, rfl⟩; exact ⟨⟨r, hr, rfl⟩, ha⟩

/-- The invariant of `canonDFS`: `p` is a canonical path from `0` along which exactly the bits
`r < m` have been `1`. -/
def DFSInv (k : ℕ) (p : List ℕ) (m : ℕ) : Prop :=
  IsCubePath k p ∧ CanonPath k p ∧ m ≤ k ∧ ∀ r < k, (UsedRow p r ↔ r < m)

theorem DFSInv.step {p : List ℕ} {m r a : ℕ} (hJ : DFSInv k p m) (hp : p ≠ []) (hr : r < k)
    (hrm : r ≤ m) (ha : a = flipBit (p.getLast hp) r) (hap : a ∉ p) :
    DFSInv k (p ++ [a]) (max m (r + 1)) := by
  obtain ⟨hc, hcan, hmk, hused⟩ := hJ
  have hv := List.getLast_mem hp
  refine ⟨(mem_nextVerts_iff hc a).1 ((mem_nextVerts_iff_of_ne_nil hp a).2 ⟨hap, r, hr, ha⟩),
    (canonPath_append_singleton hp a).2 ⟨hcan, fun r'' hr'' ha'' r' hr' => ?_⟩,
    max_le hmk hr, fun r' hr' => ?_⟩
  · have : r'' = r := flipBit_injective _ (ha''.symm.trans ha)
    exact (hused r' (by omega)).2 (by omega)
  · rw [usedRow_append_singleton, hused r' hr']
    by_cases hrr : r' = r
    · subst hrr
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      by_cases hlt : r' < m
      · exact Or.inl hlt
      · right
        have h0 : p.getLast hp / 2 ^ r' % 2 ≠ 1 :=
          fun h1 => hlt ((hused r' hr').1 ⟨_, hv, h1⟩)
        have := bit_flipBit_self (p.getLast hp) r'
        rw [← ha] at this
        omega
    · rw [ha, bit_flipBit_of_ne _ hrr]
      constructor
      · rintro (h | h)
        · omega
        · have := (hused r' hr').1 ⟨_, hv, h⟩; omega
      · intro h; left; omega

theorem DFSInv.exists_of_append {p : List ℕ} {m a : ℕ} (hJ : DFSInv k p m) (hp : p ≠ [])
    (hc : IsCubePath k (p ++ [a])) (hcan : CanonPath k (p ++ [a])) :
    ∃ r < min k (m + 1), a = flipBit (p.getLast hp) r ∧ a ∉ p := by
  obtain ⟨hap, r, hr, ha⟩ := (mem_nextVerts_iff_of_ne_nil hp a).1 ((mem_nextVerts_iff hJ.1 a).2 hc)
  have hlow := ((canonPath_append_singleton hp a).1 hcan).2 r hr ha
  refine ⟨r, ?_, ha, hap⟩
  by_contra hrm
  have hmr : m < r := by omega
  have := (hJ.2.2.2 m (by omega)).1 (hlow m hmr)
  omega

theorem reverse_concat_eq_cons (p : List ℕ) (a : ℕ) : (p ++ [a]).reverse = a :: p.reverse := by
  simp

theorem headD_reverse_eq_getLast {p : List ℕ} (hp : p ≠ []) : p.reverse.headD 0 = p.getLast hp := by
  rw [List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_eq_some_getLast hp]
  rfl

theorem mem_canonDFS : ∀ (n : ℕ) {p : List ℕ} {m : ℕ}, p ≠ [] → DFSInv k p m → ∀ q,
    q ∈ canonDFS k n p.reverse m ↔
      ∃ s, s.length = n ∧ q = (p ++ s).reverse ∧ IsCubePath k (p ++ s) ∧ CanonPath k (p ++ s)
  | 0, p, m, hp, hJ, q => by
    rw [canonDFS_zero, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, by simpa using hJ.1, by simpa using hJ.2.1⟩
    · rintro ⟨s, hs, rfl, -⟩
      rw [List.length_eq_zero_iff] at hs
      simp [hs]
  | n + 1, p, m, hp, hJ, q => by
    rw [canonDFS_succ, List.mem_flatMap, headD_reverse_eq_getLast hp]
    constructor
    · rintro ⟨r, hr, hq⟩
      rw [List.mem_range] at hr
      split_ifs at hq with hw
      · simp at hq
      · rw [List.mem_reverse] at hw
        have hJ' := hJ.step hp (by omega) (by omega) rfl hw
        rw [← reverse_concat_eq_cons, mem_canonDFS n (by simp) hJ'] at hq
        obtain ⟨s, hs, rfl, hc, hcan⟩ := hq
        exact ⟨flipBit (p.getLast hp) r :: s, by simp [hs], by simp, by simpa using hc,
          by simpa using hcan⟩
    · rintro ⟨s, hs, rfl, hc, hcan⟩
      obtain ⟨a, s, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
      have hc' : IsCubePath k (p ++ [a]) :=
        IsCubePath.of_append (M := s) (by simpa using hc) (by simp)
      have hcan' : CanonPath k (p ++ [a]) := hcan.of_prefix (by simp)
      obtain ⟨r, hr, ha, hap⟩ := hJ.exists_of_append hp hc' hcan'
      have hJ' := hJ.step hp (by omega) (by omega) ha hap
      refine ⟨r, List.mem_range.2 hr, ?_⟩
      rw [← ha]
      simp only [List.mem_reverse, hap, ↓reduceIte]
      rw [← reverse_concat_eq_cons, mem_canonDFS n (by simp) hJ']
      exact ⟨s, by simpa using hs, by simp, by simpa using hc, by simpa using hcan⟩

/-- The reversed canonical Hamiltonian paths of the `k`-cube from `0`. -/
noncomputable def canonLeaves (k : ℕ) : List (List ℕ) := canonDFS k (2 ^ k - 1) [0] 0

theorem dfsInv_zero (k : ℕ) : DFSInv k [0] 0 := by
  refine ⟨isCubePath_singleton_zero k, ?_, Nat.zero_le _, fun r _ => ?_⟩
  · intro p a hp hpre
    have := hpre.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact absurd (List.length_pos_iff.2 hp) (by omega)
  · simp [UsedRow]

theorem mem_canonLeaves (q : List ℕ) :
    q ∈ canonLeaves k ↔ q.reverse ∈ grayPaths k ∧ CanonPath k q.reverse := by
  have h := mem_canonDFS (2 ^ k - 1) (by simp) (dfsInv_zero k) q
  rw [List.reverse_singleton] at h
  rw [canonLeaves, h, mem_grayPaths_iff]
  have h1 := Nat.two_pow_pos k
  constructor
  · rintro ⟨s, hs, rfl, hc, hcan⟩
    simp only [List.reverse_reverse]
    refine ⟨⟨?_, hc⟩, hcan⟩
    rw [List.length_append, List.length_singleton, hs]
    exact Nat.add_sub_cancel' h1
  · rintro ⟨⟨hlen, hc⟩, hcan⟩
    obtain ⟨a, s, hq⟩ := List.exists_cons_of_ne_nil hc.ne_nil
    have ha : a = 0 := by simpa [hq] using hc.1
    subst ha
    refine ⟨s, by rw [hq] at hlen; simp at hlen; omega, ?_, by simpa [hq] using hc,
      by simpa [hq] using hcan⟩
    rw [← List.reverse_reverse q, hq]
    rfl

theorem nodup_canonLeaves (k : ℕ) : (canonLeaves k).Nodup := nodup_canonDFS _ _ _

/-! ### Canonical paths and canonical codes -/

theorem codeOfPath_ne_zero_iff (L : List ℕ) (i : Fin (2 ^ k)) (r : Fin k) :
    codeOfPath k L i r ≠ 0 ↔ L.getD i 0 / 2 ^ (r : ℕ) % 2 = 1 := by
  simp only [codeOfPath, bitsOf]
  rcases Nat.mod_two_eq_zero_or_one (L.getD i 0 / 2 ^ (r : ℕ)) with h | h <;> rw [h] <;> decide

theorem bit_eq_one_or_of_flipBit (v r : ℕ) :
    v / 2 ^ r % 2 = 1 ∨ flipBit v r / 2 ^ r % 2 = 1 := by
  have := bit_flipBit_self v r
  have h1 := Nat.mod_two_eq_zero_or_one (v / 2 ^ r)
  have h2 := Nat.mod_two_eq_zero_or_one (flipBit v r / 2 ^ r)
  omega

/-- For a Hamiltonian path of the cube from `0`, `CanonPath` says that its code is canonical. -/
theorem canonPath_iff_isCanonical {L : List ℕ} (hL : L ∈ grayPaths k) :
    CanonPath k L ↔ IsCanonical (codeOfPath k L) := by
  obtain ⟨hlen, hc⟩ := (mem_grayPaths_iff L).1 hL
  let g : GrayCodeFromZero k := ⟨codeOfPath k L, isGrayCode_codeOfPath hlen hc⟩
  have hbit : ∀ (i : ℕ) (hi : i < 2 ^ k) (r : Fin k),
      g.1 ⟨i, hi⟩ r ≠ 0 ↔ L[i]'(by omega) / 2 ^ (r : ℕ) % 2 = 1 := by
    intro i hi r
    rw [codeOfPath_ne_zero_iff, List.getD_eq_getElem _ _ (by simp; omega)]
  change CanonPath k L ↔ StrictMono (firstOne g.1)
  constructor
  · intro hcan r' r hlt
    obtain ⟨hf, hne⟩ := firstOne_spec g r
    have hpos := firstOne_pos g r
    have h0 : g.1 ⟨firstOne g.1 r - 1, by omega⟩ r = 0 :=
      eq_zero_of_lt_firstOne (by simp only; omega)
    have b1 := (hbit _ hf r).1 hne
    have b0 : L[firstOne g.1 r - 1]'(by omega) / 2 ^ (r : ℕ) % 2 ≠ 1 :=
      fun h => (hbit _ (by omega) r).2 h h0
    obtain ⟨s, hs, hstep⟩ := hc.2.2 (firstOne g.1 r - 1) (by omega)
    have he : L[firstOne g.1 r - 1 + 1]'(by omega) = L[firstOne g.1 r]'(by omega) := by
      congr 1; omega
    rw [he] at hstep
    have hv : firstOne g.1 r - 1 < L.length := by omega
    have hsr : s = r := by
      by_contra hne'
      have := bit_flipBit_of_ne (L[firstOne g.1 r - 1]'hv) (Ne.symm hne' : (r : ℕ) ≠ s)
      rw [← hstep] at this
      exact b0 (this ▸ b1)
    have hp : L.take (firstOne g.1 r) ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      refine ⟨by omega, fun h => ?_⟩
      rw [h, List.length_nil] at hlen
      exact absurd hlen (Nat.two_pow_pos k).ne
    have hlast : (L.take (firstOne g.1 r)).getLast hp = L[firstOne g.1 r - 1]'(by omega) := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      congr 1; simp; omega
    have hpre : L.take (firstOne g.1 r) ++ [L[firstOne g.1 r]'(by omega)] <+: L := by
      rw [List.take_concat_get']; exact List.take_prefix _ _
    obtain ⟨x, hx, hx1⟩ := hcan _ _ hp hpre r r.2 (by rw [hlast, hstep, hsr]) r' hlt
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
    have := firstOne_le (g := g.1) (r := r') (i := ⟨i, by omega⟩) ((hbit i (by omega) r').2 hx1)
    simp only at this
    omega
  · intro hmono p a hp hpre r hr ha r' hr'
    obtain ⟨t, rfl⟩ := hpre
    have hn := List.length_pos_iff.2 hp
    have hlen' : p.length + 1 ≤ 2 ^ k := by
      have := hlen; simp only [List.length_append, List.length_singleton] at this; omega
    have hgetp : ∀ j (hj : j < p.length), (p ++ [a] ++ t)[j]'(by simp; omega) = p[j] := by
      intro j hj
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]
    have hgeta : (p ++ [a] ++ t)[p.length]'(by simp) = a := by
      rw [List.getElem_append_left (by simp)]; simp
    have hle : firstOne g.1 ⟨r, hr⟩ ≤ p.length := by
      rcases bit_eq_one_or_of_flipBit (p.getLast hp) r with h | h
      · have := firstOne_le (g := g.1) (r := ⟨r, hr⟩) (i := ⟨p.length - 1, by omega⟩)
          ((hbit _ (by omega) ⟨r, hr⟩).2 (by
            rw [hgetp _ (by omega), ← List.getLast_eq_getElem hp]; exact h))
        simp only at this; omega
      · have := firstOne_le (g := g.1) (r := ⟨r, hr⟩) (i := ⟨p.length, by omega⟩)
          ((hbit _ (by omega) ⟨r, hr⟩).2 (by rw [hgeta, ha]; exact h))
        simpa using this
    have hlt := hmono (show (⟨r', by omega⟩ : Fin k) < ⟨r, hr⟩ from hr')
    obtain ⟨hf, hne⟩ := firstOne_spec g ⟨r', by omega⟩
    have := (hbit _ hf ⟨r', by omega⟩).1 hne
    rw [hgetp _ (by omega)] at this
    exact ⟨_, List.getElem_mem _, this⟩

theorem sum_map_ite_eq_sum_map_filter {α M : Type*} [AddCommMonoid M] (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → M) :
    (l.map fun x => if P x then f x else 0).sum = ((l.filter fun x => decide (P x)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

/-- A sum over the canonical Gray codes from `0` is a sum over `canonLeaves k`. -/
theorem sum_canonical_eq_sum_canonLeaves {M : Type*} [AddCommMonoid M]
    (F : (Fin (2 ^ k) → Fin k → ZMod 2) → M) :
    ∑ c : {c : GrayCodeFromZero k // IsCanonical c.1}, F c.1.1 =
      ((canonLeaves k).map fun q => F (codeOfPath k q.reverse)).sum := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun c : GrayCodeFromZero k => IsCanonical c.1) (by simp)
      (fun c : GrayCodeFromZero k => F c.1), Finset.sum_filter,
    sum_grayCodeFromZero (fun g => if IsCanonical g then F g else 0)]
  have h1 : ((grayPaths k).map fun L =>
      if IsCanonical (codeOfPath k L) then F (codeOfPath k L) else 0) =
      (grayPaths k).map fun L => if CanonPath k L then F (codeOfPath k L) else 0 :=
    List.map_congr_left fun L hL => by rw [canonPath_iff_isCanonical hL]
  rw [h1, sum_map_ite_eq_sum_map_filter]
  have hperm : List.Perm ((grayPaths k).filter (fun L => decide (CanonPath k L)))
      ((canonLeaves k).map List.reverse) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_grayPaths k).filter _)
      ((nodup_canonLeaves k).map List.reverse_injective)).2 fun L => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨hL, hcan⟩
      exact ⟨L.reverse, (mem_canonLeaves _).2 (by simpa using And.intro hL hcan), by simp⟩
    · rintro ⟨q, hq, rfl⟩
      exact (mem_canonLeaves q).1 hq
  rw [(hperm.map _).sum_eq, List.map_map]
  rfl

/-! ### Histograms -/

namespace RecList

/-- `chainChanges f (a :: l)` by the recursor. -/
noncomputable def chainFrom (f : ℕ → ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun b _ ih a => (bif Nat.beq (f a) (f b) then 0 else 1) + ih b) l

theorem chainFrom_eq (f : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    chainFrom f l a = chainChanges f (a :: l)
  | [], a => by simp [chainFrom, chainChanges]
  | b :: l, a => by
    change (bif Nat.beq (f a) (f b) then 0 else 1) + chainFrom f l b = _
    rw [chainFrom_eq f l b, chainChanges]
    by_cases h : f a = f b
    · simp [h]
    · have hb : Nat.beq (f a) (f b) = false := beq_false_of_ne h
      simp [h, hb]

/-- `chainChanges` by the recursor. -/
noncomputable def chain (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a t _ => chainFrom f t a) l

theorem chain_eq (f : ℕ → ℕ) (l : List ℕ) : chain f l = chainChanges f l := by
  cases l with
  | nil => simp [chain, chainChanges]
  | cons a l => exact chainFrom_eq f l a

end RecList

/-- The encoded transition counts of the path `q.reverse`. -/
noncomputable def leafKey (k B : ℕ) (q : List ℕ) : ℕ :=
  RecList.sumMap (fun r : Fin k =>
    RecList.chain (fun n => n / 2 ^ (r : ℕ) % 2) (RecList.reverse q) * B ^ (r : ℕ))
    (List.finRange k)

theorem leafKey_eq (k B : ℕ) (q : List ℕ) :
    leafKey k B q = encodeVec B fun r : Fin k => pathTransitions q.reverse r := by
  rw [leafKey, RecList.sumMap_eq, encodeVec, List.ofFn_eq_map]
  simp [RecList.chain_eq, RecList.reverse_eq, pathTransitions]

/-- The encoded transition counts of the canonical Gray codes from `0`, with multiplicities. -/
noncomputable def canonHist (k B : ℕ) : List (ℕ × ℕ) :=
  let l := RecList.map (fun q => (leafKey k B q, 1)) (canonLeaves k)
  RecList.hist (RecList.length l) l

theorem tableSum_canonHist (k B : ℕ) (G : ℕ → ℕ) :
    tableSum (canonHist k B) G = ∑ c : {c : GrayCodeFromZero k // IsCanonical c.1},
      G (encodeVec B fun r => transitions c.1.1 r) := by
  rw [canonHist, RecList.tableSum_hist, RecList.map_eq,
    sum_canonical_eq_sum_canonLeaves (fun g => G (encodeVec B fun r => transitions g r)),
    tableSum, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hlen : q.reverse.length = 2 ^ k :=
    ((mem_grayPaths_iff _).1 ((mem_canonLeaves q).1 hq).1).1
  simp [leafKey_eq, transitions_codeOfPath hlen]

theorem encodeVec_div_pow_mod {B : ℕ} : ∀ {k : ℕ} {v : Fin k → ℕ}, (∀ r, v r < B) →
    ∀ i : Fin k, encodeVec B v / B ^ (i : ℕ) % B = v i
  | 0, _, _, i => i.elim0
  | k + 1, v, hv, i => by
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hv 0)
    have he : encodeVec B v = v 0 + B * encodeVec B (fun r : Fin k => v r.succ) := by
      rw [encodeVec_eq_sum, encodeVec_eq_sum, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [he]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hv 0)
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hv 0), zero_add]
      exact encodeVec_div_pow_mod (fun r => hv r.succ) j

/-- Relabelling the entries of an encoded vector by `σ`. -/
noncomputable def permKey (k B : ℕ) (σ : Equiv.Perm (Fin k)) (x : ℕ) : ℕ :=
  RecList.sumMap (fun r : Fin k => x / B ^ (σ.symm r : ℕ) % B * B ^ (r : ℕ)) (List.finRange k)

theorem permKey_encodeVec {B : ℕ} {v : Fin k → ℕ} (hv : ∀ r, v r < B) (σ : Equiv.Perm (Fin k)) :
    permKey k B σ (encodeVec B v) = encodeVec B fun r => v (σ.symm r) := by
  rw [permKey, RecList.sumMap_eq, ← Fin.sum_univ_def]
  simp only [encodeVec_div_pow_mod hv]
  rw [encodeVec_eq_sum]

theorem tableSum_flatMap_map {β : Type*} (A : List (ℕ × ℕ)) (L : List β) (f : β → ℕ → ℕ)
    (G : ℕ → ℕ) :
    tableSum (A.flatMap fun p => L.map fun σ => (f σ p.1, p.2)) G =
      tableSum A (fun x => (L.map fun σ => G (f σ x)).sum) := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    rw [List.flatMap_cons, tableSum_append, ih, tableSum_cons, tableSum, List.map_map,
      ← List.sum_map_mul_left]
    rfl

theorem sum_perm_eq_sum_permsOfList {M : Type*} [AddCommMonoid M] (G : Equiv.Perm (Fin k) → M) :
    ∑ σ, G σ = ((permsOfList (List.finRange k)).map G).sum := by
  rw [← List.sum_toFinset _ (nodup_permsOfList (List.nodup_finRange k))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp [mem_permsOfList_iff]

/-- The encoded transition counts of all Gray codes from `0`, with multiplicities: the
relabellings of the rows of the canonical codes. -/
noncomputable def fullHist (k B : ℕ) : List (ℕ × ℕ) :=
  let l := RecList.flatMap (fun p => RecList.map (fun σ => (permKey k B σ p.1, p.2))
    (permsOfList (List.finRange k))) (canonHist k B)
  RecList.hist (RecList.length l) l

theorem tableSum_fullHist {B : ℕ} (hB : 2 ^ k < B) (G : ℕ → ℕ) :
    tableSum (fullHist k B) G =
      ∑ g : GrayCodeFromZero k, G (encodeVec B fun r => transitions g.1 r) := by
  rw [fullHist, RecList.tableSum_hist, RecList.flatMap_eq]
  simp_rw [RecList.map_eq]
  rw [tableSum_flatMap_map, tableSum_canonHist,
    sum_grayCodeFromZero_eq_sum_canonical (fun v => G (encodeVec B v))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_perm_eq_sum_permsOfList]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [permKey_encodeVec (fun r => (transitions_le _ r).trans_lt hB)]

/-! ### Tables of powers -/

theorem tableSum_powT_zero (H : List (ℕ × ℕ)) (F : ℕ → ℕ) : tableSum (powT H 0) F = F 0 := by
  simp [powT]

theorem tableSum_powT_one (H : List (ℕ × ℕ)) (F : ℕ → ℕ) :
    tableSum (powT H 1) F = tableSum H F := by
  simp [powT, tableSum_mulT]

theorem eqIndicator_eq_indicator (k B d ℓ n : ℕ) :
    eqIndicator k B d ℓ n = RecList.indicator (targetKeys k B d ℓ) n :=
  (RecList.indicator_eq _ _).symm

end TopComb.GrayCode
