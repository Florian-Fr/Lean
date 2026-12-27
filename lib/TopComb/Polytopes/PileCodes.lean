module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Bitwise

/-!
# A configuration of unit cubes in a pile of size `9 × 9 × 4`

The unit cubes of a pile are given by their smallest vertices `k = (k 0, k 1, k 2)`. Consider the
pile of size `9 × 9 × 4`. The cubes in the bottom layer and the cubes that meet one of the four
vertical sides of the box in a square form the *wall* (`177` cubes). This file contains a set of
`49` further cubes, the *core*, and the finite computations about the resulting set of `226` cubes
that are used in `TopComb.Polytopes.PileObstructions`:

* `TopComb.Polytopes.PileCodes.steps_wallCodes_append_coreCodes`: in the given order each of the
  `226` cubes can be added to its predecessors in a shelling;
* `TopComb.Polytopes.PileCodes.stepTest_eq_false`: none of the other `98` cubes can be added.

The condition for adding a cube is `TopComb.Polytopes.PileCodes.stepTest`. It is evaluated for the
cubes at the `26` neighbouring positions. A set of cubes is encoded by a natural number whose
binary digits belong to the positions of a pile with one additional layer on each side.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.6.
-/

@[expose] public section

namespace TopComb.Polytopes.PileCodes

/-! ### Positions and neighbours -/

/-- The coordinate `a + s`, shifted by one. -/
def shift (a : ℕ) : SignType → ℕ
  | .neg => a
  | .zero => a + 1
  | .pos => a + 2

/-- The digit that belongs to the position `(a + r, b + s, c + t)`, for signs `r`, `s`, `t`. -/
def digit (a b c : ℕ) (r s t : SignType) : ℕ := shift a r + 11 * shift b s + 121 * shift c t

/-- The cube at the position `(a + r, b + s, c + t)` belongs to the set encoded by `M`. -/
def bit (M a b c : ℕ) (r s t : SignType) : Bool := M.testBit (digit a b c r s t)

/-- **The condition for adding a cube to a shelling.** The Boolean function `N` describes the
neighbouring positions of preceding cubes. If the position `(r, s, t) ≠ 0` is occupied, then so is
one of the positions `(r, 0, 0)`, `(0, s, 0)`, `(0, 0, t)` different from `0`. The six positions
with a common square are all occupied, or one of them is occupied and the opposite one is not. -/
def stepTest (N : SignType → SignType → SignType → Bool) : Bool :=
  ([.neg, .zero, .pos].all fun r => [.neg, .zero, .pos].all fun s =>
    [.neg, .zero, .pos].all fun t => !N r s t || (r == .zero && s == .zero && t == .zero) ||
      (r != .zero && N r .zero .zero) || (s != .zero && N .zero s .zero) ||
        (t != .zero && N .zero .zero t)) &&
  ((N .pos .zero .zero && N .neg .zero .zero && N .zero .pos .zero && N .zero .neg .zero &&
      N .zero .zero .pos && N .zero .zero .neg) ||
    N .pos .zero .zero != N .neg .zero .zero || N .zero .pos .zero != N .zero .neg .zero ||
      N .zero .zero .pos != N .zero .zero .neg)

/-! ### Lists of cubes -/

/-- The position with the code `a + 9 b + 81 c` for `a, b < 9`. -/
def decode (n : ℕ) : Fin 3 → ℕ := ![n % 9, n / 9 % 9, n / 81]

/-- The code of a position. -/
def positionCode (k : Fin 3 → ℕ) : ℕ := k 0 + 9 * k 1 + 81 * k 2

/-- The digit of the cube with the code `n`. -/
def codeDigit (n : ℕ) : ℕ := digit (n % 9) (n / 9 % 9) (n / 81) .zero .zero .zero

/-- Every cube of the list satisfies the condition, where the predecessors are the cubes encoded by
`M` and the preceding cubes of the list. The condition is empty for a cube without predecessors. -/
def steps : ℕ → List ℕ → Bool
  | _, [] => true
  | M, n :: l => !M.testBit (codeDigit n) &&
      (M == 0 || stepTest (bit M (n % 9) (n / 9 % 9) (n / 81))) &&
        steps (M ||| 1 <<< codeDigit n) l

/-- The codes of the cubes of the wall, in the order of a shelling. -/
def wallCodes : List ℕ :=
  [0, 9, 18, 27, 36, 45, 54, 63, 72, 1, 10, 19, 28, 37, 46, 55, 64, 73, 2, 11, 20, 29, 38, 47,
    56, 65, 74, 3, 12, 21, 30, 39, 48, 57, 66, 75, 4, 13, 22, 31, 40, 49, 58, 67, 76, 5, 14,
    23, 32, 41, 50, 59, 68, 77, 6, 15, 24, 33, 42, 51, 60, 69, 78, 7, 16, 25, 34, 43, 52, 61,
    70, 79, 8, 17, 26, 35, 44, 53, 62, 71, 80, 81, 90, 99, 108, 117, 126, 135, 144, 153, 82,
    154, 83, 155, 84, 156, 85, 157, 86, 158, 87, 159, 88, 160, 89, 98, 107, 116, 125, 134, 143,
    161, 152, 162, 171, 180, 189, 198, 207, 216, 225, 234, 163, 235, 164, 236, 165, 237, 166,
    238, 167, 239, 168, 240, 169, 241, 170, 179, 188, 197, 206, 215, 224, 242, 233, 243, 252,
    261, 270, 279, 288, 297, 306, 315, 244, 316, 245, 317, 246, 318, 247, 319, 248, 320, 249,
    321, 250, 322, 251, 260, 269, 278, 287, 296, 305, 323, 314]

/-- The codes of the cubes of the core, in the order of a shelling. -/
def coreCodes : List ℕ :=
  [127, 136, 145, 128, 137, 146, 138, 147, 121, 95, 104, 96, 105, 114, 97, 106, 115, 202, 283,
    282, 281, 272, 263, 290, 299, 264, 273, 291, 300, 265, 274, 292, 301, 266, 275, 284, 293,
    302, 267, 276, 285, 294, 303, 182, 191, 183, 221, 222, 213]

/-- The number that encodes a list of cubes. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun M n => M ||| 1 <<< codeDigit n) 0

/-- The digits of the number that encodes a list. -/
theorem testBit_maskOf {l : List ℕ} {i : ℕ} :
    (maskOf l).testBit i = true ↔ ∃ n ∈ l, codeDigit n = i := by
  have key : ∀ (l : List ℕ) (M : ℕ),
      (l.foldl (fun M n => M ||| 1 <<< codeDigit n) M).testBit i = true ↔
        M.testBit i = true ∨ ∃ n ∈ l, codeDigit n = i := by
    intro l
    induction l with
    | nil => simp
    | cons n l ih =>
      intro M
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp [or_assoc]
  simp [maskOf, key]

theorem maskOf_append_singleton (l : List ℕ) (n : ℕ) :
    maskOf (l ++ [n]) = maskOf l ||| 1 <<< codeDigit n := by
  rw [maskOf, List.foldl_append]
  rfl

theorem maskOf_eq_zero_iff {l : List ℕ} : maskOf l = 0 ↔ l = [] := by
  refine ⟨fun h => List.eq_nil_iff_forall_not_mem.2 fun n hn => ?_, fun h => h ▸ rfl⟩
  have := testBit_maskOf.2 ⟨n, hn, rfl⟩
  simp [h] at this

/-- The meaning of `TopComb.Polytopes.PileCodes.steps` for lists. -/
theorem stepTest_of_steps {u l : List ℕ} (h : steps (maskOf u) l = true) {v w : List ℕ}
    {n : ℕ} (he : l = v ++ n :: w) : codeDigit n ∉ (u ++ v).map codeDigit ∧ (u ++ v = [] ∨
      stepTest (bit (maskOf (u ++ v)) (n % 9) (n / 9 % 9) (n / 81)) = true) := by
  induction v generalizing u l with
  | nil =>
    subst he
    simp only [List.nil_append, steps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', maskOf_eq_zero_iff] at h
    refine ⟨fun h' => ?_, by simpa using h.1.2⟩
    obtain ⟨m, hm, hm'⟩ := List.mem_map.1 h'
    rw [List.append_nil] at hm
    exact Bool.false_ne_true (h.1.1.symm.trans (testBit_maskOf.2 ⟨m, hm, hm'⟩))
  | cons m v ih =>
    subst he
    simp only [List.cons_append, steps, Bool.and_eq_true, ← maskOf_append_singleton] at h
    simpa using ih h.2 rfl

/-! ### The computations -/

/-- **The cubes of the wall and the core can be added one after the other.** -/
theorem steps_wallCodes_append_coreCodes : steps 0 (wallCodes ++ coreCodes) = true := by
  decide +kernel

/-- The cubes of the core can be added one after the other to the wall. -/
theorem steps_coreCodes : steps (maskOf wallCodes) coreCodes = true := by
  decide +kernel

/-- The positions of the wall. -/
theorem mem_wallCodes_iff : ∀ n < 324, n ∈ wallCodes ↔
    n % 9 = 0 ∨ n % 9 = 8 ∨ n / 9 % 9 = 0 ∨ n / 9 % 9 = 8 ∨ n / 81 = 0 := by
  decide +kernel

theorem lt_of_mem_wallCodes : ∀ n ∈ wallCodes, n < 324 := by
  decide +kernel

/-- The core does not meet the wall. -/
theorem bounds_of_mem_coreCodes : ∀ n ∈ coreCodes, (1 ≤ n % 9 ∧ n % 9 ≤ 7) ∧
    (1 ≤ n / 9 % 9 ∧ n / 9 % 9 ≤ 7) ∧ 1 ≤ n / 81 ∧ n / 81 ≤ 3 := by
  decide +kernel

/-- The cubes of the core in the top layer. -/
theorem mem_coreCodes_top_iff : ∀ n < 324, n / 81 = 3 → (n ∈ coreCodes ↔
    (2 ≤ n % 9 ∧ n % 9 ≤ 6) ∧ 2 ≤ n / 9 % 9 ∧ n / 9 % 9 ≤ 6) := by
  decide +kernel

/-- **None of the remaining cubes can be added** to the wall and the core. -/
theorem stepTest_eq_false : ∀ n < 324, n ∉ wallCodes ++ coreCodes →
    stepTest (bit (maskOf (wallCodes ++ coreCodes)) (n % 9) (n / 9 % 9) (n / 81)) = false := by
  decide +kernel

end TopComb.Polytopes.PileCodes
