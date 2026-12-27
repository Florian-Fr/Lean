module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# The certificate for thirteen points and four parts

The thirteen points of `ℤ³` in Table 1 of arXiv:2609.37876 (P. Soberón, *The topological
Bárány–Larman conjecture for prime numbers*) are listed in `point`. The point `v` has the color
`v / 3`, so that there are four colors with three points each and one color with a single point.
This module has the finite part of the proof that no four pairwise disjoint sets with at most one
point of each color have convex hulls with a common point.

**The data.** A `Quadruple` consists of three affine functions on `ℤ³` with integer coefficients;
the fourth function is minus their sum (`Quadruple.eval`), so that the sum of all four is zero.
If the `j`-th function is positive on the `j`-th of four sets, for every `j`, then the convex hulls
of the sets have no common point: at such a point all four functions would be positive. The list
`quadruples` has the 102 quadruples used here. A constant function, as in the first entry, is
positive on every set, so that such a quadruple separates fewer than four of the sets.

**The check.** A labeling of the points by the four parts is given by its restrictions to the
five colors. After a permutation of the parts the points `9`, `10`, `11` of the fourth color are in
the parts `0`, `1`, `2`; the points of every other color are in different parts. This leaves
`24 ^ 3 * 4 = 55296` labelings. For a point `v` and a part `j`, the binary digits of the number
`posMask v j` say which of the quadruples have a positive `j`-th function at `v`. A labeling is
settled by one of the quadruples if the bitwise conjunction of its thirteen numbers is not zero.
The kernel evaluates these conjunctions for all labelings (`check_eq_true`).

* `exists_quadruple`: for every labeling of this kind there is a quadruple of affine functions such
  that, for each point, the function of its label is positive.
-/

@[expose] public section

namespace TopComb.FourParts

/-! ### The points and the quadruples of affine functions -/

/-- The thirteen points of Table 1 of arXiv:2609.37876; the point `v` has the color `v / 3`. -/
def point : Fin 13 → ℤ × ℤ × ℤ :=
  ![(13, 60, -64), (355, 256, 429), (-85, -35, -309),
    (17, 59, -62), (174, -631, 165), (18, 61, -63),
    (12, -114, -79), (95, 132, 14), (-583, 0, 371),
    (14, 80, -66), (17, 60, -61), (25, 56, -64),
    (-72, 17, -212)]

/-- The affine function `a x + b y + c z + e` on `ℤ³`, given by its coefficients. -/
structure AffineForm where
  /-- The coefficient of the first coordinate. -/
  a : ℤ
  /-- The coefficient of the second coordinate. -/
  b : ℤ
  /-- The coefficient of the third coordinate. -/
  c : ℤ
  /-- The constant term. -/
  e : ℤ

/-- The value of an affine function at a point of `ℤ³`. -/
def AffineForm.eval (f : AffineForm) (p : ℤ × ℤ × ℤ) : ℤ :=
  f.a * p.1 + f.b * p.2.1 + f.c * p.2.2 + f.e

/-- Four affine functions with sum zero, given by the first three of them. -/
structure Quadruple where
  /-- The function of the part `0`. -/
  f₀ : AffineForm
  /-- The function of the part `1`. -/
  f₁ : AffineForm
  /-- The function of the part `2`. -/
  f₂ : AffineForm

/-- The value of the `j`-th of the four functions; the last one is minus the sum of the others. -/
def Quadruple.eval (q : Quadruple) (j : Fin 4) (p : ℤ × ℤ × ℤ) : ℤ :=
  ![q.f₀.eval p, q.f₁.eval p, q.f₂.eval p, -(q.f₀.eval p + q.f₁.eval p + q.f₂.eval p)] j

/-- The quadruples of affine functions of the certificate: each entry has the coefficients of the
first three functions. -/
def quadruples : List Quadruple := [
    ⟨⟨0, 0, 0, 17⟩, ⟨0, 0, 0, 17⟩, ⟨-1, 1, -1, -6⟩⟩,
    ⟨⟨-2, 1, 2, 103⟩, ⟨-1, -1, 0, 83⟩, ⟨0, 0, 0, 2⟩⟩,
    ⟨⟨0, 2, -1, -216⟩, ⟨0, 0, 0, 10⟩, ⟨0, -2, 1, 195⟩⟩,
    ⟨⟨-1, 0, 0, 19⟩, ⟨-2, 1, 1, 59⟩, ⟨3, -1, -1, -82⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨1, 3, -3, -384⟩⟩,
    ⟨⟨0, 0, 0, 3⟩, ⟨-2, 2, 2, 43⟩, ⟨3, 0, -2, -189⟩⟩,
    ⟨⟨0, 0, 0, 36⟩, ⟨-1, 1, 1, 241⟩, ⟨3, 1, 0, 235⟩⟩,
    ⟨⟨-2, 4, -1, -270⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩⟩, ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨3, 0, -4, -298⟩⟩,
    ⟨⟨-4, 0, 3, 255⟩, ⟨2, -1, 1, 89⟩, ⟨2, 5, -5, -645⟩⟩,
    ⟨⟨-2, 0, -1, -26⟩, ⟨-4, 0, 5, 374⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-1, 5, 0, -286⟩, ⟨3, 0, -2, -172⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-1, 5, 2, -158⟩, ⟨0, 0, 0, 1⟩, ⟨-2, -5, 0, 331⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-4, -4, 3, 492⟩, ⟨5, 0, -3, -270⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨5, -1, 2, 98⟩, ⟨-2, -5, -2, 203⟩⟩,
    ⟨⟨1, 0, -5, -332⟩, ⟨3, 0, -2, -172⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-5, 1, 1, 89⟩, ⟨-1, -1, 2, 206⟩, ⟨6, 0, -3, -296⟩⟩,
    ⟨⟨-4, 1, 4, 258⟩, ⟨0, 0, 0, 1⟩, ⟨6, 0, -4, -359⟩⟩,
    ⟨⟨-2, 0, -6, -341⟩, ⟨0, 0, 0, 1⟩, ⟨2, 0, 6, 339⟩⟩,
    ⟨⟨-2, 6, 3, -140⟩, ⟨3, 0, -2, -172⟩, ⟨-1, -6, -1, 310⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨6, -1, 3, 143⟩, ⟨-2, -5, -2, 203⟩⟩,
    ⟨⟨3, 0, -2, -172⟩, ⟨0, 0, 0, 1⟩, ⟨-2, -6, -3, 195⟩⟩,
    ⟨⟨-5, 1, 7, 454⟩, ⟨-1, 0, -3, -165⟩, ⟨6, -1, -4, -290⟩⟩,
    ⟨⟨-4, 7, 0, -344⟩, ⟨0, 0, 0, 1⟩, ⟨-2, -7, 3, 639⟩⟩,
    ⟨⟨-2, 7, -1, -453⟩, ⟨0, 0, 0, 1⟩, ⟨1, -1, 0, 51⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-5, 7, -1, -389⟩, ⟨-2, -6, 1, 451⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-5, 7, 1, -265⟩, ⟨-2, -6, 3, 579⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-1, 7, 5, -85⟩, ⟨-2, -7, -3, 255⟩⟩,
    ⟨⟨3, 0, -2, -173⟩, ⟨-4, 0, 7, 503⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨3, 0, -2, -173⟩, ⟨-4, 0, 7, 503⟩, ⟨1, 0, -5, -332⟩⟩,
    ⟨⟨4, 0, -2, -187⟩, ⟨0, 0, 0, 1⟩, ⟨-2, -7, 3, 639⟩⟩,
    ⟨⟨5, 0, -3, -267⟩, ⟨7, -4, -3, -61⟩, ⟨-1, -4, 2, 394⟩⟩,
    ⟨⟨6, 0, -3, -281⟩, ⟨-4, -7, 4, 733⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-7, 1, 8, 548⟩, ⟨0, 0, 0, 1⟩, ⟨-1, -1, -1, 18⟩⟩,
    ⟨⟨-4, 6, 2, -161⟩, ⟨-4, -3, 2, 371⟩, ⟨8, -3, -4, -212⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨3, 0, -2, -172⟩, ⟨-1, -8, 1, 559⟩⟩,
    ⟨⟨-7, 1, 8, 548⟩, ⟨0, 0, 0, 1⟩, ⟨9, 0, -6, -524⟩⟩,
    ⟨⟨-2, 0, -2, -87⟩, ⟨9, 0, -6, -518⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-8, 10, -1, -515⟩, ⟨0, 0, 0, 1⟩, ⟨-3, -10, 8, 1152⟩⟩,
    ⟨⟨-5, 2, 10, 588⟩, ⟨3, 0, -2, -172⟩, ⟨2, -2, -8, -417⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-5, -6, 10, 1056⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨3, 10, -5, -954⟩⟩, ⟨⟨0, 0, 0, 3⟩, ⟨0, 0, 0, 3⟩, ⟨-10, 1, 6, 723⟩⟩,
    ⟨⟨0, 0, 0, 8⟩, ⟨-1, -7, 3, 642⟩, ⟨10, -1, -6, -527⟩⟩,
    ⟨⟨2, 0, -6, -409⟩, ⟨-5, -5, 10, 1001⟩, ⟨3, 5, -4, -593⟩⟩,
    ⟨⟨1, 11, -5, -974⟩, ⟨0, -1, 1, 126⟩, ⟨-1, -10, 4, 843⟩⟩,
    ⟨⟨11, 0, -7, -615⟩, ⟨-3, -1, -2, -9⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨3, 0, -2, -172⟩, ⟨3, -4, -12, -565⟩⟩,
    ⟨⟨0, 2, -1, -179⟩, ⟨0, -2, 12, 879⟩, ⟨0, 0, -11, -703⟩⟩,
    ⟨⟨8, 0, -5, -441⟩, ⟨0, 0, 0, 1⟩, ⟨-4, -12, 8, 1285⟩⟩,
    ⟨⟨-8, -1, 3, 391⟩, ⟨-10, 13, 2, -486⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-1, 2, 0, -100⟩, ⟨-13, -2, 6, 708⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-10, -1, 4, 485⟩, ⟨0, 0, 0, 1⟩, ⟨14, -14, -1, 542⟩⟩,
    ⟨⟨-7, 2, 14, 870⟩, ⟨6, -2, -3, -164⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-12, -1, 5, 579⟩, ⟨-3, 9, 2, -366⟩, ⟨15, -8, -7, -216⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-14, -2, 6, 725⟩, ⟨16, -2, -6, -525⟩⟩,
    ⟨⟨18, 1, -18, -1518⟩, ⟨0, 0, 0, 1⟩, ⟨-5, -15, 18, 2118⟩⟩,
    ⟨⟨-19, -2, 7, 890⟩, ⟨0, 0, 0, 1⟩, ⟨1, 2, 4, 124⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-18, 2, 19, 1347⟩, ⟨-4, -2, -5, -107⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-20, -1, 8, 889⟩, ⟨2, 2, 4, 95⟩⟩,
    ⟨⟨18, 1, -18, -1517⟩, ⟨0, 0, 0, 2⟩, ⟨-7, -20, 17, 2385⟩⟩,
    ⟨⟨-22, 2, 22, 1601⟩, ⟨-4, -3, -4, 13⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-14, -2, 4, 621⟩, ⟨22, -22, -1, 886⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨2, -1, -1, -9⟩, ⟨17, -21, 22, 2319⟩, ⟨0, 0, 0, 5⟩⟩,
    ⟨⟨-23, -2, 10, 1143⟩, ⟨19, -10, 5, 584⟩, ⟨4, 12, -15, -1731⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-18, -10, -21, -374⟩, ⟨15, 10, 23, 538⟩⟩,
    ⟨⟨20, 1, -22, -1806⟩, ⟨-14, 17, -1, -826⟩, ⟨-6, -18, 23, 2631⟩⟩,
    ⟨⟨-24, -1, 8, 945⟩, ⟨0, 0, 0, 1⟩, ⟨1, 1, 6, 312⟩⟩,
    ⟨⟨-20, 26, -3, -1414⟩, ⟨21, -23, -1, 963⟩, ⟨-1, -3, 4, 450⟩⟩,
    ⟨⟨0, 0, 0, 2⟩, ⟨-22, 2, 22, 1598⟩, ⟨26, 1, -18, -1615⟩⟩,
    ⟨⟨27, 1, -18, -1631⟩, ⟨-26, -2, 19, 1722⟩, ⟨-1, 1, -1, -94⟩⟩,
    ⟨⟨28, 2, -13, -1409⟩, ⟨-12, 0, -6, -161⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨28, 9, -15, -1930⟩, ⟨-1, 0, 1, 141⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨28, 1, -19, -1722⟩, ⟨-29, -3, 13, 1467⟩, ⟨1, 2, 6, 252⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-30, -3, 13, 1494⟩, ⟨1, 2, 7, 316⟩⟩,
    ⟨⟨-31, 0, 21, 2120⟩, ⟨0, 0, 0, 1⟩, ⟨-1, 1, 0, -30⟩⟩,
    ⟨⟨-3, -1, 2, 256⟩, ⟨-27, 31, -1, -1460⟩, ⟨0, 0, 0, 2⟩⟩,
    ⟨⟨0, 0, 0, 2⟩, ⟨28, -23, -10, 296⟩, ⟨-8, -24, 31, 3530⟩⟩,
    ⟨⟨3, 0, -2, -162⟩, ⟨-9, 32, -4, -2006⟩, ⟨6, -32, 6, 2163⟩⟩,
    ⟨⟨-4, -1, 1, 203⟩, ⟨0, 0, 0, 1⟩, ⟨35, -17, -17, -663⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨2, -1, -1, -24⟩, ⟨27, -3, 38, 2075⟩⟩,
    ⟨⟨38, 1, -23, -2128⟩, ⟨-35, -6, 16, 1933⟩, ⟨0, 0, 0, 2⟩⟩,
    ⟨⟨-27, -1, 19, 1713⟩, ⟨-35, 40, -1, -1865⟩, ⟨0, 0, 8, 513⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-16, 42, -14, -3101⟩, ⟨14, -41, 15, 3112⟩⟩,
    ⟨⟨5, 0, -3, -267⟩, ⟨-19, -42, 23, 4247⟩, ⟨14, 42, -20, -3981⟩⟩,
    ⟨⟨42, 1, -26, -2382⟩, ⟨-19, 18, 6, -389⟩, ⟨-6, -7, -9, -30⟩⟩,
    ⟨⟨0, 0, 0, 3⟩, ⟨44, 1, -24, -2269⟩, ⟨-1, 2, 0, -12⟩⟩,
    ⟨⟨39, 0, -23, -2061⟩, ⟨-15, 45, -4, -2686⟩, ⟨0, 0, 0, 3⟩⟩,
    ⟨⟨41, 1, -25, -2302⟩, ⟨-48, -9, 14, 2217⟩, ⟨7, 8, 11, 83⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨27, 49, -30, -5228⟩, ⟨-1, 0, 1, 92⟩⟩,
    ⟨⟨53, 2, -37, -3330⟩, ⟨-52, -3, 37, 3356⟩, ⟨-1, 1, 0, -30⟩⟩,
    ⟨⟨53, 4, -24, -2645⟩, ⟨0, 0, 0, 1⟩, ⟨-10, -11, -15, -93⟩⟩,
    ⟨⟨-1, -1, -1, 29⟩, ⟨-56, 33, 27, 680⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨56, 2, -39, -3517⟩, ⟨0, 0, 0, 1⟩, ⟨5, 14, 9, -328⟩⟩,
    ⟨⟨57, 2, -40, -3585⟩, ⟨0, 0, 0, 2⟩, ⟨-1, 1, 0, -29⟩⟩,
    ⟨⟨0, 0, 0, 4⟩, ⟨1, -1, 0, 93⟩, ⟨43, 43, 66, 765⟩⟩,
    ⟨⟨2, 0, -1, -67⟩, ⟨0, 0, 0, 1⟩, ⟨53, -8, 74, 4160⟩⟩,
    ⟨⟨112, 3, -68, -6295⟩, ⟨-54, 22, -16, -1377⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨-1, -1, 0, 95⟩, ⟨-125, 100, 47, -888⟩, ⟨0, 0, 0, 1⟩⟩,
    ⟨⟨0, 0, 0, 1⟩, ⟨-176, -6, 106, 9819⟩, ⟨0, 1, 0, 36⟩⟩,
    ⟨⟨-197, -6, 118, 11027⟩, ⟨143, -156, 1, 7006⟩, ⟨54, 162, -119, -18037⟩⟩,
    ⟨⟨3602, 107, -2165, -201875⟩, ⟨0, 0, 0, 3⟩, ⟨-1, 2, 0, -12⟩⟩]

/-! ### The check -/

/-- The number whose `n`-th binary digit says whether the `n`-th element of the list has the
property `p`. -/
def mask {α : Type} (p : α → Bool) : List α → ℕ
  | [] => 0
  | a :: L => Nat.bit (p a) (mask p L)

theorem exists_of_testBit_mask {α : Type} (p : α → Bool) (L : List α) (n : ℕ)
    (h : (mask p L).testBit n = true) : ∃ a, L[n]? = some a ∧ p a = true := by
  induction L generalizing n with
  | nil => simp [mask] at h
  | cons a L ih =>
    cases n with
    | zero => exact ⟨a, rfl, by simpa [mask, Nat.testBit_bit_zero] using h⟩
    | succ n => exact ih n (by simpa [mask, Nat.testBit_bit_succ] using h)

/-- The number whose binary digits say which of the quadruples have a positive `j`-th function at
the point `v`. -/
def posMask (v : Fin 13) (j : Fin 4) : ℕ :=
  mask (fun q => decide (0 < q.eval j (point v))) quadruples

/-- The triples of three different parts. -/
def triples : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 3), (0, 3, 1), (0, 3, 2),
   (1, 0, 2), (1, 0, 3), (1, 2, 0), (1, 2, 3), (1, 3, 0), (1, 3, 2),
   (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 3), (2, 3, 0), (2, 3, 1),
   (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1)]

theorem mem_triples : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → (a, b, c) ∈ triples := by
  decide +kernel

/-- The conjunction of the numbers `posMask` of three points with labels `t`. -/
def tripleMask (u v w : Fin 13) (t : Fin 4 × Fin 4 × Fin 4) : ℕ :=
  posMask u t.1 &&& posMask v t.2.1 &&& posMask w t.2.2

/-- Every labeling of the points for which the points `9`, `10`, `11` have the labels `0`, `1`, `2`
and different points of a color have different labels is settled by one of the quadruples. -/
def check : Bool :=
  triples.all fun s => triples.all fun t => triples.all fun u => [0, 1, 2, 3].all fun j =>
    (tripleMask 9 10 11 (0, 1, 2) &&& tripleMask 0 1 2 s &&& tripleMask 3 4 5 t &&&
      tripleMask 6 7 8 u &&& posMask 12 j) != 0

/-- The kernel evaluates `check` for the list `quadruples`. -/
theorem check_eq_true : check = true := by decide +kernel

/-- **The certificate.** For every labeling `c` of the thirteen points by four parts such that the
points `9`, `10`, `11` have the labels `0`, `1`, `2` and different points of the same color have
different labels, there are four affine functions with sum zero such that the function with the
label of a point is positive at this point. -/
theorem exists_quadruple (c : Fin 13 → Fin 4)
    (hc : ∀ v w : Fin 13, v ≠ w → v.val / 3 = w.val / 3 → c v ≠ c w)
    (h9 : c 9 = 0) (h10 : c 10 = 1) (h11 : c 11 = 2) :
    ∃ q : Quadruple, ∀ v, 0 < q.eval (c v) (point v) := by
  have hmem (u v w : Fin 13) (h₁ : u ≠ v ∧ u.val / 3 = v.val / 3)
      (h₂ : u ≠ w ∧ u.val / 3 = w.val / 3) (h₃ : v ≠ w ∧ v.val / 3 = w.val / 3) :
      (c u, c v, c w) ∈ triples :=
    mem_triples _ _ _ (hc _ _ h₁.1 h₁.2) (hc _ _ h₂.1 h₂.2) (hc _ _ h₃.1 h₃.2)
  have h := check_eq_true
  simp only [check, List.all_eq_true] at h
  have h := h _ (hmem 0 1 2 (by decide) (by decide) (by decide))
    _ (hmem 3 4 5 (by decide) (by decide) (by decide))
    _ (hmem 6 7 8 (by decide) (by decide) (by decide)) (c 12)
    (by generalize c 12 = j; decide +revert)
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
  rw [← h9, ← h10, ← h11] at hn
  simp only [tripleMask, Nat.testBit_and, Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨k9, k10⟩, k11⟩, ⟨k0, k1⟩, k2⟩, ⟨k3, k4⟩, k5⟩, ⟨k6, k7⟩, k8⟩, k12⟩ := hn
  have key : ∀ v, (posMask v (c v)).testBit n = true := by
    intro v
    fin_cases v
    exacts [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12]
  obtain ⟨q, hq, -⟩ := exists_of_testBit_mask _ _ _ (key 0)
  refine ⟨q, fun v => ?_⟩
  obtain ⟨q', hq', hpos⟩ := exists_of_testBit_mask _ _ _ (key v)
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  exact of_decide_eq_true hpos

end TopComb.FourParts
