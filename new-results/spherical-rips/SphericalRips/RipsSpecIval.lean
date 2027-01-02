import SphericalRips.RipsScales

/-!
# Verified interval arithmetic with dyadic endpoints (Appendix A, §`subsec:interval`)

Intervals `[lo, hi] / 2^45` with integer endpoints, as in the program `cert_gap_7_9.py` of the
manuscript: sums and negations are exact, products use the extreme endpoint products with
outward rounding, squares have lower endpoint `0` when the interval contains `0`, square roots use
integer square roots of the scaled endpoints (checked at run time, with a trivially sound
fallback), and reciprocals of positive intervals use integer division of `2^90`.

All operations are computable and reduce in the kernel (structural recursion only), so that
certificates can be checked by `decide +kernel`. `Iv.mem x I` says that the real `x` lies in
`I`; every operation has a soundness lemma (`mem_add`, `mem_mul`, `mem_sqrt`, ...).
-/

namespace SphericalRips.Ival

/-- The scale `2^45`. -/
@[irreducible] def SC : ℤ := 35184372088832

theorem SC_eq : SC = 2 ^ 45 := by unfold SC; norm_num

theorem SC_pos : (0 : ℤ) < SC := by unfold SC; norm_num

theorem SC_posR : (0 : ℝ) < SC := by exact_mod_cast SC_pos

/-- Ceiling division by a positive integer. -/
def cdiv (x y : ℤ) : ℤ := -((-x) / y)

/-- An interval `[lo / 2^45, hi / 2^45]`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
deriving Inhabited, Repr, DecidableEq

namespace Iv

def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
def sub (a b : Iv) : Iv := a.add b.neg
def mul (a b : Iv) : Iv :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) / SC,
    cdiv (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) SC⟩
def sq (a : Iv) : Iv :=
  if a.lo ≤ 0 ∧ 0 ≤ a.hi then ⟨0, cdiv (max (a.lo * a.lo) (a.hi * a.hi)) SC⟩
  else ⟨min (a.lo * a.lo) (a.hi * a.hi) / SC, cdiv (max (a.lo * a.lo) (a.hi * a.hi)) SC⟩

/-- Newton iteration for the integer square root, with fuel (correctness is not needed: the
results are checked at run time). -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => if (x + n / x) / 2 < x then isqrtAux k n ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := if n = 0 then 0 else isqrtAux 200 n (2 ^ (Nat.log2 n / 2 + 1))

/-- A lower bound for `√(n)` (checked). -/
def sqrtLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0

/-- A checked candidate `u` for an upper bound of `√n`, with the fallback `n + 1`. -/
def sqrtHiAux (u n : ℕ) : ℕ := if n ≤ u * u then u else n + 1

/-- An upper bound for `√(n)`. -/
def sqrtHi (n : ℕ) : ℕ :=
  sqrtHiAux (if isqrt n * isqrt n < n then isqrt n + 1 else isqrt n) n

def sqrt (a : Iv) : Option Iv :=
  if a.hi < 0 then none else
    some ⟨sqrtLo (max a.lo 0 * SC).toNat, sqrtHi (a.hi * SC).toNat⟩

def inter (a b : Iv) : Option Iv :=
  if max a.lo b.lo ≤ min a.hi b.hi then some ⟨max a.lo b.lo, min a.hi b.hi⟩ else none

def inv (a : Iv) : Option Iv :=
  if 0 < a.lo then some ⟨SC * SC / a.hi, cdiv (SC * SC) a.lo⟩ else none

def div (a b : Iv) : Option Iv := (inv b).map (mul a)

/-- The exact integer `n`. -/
def cst (n : ℤ) : Iv := ⟨n * SC, n * SC⟩

/-- Membership of a real number. -/
def mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x * SC ∧ x * SC ≤ I.hi

end Iv

open Iv

/-! ## Soundness -/

theorem le_of_mem {x : ℝ} {I : Iv} (h : mem x I) : (I.lo : ℝ) ≤ I.hi := h.1.trans h.2

theorem mem_add {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x + y) (I.add J) := by
  unfold mem add at *; push_cast; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_neg {x : ℝ} {I : Iv} (hx : mem x I) : mem (-x) I.neg := by
  unfold mem neg at *; push_cast; constructor <;> linarith [hx.1, hx.2]

theorem mem_sub {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x - y) (I.sub J) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

theorem mem_cst (n : ℤ) : mem (n : ℝ) (cst n) := by
  unfold mem cst; push_cast; constructor <;> rfl

theorem floor_div_le' {m d : ℤ} (hd : 0 < d) {z : ℝ} (h : (m : ℝ) ≤ z * d) :
    ((m / d : ℤ) : ℝ) ≤ z := by
  have h1 : (m / d) * d ≤ m := Int.ediv_mul_le m hd.ne'
  have h2 : ((m / d : ℤ) : ℝ) * d ≤ m := by exact_mod_cast h1
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

theorem le_cdiv' {M d : ℤ} (hd : 0 < d) {z : ℝ} (h : z * d ≤ M) : z ≤ (cdiv M d : ℝ) := by
  unfold cdiv
  have h1 : ((-M) / d) * d ≤ -M := Int.ediv_mul_le (-M) hd.ne'
  have h2 : (((-M) / d : ℤ) : ℝ) * d ≤ -M := by exact_mod_cast h1
  have : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  nlinarith

theorem floor_div_le {m : ℤ} {z : ℝ} (h : (m : ℝ) ≤ z * SC) : ((m / SC : ℤ) : ℝ) ≤ z :=
  floor_div_le' SC_pos h

theorem le_cdiv {M : ℤ} {z : ℝ} (h : z * SC ≤ M) : z ≤ (cdiv M SC : ℝ) := le_cdiv' SC_pos h

theorem prod_bounds {X Y l1 h1 l2 h2 : ℝ} (hX1 : l1 ≤ X) (hX2 : X ≤ h1) (hY1 : l2 ≤ Y)
    (hY2 : Y ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ X * Y ∧
      X * Y ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have a1 : min (l1 * Y) (h1 * Y) ≤ X * Y ∧ X * Y ≤ max (l1 * Y) (h1 * Y) := by
    rcases le_total 0 Y with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by nlinarith)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), le_max_of_le_left (by nlinarith)⟩
  have b : ∀ z : ℝ, min (z * l2) (z * h2) ≤ z * Y ∧ z * Y ≤ max (z * l2) (z * h2) := by
    intro z
    rcases le_total 0 z with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by nlinarith)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), le_max_of_le_left (by nlinarith)⟩
  obtain ⟨b1, b2⟩ := b l1
  obtain ⟨c1, c2⟩ := b h1
  constructor
  · refine le_trans ?_ a1.1
    exact le_min ((min_le_left _ _).trans b1) ((min_le_right _ _).trans c1)
  · refine a1.2.trans ?_
    exact max_le (b2.trans (le_max_left _ _)) (c2.trans (le_max_right _ _))

theorem mem_mul {x y : ℝ} {I J : Iv} (hx : mem x I) (hy : mem y J) : mem (x * y) (I.mul J) := by
  unfold mem mul at *
  have hS := SC_posR
  obtain ⟨p1, p2⟩ := prod_bounds hx.1 hx.2 hy.1 hy.2
  have e : x * SC * (y * SC) = x * y * SC * SC := by ring
  rw [e] at p1 p2
  constructor
  · apply floor_div_le; push_cast; exact p1
  · apply le_cdiv; push_cast; exact p2

theorem mem_sq {x : ℝ} {I : Iv} (hx : mem x I) : mem (x ^ 2) I.sq := by
  unfold mem Iv.sq at *
  have hS := SC_posR
  obtain ⟨p1, p2⟩ := prod_bounds hx.1 hx.2 hx.1 hx.2
  have e : x * SC * (x * SC) = x ^ 2 * SC * SC := by ring
  rw [e] at p1 p2
  have hmax : (max (max ((I.lo : ℝ) * I.lo) (I.lo * I.hi)) (max ((I.hi : ℝ) * I.lo) (I.hi * I.hi)))
      = max ((I.lo : ℝ) * I.lo) (I.hi * I.hi) := by
    apply le_antisymm
    · apply max_le (max_le (le_max_left _ _) ?_) (max_le ?_ (le_max_right _ _))
      · rcases le_total (I.lo : ℝ) I.hi with h | h
        · nlinarith [le_max_left ((I.lo : ℝ) * I.lo) (I.hi * I.hi),
            le_max_right ((I.lo : ℝ) * I.lo) (I.hi * I.hi), sq_nonneg ((I.lo : ℝ) - I.hi)]
        · nlinarith [le_max_left ((I.lo : ℝ) * I.lo) (I.hi * I.hi),
            le_max_right ((I.lo : ℝ) * I.lo) (I.hi * I.hi), sq_nonneg ((I.lo : ℝ) - I.hi)]
      · nlinarith [le_max_left ((I.lo : ℝ) * I.lo) (I.hi * I.hi),
          le_max_right ((I.lo : ℝ) * I.lo) (I.hi * I.hi), sq_nonneg ((I.lo : ℝ) - I.hi)]
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
  rw [hmax] at p2
  have hup : x ^ 2 * SC ≤ (cdiv (max (I.lo * I.lo) (I.hi * I.hi)) SC : ℝ) := by
    apply le_cdiv; push_cast; exact p2
  split_ifs with h
  · exact ⟨by push_cast; positivity, by nlinarith⟩
  · refine ⟨?_, by nlinarith⟩
    apply floor_div_le; push_cast
    -- the interval does not contain `0`: `x²` dominates the smaller endpoint square
    push Not at h
    rcases le_or_gt I.lo 0 with hl | hl
    · have hh := h hl
      have hhR : (I.hi : ℝ) < 0 := by exact_mod_cast hh
      have hxS : x * SC < 0 := lt_of_le_of_lt hx.2 hhR
      refine (min_le_right _ _).trans ?_
      nlinarith
    · have hlR : (0 : ℝ) < I.lo := by exact_mod_cast hl
      refine (min_le_left _ _).trans ?_
      nlinarith

theorem sqrtLo_le (n : ℕ) : sqrtLo n * sqrtLo n ≤ n := by
  unfold sqrtLo; split_ifs with h
  · exact h
  · simp

theorem le_sqrtHiAux (u n : ℕ) : n ≤ sqrtHiAux u n * sqrtHiAux u n := by
  unfold sqrtHiAux
  split_ifs with h
  · exact h
  · exact (Nat.le_succ n).trans (Nat.le_mul_self _)

theorem le_sqrtHi (n : ℕ) : n ≤ sqrtHi n * sqrtHi n := le_sqrtHiAux _ n

theorem mem_sqrt {x : ℝ} {I : Iv} (hx0 : 0 ≤ x) (hx : mem x I) :
    ∃ J, I.sqrt = some J ∧ mem (√x) J := by
  unfold mem at hx
  have hS := SC_posR
  have hhi : 0 ≤ I.hi := by
    have : (0 : ℝ) ≤ I.hi := le_trans (by positivity) hx.2
    exact_mod_cast this
  refine ⟨⟨sqrtLo (max I.lo 0 * SC).toNat, sqrtHi (I.hi * SC).toNat⟩,
    by simp only [sqrt, show ¬ I.hi < 0 by omega, ↓reduceIte], ?_⟩
  have hsx : √x * SC = √(x * SC * SC) := by
    rw [show x * SC * SC = (√x * SC) ^ 2 by rw [mul_pow, Real.sq_sqrt hx0]; ring,
      Real.sqrt_sq (by positivity)]
  have hnl : (((max I.lo 0 * SC).toNat : ℕ) : ℝ) ≤ x * SC * SC := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (le_max_right _ _) SC_pos.le)]
    push_cast
    have : (max (I.lo : ℝ) 0) ≤ x * SC := max_le hx.1 (by positivity)
    nlinarith
  have hnh : x * SC * SC ≤ (((I.hi * SC).toNat : ℕ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg hhi SC_pos.le)]
    push_cast; nlinarith [hx.2]
  constructor
  · simp only
    push_cast
    rw [hsx]
    apply Real.le_sqrt_of_sq_le
    have := sqrtLo_le ((max I.lo 0 * SC).toNat)
    have h' : ((sqrtLo ((max I.lo 0 * SC).toNat) : ℕ) : ℝ) ^ 2 ≤
        (((max I.lo 0 * SC).toNat : ℕ) : ℝ) := by
      rw [_root_.sq]; exact_mod_cast this
    linarith
  · simp only
    push_cast
    rw [hsx]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have := le_sqrtHi ((I.hi * SC).toNat)
    have h' : (((I.hi * SC).toNat : ℕ) : ℝ) ≤
        ((sqrtHi ((I.hi * SC).toNat) : ℕ) : ℝ) ^ 2 := by
      rw [_root_.sq]; exact_mod_cast this
    linarith

theorem mem_inter {x : ℝ} {I J : Iv} (hx : mem x I) (hy : mem x J) :
    ∃ K, I.inter J = some K ∧ mem x K := by
  unfold mem at *
  have h1 : ((max I.lo J.lo : ℤ) : ℝ) ≤ x * SC := by push_cast; exact max_le hx.1 hy.1
  have h2 : x * SC ≤ ((min I.hi J.hi : ℤ) : ℝ) := by push_cast; exact le_min hx.2 hy.2
  have h3 : max I.lo J.lo ≤ min I.hi J.hi := by exact_mod_cast h1.trans h2
  exact ⟨⟨max I.lo J.lo, min I.hi J.hi⟩, by simp only [inter, h3, ↓reduceIte], h1, h2⟩

theorem mem_inv {x : ℝ} {I : Iv} (hpos : 0 < I.lo) (hx : mem x I) :
    ∃ J, I.inv = some J ∧ mem (1 / x) J := by
  unfold mem at hx
  have hS := SC_posR
  have hlo : (0 : ℝ) < I.lo := by exact_mod_cast hpos
  have hxS : 0 < x * SC := lt_of_lt_of_le hlo hx.1
  have hx0 : 0 < x := by nlinarith
  refine ⟨⟨SC * SC / I.hi, cdiv (SC * SC) I.lo⟩, by simp only [inv, hpos, ↓reduceIte], ?_, ?_⟩
  · have hhi : 0 < I.hi := by
      have : (0 : ℝ) < I.hi := hxS.trans_le hx.2
      exact_mod_cast this
    apply floor_div_le' hhi; push_cast
    have : (SC : ℝ) * SC = (1 / x * SC) * (x * SC) := by field_simp
    rw [this]
    have h0 : 0 ≤ 1 / x * SC := by positivity
    nlinarith [hx.2]
  · apply le_cdiv' hpos; push_cast
    have : (SC : ℝ) * SC = (1 / x * SC) * (x * SC) := by field_simp
    rw [this]
    have h0 : 0 ≤ 1 / x * SC := by positivity
    nlinarith [hx.1]

theorem mem_div {x y : ℝ} {I J : Iv} (hpos : 0 < J.lo) (hx : mem x I) (hy : mem y J) :
    ∃ K, I.div J = some K ∧ mem (x / y) K := by
  obtain ⟨K, hK, hmem⟩ := mem_inv hpos hy
  refine ⟨_, by unfold div; rw [hK]; rfl, ?_⟩
  rw [div_eq_mul_one_div]; exact mem_mul hx hmem

end SphericalRips.Ival
