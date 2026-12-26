module

public import TopComb.CechBorel.TupleCup

@[expose] public section

/-!
# The Leibniz rule for functions of pairs of tuples

Let `F` be a family of functions `F_{p,q}(a; b)` of a tuple `a` of `p + 1` elements of `A` and a
tuple `b` of `q + 1` elements of `B` with values in a commutative ring. The horizontal coboundary
`DoubleLeibniz.hcob F` deletes the entries of `a`, the vertical coboundary `DoubleLeibniz.vcob F`
those of `b`, and the total coboundary is `d_A F + (-1)ᵖ d_B F`.

Functions `c` of tuples in `A` and `s` of tuples in `B` of the same degree `k` are compared by `F`
if the total coboundary of `F` is `c` in the bidegree `(k, 0)`, `-s` in the bidegree `(0, k)` and
zero in the other bidegrees. If `F` compares the cocycles `c` and `s`, of degree `k`, and `F'`
compares the cocycles `d` and `t`, of degree `l`, then

`G_{p,q} = (-1)^{ql} F_{p-l,q} ∪ d + (-1)^{kp+k} s ∪ F'_{p,q-k}`

compares the products `c ∪ d` and `s ∪ t` (`DoubleLeibniz.product_spec`).
-/

noncomputable section

open Finset TopComb.Smith TopComb.CechBorel

namespace TopComb.DoubleLeibniz

variable {A B R : Type} [CommRing R]

/-- Families of functions of pairs of tuples. -/
abbrev Family (A B R : Type) : Type := ∀ p q : ℕ, (Fin (p + 1) → A) → (Fin (q + 1) → B) → R

/-- The horizontal coboundary, on sequences. -/
def hcob (F : Family A B R) : ℕ → ℕ → (ℕ → A) → (ℕ → B) → R
  | 0, _, _, _ => 0
  | p + 1, q, α, β => seqCob R (fun a => F p q a (seqSeg q β)) α

/-- The vertical coboundary, on sequences. -/
def vcob (F : Family A B R) : ℕ → ℕ → (ℕ → A) → (ℕ → B) → R
  | _, 0, _, _ => 0
  | p, q + 1, α, β => seqCob R (fun b => F p q (seqSeg p α) b) β

/-- The sequence `w` from the position `i` on. -/
abbrev shift {W : Type} (i : ℕ) (w : ℕ → W) : ℕ → W := fun j => w (i + j)

/-- The product of `F` with a function of tuples in `A` on the right. -/
def mulRight (F : Family A B R) {l : ℕ} (d : (Fin (l + 1) → A) → R) : Family A B R :=
  fun p q a b => if l ≤ p then
    F (p - l) q (seqSeg (p - l) (seqExt a)) b * d (seqSeg l (shift (p - l) (seqExt a))) else 0

/-- The product of `F` with a function of tuples in `B` on the left. -/
def mulLeft {k : ℕ} (s : (Fin (k + 1) → B) → R) (F : Family A B R) : Family A B R :=
  fun p q a b => if k ≤ q then
    s (seqSeg k (seqExt b)) * F p (q - k) a (seqSeg (q - k) (shift k (seqExt b))) else 0

theorem seqExt_seqSeg {W : Type} (p : ℕ) (w : ℕ → W) {i : ℕ} (hi : i ≤ p) :
    seqExt (seqSeg p w) i = w i := by
  rw [seqExt_apply_of_le _ hi]
  rfl

theorem seqSeg_seqExt_seqSeg {W : Type} {i p : ℕ} (w : ℕ → W) (hi : i ≤ p) :
    seqSeg i (seqExt (seqSeg p w)) = seqSeg i w :=
  seqSeg_congr fun _ hj => seqExt_seqSeg p w (hj.trans hi)

theorem seqSeg_shift_seqExt_seqSeg {W : Type} {i j p : ℕ} (w : ℕ → W) (h : i + j ≤ p) :
    seqSeg j (shift i (seqExt (seqSeg p w))) = seqSeg j (shift i w) :=
  seqSeg_congr fun _ hj => seqExt_seqSeg p w (by omega)

theorem mulRight_seqSeg (F : Family A B R) {l : ℕ} (d : (Fin (l + 1) → A) → R) (r q : ℕ)
    (α : ℕ → A) (b : Fin (q + 1) → B) : mulRight F d (r + l) q (seqSeg (r + l) α) b =
      F r q (seqSeg r α) b * d (seqSeg l (shift r α)) := by
  rw [mulRight, ite_eq_left (Nat.le_add_left l r), Nat.add_sub_cancel,
    seqSeg_seqExt_seqSeg _ (by omega),
    seqSeg_shift_seqExt_seqSeg _ le_rfl]

theorem mulLeft_seqSeg {k : ℕ} (s : (Fin (k + 1) → B) → R) (F : Family A B R) (p r : ℕ)
    (a : Fin (p + 1) → A) (β : ℕ → B) : mulLeft s F p (r + k) a (seqSeg (r + k) β) =
      s (seqSeg k β) * F p r a (seqSeg r (shift k β)) := by
  rw [mulLeft, ite_eq_left (Nat.le_add_left k r), Nat.add_sub_cancel,
    seqSeg_seqExt_seqSeg _ (by omega),
    seqSeg_shift_seqExt_seqSeg _ (by omega)]

/-- The horizontal coboundary of `F ∪ d` for a cocycle `d`. -/
theorem hcob_mulRight (F : Family A B R) {l : ℕ} (d : (Fin (l + 1) → A) → R) (r q : ℕ)
    (α : ℕ → A) (β : ℕ → B) (hd : ∀ i, i + 1 = r → seqCob R d (shift i α) = 0) :
    hcob (mulRight F d) (r + l) q α β = hcob F r q α β * d (seqSeg l (shift r α)) := by
  rcases r with _ | r
  · rw [Nat.zero_add]
    rcases l with _ | l
    · exact (zero_mul _).symm
    · rw [hcob, hcob, zero_mul, seqCob]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mulRight, ite_eq_right (by omega), smul_zero]
  · have e : r + 1 + l = (r + l) + 1 := by omega
    rw [e, hcob, hcob, seqCob]
    have key := seqProd_leibniz (LinearMap.mul R R) (fun a => F r q a (seqSeg q β)) d α
    rw [hd r rfl, map_zero, smul_zero, add_zero] at key
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key
    rw [mulRight_seqSeg]
    rfl

/-- The vertical coboundary of `F ∪ d`. -/
theorem vcob_mulRight (F : Family A B R) {l : ℕ} (d : (Fin (l + 1) → A) → R) (r q : ℕ)
    (α : ℕ → A) (β : ℕ → B) :
    vcob (mulRight F d) (r + l) q α β = vcob F r q α β * d (seqSeg l (shift r α)) := by
  rcases q with _ | q
  · exact (zero_mul _).symm
  · rw [vcob, vcob, seqCob, seqCob, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulRight_seqSeg, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The horizontal coboundary of `s ∪ F`. -/
theorem hcob_mulLeft {k : ℕ} (s : (Fin (k + 1) → B) → R) (F : Family A B R) (p r : ℕ)
    (α : ℕ → A) (β : ℕ → B) :
    hcob (mulLeft s F) p (r + k) α β = s (seqSeg k β) * hcob F p r α (shift k β) := by
  rcases p with _ | p
  · exact (mul_zero _).symm
  · rw [hcob, hcob, seqCob, seqCob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulLeft_seqSeg, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The vertical coboundary of `s ∪ F` for a cocycle `s`. -/
theorem vcob_mulLeft {k : ℕ} (s : (Fin (k + 1) → B) → R) (F : Family A B R) (p r : ℕ)
    (α : ℕ → A) (β : ℕ → B) (hs : r ≠ 0 → seqCob R s β = 0) :
    vcob (mulLeft s F) p (r + k) α β =
      (-1) ^ k * (s (seqSeg k β) * vcob F p r α (shift k β)) := by
  rcases r with _ | r
  · rw [Nat.zero_add, vcob, mul_zero, mul_zero]
    rcases k with _ | k
    · rfl
    · rw [vcob, seqCob]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mulLeft, ite_eq_right (by omega), smul_zero]
  · have e : r + 1 + k = (r + k) + 1 := by omega
    rw [e, vcob, vcob, seqCob]
    have key := seqProd_leibniz (LinearMap.mul R R) s (fun b => F p r (seqSeg p α) b) β
    rw [hs (by omega), map_zero, LinearMap.zero_apply, zero_add, Nat.add_comm k r] at key
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) key
    rw [mulLeft_seqSeg]
    rfl

/-- The family that compares the products. -/
def product {k l : ℕ} (F F' : Family A B R) (d : (Fin (l + 1) → A) → R)
    (s : (Fin (k + 1) → B) → R) : Family A B R :=
  fun p q a b => (-1) ^ (q * l) * mulRight F d p q a b +
    (-1) ^ (k * p + k) * mulLeft s F' p q a b

theorem hcob_product {k l : ℕ} (F F' : Family A B R) (d : (Fin (l + 1) → A) → R)
    (s : (Fin (k + 1) → B) → R) (p q : ℕ) (α : ℕ → A) (β : ℕ → B) :
    hcob (product F F' d s) p q α β = (-1) ^ (q * l) * hcob (mulRight F d) p q α β +
      (-1) ^ (k * p) * hcob (mulLeft s F') p q α β := by
  rcases p with _ | p
  · simp only [hcob, mul_zero, add_zero]
  · simp only [hcob, seqCob, product, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_succ]
    ring

theorem vcob_product {k l : ℕ} (F F' : Family A B R) (d : (Fin (l + 1) → A) → R)
    (s : (Fin (k + 1) → B) → R) (p q : ℕ) (α : ℕ → A) (β : ℕ → B) :
    vcob (product F F' d s) p q α β = (-1) ^ (q * l + l) * vcob (mulRight F d) p q α β +
      (-1) ^ (k * p + k) * vcob (mulLeft s F') p q α β := by
  rcases q with _ | q
  · simp only [vcob, mul_zero, add_zero]
  · simp only [vcob, seqCob, product, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (-1 : R) ^ ((q + 1) * l + l) = (-1) ^ (q * l) := by
      rw [show (q + 1) * l + l = q * l + 2 * l by ring, pow_add, pow_mul (-1 : R) 2 l,
        neg_one_sq, one_pow, mul_one]
    rw [h]
    ring

/-- The families `mulRight` and `mulLeft` vanish in low degrees, with their coboundaries. -/
theorem cob_mulRight_eq_zero (F : Family A B R) {l : ℕ} (d : (Fin (l + 1) → A) → R) {p q : ℕ}
    (h : p < l) (α : ℕ → A) (β : ℕ → B) :
    hcob (mulRight F d) p q α β = 0 ∧ vcob (mulRight F d) p q α β = 0 := by
  constructor
  · rcases p with _ | p
    · rfl
    · rw [hcob, seqCob]
      exact Finset.sum_eq_zero fun j _ => by rw [mulRight, ite_eq_right (by omega), smul_zero]
  · rcases q with _ | q
    · rfl
    · rw [vcob, seqCob]
      exact Finset.sum_eq_zero fun j _ => by rw [mulRight, ite_eq_right (by omega), smul_zero]

theorem cob_mulLeft_eq_zero {k : ℕ} (s : (Fin (k + 1) → B) → R) (F : Family A B R) {p q : ℕ}
    (h : q < k) (α : ℕ → A) (β : ℕ → B) :
    hcob (mulLeft s F) p q α β = 0 ∧ vcob (mulLeft s F) p q α β = 0 := by
  constructor
  · rcases p with _ | p
    · rfl
    · rw [hcob, seqCob]
      exact Finset.sum_eq_zero fun j _ => by rw [mulLeft, ite_eq_right (by omega), smul_zero]
  · rcases q with _ | q
    · rfl
    · rw [vcob, seqCob]
      exact Finset.sum_eq_zero fun j _ => by rw [mulLeft, ite_eq_right (by omega), smul_zero]

/-- The total coboundary of `F` in the bidegree `(p, q)`, on sequences. -/
def tcob (F : Family A B R) (p q : ℕ) (α : ℕ → A) (β : ℕ → B) : R :=
  hcob F p q α β + (-1) ^ p * vcob F p q α β

/-- The difference of a function `c` of tuples in `A` and a function `s` of tuples in `B`, of the
degree `k`, in the bidegree `(p, q)`. -/
def diff {k : ℕ} (c : (Fin (k + 1) → A) → R) (s : (Fin (k + 1) → B) → R) (p q : ℕ) (α : ℕ → A)
    (β : ℕ → B) : R :=
  (if q = 0 ∧ p = k then c (seqSeg k α) else 0) - (if p = 0 ∧ q = k then s (seqSeg k β) else 0)

/-- **Comparison of products.** Suppose that `F` compares `c` and `s` in the bidegree `(p - l, q)`
and `F'` compares `d` and `t` in the bidegree `(p, q - k)`, on the segments of the sequences `α`,
`β`, and that `d` and `s` are cocycles on `α` and `β`. Then the family
`(-1)^{ql} F ∪ d + (-1)^{kp+k} s ∪ F'` compares `c ∪ d` and `s ∪ t` in the bidegree `(p, q)`. -/
theorem product_spec {k l : ℕ} {c : (Fin (k + 1) → A) → R} {d : (Fin (l + 1) → A) → R}
    {s : (Fin (k + 1) → B) → R} {t : (Fin (l + 1) → B) → R} {F F' : Family A B R} {p q : ℕ}
    (h : p + q = k + l) (α : ℕ → A) (β : ℕ → B)
    (hd : ∀ i, i + 1 + l = p → seqCob R d (shift i α) = 0)
    (hs : k < q → seqCob R s β = 0)
    (hF : ∀ r, r + l = p → tcob F r q α β = diff c s r q α β)
    (hF' : ∀ r, r + k = q → tcob F' p r α (shift k β) = diff d t p r α (shift k β)) :
    tcob (product F F' d s) p q α β =
      (if q = 0 then c (seqSeg k α) * d (seqSeg l (shift k α)) else 0) -
        (if p = 0 then s (seqSeg k β) * t (seqSeg l (shift k β)) else 0) := by
  -- the two parts
  have h1 : (-1) ^ (q * l) * hcob (mulRight F d) p q α β +
      (-1) ^ p * ((-1) ^ (q * l + l) * vcob (mulRight F d) p q α β) =
        if l ≤ p then (-1) ^ (q * l) * (diff c s (p - l) q α β * d (seqSeg l (shift (p - l) α)))
          else 0 := by
    split_ifs with hl
    · obtain ⟨r, rfl⟩ : ∃ r, r + l = p := ⟨p - l, by omega⟩
      rw [Nat.add_sub_cancel, ← hF r rfl, tcob,
        hcob_mulRight F d r q α β fun i hi => hd i (by omega), vcob_mulRight]
      have e : (-1 : R) ^ (r + l) * (-1) ^ (q * l + l) = (-1) ^ (q * l) * (-1) ^ r := by
        rw [← pow_add, ← pow_add, show r + l + (q * l + l) = (q * l + r) + 2 * l by ring, pow_add,
          pow_mul (-1 : R) 2 l, neg_one_sq, one_pow, mul_one]
      rw [← mul_assoc ((-1 : R) ^ (r + l)), e]
      ring
    · obtain ⟨h1, h2⟩ := cob_mulRight_eq_zero F d (q := q) (not_le.1 hl) α β
      rw [h1, h2]
      ring
  have h2 : (-1) ^ (k * p) * hcob (mulLeft s F') p q α β +
      (-1) ^ p * ((-1) ^ (k * p + k) * vcob (mulLeft s F') p q α β) =
        if k ≤ q then (-1) ^ (k * p) * (s (seqSeg k β) * diff d t p (q - k) α (shift k β))
          else 0 := by
    split_ifs with hk
    · obtain ⟨r, rfl⟩ : ∃ r, r + k = q := ⟨q - k, by omega⟩
      rw [Nat.add_sub_cancel, ← hF' r rfl, tcob, hcob_mulLeft,
        vcob_mulLeft s F' p r α β fun hr => hs (by omega)]
      have e : (-1 : R) ^ (k * p + k) * (-1) ^ k = (-1) ^ (k * p) := by
        rw [← pow_add, show k * p + k + k = k * p + 2 * k by ring, pow_add,
          pow_mul (-1 : R) 2 k, neg_one_sq, one_pow, mul_one]
      rw [← mul_assoc ((-1 : R) ^ (k * p + k)), e]
      ring
    · obtain ⟨h1, h2⟩ := cob_mulLeft_eq_zero s F' (p := p) (not_le.1 hk) α β
      rw [h1, h2]
      ring
  have h3 : tcob (product F F' d s) p q α β =
      ((-1) ^ (q * l) * hcob (mulRight F d) p q α β +
        (-1) ^ p * ((-1) ^ (q * l + l) * vcob (mulRight F d) p q α β)) +
      ((-1) ^ (k * p) * hcob (mulLeft s F') p q α β +
        (-1) ^ p * ((-1) ^ (k * p + k) * vcob (mulLeft s F') p q α β)) := by
    rw [tcob, hcob_product, vcob_product]
    ring
  rw [h3, h1, h2]
  rcases lt_trichotomy q k with hq | rfl | hq
  · rw [ite_eq_left (show l ≤ p by omega), ite_eq_right (show ¬ k ≤ q by omega), diff,
      ite_eq_right (show ¬ (p - l = 0 ∧ q = k) by omega), ite_eq_right (show p ≠ 0 by omega)]
    rcases eq_or_ne q 0 with rfl | hq0
    · have e : p - l = k := by omega
      rw [e, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Nat.zero_mul, pow_zero]
      ring
    · rw [ite_eq_right fun h => hq0 h.1, ite_eq_right hq0]
      ring
  · obtain rfl : p = l := by omega
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.sub_self, Nat.sub_self, diff, diff]
    have e : shift 0 α = α := funext fun j => congrArg α (Nat.zero_add j)
    rw [e, ite_eq_left (show 0 = 0 ∧ q = q from ⟨rfl, rfl⟩),
      ite_eq_left (show 0 = 0 ∧ p = p from ⟨rfl, rfl⟩)]
    rcases eq_or_ne q 0 with rfl | hq0 <;> rcases eq_or_ne p 0 with rfl | hp0
    · simp only [and_self, ↓reduceIte, Nat.mul_zero, pow_zero, e]
      ring
    · simp only [and_self, ↓reduceIte, Nat.zero_mul, pow_zero, e, hp0, false_and]
      ring
    · simp only [and_self, ↓reduceIte, Nat.mul_zero, pow_zero, hq0, false_and]
      ring
    · simp only [↓reduceIte, hp0, hq0, false_and]
      ring
  · rw [ite_eq_right (show ¬ l ≤ p by omega), ite_eq_left (show k ≤ q by omega), diff,
      ite_eq_right (show ¬ (q - k = 0 ∧ p = l) by omega), ite_eq_right (show q ≠ 0 by omega)]
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [ite_eq_left (show 0 = 0 ∧ q - k = l from ⟨rfl, by omega⟩), ite_eq_left rfl, Nat.mul_zero,
        pow_zero]
      ring
    · rw [ite_eq_right fun h => hp0 h.1, ite_eq_right hp0]
      ring

end TopComb.DoubleLeibniz
