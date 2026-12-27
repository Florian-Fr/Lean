module

public import TopComb.TverbergNumbers.RankBlockProducts
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Functions of low degree in every variable

* `lowDegree p a n`: the functions of `n` variables in `ZMod p` of degree less than `a` in every
  variable;
* `lowDegreeShift p a n`: the simultaneous translation of all variables;
* `weightedRank_lowDegreeShift`: the weight of this translation is `sineWeight p a ^ n`;
* `rank_lowDegree_ge`: for `p = 2 a + 1` and `T = lowDegreeShift p a n - 1` the number
  `dim (lowDegree p a n) - rank (T ^ a) - rank (T ^ (a + 1))` is at least `(p / π) ^ n`.

These are the spaces of rows and columns in Section 3 of A. Lopez, P. Soberón, *Asymptotically sharp
bounds for the number of Tverberg partitions*, arXiv:2612.22686.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module LinearMap

attribute [-instance] AddSubgroupClass.instZModModule

variable {p : ℕ}

/-- The functions of `n` variables in `ZMod p` that have degree less than `a` in every variable. -/
def lowDegree (p a n : ℕ) : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) where
  carrier := {P | ∀ c i, (diff ^ a) (fun x => P (Function.update c i x)) = 0}
  add_mem' {P R} hP hR c i := by
    have h := map_add (diff ^ a) (fun x => P (Function.update c i x))
      (fun x => R (Function.update c i x))
    rw [hP c i, hR c i, add_zero] at h
    exact h
  zero_mem' _ _ := map_zero _
  smul_mem' r P hP c i := by
    have h := map_smul (diff ^ a) r (fun x => P (Function.update c i x))
    rw [hP c i, smul_zero] at h
    exact h

theorem mem_lowDegree {a n : ℕ} {P : (Fin n → ZMod p) → ZMod p} : P ∈ lowDegree p a n ↔
    ∀ c i, (diff ^ a) (fun x => P (Function.update c i x)) = 0 := Iff.rfl

theorem lowDegree_translate {a n : ℕ} {P : (Fin n → ZMod p) → ZMod p} (hP : P ∈ lowDegree p a n) :
    (fun c => P fun i => c i + 1) ∈ lowDegree p a n := by
  intro c i
  have h : (fun x => P fun j => Function.update c i x j + 1) =
      translate fun x => P (Function.update (fun j => c j + 1) i x) := by
    ext x
    rw [translate_apply]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  exact (congrArg _ h).trans (by rw [diff_pow_translate, hP, map_zero])

/-- The functions in `lowDegree p a n`, as a type. -/
def LowDegree (p a n : ℕ) : Type := lowDegree p a n

instance (a n : ℕ) : AddCommGroup (LowDegree p a n) :=
  inferInstanceAs (AddCommGroup (lowDegree p a n))

instance (a n : ℕ) : Module (ZMod p) (LowDegree p a n) :=
  inferInstanceAs (Module (ZMod p) (lowDegree p a n))

@[ext] theorem LowDegree.ext {a n : ℕ} {P R : LowDegree p a n} (h : ∀ c, P.1 c = R.1 c) : P = R :=
  Subtype.ext (funext h)

/-- The simultaneous translation of all variables on `LowDegree p a n`. -/
def lowDegreeShift (p a n : ℕ) : End (ZMod p) (LowDegree p a n) where
  toFun P := ⟨fun c => P.1 fun i => c i + 1, lowDegree_translate P.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lowDegreeShift_apply {a n : ℕ} (P : LowDegree p a n) (c : Fin n → ZMod p) :
    (lowDegreeShift p a n P).1 c = P.1 fun i => c i + 1 := rfl

theorem lowDegreeShift_pow_apply {a n : ℕ} (k : ℕ) (P : LowDegree p a n) (c : Fin n → ZMod p) :
    ((lowDegreeShift p a n ^ k) P).1 c = P.1 fun i => c i + k := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lowDegreeShift_apply, ih]
    refine congrArg P.1 (funext fun i => ?_)
    push_cast; ring

theorem lowDegreeShift_pow_self (a n : ℕ) : lowDegreeShift p a n ^ p = 1 := by
  ext P c
  rw [lowDegreeShift_pow_apply]; simp

theorem cons_mem_lowDegree {a n : ℕ} {P : (Fin (n + 1) → ZMod p) → ZMod p}
    (hP : P ∈ lowDegree p a (n + 1)) (x : ZMod p) :
    (fun c => P (Fin.cons x c)) ∈ lowDegree p a n := by
  intro c i
  simp only [Fin.cons_update]
  exact hP _ _

/-- The evaluation at a point, as a linear form on `LowDegree p a n`. -/
def evalLowDegree {a n : ℕ} (c : Fin n → ZMod p) : LowDegree p a n →ₗ[ZMod p] ZMod p where
  toFun P := P.1 c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A function of `n + 1` variables as a function of the first variable with values in functions of
the other variables. -/
def lowDegreeEquiv (p a n : ℕ) :
    LowDegree p a (n + 1) ≃ₗ[ZMod p] degreeLT p (LowDegree p a n) a where
  toFun P := ⟨fun x => ⟨fun c => P.1 (Fin.cons x c), cons_mem_lowDegree P.2 x⟩, by
    refine mem_degreeLT.2 (funext fun x => LowDegree.ext fun c => ?_)
    have h := diff_pow_comp (evalLowDegree c)
      (fun x => (⟨fun c => P.1 (Fin.cons x c), cons_mem_lowDegree P.2 x⟩ : LowDegree p a n)) a x
    refine h.symm.trans ?_
    have h1 := P.2 (Fin.cons 0 c) 0
    simp only [Fin.update_cons_zero] at h1
    exact congrFun h1 x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun c => (f.1 (c 0)).1 (Fin.tail c), fun c i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.tail_update_zero, Function.update_self]
      ext x
      have h := diff_pow_comp (evalLowDegree (Fin.tail c)) f.1 a x
      rw [mem_degreeLT.1 f.2, Pi.zero_apply, map_zero] at h
      exact h
    · simp only [Fin.tail_update_succ]
      have h (x : ZMod p) : Function.update c j.succ x 0 = c 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      simp only [h]
      exact (f.1 (c 0)).2 (Fin.tail c) j⟩
  left_inv P := Subtype.ext (funext fun c => congrArg P.1 (Fin.cons_self_tail c))
  right_inv f := by
    refine Subtype.ext (funext fun x => LowDegree.ext fun c => ?_)
    simp

theorem lowDegreeEquiv_apply {a n : ℕ} (P : LowDegree p a (n + 1)) (x : ZMod p)
    (c : Fin n → ZMod p) : ((lowDegreeEquiv p a n P).1 x).1 c = P.1 (Fin.cons x c) := rfl

theorem lowDegreeEquiv_shift {a n : ℕ} (P : LowDegree p a (n + 1)) :
    lowDegreeEquiv p a n (lowDegreeShift p a (n + 1) P) =
      shiftLT (lowDegreeShift p a n) a (lowDegreeEquiv p a n P) := by
  refine Subtype.ext (funext fun x => Subtype.ext (funext fun c => ?_))
  rw [lowDegreeEquiv_apply, lowDegreeShift_apply, shiftLT_apply, lowDegreeShift_apply,
    lowDegreeEquiv_apply]
  refine congrArg P.1 (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem rankSeq_lowDegreeShift_succ (a n k : ℕ) : rankSeq (lowDegreeShift p a (n + 1)) k =
    rankSeq (shiftLT (lowDegreeShift p a n) a) k :=
  rankSeq_congr (τ := lowDegreeShift p a (n + 1)) (σ := shiftLT (lowDegreeShift p a n) a)
    (lowDegreeEquiv p a n) (fun P => lowDegreeEquiv_shift P) k

variable [Fact p.Prime]

instance (a n : ℕ) : FiniteDimensional (ZMod p) (LowDegree p a n) :=
  inferInstanceAs (FiniteDimensional (ZMod p) (lowDegree p a n))

/-- The weight of the simultaneous translation on the functions of `n` variables of degree less than
`a` in every variable. -/
theorem weightedRank_lowDegreeShift {a : ℕ} (ha : a ≤ p) (n : ℕ) :
    weightedRank p (fun k => rankSeq (lowDegreeShift p a n) k) = sineWeight p a ^ n := by
  have hp := (Fact.out : p.Prime)
  induction n with
  | zero =>
    have h1 : lowDegreeShift p a 0 - 1 = 0 := by
      ext P c
      change P.1 (fun i => c i + 1) - P.1 c = 0
      rw [Subsingleton.elim (fun i => c i + 1) c, sub_self]
    have h2 : ∀ k, rankSeq (lowDegreeShift p a 0) (k + 1) = 0 := fun k => by
      rw [rankSeq, h1, zero_pow (Nat.succ_ne_zero k), range_zero, finrank_bot]
    have h3 : rankSeq (lowDegreeShift p a 0) 0 = 1 := by
      let e : LowDegree p a 0 ≃ₗ[ZMod p] ZMod p :=
        { evalLowDegree 0 with
          invFun := fun r => ⟨fun _ => r, fun _ i => i.elim0⟩
          left_inv := fun P => by
            ext c; exact congrArg P.1 (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      rw [rankSeq_zero, e.finrank_eq, finrank_self]
    rw [weightedRank_eq hp.two_le _ (by rw [rankSeq_self (lowDegreeShift_pow_self a 0),
      Nat.cast_zero])]
    simp [h2, h3]
  | succ n ih =>
    simp only [rankSeq_lowDegreeShift_succ]
    rw [weightedRank_shiftLT (lowDegreeShift_pow_self a n) ha, ih, pow_succ']

/-- For `p = 2 a + 1` and `T = lowDegreeShift p a n - 1`, the number
`dim (LowDegree p a n) - rank (T ^ a) - rank (T ^ (a + 1))` is at least `(p / π) ^ n`. This is the
estimate of the restricted rank in arXiv:2612.22686, with `π` in place of `4`. -/
theorem rank_lowDegree_ge {a : ℕ} (ha : 1 ≤ a) (hp : p = 2 * a + 1) (n : ℕ) :
    ((p : ℝ) / Real.pi) ^ n + rankSeq (lowDegreeShift p a n) a +
        rankSeq (lowDegreeShift p a n) (a + 1)
      ≤ finrank (ZMod p) (LowDegree p a n) := by
  have h1 := weightedRank_lowDegreeShift (p := p) (a := a) (by omega) n
  have h2 : weightedRank p (fun k => rankSeq (lowDegreeShift p a n) k) ≤
      rankSeq (lowDegreeShift p a n) 0 - rankSeq (lowDegreeShift p a n) a -
        rankSeq (lowDegreeShift p a n) (a + 1) := by
    have h := weightedRank_le ha (r := fun k => (rankSeq (lowDegreeShift p a n) k : ℝ))
      (by rw [← hp, rankSeq_self (lowDegreeShift_pow_self a n), Nat.cast_zero]) fun s => by
        have := rankSeq_convex (lowDegreeShift p a n) s
        have h3 : (2 : ℝ) * rankSeq (lowDegreeShift p a n) (s + 1) ≤
          rankSeq (lowDegreeShift p a n) s + rankSeq (lowDegreeShift p a n) (s + 2) := by
          exact_mod_cast this
        linarith
    rwa [← hp] at h
  have h4 : ((p : ℝ) / Real.pi) ^ n ≤ sineWeight p a ^ n := by
    have := div_pi_le_sineWeight ha
    rw [← hp] at this
    gcongr
  rw [rankSeq_zero] at h2
  linarith

end TopComb.TverbergNumbers
