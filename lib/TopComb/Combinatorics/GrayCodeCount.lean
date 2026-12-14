module

public import TopComb.Combinatorics.GrayCode

/-!
# Counting equiparting matrices by Gray codes from the zero vector

For arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass
partitions via relative equivariant obstruction theory*), Section 4: the number of non-equivalent
`ℓ`-equiparting matrices is a count of tuples of Gray codes.

* `transitions_add_left`, `IsGrayCode.add_left`: translating all columns by a fixed bit vector `c`
  (inverting the rows in `c`) keeps the transition counts and the Gray code property.
* `transitionCount_eq_sum`: if the last column of each block is the first column of the next
  (`IsChained A`), the transition counts of `(A_1, …, A_j)` are the sums of those of the blocks.
* `stabilizer_eq_bot_of_surjective`: `W_k` acts freely on matrices one of whose blocks contains
  every bit vector as a column, in particular on equiparting matrices (`j ≥ 1`) and on Gray codes.
* `numEquiparting_mul_factorial`: for `j ≥ 1`, `k! · numEquiparting j k d ℓ` is the number of
  `j`-tuples of Gray codes from the zero vector (`GrayCodeFromZero k`) whose transition counts sum
  to a vector with one entry `d − ℓ` and all others `d`. The matrices with first column `0`
  correspond to these tuples (translate each block to start at `0`), every orbit meets them, and
  `W_k` acts freely.
* `card_grayCodes_quotient_mul_factorial`: `k!` times the number of `W_k`-orbits of `k`-bit Gray
  codes is the number of Gray codes from the zero vector.
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {j k n : ℕ}

theorem bit_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

/-! ### Translation by a bit vector -/

theorem transitions_add_left (c : Fin k → ZMod 2) (s : Fin n → Fin k → ZMod 2) (r : Fin k) :
    transitions (fun i => c + s i) r = transitions s r := by
  unfold transitions
  congr 1
  ext i
  simp

theorem hammingDist_add_left_bits (c a b : Fin k → ZMod 2) :
    hammingDist (c + a) (c + b) = hammingDist a b := by
  unfold hammingDist
  congr 1
  ext r
  simp

theorem IsGrayCode.add_left {g : Fin (2 ^ k) → Fin k → ZMod 2} (hg : IsGrayCode g)
    (c : Fin k → ZMod 2) : IsGrayCode (fun i => c + g i) := by
  refine ⟨?_, fun i h => ?_⟩
  · exact (Equiv.addLeft c).bijective.comp hg.1
  · simp only
    rw [hammingDist_add_left_bits]; exact hg.2 i h

/-- The element `c ⋊ 1` of `W_k`, inverting the rows in `c`. -/
def wkShift (c : Fin k → ZMod 2) : Wk k := ⟨Multiplicative.ofAdd c, 1⟩

theorem wkShift_smul (c v : Fin k → ZMod 2) : wkShift c • v = c + v := by
  funext r
  rw [wk_smul_apply]
  rfl

/-! ### Chained blocks -/

/-- The last column of each block is the first column of the next. -/
def IsChained (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) : Prop :=
  ∀ i : Fin j, ∀ h : i.1 + 1 < j,
    A i ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ = A ⟨i.1 + 1, h⟩ ⟨0, Nat.two_pow_pos k⟩

theorem isEquipartingMatrix_iff {d ℓ : ℕ} {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} :
    IsEquipartingMatrix d ℓ A ↔
      (∀ i, IsGrayCode (A i)) ∧ IsChained A ∧ IsEquipartingCount d ℓ (transitionCount A) :=
  Iff.rfl

theorem concatBlocks_apply (A : Fin j → Fin n → Fin k → ZMod 2) (i : Fin j) (c : Fin n) :
    concatBlocks A (finProdFinEquiv (i, c)) = A i c := by
  simp [concatBlocks]

theorem transitions_eq_sum_ite (s : Fin n → Fin k → ZMod 2) (r : Fin k) :
    transitions s r =
      ∑ i : Fin n, if ∃ h : i.1 + 1 < n, s i r ≠ s ⟨i.1 + 1, h⟩ r then 1 else 0 := by
  rw [transitions, Finset.card_filter]

/-- The transition counts of chained blocks add up. -/
theorem transitionCount_eq_sum {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (hA : IsChained A)
    (r : Fin k) : transitionCount A r = ∑ i, transitions (A i) r := by
  rw [transitionCount, transitions_eq_sum_ite,
    ← (finProdFinEquiv : Fin j × Fin (2 ^ k) ≃ _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transitions_eq_sum_ite]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  apply propext
  have hp : (finProdFinEquiv (i, c) : ℕ) = c.1 + 2 ^ k * i.1 := rfl
  rw [concatBlocks_apply]
  by_cases hc : c.1 + 1 < 2 ^ k
  · have hlt : (finProdFinEquiv (i, c) : ℕ) + 1 < j * 2 ^ k := by
      rw [hp]
      have := i.2
      nlinarith
    have heq : (⟨(finProdFinEquiv (i, c) : ℕ) + 1, hlt⟩ : Fin (j * 2 ^ k)) =
        finProdFinEquiv (i, ⟨c.1 + 1, hc⟩) := by
      ext; simp only [hp]; rw [finProdFinEquiv_apply_val]; ring
    constructor
    · rintro ⟨h, hne⟩
      refine ⟨hc, ?_⟩
      have : (⟨(finProdFinEquiv (i, c) : ℕ) + 1, h⟩ : Fin (j * 2 ^ k)) =
          finProdFinEquiv (i, ⟨c.1 + 1, hc⟩) := heq
      rwa [this, concatBlocks_apply] at hne
    · rintro ⟨_, hne⟩
      refine ⟨hlt, ?_⟩
      rwa [heq, concatBlocks_apply]
  · constructor
    · rintro ⟨h, hne⟩
      exfalso
      have hc' : c.1 = 2 ^ k - 1 := by have := c.2; omega
      have hi : i.1 + 1 < j := by
        rw [hp] at h
        by_contra hi
        have : j ≤ i.1 + 1 := by omega
        have := Nat.mul_le_mul_right (2 ^ k) this
        nlinarith
      have heq : (⟨(finProdFinEquiv (i, c) : ℕ) + 1, h⟩ : Fin (j * 2 ^ k)) =
          finProdFinEquiv (⟨i.1 + 1, hi⟩, ⟨0, Nat.two_pow_pos k⟩) := by
        ext; simp only [hp]; rw [finProdFinEquiv_apply_val]; simp only; rw [hc']
        have := Nat.two_pow_pos k
        rw [Nat.mul_succ]; omega
      rw [heq, concatBlocks_apply, ← hA i hi] at hne
      exact hne (by congr 2; ext; exact hc')
    · rintro ⟨h, _⟩; exact absurd h hc

theorem transitionCount_eq_sum' {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (hA : IsChained A) :
    transitionCount A = fun r => ∑ i, transitions (A i) r :=
  funext (transitionCount_eq_sum hA)

/-! ### Free action -/

theorem eq_one_of_forall_smul_eq {g : Wk k} (h : ∀ c : Fin k → ZMod 2, g • c = c) : g = 1 := by
  have hl : g.left = 1 := by
    have h0 := h 0
    apply Multiplicative.toAdd.injective
    funext r
    have := congrFun h0 r
    rw [wk_smul_apply] at this
    simpa using this
  have hr : g.right = 1 := by
    refine Equiv.ext fun r => ?_
    have := congrFun (h (Pi.single r 1)) (g.right r)
    rw [wk_smul_apply, hl] at this
    simp only [toAdd_one, Pi.zero_apply, zero_add, Equiv.symm_apply_apply, Pi.single_eq_same]
      at this
    show g.right r = r
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
  exact SemidirectProduct.ext hl hr

/-- `W_k` acts freely on matrices one of whose blocks takes every bit vector as a column. -/
theorem stabilizer_eq_bot_of_surjective {X : Type*} [MulAction (Wk k) X]
    (f : X → Fin n → Fin k → ZMod 2) (hf : ∀ (g : Wk k) x, f (g • x) = fun p => g • f x p)
    (hsurj : ∀ x, Surjective (f x)) (x : X) : MulAction.stabilizer (Wk k) x = ⊥ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro hg
    apply eq_one_of_forall_smul_eq
    intro c
    obtain ⟨p, rfl⟩ := hsurj x c
    have := congrFun (hf g x) p
    rw [hg] at this
    exact this.symm
  · rintro rfl; exact one_smul _ _

theorem card_wk (k : ℕ) : Nat.card (Wk k) = 2 ^ k * k ! := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

/-- For a free action, the number of elements is the number of orbits times `|W_k|`. -/
theorem card_eq_card_quotient_mul_of_free {X : Type*} [MulAction (Wk k) X]
    (hfree : ∀ x : X, MulAction.stabilizer (Wk k) x = ⊥) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient (Wk k) X) * (2 ^ k * k !) := by
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod, card_wk]

/-! ### Gray codes from the zero vector -/

/-- The `k`-bit Gray codes whose first column is the zero vector. -/
abbrev GrayCodeFromZero (k : ℕ) :=
  {g : Fin (2 ^ k) → Fin k → ZMod 2 // IsGrayCode g ∧ g ⟨0, Nat.two_pow_pos k⟩ = 0}

/-- The `W_k`-invariant set of `k`-bit Gray codes. -/
def grayCodes (k : ℕ) : SubMulAction (Wk k) (Fin (2 ^ k) → Fin k → ZMod 2) where
  carrier := {g | IsGrayCode g}
  smul_mem' w _ hg := IsGrayCode.smul hg w

/-- The first column of block `m` of the matrix of a tuple of codes from `0`: the sum of the last
columns of the earlier codes. -/
def startCol (t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) : ℕ → Fin k → ZMod 2
  | 0 => 0
  | m + 1 => startCol t m +
      if h : m < j then t ⟨m, h⟩ ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ else 0

/-- The matrix of a tuple of codes from `0`: block `i` is code `i` translated to start at the
last column of block `i − 1`. -/
def tupleMatrix (t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) :
    Fin j → Fin (2 ^ k) → Fin k → ZMod 2 :=
  fun i p => startCol t i.1 + t i p

theorem isChained_tupleMatrix {t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2}
    (ht : ∀ i, t i ⟨0, Nat.two_pow_pos k⟩ = 0) : IsChained (tupleMatrix t) := by
  intro i h
  simp only [tupleMatrix, startCol, ht, add_zero, dite_eq_left i.2]

/-- Translating each block of a matrix to start at `0`. -/
def blocksFromZero (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) :
    Fin j → Fin (2 ^ k) → Fin k → ZMod 2 :=
  fun i p => A i ⟨0, Nat.two_pow_pos k⟩ + A i p

theorem bits_add_self (v : Fin k → ZMod 2) : v + v = 0 := by
  funext r; exact bit_add_self _

theorem bits_add_cancel_left (a y : Fin k → ZMod 2) : a + (a + y) = y := by
  rw [← add_assoc, bits_add_self, zero_add]

theorem bits_add_add_cancel (x a y : Fin k → ZMod 2) : x + a + (a + y) = x + y := by
  rw [add_assoc, bits_add_cancel_left]

theorem startCol_blocksFromZero {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (hA : IsChained A)
    (hj : 0 < j) : ∀ m (hm : m < j), startCol (blocksFromZero A) m =
      A ⟨0, hj⟩ ⟨0, Nat.two_pow_pos k⟩ + A ⟨m, hm⟩ ⟨0, Nat.two_pow_pos k⟩
  | 0, _ => by rw [startCol, bits_add_self]
  | m + 1, hm => by
    rw [startCol, startCol_blocksFromZero hA hj m (by omega), dite_eq_left (by omega),
      blocksFromZero, bits_add_add_cancel]
    rw [hA ⟨m, by omega⟩ hm]

theorem tupleMatrix_blocksFromZero {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (hA : IsChained A)
    (hj : 0 < j) (i : Fin j) (p : Fin (2 ^ k)) :
    tupleMatrix (blocksFromZero A) i p = A ⟨0, hj⟩ ⟨0, Nat.two_pow_pos k⟩ + A i p := by
  rw [tupleMatrix, startCol_blocksFromZero hA hj i.1 i.2, blocksFromZero, bits_add_add_cancel]

theorem startCol_zero (t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) : startCol t 0 = 0 := rfl

theorem blocksFromZero_smul_tupleMatrix (c : Fin k → ZMod 2)
    {t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} (ht : ∀ i, t i ⟨0, Nat.two_pow_pos k⟩ = 0) :
    blocksFromZero (wkShift c • tupleMatrix t) = t := by
  funext i p
  simp only [blocksFromZero, Pi.smul_apply, wkShift_smul, tupleMatrix, ht, add_zero]
  rw [← add_assoc c, bits_add_cancel_left]

theorem isGrayCode_blocksFromZero {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2}
    (hA : ∀ i, IsGrayCode (A i)) (i : Fin j) : IsGrayCode (blocksFromZero A i) :=
  (hA i).add_left _

theorem blocksFromZero_zero (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (i : Fin j) :
    blocksFromZero A i ⟨0, Nat.two_pow_pos k⟩ = 0 :=
  bits_add_self _

theorem transitions_blocksFromZero (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (i : Fin j)
    (r : Fin k) : transitions (blocksFromZero A i) r = transitions (A i) r :=
  transitions_add_left _ _ r

theorem transitions_tupleMatrix (t : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (i : Fin j)
    (r : Fin k) : transitions (tupleMatrix t i) r = transitions (t i) r :=
  transitions_add_left _ _ r

/-- The general count: `S` is a `W_k`-invariant set of matrices with Gray code blocks, chained,
whose transition counts satisfy `P`. Then `k!` times the number of orbits is the number of tuples
of Gray codes from `0` whose transition counts sum to a vector satisfying `P`. -/
theorem card_quotient_mul_factorial (hj : 0 < j)
    (S : SubMulAction (Wk k) (Fin j → Fin (2 ^ k) → Fin k → ZMod 2)) (P : (Fin k → ℕ) → Prop)
    (hS : ∀ A, A ∈ S ↔ (∀ i, IsGrayCode (A i)) ∧ IsChained A ∧ P (transitionCount A)) :
    Nat.card (MulAction.orbitRel.Quotient (Wk k) S) * k ! =
      Nat.card {t : Fin j → GrayCodeFromZero k // P (fun r => ∑ i, transitions (t i).1 r)} := by
  have hfree : ∀ x : S, MulAction.stabilizer (Wk k) x = ⊥ :=
    stabilizer_eq_bot_of_surjective (fun x => x.1 ⟨0, hj⟩) (fun _ _ => rfl)
      (fun x => (((hS _).1 x.2).1 _).1.2)
  have h1 := card_eq_card_quotient_mul_of_free hfree
  let e : S ≃ (Fin k → ZMod 2) ×
      {t : Fin j → GrayCodeFromZero k // P (fun r => ∑ i, transitions (t i).1 r)} :=
    { toFun := fun x =>
        have hx := (hS _).1 x.2
        (x.1 ⟨0, hj⟩ ⟨0, Nat.two_pow_pos k⟩,
          ⟨fun i => ⟨blocksFromZero x.1 i, isGrayCode_blocksFromZero hx.1 i,
            blocksFromZero_zero _ i⟩, by
            simpa only [transitions_blocksFromZero, ← transitionCount_eq_sum hx.2.1]
              using hx.2.2⟩)
      invFun := fun ct =>
        ⟨wkShift ct.1 • tupleMatrix (fun i => (ct.2.1 i).1), S.smul_mem _ <| (hS _).2
          ⟨fun i => (ct.2.1 i).2.1.add_left _,
            isChained_tupleMatrix (fun i => (ct.2.1 i).2.2), by
            simpa only [transitionCount_eq_sum' (isChained_tupleMatrix (fun i => (ct.2.1 i).2.2)),
              transitions_tupleMatrix] using ct.2.2⟩⟩
      left_inv := fun x => by
        have hx := (hS _).1 x.2
        apply Subtype.ext
        funext i p
        simp only [Pi.smul_apply, wkShift_smul]
        rw [tupleMatrix_blocksFromZero hx.2.1 hj, ← add_assoc, bits_add_self, zero_add]
      right_inv := fun ct => by
        obtain ⟨c, t, ht⟩ := ct
        refine Prod.ext ?_ (Subtype.ext (funext fun i => Subtype.ext ?_))
        · simp only [Pi.smul_apply, wkShift_smul, tupleMatrix,
            startCol_zero, (t _).2.2, add_zero]
        · exact congrFun (blocksFromZero_smul_tupleMatrix c (fun i => (t i).2.2)) i }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k → ZMod 2),
    Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
  have := h1.symm
  rw [mul_comm (2 ^ k), ← mul_assoc] at this
  exact Nat.eq_of_mul_eq_mul_right h2 (this.trans (mul_comm _ _))

/-- `k! · N(j, k, d) = #{(G_1, …, G_j) Gray codes from 0 : ∑ tc(G_i) has one entry d − ℓ, the
others d}` for `j ≥ 1`. -/
theorem numEquiparting_mul_factorial (hj : 0 < j) (d ℓ : ℕ) :
    numEquiparting j k d ℓ * k ! = Fintype.card {t : Fin j → GrayCodeFromZero k //
      IsEquipartingCount d ℓ (fun r => ∑ i, transitions (t i).1 r)} := by
  rw [numEquiparting, ← Nat.card_eq_fintype_card]
  exact card_quotient_mul_factorial hj _ _ fun _ => Iff.rfl

/-- `k!` times the number of `W_k`-orbits of `k`-bit Gray codes is the number of Gray codes from
the zero vector. -/
theorem card_grayCodes_quotient_mul_factorial (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Wk k) (grayCodes k)) * k ! =
      Fintype.card (GrayCodeFromZero k) := by
  have hfree : ∀ x : grayCodes k, MulAction.stabilizer (Wk k) x = ⊥ :=
    stabilizer_eq_bot_of_surjective (fun x => x.1) (fun _ _ => rfl) (fun x => x.2.1.2)
  have h1 := card_eq_card_quotient_mul_of_free hfree
  let z : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  let e : grayCodes k ≃ (Fin k → ZMod 2) × GrayCodeFromZero k :=
    { toFun := fun g => (g.1 z, ⟨fun p => g.1 z + g.1 p, g.2.add_left _, bits_add_self _⟩)
      invFun := fun cg => ⟨wkShift cg.1 • cg.2.1, (grayCodes k).smul_mem _ cg.2.2.1⟩
      left_inv := fun g => by
        apply Subtype.ext
        funext p
        simp only [Pi.smul_apply, wkShift_smul]
        rw [← add_assoc, bits_add_self, zero_add]
      right_inv := fun cg => by
        obtain ⟨c, g, hg⟩ := cg
        refine Prod.ext ?_ (Subtype.ext (funext fun p => ?_))
        · simp only [Pi.smul_apply, wkShift_smul]
          rw [show g z = 0 from hg.2, add_zero]
        · simp only [Pi.smul_apply, wkShift_smul]
          rw [show g z = 0 from hg.2, add_zero, ← add_assoc, bits_add_self, zero_add] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k → ZMod 2),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.card_eq_fintype_card] at h1
  have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
  have := h1.symm
  rw [mul_comm (2 ^ k), ← mul_assoc] at this
  exact Nat.eq_of_mul_eq_mul_right h2 (this.trans (mul_comm _ _))

end TopComb.GrayCode
