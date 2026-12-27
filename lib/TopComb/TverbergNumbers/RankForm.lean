module

public import TopComb.TverbergNumbers.RankTwoLabels
public import TopComb.TverbergNumbers.RankLowDegree

/-!
# The bilinear form of the cup power of the carry cocycle

Let `p = 2 a + 1` be an odd prime and `n` an even number.

* `labelWeight c`: the product of the factors `c_{2j} - c_{2j+1} + 1`;
* `isLabelCycle_mul`: if `P` and `R` have degree less than `a` in every variable, `P` has degree at
  most `a` and `R` has degree less than `a` under simultaneous translations, then
  `labelWeight * P * R` is a label cycle;
* `carrySum_eq`: the sum `∑ c, carryProductFrom u c * G c` does not depend on the root label `u` if
  all sums of `G` over a single label are zero;
* `eq_zero_of_form`: the form `∑ c, carryProduct c * (labelWeight c * P c * R c)` is nondegenerate
  on the functions of degree less than `a` in every variable.

The matrices, the weight and the restrictions are from Section 3 of A. Lopez, P. Soberón,
*Asymptotically sharp bounds for the number of Tverberg partitions*, arXiv:2612.22686.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Module

variable {p : ℕ}

/-- The weight of a word of labels: the product of `c_{2j} - c_{2j+1} + 1` over the consecutive
pairs. -/
def labelWeight : (n : ℕ) → (Fin n → ZMod p) → ZMod p
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, c => (c 0 - c 1 + 1) * labelWeight n fun i => c i.succ.succ

/-- The product of the carries over the consecutive pairs of labels, for the root label `u`. -/
def carryProductFrom : (n : ℕ) → ZMod p → (Fin n → ZMod p) → ZMod p
  | 0, _, _ => 1
  | 1, _, _ => 1
  | n + 2, u, c => carry u (c 0) (c 1) * carryProductFrom n (c 1) fun i => c i.succ.succ

/-- The labels `u, c 0, …, c (n - 1)` as a function on the natural numbers. -/
def rootedLabelFrom {n : ℕ} (u : ZMod p) (c : Fin n → ZMod p) : ℕ → ZMod p
  | 0 => u
  | k + 1 => if h : k < n then c ⟨k, h⟩ else 0

theorem carryProductFrom_eq_prod {n : ℕ} (u : ZMod p) (c : Fin n → ZMod p) :
    carryProductFrom n u c = ∏ j ∈ Finset.range (n / 2), carry (rootedLabelFrom u c (2 * j))
      (rootedLabelFrom u c (2 * j + 1)) (rootedLabelFrom u c (2 * j + 2)) := by
  induction n using Nat.twoStepInduction generalizing u with
  | zero => simp [carryProductFrom]
  | one => simp [carryProductFrom]
  | more n ih _ =>
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, Finset.prod_range_succ', carryProductFrom, ih,
      mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have h : ∀ k, rootedLabelFrom (c 1) (fun i : Fin n => c i.succ.succ) k =
        rootedLabelFrom u c (k + 2) := fun k => by
      rcases k with _ | k
      · simp [rootedLabelFrom]
      · simp [rootedLabelFrom]
    rw [h, h, h]
    ring_nf

theorem carryProduct_eq {n : ℕ} (c : Fin n → ZMod p) : carryProduct c = carryProductFrom n 0 c := by
  have h : rootedLabel c = rootedLabelFrom 0 c := by
    ext k; cases k <;> rfl
  rw [carryProduct, carryProductFrom_eq_prod, h]

theorem labelWeight_translate {n : ℕ} (c : Fin n → ZMod p) (j : ZMod p) :
    labelWeight n (fun i => c i + j) = labelWeight n c := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ => rw [labelWeight, labelWeight, ih fun i => c i.succ.succ]; ring

theorem diff_pow_translate_lowDegree {a n : ℕ} (P : LowDegree p a n) (c : Fin n → ZMod p) (k : ℕ)
    (x : ZMod p) : (diff ^ k) (fun j => P.1 fun i => c i + j) x =
      (((lowDegreeShift p a n - 1) ^ k) P).1 fun i => c i + x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [diff_pow_succ_apply', diff_apply, ih, ih, pow_succ', mul_apply_eq_comp]
    set R := ((lowDegreeShift p a n - 1) ^ k) P
    change _ = R.1 (fun i => c i + x + 1) - R.1 fun i => c i + x
    simp only [add_assoc]

variable [Fact p.Prime]

theorem diff_pow_labelWeight {n : ℕ} (c : Fin n → ZMod p) (i : Fin n) :
    (diff ^ 2) (fun x => labelWeight n (Function.update c i x)) = 0 := by
  have h1 : ∀ r : ZMod p, (diff ^ 2) (fun _ : ZMod p => r) = 0 := fun r => by
    simpa using diff_pow_two_affine (0 : ZMod p) r
  induction n using Nat.twoStepInduction with
  | zero => exact i.elim0
  | one => exact h1 1
  | more n ih _ =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · set t := labelWeight n fun i => c i.succ.succ with ht
      rw [← diff_pow_two_affine t ((1 - c 1) * t)]
      congr 1; ext x
      have h2 : (fun i : Fin n => Function.update c 0 x i.succ.succ) = fun i => c i.succ.succ := by
        ext i; exact Function.update_of_ne (Fin.succ_ne_zero _) _ _
      have h3 : Function.update c 0 x 1 = c 1 := Function.update_of_ne (Fin.succ_ne_zero 0) _ _
      rw [labelWeight, h2, h3, Function.update_self]; ring
    · set t := labelWeight n fun i => c i.succ.succ with ht
      rw [← diff_pow_two_affine (-t) ((c 0 + 1) * t)]
      congr 1; ext x
      change labelWeight (n + 2) (Function.update c 1 x) = _
      have h2 : (fun i : Fin n => Function.update c 1 x i.succ.succ) = fun i => c i.succ.succ := by
        ext i
        refine Function.update_of_ne (fun h => Fin.succ_ne_zero i ?_) _ _
        exact Fin.succ_injective _ h
      have h3 : Function.update c 1 x 0 = c 0 := Function.update_of_ne (Fin.succ_ne_zero 0).symm _ _
      rw [labelWeight, h2, h3, Function.update_self]; ring
    · have h2 : ∀ x, (fun k : Fin n => Function.update c i.succ.succ x k.succ.succ) =
          Function.update (fun k : Fin n => c k.succ.succ) i x := fun x => by
        ext k
        rcases eq_or_ne k i with rfl | hk
        · simp
        · rw [Function.update_of_ne hk, Function.update_of_ne]
          exact fun h => hk (Fin.succ_injective _ (Fin.succ_injective _ h))
      have h3 : ∀ x, Function.update c i.succ.succ x 0 = c 0 := fun x =>
        Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
      have h4 : ∀ x, Function.update c i.succ.succ x 1 = c 1 := fun x =>
        Function.update_of_ne (fun h => (Fin.succ_ne_zero i).symm (Fin.succ_injective _ h)) _ _
      simp only [labelWeight, h2, h3, h4]
      have h5 := map_smul (diff ^ 2) (c 0 - c 1 + 1)
        fun x => labelWeight n (Function.update (fun k : Fin n => c k.succ.succ) i x)
      rw [ih, smul_zero] at h5
      exact h5

theorem sum_update_eq_zero {a n : ℕ} (hp : p = 2 * a + 1) {P R : (Fin n → ZMod p) → ZMod p}
    (hP : P ∈ lowDegree p a n) (hR : R ∈ lowDegree p a n) (c : Fin n → ZMod p) (i : Fin n) :
    ∑ x, labelWeight n (Function.update c i x) * P (Function.update c i x) *
      R (Function.update c i x) = 0 :=
  sum_affine_mul_eq_zero hp (diff_pow_labelWeight c i) (hP c i) (hR c i)

/-- The products `labelWeight * P * R` are label cycles, if `P` and `R` have degree less than `a` in
every variable, `(T ^ (a + 1)) P = 0` and `(T ^ a) R = 0`, for the difference `T` under the
simultaneous translation. -/
theorem isLabelCycle_mul {a n : ℕ} (hp : p = 2 * a + 1) {P R : LowDegree p a n}
    (hP : ((lowDegreeShift p a n - 1) ^ (a + 1)) P = 0)
    (hR : ((lowDegreeShift p a n - 1) ^ a) R = 0) :
    IsLabelCycle fun c => labelWeight n c * P.1 c * R.1 c where
  sum_update c i := sum_update_eq_zero hp P.2 R.2 c i
  sum_translate c := by
    have h1 : (diff ^ (a + 1)) (fun j => P.1 fun i => c i + j) = 0 := by
      ext x; rw [diff_pow_translate_lowDegree, hP]; rfl
    have h2 : (diff ^ a) (fun j => R.1 fun i => c i + j) = 0 := by
      ext x; rw [diff_pow_translate_lowDegree, hR]; rfl
    have h3 := sum_eq_zero_of_diff_pow (diff_pow_mul_eq_zero h1 h2 (k := p - 1) (by omega))
    simp only [labelWeight_translate, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h3

/-- The sum of `G` against the cup power of the carry cocycle with the root label `u`. -/
def carrySum (n : ℕ) (u : ZMod p) (G : (Fin n → ZMod p) → ZMod p) : ZMod p :=
  ∑ c, carryProductFrom n u c * G c

/-- A word with two more labels. -/
def consTwo {n : ℕ} (x y : ZMod p) (c : Fin n → ZMod p) : Fin (n + 2) → ZMod p :=
  Fin.cons x (Fin.cons y c : Fin (n + 1) → ZMod p)

omit [Fact p.Prime] in
@[simp] theorem consTwo_zero {n : ℕ} (x y : ZMod p) (c : Fin n → ZMod p) :
    consTwo x y c 0 = x := rfl

omit [Fact p.Prime] in
@[simp] theorem consTwo_one {n : ℕ} (x y : ZMod p) (c : Fin n → ZMod p) : consTwo x y c 1 = y := rfl

omit [Fact p.Prime] in
@[simp] theorem consTwo_succ_succ {n : ℕ} (x y : ZMod p) (c : Fin n → ZMod p) (i : Fin n) :
    consTwo x y c i.succ.succ = c i := rfl

omit [Fact p.Prime] in
theorem update_consTwo_zero {n : ℕ} (x y z : ZMod p) (c : Fin n → ZMod p) :
    Function.update (consTwo x y c) 0 z = consTwo z y c := Fin.update_cons_zero _ _ _

omit [Fact p.Prime] in
theorem update_consTwo_one {n : ℕ} (x y z : ZMod p) (c : Fin n → ZMod p) :
    Function.update (consTwo x y c) 1 z = consTwo x z c := by
  have h := Fin.cons_update (α := fun _ => ZMod p) x (Fin.cons y c : Fin (n + 1) → ZMod p) 0 z
  rw [Fin.update_cons_zero] at h
  exact h.symm

omit [Fact p.Prime] in
theorem update_consTwo_succ_succ {n : ℕ} (x y z : ZMod p) (c : Fin n → ZMod p) (i : Fin n) :
    Function.update (consTwo x y c) i.succ.succ z = consTwo x y (Function.update c i z) := by
  rw [consTwo, consTwo, ← Fin.cons_update, ← Fin.cons_update]

theorem sum_consTwo {n : ℕ} (G : (Fin (n + 2) → ZMod p) → ZMod p) :
    ∑ c, G c = ∑ x, ∑ y, ∑ c, G (consTwo x y c) := by
  have h : ∀ {m : ℕ} (G : (Fin (m + 1) → ZMod p) → ZMod p),
      ∑ c, G c = ∑ x, ∑ c, G (Fin.cons x c) := fun {m} G => by
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => ZMod p) G).symm
  rw [h]
  exact Finset.sum_congr rfl fun x _ => h _

theorem carrySum_add_two {n : ℕ} (u : ZMod p) (G : (Fin (n + 2) → ZMod p) → ZMod p) :
    carrySum (n + 2) u G =
      ∑ x, ∑ y, carry u x y * carrySum n y fun c => G (consTwo x y c) := by
  rw [carrySum, sum_consTwo]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [carrySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [carryProductFrom]
  simp [mul_assoc]

/-- The sum against the cup power of the carry cocycle does not depend on the root label, if the
sums over all single labels are zero. -/
theorem carrySum_eq {n : ℕ} {G : (Fin n → ZMod p) → ZMod p}
    (hG : ∀ c i, ∑ x, G (Function.update c i x) = 0) (u v : ZMod p) :
    carrySum n u G = carrySum n v G := by
  induction n using Nat.twoStepInduction generalizing u v with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    have h1 : ∀ x y u v, carrySum n u (fun c => G (consTwo x y c)) =
        carrySum n v fun c => G (consTwo x y c) := fun x y u v =>
      ih (fun c i => by
        simpa only [update_consTwo_succ_succ] using hG (consTwo x y c) i.succ.succ) u v
    rw [carrySum_add_two, carrySum_add_two]
    simp only [h1 _ _ _ 0]
    refine sum_carry_eq (fun y => ?_) (fun x => ?_) u v
    · unfold carrySum
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← Finset.mul_sum]
      have := hG (consTwo 0 y c) 0
      simp only [update_consTwo_zero] at this
      rw [this, mul_zero]
    · unfold carrySum
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← Finset.mul_sum]
      have := hG (consTwo x 0 c) 1
      simp only [update_consTwo_one] at this
      rw [this, mul_zero]

/-- The form of the cup power of the carry cocycle is nondegenerate on the functions of degree less
than `a` in every variable. -/
theorem eq_zero_of_form {a n : ℕ} (hp : p = 2 * a + 1) (hn : Even n) {P : (Fin n → ZMod p) → ZMod p}
    (hP : P ∈ lowDegree p a n) (h : ∀ R ∈ lowDegree p a n,
      carrySum n 0 (fun c => labelWeight n c * P c * R c) = 0) : P = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h1 := h (fun _ => 1) fun _ i => i.elim0
    ext c
    rw [carrySum, Fintype.sum_eq_single c fun d hd => absurd (Subsingleton.elim d c) hd] at h1
    simpa [carryProductFrom, labelWeight] using h1
  | one => exact absurd hn (by decide)
  | more n ih _ =>
    have hn' : Even n := by
      rw [Nat.even_add] at hn; exact hn.2 even_two
    have hPxy : ∀ x y, (fun c => P (consTwo x y c)) ∈ lowDegree p a n := fun x y c i => by
      simpa only [update_consTwo_succ_succ] using hP (consTwo x y c) i.succ.succ
    -- the pairing of the slices of `P` with a fixed function of the remaining labels
    have key : ∀ R' ∈ lowDegree p a n, (fun x y => carrySum n 0 fun c =>
        labelWeight n c * P (consTwo x y c) * R' c) = 0 := by
      intro R' hR'
      let L : ((Fin n → ZMod p) → ZMod p) →ₗ[ZMod p] ZMod p :=
        { toFun := fun f => ∑ c, carryProductFrom n 0 c * (labelWeight n c * f c * R' c)
          map_add' := fun f g => by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by
              rw [Pi.add_apply]; ring
          map_smul' := fun r f => by
            rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul]; ring }
      apply eq_zero_of_two_label_form hp
      refine ⟨fun y => ?_, fun x => ?_, fun R S hR hS => ?_⟩
      · ext z
        refine (diff_pow_comp L (fun x c => P (consTwo x y c)) a z).trans ?_
        convert L.map_zero using 2
        ext c
        refine (diff_pow_comp (LinearMap.proj c) (fun x c => P (consTwo x y c)) a z).symm.trans ?_
        have h1 := hP (consTwo 0 y c) 0
        simp only [update_consTwo_zero] at h1
        exact congrFun h1 z
      · ext z
        refine (diff_pow_comp L (fun y c => P (consTwo x y c)) a z).trans ?_
        convert L.map_zero using 2
        ext c
        refine (diff_pow_comp (LinearMap.proj c) (fun y c => P (consTwo x y c)) a z).symm.trans ?_
        have h1 := hP (consTwo x 0 c) 1
        simp only [update_consTwo_one] at h1
        exact congrFun h1 z
      · set Q : (Fin (n + 2) → ZMod p) → ZMod p :=
          fun c => R (c 0) * S (c 1) * R' fun i => c i.succ.succ with hQ
        have hQc : ∀ x y c, Q (consTwo x y c) = R x * S y * R' c := fun _ _ _ => rfl
        have hQm : Q ∈ lowDegree p a (n + 2) := by
          intro c i
          obtain ⟨x, y, d, rfl⟩ : ∃ x y d, c = consTwo x y d :=
            ⟨c 0, c 1, fun i => c i.succ.succ, by
              ext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i⟩
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
          · simp only [update_consTwo_zero, hQc]
            have h1 := map_smul (diff ^ a) (S y * R' d) R
            rw [hR, smul_zero] at h1
            rw [← h1]; congr 1; ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
          · change (diff ^ a) (fun z => Q (Function.update (consTwo x y d) 1 z)) = 0
            simp only [update_consTwo_one, hQc]
            have h1 := map_smul (diff ^ a) (R x * R' d) S
            rw [hS, smul_zero] at h1
            rw [← h1]; congr 1; ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
          · simp only [update_consTwo_succ_succ, hQc]
            have h1 := map_smul (diff ^ a) (R x * S y) fun z => R' (Function.update d i z)
            rw [hR', smul_zero] at h1
            exact h1
        have h1 := h Q hQm
        rw [carrySum_eq (sum_update_eq_zero hp hP hQm) 0 (-1), carrySum_add_two] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1
        have h2 : ∀ c, labelWeight (n + 2) (consTwo x y c) * P (consTwo x y c) * Q (consTwo x y c) =
            ((x - y + 1) * (R x * S y)) * (labelWeight n c * P (consTwo x y c) * R' c) :=
          fun c => by
          rw [hQc, labelWeight]; simp; ring
        have h3 : ∀ u, carrySum n u (fun c => labelWeight (n + 2) (consTwo x y c) *
            P (consTwo x y c) * Q (consTwo x y c)) = ((x - y + 1) * (R x * S y)) *
              carrySum n u fun c => labelWeight n c * P (consTwo x y c) * R' c := fun u => by
          simp only [h2]
          rw [carrySum, carrySum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [h3, carrySum_eq (sum_update_eq_zero hp (hPxy x y) hR') y 0]; ring
    ext c
    have h1 := ih hn' (hPxy (c 0) (c 1)) fun R' hR' => congrFun (congrFun (key R' hR') (c 0)) (c 1)
    have h2 : c = consTwo (c 0) (c 1) fun i => c i.succ.succ := by
      ext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
    rw [h2]
    exact congrFun h1 _

end TopComb.TverbergNumbers
