module

public import TopComb.MassPartition.MomentCurve.Windows
public import TopComb.MassPartition.MomentCurve.SignedCount
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Signs of shuffles

At the zero of the reference map given by a set `S` of intervals (arXiv:1509.02959, Section 4),
the inverse chart lists the roots `(l, j)`, `l < m`, `j < 3`, in lexicographic order, splits them
into the roots of the two polynomials (the set `own S` and its complement), and keeps the order
within each part. The sign of this shuffle enters the local index.

* `shuffle A`: the increasing enumerations of `A` and `Aᶜ`, side by side, as an equivalence
  `Fin k ⊕ Fin k' ≃ Fin N`; the sign of the permutation `shufflePerm A` of `Fin N` is
  `∏_{x ∈ A, y ∉ A} (if x < y then 1 else -1)` (`sign_shufflePerm`).
* `det_funCongrLeft`: the determinant of the permutation of coordinates by `τ` is `sign τ`.
* `ownSign_eq`: for `A = own S` in lexicographic order this sign is
  `(-1)^(m + |S| (m - |S|)) (-1)^{inv S}`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MassPartition

/-! ### Shuffles -/

section Shuffle

variable {N : ℕ}

/-- The increasing enumerations of `A` and of `Aᶜ`, side by side. -/
def shuffle (A : Finset (Fin N)) {k k' : ℕ} (hk : A.card = k) (hk' : Aᶜ.card = k') :
    Fin k ⊕ Fin k' ≃ Fin N :=
  (Equiv.sumCongr (A.orderIsoOfFin hk).toEquiv
    ((Aᶜ.orderIsoOfFin hk').toEquiv.trans (Equiv.subtypeEquivRight fun _ => mem_compl))).trans
    (Equiv.sumCompl (· ∈ A))

theorem shuffle_inl (A : Finset (Fin N)) {k k' : ℕ} (hk : A.card = k) (hk' : Aᶜ.card = k')
    (a : Fin k) : shuffle A hk hk' (Sum.inl a) = A.orderEmbOfFin hk a := rfl

theorem shuffle_inr (A : Finset (Fin N)) {k k' : ℕ} (hk : A.card = k) (hk' : Aᶜ.card = k')
    (a : Fin k') : shuffle A hk hk' (Sum.inr a) = Aᶜ.orderEmbOfFin hk' a := rfl

/-- The shuffle as a permutation of `Fin N`: the positions `0, …, k-1` go to `A`, the others
to `Aᶜ`, increasingly. -/
def shufflePerm (A : Finset (Fin N)) {k k' : ℕ} (hk : A.card = k) (hk' : Aᶜ.card = k')
    (hN : k + k' = N) : Equiv.Perm (Fin N) :=
  (finSumFinEquiv.trans (finCongr hN)).symm.trans (shuffle A hk hk')

/-- **The sign of a shuffle.** -/
theorem sign_shufflePerm (A : Finset (Fin N)) {k k' : ℕ} (hk : A.card = k) (hk' : Aᶜ.card = k')
    (hN : k + k' = N) :
    Equiv.Perm.sign (shufflePerm A hk hk' hN) =
      ∏ x ∈ A, ∏ y ∈ Aᶜ, (if x < y then 1 else -1) := by
  set τ := shufflePerm A hk hk' hN
  set e₀ : Fin k ⊕ Fin k' ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
  have hτ : ∀ u, τ (e₀ u) = shuffle A hk hk' u := fun u => by
    show shuffle A hk hk' (e₀.symm (e₀ u)) = _
    rw [Equiv.symm_apply_apply]
  have h1 : ∀ a : Fin k, (e₀ (Sum.inl a) : ℕ) = a := fun a => by simp [e₀]
  have h2 : ∀ a : Fin k', (e₀ (Sum.inr a) : ℕ) = k + a := fun a => by simp [e₀]
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hI : ∀ j : Fin N, ∏ i ∈ Iio j, (if τ i < τ j then (1 : ℤˣ) else -1) =
      ∏ i, if i < j then (if τ i < τ j then 1 else -1) else 1 := fun j => by
    rw [← prod_filter, filter_gt_eq_Iio]
  simp only [hI]
  rw [show (∏ j : Fin N, ∏ i : Fin N,
      (if i < j then (if τ i < τ j then (1 : ℤˣ) else -1) else 1)) =
      ∏ v, ∏ u, (if e₀ u < e₀ v then (if τ (e₀ u) < τ (e₀ v) then (1 : ℤˣ) else -1) else 1) from by
    rw [← e₀.prod_comp]
    exact prod_congr rfl fun v _ => (e₀.prod_comp _).symm]
  simp only [hτ, Fintype.prod_sum_type]
  have hA : ∀ a b : Fin k, shuffle A hk hk' (Sum.inl a) < shuffle A hk hk' (Sum.inl b) ↔ a < b :=
    fun a b => (A.orderEmbOfFin hk).lt_iff_lt
  have hB : ∀ a b : Fin k', shuffle A hk hk' (Sum.inr a) < shuffle A hk hk' (Sum.inr b) ↔
      a < b := fun a b => (Aᶜ.orderEmbOfFin hk').lt_iff_lt
  have e1 : ∀ a b : Fin k, (if e₀ (Sum.inl a) < e₀ (Sum.inl b) then
      (if shuffle A hk hk' (Sum.inl a) < shuffle A hk hk' (Sum.inl b) then (1 : ℤˣ) else -1)
        else 1) = 1 := fun a b => by
    split_ifs with h h' <;> try rfl
    exact absurd ((hA a b).mpr (by rw [Fin.lt_def, h1, h1] at h; exact h)) h'
  have e2 : ∀ (a : Fin k') (b : Fin k), (if e₀ (Sum.inr a) < e₀ (Sum.inl b) then
      (if shuffle A hk hk' (Sum.inr a) < shuffle A hk hk' (Sum.inl b) then (1 : ℤˣ) else -1)
        else 1) = 1 := fun a b => by
    have : ¬ e₀ (Sum.inr a) < e₀ (Sum.inl b) := by rw [Fin.lt_def, h1, h2]; omega
    simp only [this, ite_false]
  have e3 : ∀ (a : Fin k) (b : Fin k'), (if e₀ (Sum.inl a) < e₀ (Sum.inr b) then
      (if shuffle A hk hk' (Sum.inl a) < shuffle A hk hk' (Sum.inr b) then (1 : ℤˣ) else -1)
        else 1) =
      (if shuffle A hk hk' (Sum.inl a) < shuffle A hk hk' (Sum.inr b) then (1 : ℤˣ) else -1) :=
    fun a b => by
      have : e₀ (Sum.inl a) < e₀ (Sum.inr b) := by rw [Fin.lt_def, h1, h2]; omega
      simp only [this, ite_true]
  have e4 : ∀ a b : Fin k', (if e₀ (Sum.inr a) < e₀ (Sum.inr b) then
      (if shuffle A hk hk' (Sum.inr a) < shuffle A hk hk' (Sum.inr b) then (1 : ℤˣ) else -1)
        else 1) = 1 := fun a b => by
    split_ifs with h h' <;> try rfl
    exact absurd ((hB a b).mpr (by rw [Fin.lt_def, h2, h2] at h; simpa using h)) h'
  simp only [e1, e2, e3, e4, prod_const_one, one_mul, mul_one]
  rw [prod_comm]
  have hpA : ∀ g : Fin N → ℤˣ, ∏ a : Fin k, g (shuffle A hk hk' (Sum.inl a)) = ∏ x ∈ A, g x :=
    fun g => by
      rw [← prod_coe_sort A g]
      exact Fintype.prod_equiv (A.orderIsoOfFin hk).toEquiv _ _ fun a => rfl
  have hpB : ∀ g : Fin N → ℤˣ, ∏ b : Fin k', g (shuffle A hk hk' (Sum.inr b)) =
      ∏ y ∈ Aᶜ, g y := fun g => by
    rw [← prod_coe_sort Aᶜ g]
    exact Fintype.prod_equiv (Aᶜ.orderIsoOfFin hk').toEquiv _ _ fun a => rfl
  rw [hpA (fun x => ∏ b, if x < shuffle A hk hk' (Sum.inr b) then 1 else -1)]
  exact prod_congr rfl fun x _ => hpB (fun y => if x < y then 1 else -1)

end Shuffle

/-- **Permutations of coordinates** have the sign as determinant. -/
theorem det_funCongrLeft {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) :
    LinearMap.det (LinearEquiv.funCongrLeft ℝ ℝ τ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  have hM : LinearMap.toMatrix' (LinearEquiv.funCongrLeft ℝ ℝ τ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
      τ.permMatrix ℝ := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Equiv.toPEquiv_apply, Pi.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix', hM, Matrix.det_permutation]

/-! ### The shuffle of the reference roots -/

section Own

variable {m : ℕ}

/-- The roots of the first polynomial, in the lexicographic order `(l, j) ↦ 3l + j`. -/
def ownLex (S : Finset (Fin m)) : Finset (Fin (m * 3)) := (own S).map finProdFinEquiv.toEmbedding

theorem finProdFinEquiv_lt_iff (l l' : Fin m) (j j' : Fin 3) :
    finProdFinEquiv (l, j) < finProdFinEquiv (l', j') ↔ (j : ℕ) + 3 * l < j' + 3 * l' := by
  simp [Fin.lt_def, finProdFinEquiv]

/-- The pairs of roots `(l, j)` owned by the first polynomial and `(l', j')` by the second, in
`I_l × I_{l'}`, counted with the sign of the order. -/
theorem prod_own_block (S : Finset (Fin m)) (l l' : Fin m) :
    ∏ j : Fin 3, ∏ j' : Fin 3, (if (l, j) ∈ own S ∧ (l', j') ∉ own S then
      (if finProdFinEquiv (l, j) < finProdFinEquiv (l', j') then (1 : ℤˣ) else -1) else 1) =
      (if l = l' then -1 else 1) * (if l' < l ∧ l ∈ S ∧ l' ∉ S then -1 else 1) := by
  rcases lt_trichotomy l l' with h | rfl | h
  · have hl : ∀ j j' : Fin 3, finProdFinEquiv (l, j) < finProdFinEquiv (l', j') := fun j j' => by
      rw [finProdFinEquiv_lt_iff]
      have := Fin.lt_def.mp h
      omega
    have hne : l ≠ l' := h.ne
    have hn : ¬ l' < l := not_lt.mpr h.le
    simp only [hl, ite_true, ite_self, prod_const_one, hne, hn, false_and, ite_false, mul_one]
  · have hl : ∀ j j' : Fin 3, finProdFinEquiv (l, j) < finProdFinEquiv (l, j') ↔ j < j' :=
      fun j j' => by rw [finProdFinEquiv_lt_iff, Fin.lt_def]; omega
    simp only [hl, lt_irrefl, false_and, ite_false, ite_true, mul_one, Fin.prod_univ_three,
      mem_own]
    by_cases hS : l ∈ S <;> simp [hS]
  · have hl : ∀ j j' : Fin 3, ¬ finProdFinEquiv (l, j) < finProdFinEquiv (l', j') := fun j j' => by
      rw [finProdFinEquiv_lt_iff]
      have := Fin.lt_def.mp h
      omega
    have hne : l ≠ l' := h.ne'
    simp only [hl, ite_false, hne, h, true_and, one_mul, Fin.prod_univ_three, mem_own]
    by_cases hS : l ∈ S <;> by_cases hS' : l' ∈ S <;> simp [hS, hS']

theorem invCount_add (S : Finset (Fin m)) :
    (∑ l : Fin m, ∑ l' : Fin m, if l' < l ∧ l ∈ S ∧ l' ∉ S then 1 else 0) + invCount S =
      S.card * (m - S.card) := by
  rw [invCount, ← sum_add_distrib]
  have h : ∀ i j : Fin m, ((if j < i ∧ i ∈ S ∧ j ∉ S then 1 else 0) +
      (if i ∈ S ∧ j ∉ S ∧ i < j then 1 else 0) : ℕ) = if i ∈ S ∧ j ∉ S then 1 else 0 :=
    fun i j => by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, true_and, and_true,
        not_true_eq_false, not_false_eq_true, and_false, false_and, ite_false, add_zero]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · exact absurd hi hj
      · simp [h, not_lt.mpr h.le]
  rw [sum_congr rfl fun i _ => sum_add_distrib.symm]
  simp only [h]
  have h2 : ∀ i : Fin m, (∑ j : Fin m, if i ∈ S ∧ j ∉ S then 1 else 0) =
      if i ∈ S then m - S.card else 0 := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ite_true]
      rw [sum_boole, show (univ.filter fun j : Fin m => j ∉ S) = Sᶜ from by ext; simp,
        card_compl, Fintype.card_fin, Nat.cast_id]
    · simp [hi]
  simp only [h2]
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]

/-- **The sign of the reference shuffle**: `(-1)^(m + |S| (m - |S|)) (-1)^{inv S}`. -/
theorem ownSign_eq (S : Finset (Fin m)) :
    ∏ x ∈ ownLex S, ∏ y ∈ (ownLex S)ᶜ, (if x < y then (1 : ℤˣ) else -1) =
      (-1) ^ (m + S.card * (m - S.card)) * (-1) ^ invCount S := by
  set φ := (finProdFinEquiv : Fin m × Fin 3 ≃ Fin (m * 3))
  have hmem : ∀ p, φ p ∈ ownLex S ↔ p ∈ own S := fun p => by
    simp [ownLex, φ]
  have e1 : ∏ x ∈ ownLex S, ∏ y ∈ (ownLex S)ᶜ, (if x < y then (1 : ℤˣ) else -1) =
      ∏ p : Fin m × Fin 3, ∏ q : Fin m × Fin 3, (if p ∈ own S ∧ q ∉ own S then
        (if φ p < φ q then (1 : ℤˣ) else -1) else 1) := by
    have hu : ∀ (A : Finset (Fin (m * 3))) (g : Fin (m * 3) → ℤˣ),
        ∏ x ∈ A, g x = ∏ x, if x ∈ A then g x else 1 := fun A g => by
      rw [prod_ite_mem, univ_inter]
    rw [hu, ← φ.prod_comp]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p ∈ own S
    · simp only [(hmem p).mpr hp, ite_true]
      rw [hu, ← φ.prod_comp]
      refine prod_congr rfl fun q _ => ?_
      simp only [mem_compl, hmem, hp, true_and]
    · have hp' : φ p ∉ ownLex S := fun h => hp ((hmem p).mp h)
      simp only [hp', ite_false]
      exact (prod_eq_one fun q _ => by simp [hp]).symm
  rw [e1]
  simp only [Fintype.prod_prod_type]
  rw [prod_congr rfl fun l _ => prod_comm]
  simp only [φ, prod_own_block, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, prod_const,
    card_univ, Fintype.card_fin]
  have hc : ∀ l : Fin m, ∏ l' : Fin m, (if l' < l ∧ l ∈ S ∧ l' ∉ S then (-1 : ℤˣ) else 1) =
      (-1) ^ (∑ l' : Fin m, if l' < l ∧ l ∈ S ∧ l' ∉ S then 1 else 0) := fun l => by
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun l' _ => by split_ifs <;> simp
  simp only [hc, prod_pow_eq_pow_sum]
  have hadd := invCount_add S
  have hinv : ((-1 : ℤˣ) ^ invCount S) * (-1) ^ invCount S = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [pow_add, mul_assoc]
  congr 1
  rw [← hadd, pow_add, mul_assoc, hinv, mul_one]

end Own

end TopComb.MassPartition
