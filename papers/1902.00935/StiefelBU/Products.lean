module

public import TopComb.Index.Products.Ramos
public import TopComb.Index.Products.Hopf

@[expose] public section

/-!
# Ramos's recursion and consequences for products of spheres

The coefficient forms of Lemma 2.4, Theorem 2.5 and Remarks 2.6–2.9 of arXiv:1902.00935.
The invariant in these statements is the coefficient of the top monomial in the Euler
polynomial over `ZMod 2`.
-/

noncomputable section

open Finset TopComb TopComb.Examples TopComb.Products

namespace StiefelBU

/-- Lemma 2.4, second sentence, of arXiv:1902.00935 for the coefficient invariant. -/
theorem lemma_2_4 {k : ℕ} {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (χ : ι → Finset (Fin k)) (_hdim : Fintype.card ι = ∑ i, n i)
    (h : ramosParity n χ = 1) (F : (∀ i, Sphere (n i)) → ι → ℝ)
    (hF : Continuous F)
    (heq : ∀ x i j,
      F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  exists_zero_of_ramosParity n χ h F hF heq

/-- Theorem 2.5 of arXiv:1902.00935: the recursion for the coefficient invariant, with
terms with zero sphere dimension contributing zero. -/
theorem theorem_2_5 {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (c : Finset (Fin k)) :
    ramosParity n (Fin.snoc χ c) =
      ∑ i ∈ c.filter (fun i => n i ≠ 0),
        ramosParity (Function.update n i (n i - 1)) χ :=
  ramosParity_snoc n χ c

/-- Remark 2.6 of arXiv:1902.00935: a zero-dimensional final factor is removed by restricting
the characters to the other generators. -/
theorem remark_2_6_zero {k : ℕ} {ι : Type*} [Fintype ι]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin (k + 1))) :
    ramosParity (Fin.snoc n 0) χ =
      ramosParity n (fun j => restrictCharacter (χ j)) :=
  ramosParity_zero_factor n χ

/-- Remark 2.6 of arXiv:1902.00935: the one-dimensional generator has parity one. -/
theorem remark_2_6_one :
    ramosParity (fun _ : Fin 1 => 1) (fun _ : Fin 1 => ({0} : Finset (Fin 1))) = 1 := by
  have h : Finsupp.single (0 : Fin 1) 1 =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 1 => 1) := by
    apply Finsupp.ext
    intro i
    fin_cases i
    simp
  simp [ramosParity, MvPolynomial.coeff_X, h]

/-- The intermediate-value consequence in Remark 2.6 of arXiv:1902.00935. -/
theorem remark_2_6_ivt (F : C(Sphere 1, EuclideanSpace ℝ (Fin 1)))
    (hF : ∀ x, F (-x) = -F x) : ∃ x, F x = 0 :=
  oddSphere_zero F hF

/-- Equation (2) in Remark 2.7 of arXiv:1902.00935, for the coefficient invariant. -/
theorem remark_2_7_eq {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : 0 < n i) :
    ramosParity n (Fin.snoc χ {i}) =
      ramosParity (Function.update n i (n i - 1)) χ :=
  ramosParity_snoc_singleton n χ i (Nat.ne_of_gt hi)

/-- Equation (2) in Remark 2.7 of arXiv:1902.00935 at a zero sphere dimension, with the
zero-term convention of the recursion. -/
theorem remark_2_7_zero {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : n i = 0) :
    ramosParity n (Fin.snoc χ {i}) = 0 :=
  ramosParity_snoc_singleton_zero n χ i hi

/-- The parity value in Remark 2.7 of arXiv:1902.00935. -/
theorem remark_2_7_one {k : ℕ} (n : Fin k → ℕ) :
    ramosParity n (fun p : Σ i : Fin k, Fin (n i) => ({p.1} : Finset (Fin k))) = 1 :=
  ramosParity_singletons n

/-- The Dzedzej–Idzik–Izydorek consequence in Remark 2.7 of arXiv:1902.00935. -/
theorem remark_2_7_dii {k : ℕ} (n : Fin k → ℕ)
    (F : (∀ i, Sphere (n i)) → (Σ i : Fin k, Fin (n i)) → ℝ) (hF : Continuous F)
    (heq : ∀ x i j,
      F (Function.update x i (-x i)) j = (if i = j.1 then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  exists_zero_of_ramosParity n (fun p : Σ i : Fin k, Fin (n i) => {p.1})
    (remark_2_7_one n) F hF
    (fun x i j => by simpa only [mem_singleton] using heq x i j)

/-- Equation (3) in Remark 2.8 of arXiv:1902.00935, including its zero-exponent convention. -/
theorem remark_2_8_rec {N : ℕ} (p q : ℕ) (χ : Fin N → Finset (Fin 2)) :
    ramosParity ![p, q] (Fin.snoc χ univ) =
      (if p = 0 then 0 else ramosParity ![p - 1, q] χ) +
      (if q = 0 then 0 else ramosParity ![p, q - 1] χ) := by
  have h0 : Function.update ![p, q] 0 (p - 1) = ![p - 1, q] := by
    ext i
    fin_cases i <;> simp
  have h1 : Function.update ![p, q] 1 (q - 1) = ![p, q - 1] := by
    ext i
    fin_cases i <;> simp
  rw [ramosParity_snoc, sum_filter, Fin.sum_univ_two]
  simp [h0, h1]

/-- The binomial formula in Remark 2.8 of arXiv:1902.00935. -/
theorem remark_2_8_binomial (p q : ℕ) :
    ramosParity ![p, q] (fun _ : Fin (p + q) => (univ : Finset (Fin 2))) =
      ((p + q).choose p : ZMod 2) := by
  have hchar : twoChars (p + q) 0 0 =
      (fun _ : Fin (p + q) => (univ : Finset (Fin 2))) := by
    simp [twoChars, Fin.append_right_nil]
  rw [ramosParity_eq_choiceCount, ← hchar,
    choiceCount_two (by omega) (Nat.zero_le _) (Nat.zero_le _), Nat.sub_zero]

/-- Remark 2.8 of arXiv:1902.00935: the coefficient is one exactly for an odd binomial
coefficient, equivalently for disjoint nonzero binary digits. -/
theorem remark_2_8 (p q : ℕ) :
    (ramosParity ![p, q] (fun _ : Fin (p + q) => (univ : Finset (Fin 2))) = 1 ↔
      Odd ((p + q).choose p)) ∧
    (Odd ((p + q).choose p) ↔ DisjointBits p q) := by
  exact ⟨by rw [remark_2_8_binomial, ZMod.natCast_eq_one_iff_odd],
    odd_choose_iff_disjointBits p q⟩

/-- Remark 2.9 of arXiv:1902.00935: the Mani-Levitska–Vrećica–Živaljević parity value. -/
theorem remark_2_9 (t : ℕ) :
    ramosParity ![3 * 2 ^ t - 1, 3 * 2 ^ t - 2]
      (twoChars (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1)) = 1 := by
  have hpos := Nat.two_pow_pos t
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, Nat.mul_comm]
  have hd : 3 * 2 ^ t - 1 + (3 * 2 ^ t - 2) =
      2 ^ (t + 1) - 1 + (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) := by omega
  have hb : 2 ^ (t + 1) - 1 ≤ 3 * 2 ^ t - 1 := by omega
  have hc : 2 ^ (t + 1) - 1 ≤ 3 * 2 ^ t - 2 := by omega
  rw [ramosParity_eq_choiceCount, choiceCount_two hd hb hc]
  have hsub : 3 * 2 ^ t - 1 - (2 ^ (t + 1) - 1) = 2 ^ t := by omega
  have hsum : 2 ^ (t + 1) - 1 = 2 ^ t + (2 ^ t - 1) := by omega
  rw [hsub, hsum, ZMod.natCast_eq_one_iff_odd, odd_choose_iff_disjointBits]
  exact (disjointBits_of_lt_pow_dvd (by omega : 2 ^ t - 1 < 2 ^ t) (dvd_refl _)).symm

/-- The Mani-Levitska–Vrećica–Živaljević zero theorem in Remark 2.9 of arXiv:1902.00935. -/
theorem remark_2_9_mlvz (t : ℕ)
    (F : (∀ i, Sphere (![3 * 2 ^ t - 1, 3 * 2 ^ t - 2] i)) →
      Fin ((2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1)) → ℝ)
    (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j =
      (if i ∈ twoChars (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1) j
        then -1 else 1) * F x j) : ∃ x, F x = 0 :=
  exists_zero_of_ramosParity _ _ (remark_2_9 t) F hF heq

end StiefelBU
