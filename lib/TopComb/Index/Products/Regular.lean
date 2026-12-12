module

public import TopComb.Index.Products.Ideal
public import TopComb.Combinatorics.MLVZ

@[expose] public section

/-!
# Products of spheres and the regular representation of `(ℤ/2)^k`

The group `(ℤ/2)^k` acts on `ℝ^{(ℤ/2)^k}` by translation of the coordinates. The sum-zero
subspace is the reduced regular representation `U_k`, the target of the test maps for mass
partitions by hyperplanes (P. Mani-Levitska, S. Vrećica, R. Živaljević, *Topology and
Combinatorics of Partitions of Masses by Hyperplanes*, arXiv:math/0310377; P. V. M. Blagojević,
G. M. Ziegler, *The ideal-valued index for a dihedral group action, and mass partition by two
hyperplanes*, arXiv:0704.1943). The Walsh transform `walsh y S = ∑_β (-1)^{∑_{i ∈ S} βᵢ} y_β`
splits it into the nontrivial characters: translation by the basis vector `eᵢ` multiplies
`walsh y S` by `-1` if `i ∈ S` and by `1` otherwise (`walsh_translate`), and a vector with sum
zero and vanishing transform at every `S ≠ ∅` is zero (`eq_zero_of_walsh`). The Euler class of
`U_k` is therefore the product `D_k` of all nonzero linear forms (`Dickson.nonzeroForms`).

* `exists_zero_regular`: equivariant maps from `∏ S^{nᵢ}` to `j` copies of `U_k` plus some
  character coordinates have a zero if `D_k^j · ∏ₘ ∑_{i ∈ ψ m} uᵢ ∉ ⟨u_i^{n_i+1}⟩`.
* `admissibleOdd_iff_not_mem_span`: for `n = (d, …, d)` the condition for `D_k^j` alone is
  `Dickson.AdmissibleOdd k j d`.
* `exists_zero_regular_of_admissibleOdd`: the topological statement behind the bound
  `Δ(j, k) ≤ d` of arXiv:math/0310377, for maps `(S^d)^k → U_k^{⊕j}`;
  `exists_zero_regular_mlvz`: its case `j = 2^t + r`, `d = 2^{t+k-1} + r`.
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb.Products

/-- The sign `(-1)^a` of `a ∈ ℤ/2`. -/
def walshSign (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

theorem walshSign_zero : walshSign 0 = 1 := by
  simp [walshSign]

theorem walshSign_one : walshSign 1 = -1 := by
  simp [walshSign]

theorem walshSign_add (a b : ZMod 2) : walshSign (a + b) = walshSign a * walshSign b := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [walshSign_zero, walshSign_one, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- Adding `1` changes the sign. -/
theorem walshSign_add_one (a : ZMod 2) : walshSign (a + 1) = -walshSign a := by
  rw [walshSign_add, walshSign_one, mul_neg_one]

/-- Distinct elements of `ZMod 2` have opposite signs. -/
theorem walshSign_ne (a b : ZMod 2) (h : a ≠ b) : walshSign a = -walshSign b := by
  have hab : a = b + 1 := by
    have h2 : ∀ c d : ZMod 2, c ≠ d → c = d + 1 := by decide
    exact h2 a b h
  rw [hab, walshSign_add_one]

theorem walshSign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    walshSign (∑ i ∈ s, f i) = ∏ i ∈ s, walshSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [walshSign]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, walshSign_add, ih]

/-- The Walsh transform of `y : (ℤ/2)^k → ℝ` at the character with support `S`:
`∑_β (-1)^{∑_{i ∈ S} βᵢ} y_β`. -/
def walsh {k : ℕ} (y : (Fin k → ZMod 2) → ℝ) (S : Finset (Fin k)) : ℝ :=
  ∑ β, walshSign (∑ i ∈ S, β i) * y β

theorem walsh_empty {k : ℕ} (y : (Fin k → ZMod 2) → ℝ) : walsh y ∅ = ∑ β, y β := by
  simp [walsh, walshSign]

/-- Translation by the basis vector `eᵢ` multiplies the Walsh coefficient at `S` by the value of
the character `S` at `eᵢ`. -/
theorem walsh_translate {k : ℕ} (y : (Fin k → ZMod 2) → ℝ) (i : Fin k) (S : Finset (Fin k)) :
    walsh (fun β => y (β + Pi.single i 1)) S = (if i ∈ S then -1 else 1) * walsh y S := by
  have hself : (Pi.single i 1 : Fin k → ZMod 2) + Pi.single i 1 = 0 := by
    rw [← Pi.single_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  rw [walsh, ← Fintype.sum_equiv (Equiv.addRight (Pi.single i 1 : Fin k → ZMod 2)) _ _
    fun _ => rfl, walsh, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  simp only [Equiv.coe_addRight, add_assoc, hself, add_zero, Pi.add_apply, sum_add_distrib,
    walshSign_add, sum_pi_single']
  split_ifs
  · rw [walshSign_one]; ring
  · rw [walshSign_zero]; ring

/-- Orthogonality: `∑_S (-1)^{∑_{i ∈ S} δᵢ}` is `2^k` for `δ = 0` and `0` otherwise. -/
theorem sum_walshSign {k : ℕ} (δ : Fin k → ZMod 2) :
    ∑ S : Finset (Fin k), walshSign (∑ i ∈ S, δ i) = if δ = 0 then 2 ^ k else 0 := by
  simp_rw [walshSign_sum]
  rw [← powerset_univ, ← prod_one_add]
  split_ifs with h
  · simp [h, walshSign, show (1 : ℝ) + 1 = 2 by norm_num]
  · obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    refine prod_eq_zero (mem_univ i) ?_
    have : δ i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
    simp [this, walshSign]

/-- Walsh inversion: `∑_S (-1)^{∑_{i ∈ S} γᵢ} walsh y S = 2^k y_γ`. -/
theorem sum_walshSign_mul_walsh {k : ℕ} (y : (Fin k → ZMod 2) → ℝ) (γ : Fin k → ZMod 2) :
    ∑ S, walshSign (∑ i ∈ S, γ i) * walsh y S = 2 ^ k * y γ := by
  simp_rw [walsh, mul_sum]
  rw [sum_comm]
  have (β : Fin k → ZMod 2) : ∑ S : Finset (Fin k),
      walshSign (∑ i ∈ S, γ i) * (walshSign (∑ i ∈ S, β i) * y β) =
        (if β + γ = 0 then 2 ^ k else 0) * y β := by
    rw [← sum_walshSign, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    simp only [Pi.add_apply, sum_add_distrib, walshSign_add]
    ring
  simp_rw [this]
  have hγ (β : Fin k → ZMod 2) : β + γ = 0 ↔ β = γ := by
    rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  simp [hγ]

/-- A vector with sum zero whose Walsh transform vanishes at every nonempty `S` is zero. -/
theorem eq_zero_of_walsh {k : ℕ} {y : (Fin k → ZMod 2) → ℝ} (hsum : ∑ β, y β = 0)
    (h : ∀ S : Finset (Fin k), S.Nonempty → walsh y S = 0) : y = 0 := by
  have h' (S : Finset (Fin k)) : walsh y S = 0 := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [walsh_empty, hsum]
    · exact h S hS
  funext γ
  have := sum_walshSign_mul_walsh y γ
  simp only [h', mul_zero, sum_const_zero] at this
  simpa using this.symm

/-- **Products of spheres and the regular representation.** Let generator `i` of `(ℤ/2)^k` act
antipodally on the factor `S^{nᵢ}` of `∏ S^{nᵢ}`, by translation by `eᵢ` on the coordinates of
`j` copies of `ℝ^{(ℤ/2)^k}`, and by the characters `ψ m` on `M` further coordinates. If
`D_k^j · ∏ₘ ∑_{i ∈ ψ m} uᵢ ∉ ⟨u_i^{n_i+1}⟩` in `𝔽₂[u₀, …, u_{k-1}]`, then every pair of
continuous equivariant maps `F`, `G`, the copies of `F` having coordinate sum zero (values in
the reduced regular representation `U_k`), has a common zero. This is the Fadell–Husseini
criterion (E. Fadell, S. Husseini, 1988) for the target `U_k^{⊕j} ⊕ ⨁ₘ ℝ_{ψ m}`, as used in
arXiv:math/0310377 and in the proof of Theorem 4.1 of arXiv:2210.15423. -/
theorem exists_zero_regular {k j M : ℕ} (n : Fin k → ℕ) (ψ : Fin M → Finset (Fin k))
    (hFH : (Dickson.nonzeroForms k ^ j * ∏ m, ∑ i ∈ ψ m, X i) ∉
      Ideal.span (Set.range fun i => X i ^ (n i + 1)))
    (F : (∀ i, Examples.Sphere (n i)) → Fin j → (Fin k → ZMod 2) → ℝ)
    (G : (∀ i, Examples.Sphere (n i)) → Fin M → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hGeq : ∀ x i m, G (Function.update x i (-x i)) m = (if i ∈ ψ m then -1 else 1) * G x m) :
    ∃ x, F x = 0 ∧ G x = 0 := by
  let ι := (Fin j × {S : Finset (Fin k) // S.Nonempty}) ⊕ Fin M
  let χ : ι → Finset (Fin k) := Sum.elim (fun p => p.2.1) ψ
  let Φ (x : ∀ i, Examples.Sphere (n i)) : ι → ℝ :=
    Sum.elim (fun p => walsh (F x p.1) p.2.1) (G x)
  have hprod : (∏ p, ∑ i ∈ χ p, (X i : MvPolynomial (Fin k) (ZMod 2))) =
      Dickson.nonzeroForms k ^ j * ∏ m, ∑ i ∈ ψ m, X i := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Dickson.nonzeroForms_eq_prod,
      ← prod_subtype_eq_prod_filter]
    simp [χ, prod_const]
  have hΦ : Continuous Φ := by
    refine continuous_pi fun p => ?_
    rcases p with ⟨l, S⟩ | m
    · exact continuous_finsetSum _ fun β _ =>
        continuous_const.mul ((continuous_apply β).comp ((continuous_apply l).comp hF))
    · exact (continuous_apply m).comp hG
  have hΦeq : ∀ x i p, Φ (Function.update x i (-x i)) p = (if i ∈ χ p then -1 else 1) * Φ x p := by
    intro x i p
    rcases p with ⟨l, S⟩ | m
    · simp only [Φ, χ, Sum.elim_inl]
      rw [show F (Function.update x i (-x i)) l = fun β => F x l (β + Pi.single i 1) from
        funext (hFeq x i l)]
      exact walsh_translate _ _ _
    · exact hGeq x i m
  obtain ⟨x, hx⟩ := exists_zero_of_not_mem_span n χ (hprod ▸ hFH) Φ hΦ hΦeq
  refine ⟨x, funext fun l => eq_zero_of_walsh (hsum x l) fun S hS => ?_, funext fun m => ?_⟩
  · exact congrFun hx (Sum.inl (l, ⟨S, hS⟩))
  · exact congrFun hx (Sum.inr m)

/-- For exponents bounded by `d`, the parity condition for `D_k^j` alone is
`Dickson.AdmissibleOdd k j d`. -/
theorem admissibleOdd_iff_not_mem_span (k j d : ℕ) :
    Dickson.AdmissibleOdd k j d ↔
      Dickson.nonzeroForms k ^ j ∉ Ideal.span (Set.range fun i : Fin k => X i ^ (d + 1)) := by
  rw [not_mem_span_X_pow_iff (fun _ => d)]
  have h2 : ∀ c : ZMod 2, c = 1 ↔ c ≠ 0 := by decide
  simp only [Dickson.AdmissibleOdd, h2]

/-- **The Mani-Levitska–Vrećica–Živaljević criterion.** If `D_k^j` has a monomial with odd
coefficient whose exponents are at most `d` (`Dickson.AdmissibleOdd k j d`), then every
continuous map `(S^d)^k → U_k^{⊕j}` that is equivariant for the coordinatewise antipodal actions
and the translation action has a zero. This is the topological part of the bound
`Δ(j, k) ≤ d` of arXiv:math/0310377. -/
theorem exists_zero_regular_of_admissibleOdd {k j d : ℕ} (h : Dickson.AdmissibleOdd k j d)
    (F : (Fin k → Examples.Sphere d) → Fin j → (Fin k → ZMod 2) → ℝ) (hF : Continuous F)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1)) :
    ∃ x, F x = 0 := by
  have hFH : (Dickson.nonzeroForms k ^ j * ∏ m : Fin 0, ∑ i ∈ Fin.elim0 m, X i) ∉
      Ideal.span (Set.range fun i : Fin k => X i ^ (d + 1)) := by
    rw [Fin.prod_univ_zero, mul_one]
    exact (admissibleOdd_iff_not_mem_span k j d).mp h
  obtain ⟨x, hx, -⟩ := exists_zero_regular (fun _ => d) Fin.elim0 hFH F (fun _ => Fin.elim0)
    hF continuous_const hsum hFeq (fun _ _ m => m.elim0)
  exact ⟨x, hx⟩

/-- **The Mani-Levitska–Vrećica–Živaljević bound, topological part.** For `j = 2^t + r` with
`r < 2^t` and `d = 2^{t+k-1} + r`, every continuous map `(S^d)^k → U_k^{⊕j}` that is equivariant
for the coordinatewise antipodal actions and the translation action has a zero. This is the
topological part of `Δ(2^t + r, k) ≤ 2^{t+k-1} + r` (arXiv:math/0310377; Theorem 3.2 of
arXiv:1502.02975), with the parity condition `Dickson.admissibleOdd_mlvz`. -/
theorem exists_zero_regular_mlvz {k t r : ℕ} (hr : r < 2 ^ t)
    (F : (Fin k → Examples.Sphere (2 ^ (t + k - 1) + r)) → Fin (2 ^ t + r) →
      (Fin k → ZMod 2) → ℝ) (hF : Continuous F)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1)) :
    ∃ x, F x = 0 :=
  exists_zero_regular_of_admissibleOdd (Dickson.admissibleOdd_mlvz hr) F hF hsum hFeq

end TopComb.Products
