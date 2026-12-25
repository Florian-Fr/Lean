module

public import TopComb.InvariantTheory.Unitriangular
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# The unitriangular group is a Sylow subgroup of the general linear group

Let `F` be a finite field with `q` elements and characteristic `p`. The group of lower triangular
`m × m` matrices with ones on the diagonal has order `q^{m(m-1)/2}` (`card_lowerUnitriangular`) and
index `∏_{i=1}^m (q^i - 1)` in `GL_m(F)` (`index_lowerUnitriangular`). It is therefore a Sylow
`p`-subgroup (`lowerSylow`). These facts are used in Section 7.2 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration
spaces mod 2*, arXiv:2004.12350, for `F = 𝔽₂`.
-/

noncomputable section

open Finset

namespace TopComb.InvariantTheory

variable (F : Type*) [Field F]

/-- A lower unitriangular matrix is determined by its entries below the diagonal, which are
arbitrary. -/
def lowerEntriesEquiv (ι : Type*) [Fintype ι] [LinearOrder ι] :
    lowerUnitriangular ι F ≃ ((j : ι) → {i // j < i} → F) :=
  Equiv.ofBijective (fun g j i => (g.1 : Matrix ι ι F) i j) (by
    constructor
    · intro g h hgh
      refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [g.2.2 i j hij, h.2.2 i j hij]
      · rw [g.2.1 i, h.2.1 i]
      · exact congrFun (congrFun hgh j) ⟨i, hij⟩
    · intro c
      obtain ⟨g, hg, h⟩ := exists_mem_lowerUnitriangular
        (Matrix.of fun i j => if i = j then 1 else if h : j < i then c j ⟨i, h⟩ else 0)
        (fun i => by simp) fun i j hij => by simp [hij.ne, hij.not_gt]
      refine ⟨⟨g, hg⟩, funext fun j => funext fun i => ?_⟩
      have h1 : (i : ι) ≠ j := i.2.ne'
      simp [h, h1, i.2])

variable [Fintype F]

/-- The order of the lower unitriangular group is `q^{0 + 1 + ⋯ + (m-1)}`. -/
theorem card_lowerUnitriangular (m : ℕ) :
    Nat.card (lowerUnitriangular (Fin m) F) = Fintype.card F ^ (m * (m - 1) / 2) := by
  rw [Nat.card_congr (lowerEntriesEquiv F (Fin m)), Nat.card_pi, ← sum_range_id,
    ← prod_pow_eq_pow_sum, ← Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ i)]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  have h : Fintype.card {i // j < i} = (Fin.revPerm j : ℕ) := by
    rw [Fintype.card_subtype, Fin.revPerm_apply, Fin.val_rev]
    have : univ.filter (j < ·) = Finset.Ioi j := by ext; simp
    rw [this, Fin.card_Ioi]
    omega
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h]

private theorem card_GL_eq (m : ℕ) : Nat.card (GL (Fin m) F) =
    Fintype.card F ^ (m * (m - 1) / 2) * ∏ i ∈ range m, (Fintype.card F ^ (i + 1) - 1) := by
  rw [Matrix.card_GL_field, ← prod_range_reflect, ← sum_range_id, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, Fin.prod_univ_eq_prod_range
      (fun i => Fintype.card F ^ m - Fintype.card F ^ i)]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [Nat.mul_sub, mul_one, ← pow_add]
  congr 2
  omega

/-- The index of the lower unitriangular group in the general linear group is
`(q - 1)(q² - 1) ⋯ (q^m - 1)`. -/
theorem index_lowerUnitriangular (m : ℕ) :
    (lowerUnitriangular (Fin m) F).index = ∏ i ∈ range m, (Fintype.card F ^ (i + 1) - 1) := by
  have h := (lowerUnitriangular (Fin m) F).card_mul_index
  rw [card_GL_eq, card_lowerUnitriangular] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) h

/-- **The group of lower triangular matrices with ones on the diagonal is a Sylow `p`-subgroup** of
the general linear group over a finite field of characteristic `p`. -/
def lowerSylow (p m : ℕ) [hp : Fact p.Prime] [CharP F p] : Sylow p (GL (Fin m) F) :=
  IsPGroup.toSylow (P := lowerUnitriangular (Fin m) F)
    (by
      obtain ⟨k, -, hk⟩ := FiniteField.card F p
      refine IsPGroup.of_card (n := k * (m * (m - 1) / 2)) ?_
      rw [card_lowerUnitriangular, hk, pow_mul])
    (by
      rw [index_lowerUnitriangular, hp.out.prime.dvd_finsetProd_iff]
      rintro ⟨i, -, hi⟩
      obtain ⟨k, -, hk⟩ := FiniteField.card F p
      have h1 : p ∣ Fintype.card F ^ (i + 1) :=
        dvd_pow (hk ▸ dvd_pow_self p k.ne_zero) (Nat.succ_ne_zero i)
      have h2 : 1 ≤ Fintype.card F ^ (i + 1) := Nat.one_le_pow _ _ Fintype.card_pos
      have h3 := (Nat.dvd_sub_iff_right h2 h1).1 hi
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3))

@[simp]
theorem coe_lowerSylow (p m : ℕ) [Fact p.Prime] [CharP F p] :
    (lowerSylow F p m : Subgroup (GL (Fin m) F)) = lowerUnitriangular (Fin m) F := rfl

end TopComb.InvariantTheory
