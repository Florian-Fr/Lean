module

public import TopComb.CechBorel.ProjectiveStructure
public import TopComb.CechBorel.DualityBases

/-!
# Cohomology rings of lens spaces

Let `k` be a field, `a ∈ Ȟ¹(X; k)` and `b ∈ Ȟ²(X; k)`.

* `Cech.IsLensPair r s a b`: the ring `Ȟ^*(X; k)` is `k[a, b]/(a², b^r, a b^s)`, in the form of the
  three relations and the basis `bʲ` (`j < r`), `a bʲ` (`j < s`).
* `Cech.IsLensPair.finrank_eq`, `Cech.IsLensPair.sum_finrank_even`,
  `Cech.IsLensPair.sum_finrank_odd`: the ranks; the even part has rank `r` and the odd part has
  rank `s`.
* `Cech.exists_isLensPair`: if `Ȟ^*(X; k)` is not zero and is spanned by the products `bʲ`, `a bʲ`,
  where `a² = 0` and `b` is nilpotent, then it is of this form with `1 ≤ r` and `s ≤ r`.

For `r = s = n + 1` this is the cohomology ring mod `p` of the lens space `S²ⁿ⁺¹/ℤ_p`, `p` odd, and
for `r = n + 1`, `s = n` that of its `2n`-skeleton (Bredon, *Introduction to Compact Transformation
Groups*, Exercises VII.8 and VII.9, p. 429).
-/

@[expose] public section

noncomputable section

open Module DirectSum

universe u

namespace TopComb.Cech

variable {k : Type} [Field k] {X : Type u} [TopologicalSpace X]

/-- The products `bʲ` (`j < r`) and `a bʲ` (`j < s`) for `a ∈ Ȟ¹(X; k)` and `b ∈ Ȟ²(X; k)`. -/
def lensMonomial (r s : ℕ) (a : CohomologyGroup k X 1) (b : CohomologyGroup k X 2) :
    Fin r ⊕ Fin s → CohomologyRing k X :=
  Sum.elim (fun j => of (CohomologyGroup k X) 2 b ^ (j : ℕ))
    fun j => of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 2 b ^ (j : ℕ)

/-- The degrees `2j` of `bʲ` and `2j + 1` of `a bʲ`. -/
def lensDegree (r s : ℕ) : Fin r ⊕ Fin s → ℕ := Sum.elim (fun j => 2 * (j : ℕ)) fun j => 2 * j + 1

theorem injective_lensDegree (r s : ℕ) : Function.Injective (lensDegree r s) := by
  rintro (i | i) (j | j) h <;> simp only [lensDegree, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem sum_lensDegree_even (r s i : ℕ) :
    (∑ j, if lensDegree r s j = 2 * i then 1 else 0) = if i < r then 1 else 0 := by
  have h1 : (∑ j : Fin r, if lensDegree r s (Sum.inl j) = 2 * i then 1 else 0) =
      ∑ j : Fin r, if (j : ℕ) = i then 1 else 0 := Finset.sum_congr rfl fun j _ =>
    ite_congr (propext (mul_right_inj' two_ne_zero)) (fun _ => rfl) fun _ => rfl
  rw [Fintype.sum_sum_type, h1, Fin.sum_univ_eq_sum_range (fun j => if j = i then 1 else 0),
    Finset.sum_ite_eq', Finset.sum_eq_zero (fun j _ => ite_eq_right (by
      simp only [lensDegree, Sum.elim_inr]
      omega)), add_zero]
  simp only [Finset.mem_range]

theorem sum_lensDegree_odd (r s i : ℕ) :
    (∑ j, if lensDegree r s j = 2 * i + 1 then 1 else 0) = if i < s then 1 else 0 := by
  have h1 : (∑ j : Fin s, if lensDegree r s (Sum.inr j) = 2 * i + 1 then 1 else 0) =
      ∑ j : Fin s, if (j : ℕ) = i then 1 else 0 := Finset.sum_congr rfl fun j _ =>
    ite_congr (propext ((add_left_inj 1).trans (mul_right_inj' two_ne_zero))) (fun _ => rfl)
      fun _ => rfl
  rw [Fintype.sum_sum_type, h1, Fin.sum_univ_eq_sum_range (fun j => if j = i then 1 else 0),
    Finset.sum_ite_eq', Finset.sum_eq_zero (fun j _ => ite_eq_right (by
      simp only [lensDegree, Sum.elim_inl]
      omega)), zero_add]
  simp only [Finset.mem_range]

theorem sum_range_ite_lt {r N : ℕ} (hN : r ≤ N) :
    (∑ i ∈ Finset.range N, if i < r then 1 else 0) = r := by
  rw [Finset.sum_boole, show (Finset.range N).filter (· < r) = Finset.range r by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega, Finset.card_range, Nat.cast_id]

/-- The powers of a class of degree two are homogeneous. -/
theorem exists_of_eq_pow (b : CohomologyGroup k X 2) (j : ℕ) :
    ∃ e, of (CohomologyGroup k X) 2 b ^ j = of (CohomologyGroup k X) (2 * j) e := by
  induction j with
  | zero => exact ⟨one PUnit.{1} X k, by rw [pow_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨ringCup rfl e b, by rw [pow_succ, he, of_mul_of_eq]⟩

theorem exists_of_eq_lensMonomial {r s : ℕ} (a : CohomologyGroup k X 1) (b : CohomologyGroup k X 2)
    (j : Fin r ⊕ Fin s) : ∃ e, lensMonomial r s a b j =
      of (CohomologyGroup k X) (lensDegree r s j) e := by
  rcases j with j | j
  · exact exists_of_eq_pow b j
  · obtain ⟨e, he⟩ := exists_of_eq_pow b j
    exact ⟨ringCup (add_comm 1 (2 * (j : ℕ))) a e, (congrArg _ he).trans (of_mul_of_eq _ a e)⟩

theorem degreePart_lensMonomial {r s : ℕ} (a : CohomologyGroup k X 1) (b : CohomologyGroup k X 2)
    (j : Fin r ⊕ Fin s) : degreePart k _ (lensDegree r s j) (lensMonomial r s a b j) =
      lensMonomial r s a b j := by
  obtain ⟨e, he⟩ := exists_of_eq_lensMonomial a b j
  rw [he, degreePart_of_same]

/-- **The cohomology ring `k[a, b]/(a², b^r, a b^s)`** with `deg a = 1` and `deg b = 2`: the classes
`a` and `b` satisfy the three relations and the products `bʲ` for `j < r` and `a bʲ` for `j < s` are
a basis of `Ȟ^*(X; k)`. -/
structure IsLensPair (r s : ℕ) (a : CohomologyGroup k X 1) (b : CohomologyGroup k X 2) : Prop where
  /-- The relation `a² = 0`. -/
  sq_eq_zero : of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 1 a = 0
  /-- The relation `b^r = 0`. -/
  pow_eq_zero : of (CohomologyGroup k X) 2 b ^ r = 0
  /-- The relation `a b^s = 0`. -/
  mul_pow_eq_zero : of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 2 b ^ s = 0
  /-- The basis. -/
  bijective : Function.Bijective fun c : Fin r ⊕ Fin s → k => ∑ j, c j • lensMonomial r s a b j

namespace IsLensPair

variable {r s : ℕ} {a : CohomologyGroup k X 1} {b : CohomologyGroup k X 2}
  (h : IsLensPair r s a b)

include h

/-- **The ranks of the cohomology groups**: the number of products `bʲ`, `a bʲ` of degree `i`. -/
theorem finrank_eq (i : ℕ) : FiniteDimensional k (CohomologyGroup k X i) ∧
    finrank k (CohomologyGroup k X i) = ∑ j, if lensDegree r s j = i then 1 else 0 :=
  finrank_of_homogeneous_basis (degreePart_lensMonomial a b) h.bijective i

theorem finrank_even (i : ℕ) :
    finrank k (CohomologyGroup k X (2 * i)) = if i < r then 1 else 0 :=
  (h.finrank_eq _).2.trans (sum_lensDegree_even r s i)

theorem finrank_odd (i : ℕ) :
    finrank k (CohomologyGroup k X (2 * i + 1)) = if i < s then 1 else 0 :=
  (h.finrank_eq _).2.trans (sum_lensDegree_odd r s i)

/-- The even part has rank `r`. -/
theorem sum_finrank_even {N : ℕ} (hN : r ≤ N) :
    ∑ i ∈ Finset.range N, finrank k (CohomologyGroup k X (2 * i)) = r := by
  simp only [h.finrank_even]
  exact sum_range_ite_lt hN

/-- The odd part has rank `s`. -/
theorem sum_finrank_odd {N : ℕ} (hN : s ≤ N) :
    ∑ i ∈ Finset.range N, finrank k (CohomologyGroup k X (2 * i + 1)) = s := by
  simp only [h.finrank_odd]
  exact sum_range_ite_lt hN

/-- The cohomology vanishes in the degrees `≥ 2 max (r, s)`. -/
theorem subsingleton {i N : ℕ} (hr : r ≤ N) (hs : s ≤ N) (hi : 2 * N ≤ i) :
    Subsingleton (CohomologyGroup k X i) := by
  have := (h.finrank_eq i).1
  refine (finrank_zero_iff (R := k)).1 ?_
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [h.finrank_even, ite_eq_right (by omega)]
  · rw [h.finrank_odd, ite_eq_right (by omega)]

end IsLensPair

/-- **Rings spanned by the products `bʲ` and `a bʲ`**: if `Ȟ^*(X; k) ≠ 0` is spanned by these
products, `a² = 0` and `b` is nilpotent, then it is `k[a, b]/(a², b^r, a b^s)` for numbers
`r ≥ 1` and `s ≤ r`. -/
theorem exists_isLensPair [Nontrivial (CohomologyRing k X)] {a : CohomologyGroup k X 1}
    {b : CohomologyGroup k X 2}
    (ha : of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 1 a = 0)
    (hb : IsNilpotent (of (CohomologyGroup k X) 2 b))
    (hspan : ∀ x, x ∈ Submodule.span k (Set.range (fun j : ℕ => of (CohomologyGroup k X) 2 b ^ j) ∪
      Set.range fun j : ℕ => of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 2 b ^ j)) :
    ∃ r s, 1 ≤ r ∧ s ≤ r ∧ IsLensPair r s a b := by
  classical
  have hb' : ∃ j, of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 2 b ^ j = 0 :=
    hb.imp fun j hj => by rw [hj, mul_zero]
  have hr := Nat.find_spec hb
  have hs := Nat.find_spec hb'
  refine ⟨Nat.find hb, Nat.find hb', ?_, Nat.find_min' hb' (by rw [hr, mul_zero]),
    ha, hr, hs, ?_, fun x => ?_⟩
  · refine Nat.one_le_iff_ne_zero.2 fun h0 => one_ne_zero (α := CohomologyRing k X) ?_
    rw [← hr, h0, pow_zero]
  · refine LinearMap.ker_eq_bot (f := Fintype.linearCombination k
      (lensMonomial (Nat.find hb) (Nat.find hb') a b)) |>.1 (LinearMap.ker_eq_bot'.2 fun c hc => ?_)
    funext i
    have h1 := degreePart_sum_homogeneous (degreePart_lensMonomial a b) c (lensDegree _ _ i)
    rw [show ∑ j, c j • lensMonomial (Nat.find hb) (Nat.find hb') a b j = 0 from hc, map_zero,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [ite_eq_right fun h => hj (injective_lensDegree _ _ h), zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl] at h1
    refine (smul_eq_zero.1 h1.symm).resolve_right ?_
    rcases i with i | i
    · exact Nat.find_min hb i.2
    · exact Nat.find_min hb' i.2
  · have hle : Submodule.span k (Set.range (fun j : ℕ => of (CohomologyGroup k X) 2 b ^ j) ∪
        Set.range fun j : ℕ => of (CohomologyGroup k X) 1 a * of (CohomologyGroup k X) 2 b ^ j) ≤
          LinearMap.range (Fintype.linearCombination k
            (lensMonomial (Nat.find hb) (Nat.find hb') a b)) := by
      rw [Fintype.range_linearCombination, Submodule.span_le]
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · by_cases hj : j < Nat.find hb
        · exact Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩
        · dsimp only
          rw [← Nat.add_sub_of_le (not_lt.1 hj), pow_add, hr, zero_mul]
          exact zero_mem _
      · by_cases hj : j < Nat.find hb'
        · exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
        · dsimp only
          rw [← Nat.add_sub_of_le (not_lt.1 hj), pow_add, ← mul_assoc, hs, zero_mul]
          exact zero_mem _
    exact hle (hspan x)

end TopComb.Cech
