module

public import TopComb.CechBorel.OddPrimeExclusion

/-!
# Actions of groups of odd prime order on cohomology products of two spheres

Let a group `G` of odd prime order `p` act on a finitistic space `X` with the cohomology ring of
`Sⁿ × Sᵐ`, `0 ≤ n ≤ m`, `0 < m`, coefficients in `ℤ_p`, with a fixed point. The cohomology of the
fixed point set is determined up to a few cases (`CechBorel.fixedPoints_sphereProduct`): Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.9.1 (p. 416), except for its last
assertion.

If `X` is not totally nonhomologous to zero, then the total rank of the fixed point set is at most
three, and the Euler characteristic, the nonzero products of `TopComb.CechBorel.OddPrimeTransfer`
and, for `n` odd and `m` even, `TopComb.CechBorel.OddPrimeExclusion` leave the cases (5)–(7).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb.CechBorel

open TopComb.Cech OddPrime

variable {p : ℕ} [Fact p.Prime]

/-- **Spaces of rank one in even degrees and rank one in odd degrees** are cohomology spheres of odd
dimension. -/
theorem exists_sphere_of_ranks {Y : Type u} [TopologicalSpace Y] [Nonempty Y] {K : ℕ}
    [hfin : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i)]
    (hK : ∀ i, 2 * K ≤ i → Subsingleton (CohomologyGroup (ZMod p) Y i))
    (he : evenRank (cohomologyRank p Y) K = 1) (ho : oddRank (cohomologyRank p Y) K = 1) :
    ∃ q, Odd q ∧ IsModCohomologySphere p Y q := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · exact absurd he zero_ne_one
    · omega⟩
  obtain ⟨q, hq, h⟩ := exists_isModCohomologySphere p (Y := Y) (N := 2 * K + 1) hfin
    (fun i hi => hK i (by omega)) (by
      have := sum_range_eq_evenRank_add_oddRank (cohomologyRank p Y) (K + 1)
      rw [he, ho] at this
      exact this)
  refine ⟨q, ?_, h⟩
  by_contra hq'
  have hz : ∀ i, Odd i → cohomologyRank p Y i = 0 := fun i hi => by
    have := (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Y i)).symm.trans (h i)
    have e : cohomologyRank p Y i = (if i = 0 then 1 else 0) + if i = q then 1 else 0 := by
      exact_mod_cast this
    rw [e, ite_eq_right (by rintro rfl; exact absurd hi (by decide)),
      ite_eq_right (by rintro rfl; exact hq' hi)]
  have : oddRank (cohomologyRank p Y) (K + 1) = 0 :=
    Finset.sum_eq_zero fun i _ => hz _ (odd_two_mul_add_one i)
  omega

variable {G : Type} [Group G] (hG : Nat.card G = p) (hp : p ≠ 2) {X : Type u} [TopologicalSpace X]
  [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : Finitistic X)
  {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)

include hG hp hX hnm hm in
/-- **Theorem VII.9.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 416), without
its last assertion: let `X` be a finitistic space with the cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`,
`0 < m`, coefficients in `ℤ_p`, `p` odd, and let a group of order `p` act on `X` with fixed point
set `F ≠ ∅`. Then one of the following holds.

1. `F ∼ S^q × S^r` with `n − q ≥ 0` even and `m − r ≥ 0` even.
2. `F ∼ P³(q)` with `n`, `m`, `q` even and `q < n`.
3. `F ∼ point + P²(q)` with `n`, `m`, `q` even and `q < n`.
4. `F ∼ S^q + S^r`, where `n`, `m`, `q`, `r` are even and `q, r ≤ m`, or `n` is even, `m`, `q`, `r`
   are odd and `q, r ≤ m`, or `m` is even, `n`, `q`, `r` are odd and `q, r ≤ n`.
5. `F ∼ S^q` with `n` even, `m` odd and `q` odd.
6. `F ∼ point + S^q` with `n = m` odd, `q` even, `q < n` and `p = 3`.
7. `F ∼ P²(q)` with `n = m` odd, `q` even, `q < n` and `p = 3`. -/
theorem fixedPoints_sphereProduct (h : IsCohomologySphereProduct (ZMod p) X n m)
    [Nonempty (MulAction.fixedPoints G X)] :
    (∃ q ≤ n, ∃ r ≤ m, Even (n - q) ∧ Even (m - r) ∧
      IsCohomologySphereProduct (ZMod p) (MulAction.fixedPoints G X) q r) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (MulAction.fixedPoints G X) 3 q) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧
        IsCohomologyProjectiveSpace (ZMod p) D 2 q) ∨
    (∃ q r, ((Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
        (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n)) ∧
      ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ IsModCohomologySphere p D q ∧
        IsModCohomologySphere p ↥Dᶜ r) ∨
    (Even n ∧ Odd m ∧ ∃ q, Odd q ∧ IsModCohomologySphere p (MulAction.fixedPoints G X) q) ∨
    (p = 3 ∧ n = m ∧ Odd n ∧ ∃ q < n, Even q ∧ ∃ D : Set (MulAction.fixedPoints G X),
      IsClopen D ∧ IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsModCohomologySphere p D q) ∨
    (p = 3 ∧ n = m ∧ Odd n ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (MulAction.fixedPoints G X) 2 q) := by
  by_cases hT : TotallyNonhomologous (G := G) p (∅ : Set X)
  · rcases sphereProduct_of_totallyNonhomologous hG hp hX hnm hm h hT with h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]
  refine .inr (.inr (.inr (.inr ?_)))
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  set K := n + m + 1 with hKdef
  have hK := fun i (hi : 2 * K ≤ i) => hN i (by omega)
  have hK' := fun i (hi : 2 * K ≤ i) => hV i (by omega)
  -- the ranks of the fixed point set in even and odd degrees
  have hr3 : totalRank (ZMod p) (MulAction.fixedPoints G X) (n + m) ≤ 3 := by
    have h₁ := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).2 0
    rw [← Finset.range_eq_Ico] at h₁
    have h₂ : totalRank (ZMod p) (MulAction.fixedPoints G X) (n + m) ≤ 4 :=
      h₁.trans_eq h.totalRank_eq
    have h₃ : totalRank (ZMod p) (MulAction.fixedPoints G X) (n + m) ≠ 4 := fun h4 =>
      hT ((sum_finrank_fixed_eq_iff p hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX (n + m)
        hN).1 (h4.trans h.totalRank_eq.symm))
    omega
  have hreq := totalRank_eq_evenRank_add_oddRank (p := p) (K := K) (by omega) hV
  have hchi := evenRank_sub_oddRank_dvd hG hX hK hK'
  have hX' := h.evenRank_eq (K := K) (by omega)
  have h0F : ∀ i, Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i) ↔
      cohomologyRank p (MulAction.fixedPoints G X) i = 0 := fun i =>
    (finrank_zero_iff (R := ZMod p)).symm
  have he1 : 1 ≤ evenRank (cohomologyRank p (MulAction.fixedPoints G X)) K := by
    refine le_trans (Nat.one_le_iff_ne_zero.2 fun h' => ?_)
      (le_evenRank _ (by omega : 0 < 2 * K) Even.zero)
    have := (h0F 0).2 h'
    exact one_ne_zero_of_nonempty (k := ZMod p) (Y := MulAction.fixedPoints G X)
      (Subsingleton.elim _ _)
  set e := evenRank (cohomologyRank p (MulAction.fixedPoints G X)) K with he
  set o := oddRank (cohomologyRank p (MulAction.fixedPoints G X)) K with ho
  rw [hreq] at hr3
  rw [hX'.1, hX'.2] at hchi
  have hconst : finrank (ZMod p) (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) 0) = 1 →
      ∀ v : CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) 0,
        ∃ c : ZMod p, c • one PUnit.{1} _ (ZMod p) = v := fun h' v => by
    obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one h' v
    exact ⟨c, hc.symm⟩
  -- spheres of odd dimension are excluded by nonzero products of odd degree `n`
  have hsph : ∀ k, Odd n → HasNonzeroProducts p G X n k → e = 1 → o = 1 → False :=
    fun k hn hP he' ho' => by
      obtain ⟨q, hq, hS⟩ := exists_sphere_of_ranks hK' he' ho'
      have hq0 : q ≠ 0 := by rintro rfl; exact absurd hq (by decide)
      refine hP.false_of_sphere hG (hconst ?_) hq (fun i hi hiq => (h0F i).2 ?_) (.inl hn)
      · rw [IsModCohomologySphere.finrank_eq hS, ite_eq_left rfl, ite_eq_right hq0.symm]
      · exact (IsModCohomologySphere.finrank_eq hS i).trans (by
          rw [ite_eq_right hi, ite_eq_right hiq])
  have hprime := (Fact.out : p.Prime)
  by_cases h0 : ∀ i x, translationDiff p hg X i x = 0
  · have hlt : n < m := hnm.lt_of_ne fun hmn =>
      hT (totallyNonhomologous_of_eq hG hg hnm hm h hmn h0)
    have hT' := smulCohomologyMap_eq_id_of_translationDiff hg h0
    have hle := evenRank_le_of_trivial hG hX hK hK' hp hT'
    have hlo := oddRank_le_of_trivial hG hX hK hK' hp hT'
    rw [← he, hX'.1] at hle
    rw [← ho, hX'.2] at hlo
    rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd m with hm' | hm'
    · -- both dimensions are even
      exfalso
      have hP := hasNonzeroProducts_of_even hG hg hnm hm h hX hp hlt
        ((Nat.even_sub hnm).2 (iff_of_true hm' hn)) h0
      simp only [hn, hm', hn.add hm', ite_true] at hle hlo hchi
      have ho0 : o = 0 := by omega
      have he' : e = 1 := by
        rcases eq_zero_or_of_prime_dvd hprime hp hchi (by omega) (by omega) with h | h <;> omega
      have hz := finrank_of_totalRank_one hf hV (hreq.trans (by rw [he', ho0]))
      exact hP.false_of_sphere hG (hconst ((hz 0).trans (ite_eq_left rfl))) odd_one
        (fun i hi _ => (h0F i).2 ((hz i).trans (ite_eq_right hi)))
        (.inr ((h0F 1).2 ((hz 1).trans (ite_eq_right one_ne_zero))))
    · -- `n` is even and `m` is odd
      have h2 : ¬Even m := Nat.not_even_iff_odd.2 hm'
      simp only [hn, h2, Nat.not_even_iff_odd.2 (hn.add_odd hm'), ite_true, ite_false]
        at hle hlo hchi
      have he' : e = 1 ∧ o = 1 := by
        rcases eq_zero_or_of_prime_dvd hprime hp hchi (by omega) (by omega) with h | h <;> omega
      exact .inl ⟨hn, hm', exists_sphere_of_ranks hK' he'.1 he'.2⟩
    · exact absurd (totallyNonhomologous_of_odd_of_even hG hg hp hnm hn hm' h h0) hT
    · -- both dimensions are odd
      exfalso
      have h2 : ¬Even m := Nat.not_even_iff_odd.2 hm'
      have h1 : ¬Even n := Nat.not_even_iff_odd.2 hn
      have hP := hasNonzeroProducts_of_even hG hg hnm hm h hX hp hlt
        ((Nat.even_sub hnm).2 (iff_of_false h2 h1)) h0
      simp only [h1, h2, hn.add_odd hm', ite_true, ite_false] at hle hlo hchi
      have he' : e = 1 ∧ o = 1 := by
        rcases eq_zero_or_of_prime_dvd hprime hp hchi (by omega) (by omega) with h | h <;> omega
      exact hsph _ hn hP he'.1 he'.2
  · push Not at h0
    obtain ⟨rfl, hn, hP⟩ := hasNonzeroProducts_of_translationDiff hG hg hnm hm h hX hp h0
    have h1 : ¬Even n := Nat.not_even_iff_odd.2 hn
    simp only [h1, hn.add_odd hn, ite_true, ite_false] at hchi
    rcases eq_zero_or_of_prime_dvd hprime hp hchi (by omega) (by omega) with h' | ⟨hp3, h'⟩
    · exact (hsph _ hn hP (by omega) (by omega)).elim
    · have ho0 : o = 0 := by omega
      have hodd : ∀ i, Odd i → cohomologyRank p (MulAction.fixedPoints G X) i = 0 := fun i hi => by
        by_cases hiK : i < 2 * K
        · exact Nat.le_zero.1 ((le_oddRank _ hiK hi).trans_eq ho0)
        · exact (h0F i).1 (hK' i (by omega))
      rcases hP.cases_of_even hG hV hn (hn.add_odd odd_one) (fun i hi => (h0F i).2 (hodd i hi))
        (hreq.trans (by omega)) with h | h
      · exact .inr (.inr ⟨hp3, rfl, hn, h⟩)
      · exact .inr (.inl ⟨hp3, rfl, hn, h⟩)

end TopComb.CechBorel
