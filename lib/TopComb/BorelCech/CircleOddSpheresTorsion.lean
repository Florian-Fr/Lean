module

public import TopComb.BorelCech.CircleLocalization
public import TopComb.CechBorel.ProjectiveIntegral
public import TopComb.Cech.RationalCoefficients

/-!
# Circle actions without `p`-torsion

Let the circle act on the compact Hausdorff space `Y` with fixed set `F`, let the groups
`Ȟⁿ(Y; ℤ)` be finitely generated and let `p` be a prime.

* `TopComb.BorelCech.tsum_rank_fixed_circle_le`: `∑ rk Ȟⁱ(F) ≤ ∑ rk Ȟⁱ(Y)` over a field of
  characteristic zero;
* `TopComb.BorelCech.finite_cohomology_circle_int`: the groups `Ȟⁿ_G(Y; ℤ)` are finitely
  generated;
* `TopComb.BorelCech.circle_torsion_free_and_totallyNonhomologous`: if
  `∑ rk Ȟⁱ(Y; ℤ_p) ≤ ∑ rk Ȟⁱ(F; ℚ) < ∞`, then `Ȟ^*(Y; ℤ)` has no `p`-torsion and `Y` is totally
  nonhomologous to zero in `Y_G` for the coefficients `ℤ_p`.

These are the steps of the proof of Theorem VII.10.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 423–424, that compare the ranks.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules

universe u v

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Ranks

variable {X : Type u} [TopologicalSpace X] {A : Set X} {n : ℕ} (p : ℕ) [Fact p.Prime]
  [Module.Finite ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{u} n)]
  [Module.Finite (ZMod p) (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n)]

/-- **The coefficient sequence in one degree**: `Ȟⁿ(X, A; ℤ)/p` is a subgroup of
`Ȟⁿ(X, A; ℤ_p)`, so its order `p^{rk Ȟⁿ(X, A; ℤ)} |Ȟⁿ(X, A; ℤ)[p]|` is at most
`p^{dim Ȟⁿ(X, A; ℤ_p)}`. -/
theorem pow_finrank_int_mul_card_le :
    p ^ Module.finrank ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{u} n) *
        Nat.card (nsmulAddMonoidHom (α := Cech.cohomology PUnit.{1} X A intCoeff.{u} n) p).ker ≤
      p ^ Module.finrank (ZMod p)
        (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n) := by
  have : Finite (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n) :=
    Module.finite_of_finite (ZMod p)
  rw [← index_range_nsmul_eq_pow_finrank_mul _ p (Fact.out : p.Prime).ne_zero]
  have h : (nsmulAddMonoidHom (α := Cech.cohomology PUnit.{1} X A intCoeff.{u} n) p).range =
      (reduceHom p A n).ker := by
    ext x
    exact (reduceHom_eq_zero_iff p x).symm
  rw [h, AddSubgroup.index_ker]
  have h₁ := Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n)
  rw [Nat.card_zmod] at h₁
  rw [← h₁]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- **The integral rank is at most the rank modulo `p`**, in one degree. -/
theorem finrank_int_le_mod : Module.finrank ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{u} n) ≤
    Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n) ∧
      (Module.finrank ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{u} n) =
        Module.finrank (ZMod p)
          (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) n) →
        ∀ x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n, p • x = 0 → x = 0) := by
  have h := pow_finrank_int_mul_card_le (X := X) (A := A) (n := n) p
  obtain ⟨t, ht⟩ := exists_card_ker_nsmul_eq_pow
    (Cech.cohomology PUnit.{1} X A intCoeff.{u} n) p
  rw [ht, ← pow_add, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h
  refine ⟨by omega, fun h₁ x hx => ?_⟩
  rw [show t = 0 by omega, pow_zero, AddSubgroup.card_eq_one, AddSubgroup.eq_bot_iff_forall] at ht
  exact ht x hx

end Ranks

section Circle

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y] [T2Space Y]

/-- **The rank inequality for circle actions** in characteristic zero, without a condition on the
orbit types: `∑ rk Ȟⁱ(F, A ∩ F) ≤ ∑ rk Ȟⁱ(X, A)` (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.10.9, p. 163, for the total ranks). -/
theorem tsum_rank_fixed_circle_le [ParacompactSpace Y]
    (hB : Finitistic (orbitRel.Quotient Circle Y)) {A : SubMulAction Circle Y}
    (hA : IsClosed (A : Set Y)) {K : Type v} [Field K] [Algebra ℚ K] (M : ModuleCat.{v} K) :
    ∑' i, rankENat K (Cech.cohomology PUnit.{1} (CechBorel.fixedSub Circle Y)
        (Subtype.val ⁻¹' (A : Set Y)) M i) ≤
      ∑' i, rankENat K (Cech.cohomology PUnit.{1} Y (A : Set Y) M i) := by
  by_cases hsum : ∑' i, rankENat K (Cech.cohomology PUnit.{1} Y (A : Set Y) M i) < ⊤
  swap
  · rw [not_lt_top_iff.1 hsum]
    exact le_top
  have hF : IsClosed (CechBorel.fixedSub Circle Y : Set Y) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hsum
  have hX : ∀ i, m < i → Subsingleton (Cech.cohomology PUnit.{1} Y (A : Set Y) M i) := fun i hi =>
    rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 (hm i hi.le))
  have hX' := subsingleton_fixed_of_vanishing hB hA M hX
  have hT := totallyNonhomologous_of_trivial (CechBorel.fixedSub_smul (G := Circle) (X := Y))
    (Subtype.val ⁻¹' (A : Set Y)) M
  have hAF : IsClosed (traceSub A (CechBorel.fixedSub Circle Y) :
      Set (CechBorel.fixedSub Circle Y)) := hA.preimage continuous_subtype_val
  have hr : ∀ f : ℕ → ℕ∞, (∀ i, m < i → f i = 0) →
      ∑' i, f i = ∑ i ∈ Finset.range (m + 1), f i := fun f hf =>
    tsum_eq_sum fun i hi => hf i (by simpa using hi)
  have hF := (isGysinSequence_circle hAF M).rankENat_eq_residueSum hT
  rw [hr _ fun i hi => have := hX' i hi; rankENat_eq_zero,
    hr _ fun i hi => have := hX i hi; rankENat_eq_zero]
  refine le_trans ?_ ((isGysinSequence_circle hA M).sum_rankENat_le (r := m + 1) (by omega) hX)
  refine le_of_eq ?_
  calc _ = ∑ i ∈ Finset.range (m + 1 + 2), rankENat K (Cech.cohomology PUnit.{1}
        (CechBorel.fixedSub Circle Y) (Subtype.val ⁻¹' (A : Set Y)) M i) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        have := hX' i (by simpa using hi)
        exact rankENat_eq_zero
    _ = _ := by
        rw [← sum_residueSum _ two_pos]
        exact Finset.sum_congr rfl fun j _ => (hF (m + 1 + j)).symm.trans
          (rankENat_congr (LinearEquiv.ofBijective _
            (bijective_fixedRestriction_circle hB hA M hX (by omega)))).symm

/-- **Finite generation of the equivariant cohomology**: if the groups `Ȟⁱ(Y; ℤ)` are finitely
generated, so are the groups `Ȟⁿ_G(Y; ℤ)`, by the Gysin sequence. -/
theorem finite_cohomology_circle_int [ParacompactSpace Y]
    (h : ∀ n, Module.Finite ℤ (Cech.cohomology PUnit.{1} Y ∅ intCoeff.{0} n)) (n : ℕ) :
    Module.Finite ℤ (cohomology Circle Y ∅ intCoeff.{0} n) := by
  have S := isGysinSequence_circle (A := (⊥ : SubMulAction Circle Y)) isClosed_empty intCoeff.{0}
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := h n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact Module.Finite.of_injective _ (S.injective_π n hn)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := ih i (by omega)
      exact Cech.module_finite_of_exact (S.exact_t_π rfl)

/-- Finite sums in `ℕ∞` with `f ≤ g` and `∑ g ≤ ∑ f < ∞` have equal terms. -/
theorem eq_of_tsum_le {f g : ℕ → ℕ∞} (hfg : ∀ i, f i ≤ g i) (h : ∑' i, g i ≤ ∑' i, f i)
    (hf : ∑' i, g i < ⊤) (i : ℕ) : f i = g i := by
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hf
  have hm' : ∀ i ≥ m, f i = 0 := fun i hi => le_antisymm ((hfg i).trans (hm i hi).le) bot_le
  by_cases hi : i < m
  · have hr : ∀ f : ℕ → ℕ∞, (∀ i ≥ m, f i = 0) → ∑' i, f i = ∑ i ∈ Finset.range m, f i :=
      fun f hf => tsum_eq_sum fun i hi => hf i (by simpa using hi)
    have hg : ∀ i, g i ≠ ⊤ := fun i => ((le_tsum g i).trans_lt hf).ne
    have hf' : ∀ i, f i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hg i) (hfg i)
    lift f to ℕ → ℕ using hf'
    lift g to ℕ → ℕ using hg
    rw [hr _ hm, hr _ hm'] at h
    norm_cast at h
    have h₁ := (Finset.sum_eq_sum_iff_of_le (s := Finset.range m) (f := f) (g := g) fun i _ =>
      Nat.cast_le.1 (hfg i)).1 (le_antisymm (Finset.sum_le_sum fun i _ => Nat.cast_le.1 (hfg i)) h)
    exact congrArg _ (h₁ i (Finset.mem_range.2 hi))
  · rw [hm i (not_lt.1 hi), hm' i (not_lt.1 hi)]

/-- **The integral rank and the rank modulo `p`** in `ℕ∞`, in one degree. -/
theorem rankENat_rat_le_mod (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [CompactSpace X]
    (A : Set X) (n : ℕ) [Module.Finite ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{0} n)] :
    rankENat ℚ (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} ℚ) n) ≤
      rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} (ZMod p)) n) ∧
    (rankENat ℚ (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} ℚ) n) =
      rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} (ZMod p)) n) →
        ∀ x : Cech.cohomology PUnit.{1} X A intCoeff.{0} n, p • x = 0 → x = 0) := by
  have h₀ : rankENat ℚ (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} ℚ) n) =
      (Module.finrank ℤ (Cech.cohomology PUnit.{1} X A intCoeff.{0} n) : ℕ∞) := by
    rw [rankENat, rank_rat_eq_rank_int, ← Module.finrank_eq_rank]
    simp
  rw [h₀]
  by_cases h : rankENat (ZMod p)
    (Cech.cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} (ZMod p)) n) < ⊤
  · have := finiteDimensional_of_rankENat_lt_top h
    rw [rankENat_eq_finrank, Nat.cast_le, Nat.cast_inj]
    exact finrank_int_le_mod p
  · rw [not_lt_top_iff.1 h]
    exact ⟨le_top, fun h => absurd h (ENat.natCast_ne_top _)⟩

/-- **No torsion and total nonhomology to zero from the ranks** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 423–424). Let the circle act on the compact Hausdorff space `Y` with
fixed set `F`, let the groups `Ȟⁿ(Y; ℤ)` be finitely generated, and let
`∑ rk Ȟⁱ(Y; ℤ_p) ≤ ∑ rk Ȟⁱ(F; ℚ)`, the left side being finite. Then `Ȟ^*(Y; ℤ)` has no
`p`-torsion, and `Y` is totally nonhomologous to zero in `Y_G` for the coefficients `ℤ_p`.

The proof compares, in every degree `n`, the ranks of `Ȟⁿ_G(Y; ℚ)`, `Ȟⁿ_G(Y; ℤ)` and
`Ȟⁿ_G(Y; ℤ_p)`; these are cohomology groups of a compact space `S^{2N+1} ×_G Y`. -/
theorem circle_torsion_free_and_totallyNonhomologous [CompactSpace Y] (p : ℕ) [Fact p.Prime]
    (hfg : ∀ n, Module.Finite ℤ (Cech.cohomology PUnit.{1} Y ∅ intCoeff.{0} n))
    (hfin : ∑' i, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) < ⊤)
    (hle : ∑' i, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) ≤
      ∑' i, rankENat ℚ (Cech.CohomologyGroup ℚ (CechBorel.fixedSub Circle Y) i)) :
    (∀ n (x : Cech.CohomologyGroup ℤ Y n), p • x = 0 → x = 0) ∧
      TotallyNonhomologous Circle (∅ : Set Y) (Smith.fieldCoeff.{0, 0} (ZMod p)) := by
  have hB : Finitistic (orbitRel.Quotient Circle Y) := finitistic_of_compactSpace
  have h₁ := tsum_rank_fixed_circle_le (A := (⊥ : SubMulAction Circle Y)) hB isClosed_empty
    (Smith.fieldCoeff.{0, 0} ℚ)
  have h₂ : ∀ i, rankENat ℚ (Cech.CohomologyGroup ℚ Y i) ≤
      rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) := fun i =>
    (rankENat_rat_le_mod p Y ∅ i).1
  have h₃ : ∀ i, rankENat ℚ (Cech.CohomologyGroup ℚ Y i) =
      rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) :=
    eq_of_tsum_le h₂ (hle.trans h₁) hfin
  refine ⟨fun i => (rankENat_rat_le_mod p Y ∅ i).2 (h₃ i), ?_⟩
  have hsum : ∑' i, rankENat ℚ (Cech.CohomologyGroup ℚ Y i) < ⊤ :=
    (tsum_congr h₃).trans_lt hfin
  have hT : TotallyNonhomologous Circle (∅ : Set Y) (Smith.fieldCoeff.{0, 0} ℚ) :=
    (tsum_rankENat_fixed_circle_eq_iff (A := (⊥ : SubMulAction Circle Y)) hB isClosed_empty
      (Smith.fieldCoeff.{0, 0} ℚ) hsum).1 (le_antisymm (((tsum_congr h₃).le).trans hle) h₁)
  have hfd : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i) := fun i =>
    finiteDimensional_of_rankENat_lt_top ((le_tsum (fun i => rankENat (ZMod p)
      (Cech.CohomologyGroup (ZMod p) Y i)) i).trans_lt hfin)
  refine (rankENat_circle_eq_iff (A := (⊥ : SubMulAction Circle Y)) isClosed_empty
    (Smith.fieldCoeff.{0, 0} (ZMod p)) hfd).1 fun n => le_antisymm
      (rankENat_circle_le (A := (⊥ : SubMulAction Circle Y)) isClosed_empty _ n) ?_
  have h₄ : residueSum 2 (fun i => rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) Y i)) n =
      rankENat ℚ (cohomology Circle Y ∅ (Smith.fieldCoeff.{0, 0} ℚ) n) :=
    (congrArg (fun f => residueSum 2 f n) (funext h₃).symm).trans
      ((isGysinSequence_circle (A := (⊥ : SubMulAction Circle Y)) isClosed_empty
        (Smith.fieldCoeff.{0, 0} ℚ)).rankENat_eq_residueSum hT n).symm
  refine h₄.le.trans ?_
  -- the comparison in the compact space `S^{2n+3} ×_G Y`
  have hA : IsClosed ((⊥ : SubMulAction Circle Y) : Set Y) := isClosed_empty
  have hf : Module.Finite ℤ (cohomologyOver Circle (CircleStages.Sphere (n + 2)) Y ∅
      intCoeff.{0} n) :=
    have := finite_cohomology_circle_int hfg n
    Module.Finite.equiv (sphereStageEquiv hA intCoeff.{0} n.lt_succ_self)
  have : CompactSpace (CircleStages.Sphere (n + 2)) := inferInstance
  refine (rankENat_congr (sphereStageEquiv hA (Smith.fieldCoeff.{0, 0} ℚ) n.lt_succ_self)).le.trans
    ((rankENat_rat_le_mod p _ _ n).1.trans
      (rankENat_congr (sphereStageEquiv hA (Smith.fieldCoeff.{0, 0} (ZMod p))
        n.lt_succ_self)).symm.le)

end Circle

end TopComb.BorelCech
