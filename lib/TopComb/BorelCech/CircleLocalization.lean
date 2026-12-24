module

public import TopComb.BorelCech.CircleVanishing

/-!
# Equivariant cohomology and fixed points of circle actions

Let the circle act on a paracompact Hausdorff space `X` with finitistic orbit space, let `F` be the
fixed set and `A ⊆ X` closed and invariant. The coefficients `M` are a module over a `ℚ`-algebra.

* `BorelCech.subsingleton_orbit_of_vanishing`, `BorelCech.subsingleton_fixed_of_vanishing`: if
  `Ȟⁱ(X, A; M) = 0` for `i > n`, then `Ȟⁱ(X*, A* ∪ F; M) = 0` for `i ≥ n` and
  `Ȟⁱ(F, A ∩ F; M) = 0` for `i > n`.
* `BorelCech.bijective_fixedRestriction_circle`: if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
  `j^* : Ȟᵏ_G(X, A; M) → Ȟᵏ_G(F, A ∩ F; M)` is an isomorphism for `k > n`.
* `BorelCech.injective_fixedRestriction_circle`: if moreover `(X, A)` is totally nonhomologous to
  zero, `j^*` is a monomorphism in all degrees (Bredon, *Introduction to Compact Transformation
  Groups*, Theorem VII.1.5, p. 374).
* `BorelCech.tsum_rankENat_fixed_circle_eq_iff`: over a field, `∑ rk Ȟⁱ(X, A) = ∑ rk Ȟⁱ(F, A ∩ F)`
  if and only if `(X, A)` is totally nonhomologous to zero (Bredon, *Introduction to Compact
  Transformation Groups*, Theorem VII.1.6, p. 374).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  Pointwise

universe v

namespace TopComb.BorelCech

section Circle

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X]
  (hB : Finitistic (orbitRel.Quotient Circle X)) {A : SubMulAction Circle X}
  (hA : IsClosed (A : Set X))

section Ring

variable {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)

include hB hA

/-- **The orbit space of the pair in large degrees**: if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
`Ȟⁱ(X*, A* ∪ F; M) = 0` for `i ≥ n` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition III.10.7, p. 162). -/
theorem subsingleton_orbit_of_vanishing {S : Set X} (hS : (A : Set X) ∪ fixedPoints Circle X = S)
    {n : ℕ} (hX : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i)) (i : ℕ)
    (hi : n ≤ i) : Subsingleton (Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' S) M i) := by
  have := subsingleton_unionFixed_of_vanishing hB hA hS hX hi
  exact (circleOrbitsEquiv hB hA hS M i).injective.subsingleton

/-- **Theorem VII.1.5 for the circle, first part** (Bredon, *Introduction to Compact Transformation
Groups*, p. 374): if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
`j^* : Ȟᵏ_G(X, A; M) → Ȟᵏ_G(F, A ∩ F; M)` is bijective for `k > n`. -/
theorem bijective_fixedRestriction_circle {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i)) {k : ℕ}
    (hk : n < k) : Function.Bijective (fixedRestriction (G := Circle) (A : Set X) M k).hom := by
  have h := subsingleton_orbit_of_vanishing hB hA M rfl hX
  have := h k hk.le
  have := h (k + 1) (by omega)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y =>
    (exact_circleFixed₂ hB hA rfl M k y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨z, rfl⟩ := (exact_circleFixed₁ hB hA rfl M subset_union_left k x).1 hx
  rw [Subsingleton.elim z 0, map_zero]

/-- **The fixed set in large degrees**: if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
`Ȟⁱ(F, A ∩ F; M) = 0` for `i > n` (Bredon, *Introduction to Compact Transformation Groups*,
Proposition III.10.7, p. 162). A class of `F` is the restriction to the fibre of a class of
`Ȟⁱ_G(F, A ∩ F; M) ≅ Ȟⁱ_G(X, A; M)`, and the restriction factors through `Ȟⁱ(X, A; M)`. -/
theorem subsingleton_fixed_of_vanishing {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i)) (i : ℕ)
    (hi : n < i) : Subsingleton (Cech.cohomology PUnit.{1} (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) M i) := by
  refine subsingleton_of_forall_eq 0 fun y => ?_
  have hG := CechBorel.fixedSub_smul (G := Circle) (X := X)
  let e : MilnorJoin Circle := vertexPoint 0 1
  obtain ⟨w, hw⟩ := (bijective_fixedRestriction_circle hB hA M hX hi).2
    ((fromFibre (MilnorJoin Circle) hG (Subtype.val ⁻¹' (A : Set X)) M i).hom y)
  have h₁ := fibreMapOver_fromFibre hG (Subtype.val ⁻¹' (A : Set X)) M e i y
  have := hX i hi
  rw [← hw] at h₁
  refine h₁.symm.trans ((fibreMapOver_naturality (φ := MonoidHom.id Circle) (fun _ _ => rfl) _ _ e
    w).trans ?_)
  rw [Subsingleton.elim ((fibreMapOver _ _ _ _).hom w) 0, map_zero]

/-- **Theorem VII.1.5 for the circle, second part** (Bredon, *Introduction to Compact Transformation
Groups*, p. 374): if `Ȟⁱ(X, A; M) = 0` for large `i` and `(X, A)` is totally nonhomologous to zero,
then `j^* : Ȟᵏ_G(X, A; M) → Ȟᵏ_G(F, A ∩ F; M)` is injective for all `k`. -/
theorem injective_fixedRestriction_circle {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i))
    (hT : TotallyNonhomologous Circle (A : Set X) M) (k : ℕ) :
    Function.Injective (fixedRestriction (G := Circle) (A : Set X) M k).hom := by
  have ht := (isGysinSequence_circle hA M).forall_surjective_iff.1 hT
  have hj := fun k hk => (bijective_fixedRestriction_circle hB hA M hX (k := k) hk).1
  -- descending induction on the degree
  have key : ∀ r k, n < k + 2 * r →
      Function.Injective (fixedRestriction (G := Circle) (A : Set X) M k).hom := by
    intro r
    induction r with
    | zero => exact fun k hk => hj k hk
    | succ r ih =>
      intro k hk
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      refine (injective_iff_map_eq_zero _).1 (ht k (2 + k) rfl) x ?_
      refine (injective_iff_map_eq_zero _).1 (ih (2 + k) (by omega)) _ ?_
      exact (fixedRestriction_act (A : Set X) rfl (circleClass R) x).trans (by rw [hx, map_zero])
  exact key (n + 1) k (by omega)

end Ring

section Field

variable {K : Type v} [Field K] [Algebra ℚ K] (M : ModuleCat.{v} K)

include hB hA

/-- **Theorem VII.1.6 for the circle, (a) ⟺ (c)** (Bredon, *Introduction to Compact Transformation
Groups*, p. 374): if `∑ᵢ rk Ȟⁱ(X, A; M) < ∞`, then `∑ᵢ rk Ȟⁱ(X, A; M) = ∑ᵢ rk Ȟⁱ(F, A ∩ F; M)` if
and only if `(X, A)` is totally nonhomologous to zero. The proof compares the ranks of
`Ȟᵏ_G(X, A; M) ≅ Ȟᵏ_G(F, A ∩ F; M)` in two consecutive large degrees `k`. -/
theorem tsum_rankENat_fixed_circle_eq_iff
    (hsum : ∑' i, rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i) < ⊤) :
    ∑' i, rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i) =
        ∑' i, rankENat K (Cech.cohomology PUnit.{1} (CechBorel.fixedSub Circle X)
          (Subtype.val ⁻¹' (A : Set X)) M i) ↔
      TotallyNonhomologous Circle (A : Set X) M := by
  have hF : IsClosed (CechBorel.fixedSub Circle X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hsum
  have hX : ∀ i, m < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i) := fun i hi =>
    rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 (hm i hi.le))
  have hX' : ∀ i, m < i → Subsingleton (Cech.cohomology PUnit.{1} (CechBorel.fixedSub Circle X)
      (Subtype.val ⁻¹' (A : Set X)) M i) := subsingleton_fixed_of_vanishing hB hA M hX
  have hfd : ∀ i, FiniteDimensional K (Cech.cohomology PUnit.{1} X (A : Set X) M i) := fun i =>
    finiteDimensional_of_rankENat_lt_top ((le_tsum (fun i => rankENat K
      (Cech.cohomology PUnit.{1} X (A : Set X) M i)) i).trans_lt hsum)
  have hT := totallyNonhomologous_of_trivial (CechBorel.fixedSub_smul (G := Circle) (X := X))
    (Subtype.val ⁻¹' (A : Set X)) M
  have hAF : IsClosed (traceSub A (CechBorel.fixedSub Circle X) : Set (CechBorel.fixedSub Circle X))
      :=
    hA.preimage continuous_subtype_val
  have hr : ∀ f : ℕ → ℕ∞, (∀ i, m < i → f i = 0) →
      ∑' i, f i = ∑ i ∈ Finset.range (m + 1), f i := fun f hf =>
    tsum_eq_sum fun i hi => hf i (by simpa using hi)
  refine Iff.trans ?_
    ((isGysinSequence_circle hA M).sum_rankENat_eq_iff hfd (r := m + 1) (by omega) hX)
  rw [hr _ fun i hi => have := hX i hi; rankENat_eq_zero,
    hr _ fun i hi => have := hX' i hi; rankENat_eq_zero, eq_comm]
  refine Eq.congr_left ?_
  have hF := (isGysinSequence_circle hAF M).rankENat_eq_residueSum hT
  calc _ = ∑ i ∈ Finset.range (m + 1 + 2), rankENat K (Cech.cohomology PUnit.{1}
        (CechBorel.fixedSub Circle X) (Subtype.val ⁻¹' (A : Set X)) M i) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        have := hX' i (by simpa using hi)
        exact rankENat_eq_zero
    _ = _ := by
        rw [← sum_residueSum _ two_pos]
        exact Finset.sum_congr rfl fun j _ => (hF (m + 1 + j)).symm.trans
          (rankENat_congr (LinearEquiv.ofBijective _
            (bijective_fixedRestriction_circle hB hA M hX (by omega)))).symm

end Field

end Circle

end TopComb.BorelCech
