module

public import TopComb.Cech.SmithGysinGeneral
public import TopComb.Cech.RationalSpheres

/-!
# Theorem III.10.9 and Corollaries III.10.10, III.10.11 for the circle

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.9 (p. 163) and
Corollaries III.10.10 and III.10.11 (p. 164), for an action of the circle `T` with finitely many
orbit types (finitely many isotropy groups) on a paracompact Hausdorff space `X` with finitistic
orbit space `X*`, `A ⊆ X` closed and invariant, and coefficients `M` over a field `k` of
characteristic `0`. As in the proof of Proposition III.10.7 (p. 162), a cyclic subgroup `μ_N` of
`T` contains the isotropy groups other than `T` (`TopComb.Cech.exists_stabilizer_le_circleRoots`),
the circle acts semifreely on `X/μ_N` (`TopComb.Cech.rootsQuot_semifree`) with the same orbit
space and the same fixed set, and `Ȟ*(X/μ_N, A/μ_N; M) ≅ Ȟ*(X, A; M)`
(`TopComb.Cech.rootsMkCohomologyIso`); the semifree case (`Cech/SmithGysinRank.lean`) applied to
`(X/μ_N, A/μ_N)` gives the results for `(X, A)`.

* `TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite`: the inequality of Theorem III.10.9.
* `TopComb.Cech.cohomologyFG_fixed_orbit_of_rational`,
  `TopComb.Cech.gradedEulerChar_eq_of_finite`: the finite generation and the Euler characteristic
  of Theorem III.10.9.
* `TopComb.Cech.fixed_odd_of_finite`, `TopComb.Cech.fixed_even_of_finite`: Corollary III.10.11.
* `TopComb.Cech.circle_fixed_isRatCohomologySphere`,
  `TopComb.Cech.circle_fixed_isRatCohomologyDisk`: Corollary III.10.10 for the circle.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Pointwise

universe u v w

namespace TopComb

/-- **The Euler characteristic is invariant under isomorphisms in each degree.** -/
theorem gradedEulerChar_congr {k : Type v} [Field k] {V W : ℕ → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] (e : ∀ i, V i ≃ₗ[k] W i) :
    gradedEulerChar k V = gradedEulerChar k W := by
  unfold gradedEulerChar
  congr 1
  funext j
  rw [(e j).finrank_eq]

namespace Cech

section Ranks

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] {N : ℕ} [NeZero N] {k : Type v} [Field k] (M : ModuleCat.{max u v} k)
  {A : Set X}

/-- **The ranks of `Ȟʲ(X*, A* ∪ X^T)` are those for `X/μ_N`.** -/
theorem orbitUnionRank_rootsQuot :
    orbitUnionRank (X := RootsQuot X N) M (A := rootsMk '' A) = orbitUnionRank M (A := A) :=
  funext fun j =>
    (rankENat_congr (rootsQuotOrbitFixedCohomologyIso (N := N) M j A).toLinearEquiv).symm

/-- **The ranks of `Ȟʲ(X^T, A^T)` are those for `X/μ_N`**, for `A` invariant. -/
theorem fixedRank_rootsQuot (hA : ∀ g : Circle, g • A ⊆ A) :
    fixedRank (X := RootsQuot X N) M (A := rootsMk '' A) = fixedRank M (A := A) :=
  funext fun j => rankENat_congr (rootsFixedCohomologyIso (N := N) M j hA).toLinearEquiv

/-- **The ranks of `Ȟʲ(X, A)` are those for `X/μ_N`** in characteristic `0`, for `X`
paracompact and `A` invariant. -/
theorem pairRank_rootsQuot [ParacompactSpace X] [CharZero k] (hA : ∀ g : Circle, g • A ⊆ A) :
    pairRank (X := RootsQuot X N) M (A := rootsMk '' A) = pairRank M (A := A) :=
  funext fun j => rankENat_congr (rootsMkCohomologyIso (N := N) M j hA).toLinearEquiv

end Ranks

section Circle

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] (hB : Finitistic (orbitRel.Quotient Circle X))
  (hfin : (range fun x : X => stabilizer Circle x).Finite)
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  {k : Type v} [Field k] [CharZero k] (M : ModuleCat.{max u v} k)

include hB hfin hA hAc in
/-- **Theorem III.10.9, the inequality** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.10.9, p. 163): let the circle act with finitely many orbit types on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, let `A ⊆ X` be closed and
invariant and let `M` be a module over a field `k` of characteristic `0`. Then
`rk Ȟⁿ⁻¹(X*, A* ∪ X^T) + ∑ᵢ rk Ȟⁿ⁺²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟⁿ⁺²ⁱ(X, A)` in `ℕ∞`, where
`Ȟ⁻¹ = 0`. -/
theorem shiftRank_add_tsum_fixed_le_of_finite (n : ℕ) :
    shiftRank (orbitUnionRank M (A := A)) n + ∑' i, fixedRank M (A := A) (n + 2 * i) ≤
      ∑' i, pairRank M (A := A) (n + 2 * i) := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have h := shiftRank_add_tsum_fixed_le M (rootsQuot_semifree hH)
    (finitistic_rootsQuot_orbit hB) (smul_image_rootsMk_subset hA) (isClosed_image_rootsMk hAc hA) n
  rwa [orbitUnionRank_rootsQuot, fixedRank_rootsQuot M hA, pairRank_rootsQuot M hA] at h

include hB hfin hA hAc in
/-- **Theorem III.10.9 for `n = 0`**: `∑ᵢ rk Ȟ²ⁱ(X^T, A^T) ≤ ∑ᵢ rk Ȟ²ⁱ(X, A)`. -/
theorem tsum_fixed_even_le_of_finite :
    ∑' i, fixedRank M (A := A) (2 * i) ≤ ∑' i, pairRank M (A := A) (2 * i) := by
  have h := shiftRank_add_tsum_fixed_le_of_finite hB hfin hA hAc M 0
  simp only [shiftRank_zero, zero_add] at h
  exact h

include hB hfin hA hAc in
/-- **Theorem III.10.9, finite generation** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.10.9, p. 163): in the setting of
`TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite`, if `Ȟ*(X, A; M)` is finitely generated,
then so are `Ȟ*(X^T, A^T; M)` and `Ȟ*(X*, A*; M)`. -/
theorem cohomologyFG_fixed_orbit_of_rational (h : CohomologyFG X A M) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) M ∧
      CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) M := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  exact cohomologyFG_of_rootsQuot hA hAc hB hH M
    (h.of_linearEquiv fun i => (rootsMkCohomologyIso (N := N) M i hA).symm.toLinearEquiv)

include hB hfin hA hAc in
/-- **Theorem III.10.9, the Euler characteristic** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.9, p. 163): in the setting of
`TopComb.Cech.shiftRank_add_tsum_fixed_le_of_finite`, if `Ȟ*(X, A; M)` is finitely generated,
then `χ(X, A) = χ(X^T, A^T)`. -/
theorem gradedEulerChar_eq_of_finite (h : CohomologyFG X A M) :
    gradedEulerChar k (fun i => cohomology PUnit.{1} X A M i) =
      gradedEulerChar k (fun i =>
        cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i) := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have h' := gradedEulerChar_eq_of_semifree M (rootsQuot_semifree hH)
    (finitistic_rootsQuot_orbit hB) (smul_image_rootsMk_subset hA) (isClosed_image_rootsMk hAc hA)
    (h.of_linearEquiv fun i => (rootsMkCohomologyIso (N := N) M i hA).symm.toLinearEquiv)
  exact (gradedEulerChar_congr fun i => (rootsMkCohomologyIso (N := N) M i hA).symm.toLinearEquiv
    ).trans (h'.trans (gradedEulerChar_congr fun i =>
      (rootsFixedCohomologyIso (N := N) M i hA).toLinearEquiv))

include hB hfin hA hAc in
/-- **Corollary III.10.11, odd degrees** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.10.11, p. 164): let the circle act with finitely many orbit types on a paracompact
Hausdorff space `X` with finitistic orbit space `X*`, let `A ⊆ X` be closed and invariant and let
`M` be a module over a field of characteristic `0`. If `Ȟʲ(X, A; M) = 0` for all odd `j`, then
`Ȟʲ(X^T, A^T; M) = 0` for all odd `j` and `∑ rk Ȟʲ(X^T, A^T; M) = ∑ rk Ȟʲ(X, A; M)` in `ℕ∞`. -/
theorem fixed_odd_of_finite (hX : ∀ j, Odd j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Odd j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, fixedRank M (A := A) j = ∑' j, pairRank M (A := A) j := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  obtain ⟨h₁, h₂⟩ := fixed_odd_of_semifree M (rootsQuot_semifree hH)
    (finitistic_rootsQuot_orbit hB) (smul_image_rootsMk_subset hA) (isClosed_image_rootsMk hAc hA)
    fun j hj => by
      have := hX j hj
      exact (rootsMkCohomologyIso (N := N) M j hA).toLinearEquiv.injective.subsingleton
  rw [fixedRank_rootsQuot M hA, pairRank_rootsQuot M hA] at h₂
  refine ⟨fun j hj => ?_, h₂⟩
  have := h₁ j hj
  exact (rootsFixedCohomologyIso (N := N) M j hA).symm.toLinearEquiv.injective.subsingleton

include hB hfin hA hAc in
/-- **Corollary III.10.11, even degrees** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary III.10.11, p. 164): in the setting of `TopComb.Cech.fixed_odd_of_finite`, if
`Ȟʲ(X, A; M) = 0` for all even `j`, then `Ȟʲ(X^T, A^T; M) = 0` for all even `j` and
`∑ rk Ȟʲ(X^T, A^T; M) = ∑ rk Ȟʲ(X, A; M)` in `ℕ∞`. -/
theorem fixed_even_of_finite (hX : ∀ j, Even j → Subsingleton (cohomology PUnit.{1} X A M j)) :
    (∀ j, Even j →
      Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M j)) ∧
      ∑' j, fixedRank M (A := A) j = ∑' j, pairRank M (A := A) j := by
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  obtain ⟨h₁, h₂⟩ := fixed_even_of_semifree M (rootsQuot_semifree hH)
    (finitistic_rootsQuot_orbit hB) (smul_image_rootsMk_subset hA) (isClosed_image_rootsMk hAc hA)
    fun j hj => by
      have := hX j hj
      exact (rootsMkCohomologyIso (N := N) M j hA).toLinearEquiv.injective.subsingleton
  rw [fixedRank_rootsQuot M hA, pairRank_rootsQuot M hA] at h₂
  refine ⟨fun j hj => ?_, h₂⟩
  have := h₁ j hj
  exact (rootsFixedCohomologyIso (N := N) M j hA).symm.toLinearEquiv.injective.subsingleton

include hB hfin in
/-- **Corollary III.10.10 for the circle, spheres** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.10, p. 164, for `T`): if the circle acts with finitely
many orbit types on a paracompact Hausdorff space `X` with finitistic orbit space and `X` is a
rational Čech cohomology `n`-sphere, then either `X^T` is empty and `n` is odd, or `X^T` is a
rational Čech cohomology `r`-sphere for some `r ≤ n` with `n − r` even. -/
theorem circle_fixed_isRatCohomologySphere {n : ℕ} (hS : IsRatCohomologySphere X n) :
    (IsEmpty (fixedPoints Circle X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints Circle X) r ∧ Even (n - r) := by
  have hA : ∀ g : Circle, g • (∅ : Set X) ⊆ ∅ := fun g => by simp
  refine isRatCohomologySphere_of_parity_le hS (fun m => ?_) (fun h => ?_)
  · have := le_add_self.trans (shiftRank_add_tsum_fixed_le_of_finite hB hfin hA isClosed_empty
      (Smith.fieldCoeff.{0, u} ℚ) m)
    simpa only [fixedRank, pairRank, preimage_empty] using this
  · have := gradedEulerChar_eq_of_finite hB hfin hA isClosed_empty
      (Smith.fieldCoeff.{0, u} ℚ) h
    simpa only [preimage_empty] using this

include hB hfin in
/-- **Corollary III.10.10 for the circle, disks** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary III.10.10, p. 164, for `T`): if the circle acts with finitely
many orbit types on a paracompact Hausdorff space `X` with finitistic orbit space, `A ⊆ X` is
closed and invariant and `(X, A)` is a rational Čech cohomology `n`-disk, then `(X^T, A^T)` is a
rational Čech cohomology `r`-disk for some `r ≤ n` with `n − r` even. -/
theorem circle_fixed_isRatCohomologyDisk (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
    {n : ℕ} (hD : IsRatCohomologyDisk X A n) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints Circle X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  isRatCohomologyDisk_of_parity_le hD
    (fun m => le_add_self.trans (shiftRank_add_tsum_fixed_le_of_finite hB hfin hA hAc
      (Smith.fieldCoeff.{0, u} ℚ) m))
    (gradedEulerChar_eq_of_finite hB hfin hA hAc (Smith.fieldCoeff.{0, u} ℚ))

end Circle

end Cech

end TopComb
