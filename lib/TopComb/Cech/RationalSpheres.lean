module

public import TopComb.Cech.SmithGysinRank
public import TopComb.Cech.Spheres

/-!
# Rational Čech cohomology spheres and disks

Bredon, *Introduction to Compact Transformation Groups*, Corollary III.10.10 (p. 164): the
rational forms of Theorems III.10.2 and III.10.3. A **rational Čech cohomology `n`-sphere** is a
space `X` with `Ȟⁱ(X; ℚ)` of rank `1` for `i = 0` and `i = n` (rank `2` in degree `0` for
`n = 0`) and zero otherwise (`TopComb.Cech.IsRatCohomologySphere`); a **rational Čech cohomology
`n`-disk** is a pair `(X, A)` with `Ȟⁱ(X, A; ℚ)` of rank `1` for `i = n` and zero otherwise
(`TopComb.Cech.IsRatCohomologyDisk`), as the mod `p` forms `TopComb.Cech.IsModCohomologySphere`,
`TopComb.Cech.IsModCohomologyDisk` with the coefficients `Smith.fieldCoeff ℚ`.

* **The numerical core** (`TopComb.Cech.exists_ranks_of_parity_le`): ranks of a graded vector
  space `V` bounded in each parity of degrees `≥ m` by those of a graded space `W` with ranks
  vanishing above `n`, and with `χ(V) = χ(W)`, have the bounds of the proof of Theorem III.5.1.
* **Spheres and disks from the rational Floyd theorem**
  (`TopComb.Cech.isRatCohomologySphere_of_parity_le`,
  `TopComb.Cech.isRatCohomologyDisk_of_parity_le`): if the ranks of `Ȟ*(F, B; ℚ)` satisfy the
  inequalities of Theorem III.10.9 against those of a rational Čech cohomology `n`-sphere (disk)
  `(X, A)`, and `χ(F, B) = χ(X, A)` when `Ȟ*(X, A; ℚ)` is finitely generated, then `F` is empty
  with `n` odd, or a rational Čech cohomology `r`-sphere, `r ≤ n`, `n − r` even (`(F, B)` a
  rational Čech cohomology `r`-disk, `r ≤ n`, `n − r` even).
* **Semifree circle actions** (`TopComb.Cech.circle_fixed_isRatCohomologySphere_of_semifree`,
  `TopComb.Cech.circle_fixed_isRatCohomologyDisk_of_semifree`): the circle case of
  Corollary III.10.10 for semifree actions with finitistic orbit space, from
  `TopComb.Cech.shiftRank_add_tsum_fixed_le` and `TopComb.Cech.gradedEulerChar_eq_of_semifree`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

section Definitions

/-- `X` is a **rational Čech cohomology `n`-sphere** (Bredon, p. 164, as on p. 129):
`Ȟⁱ(X; ℚ)` has rank `1` for `i = 0` and for `i = n` (rank `2` in degree `0` if `n = 0`), and
is zero otherwise. -/
def IsRatCohomologySphere (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, rankENat ℚ (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} ℚ) i) =
    (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

/-- `(X, A)` is a **rational Čech cohomology `n`-disk** (Bredon, p. 164, as on p. 129):
`Ȟⁱ(X, A; ℚ) = 0` for `i ≠ n` and `Ȟⁿ(X, A; ℚ) ≅ ℚ`. -/
def IsRatCohomologyDisk (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) : Prop :=
  ∀ i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i) =
    ((if i = n then 1 else 0 : ℕ) : ℕ∞)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **Invariance of rational spheres** under homeomorphisms. -/
theorem IsRatCohomologySphere.of_homeomorph (e : X ≃ₜ Y) (h : IsRatCohomologySphere X n) :
    IsRatCohomologySphere Y n := fun i => by
  rw [← h i]
  exact congrArg Cardinal.toENat (cohomologyIsoOfHomeomorph .rel
    (Smith.fieldCoeff.{0, u} ℚ) i e preimage_empty).toLinearEquiv.rank_eq

/-- **Invariance of rational disks** under homeomorphisms of pairs. -/
theorem IsRatCohomologyDisk.of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : e ⁻¹' B = A) (h : IsRatCohomologyDisk X A n) : IsRatCohomologyDisk Y B n :=
  fun i => by
    rw [← h i]
    exact congrArg Cardinal.toENat (cohomologyIsoOfHomeomorph .rel
      (Smith.fieldCoeff.{0, u} ℚ) i e hAB).toLinearEquiv.rank_eq

/-- **A rational sphere is nonempty.** -/
theorem nonempty_of_isRatCohomologySphere (h : IsRatCohomologySphere X n) : Nonempty X := by
  by_contra hne
  have : IsEmpty X := not_nonempty_iff.mp hne
  have h0 := (h 0).symm.trans (rankENat_cohomology_of_isEmpty_field ℚ ∅ 0)
  simp at h0

/-- **The dimension of a rational sphere is unique.** -/
theorem IsRatCohomologySphere.eq {r s : ℕ} (hr : IsRatCohomologySphere X r)
    (hs : IsRatCohomologySphere X s) : r = s := by
  have h := (hr r).symm.trans (hs r)
  by_contra hne
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [hne] at h
  · simp [hr0.ne', hne] at h

/-- **The dimension of a rational disk is unique.** -/
theorem IsRatCohomologyDisk.eq {A : Set X} {r s : ℕ} (hr : IsRatCohomologyDisk X A r)
    (hs : IsRatCohomologyDisk X A s) : r = s := by
  have h := (hr r).symm.trans (hs r)
  by_contra hne
  simp [hne] at h

end Definitions

section Numerical

variable {k : Type} [Field k] {V W : ℕ → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]

/-- A sum over `ℕ` in `ℕ∞` is the sum over the even and the odd indices. -/
theorem tsum_eq_tsum_even_add_tsum_odd (f : ℕ → ℕ∞) :
    ∑' j, f j = ∑' i, f (2 * i) + ∑' i, f (2 * i + 1) :=
  (tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable).symm

/-- **The numerical core of the rational Smith theorems** (Bredon, proofs of Theorems III.5.1,
III.5.2 with Theorem III.10.9 in place of Theorem III.4.1): if `rk W j = c j`, `c j = 0` for
`j > n`, `∑ᵢ rk V (m + 2i) ≤ ∑ᵢ rk W (m + 2i)` for every `m`, and `χ(W) = χ(V)` when `W` is
finitely generated, then the ranks `a j` of `V` are finite, vanish above `n`, satisfy
`∑_{j ≤ n} a j ≤ ∑_{j ≤ n} c j` and `∑ (−1)^j a j = ∑ (−1)^j c j`. -/
theorem exists_ranks_of_parity_le {n : ℕ} (c : ℕ → ℕ) (hc : ∀ j, rankENat k (W j) = c j)
    (hcn : ∀ j, n < j → c j = 0)
    (hfl : ∀ m, ∑' i, rankENat k (V (m + 2 * i)) ≤ ∑' i, rankENat k (W (m + 2 * i)))
    (hχ : GradedFG k W → gradedEulerChar k W = gradedEulerChar k V) :
    ∃ a : ℕ → ℕ, (∀ j, rankENat k (V j) = a j) ∧ (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ j ∈ Finset.range (n + 1), c j ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j =
        ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * c j := by
  have hIci : ∀ (f : ℕ → ℕ∞) (m : ℕ), ∑' j : Set.Ici m, f j =
      ∑' i, f (m + 2 * i) + ∑' i, f (m + 1 + 2 * i) := fun f m => by
    let e : ℕ ≃ Set.Ici m := ⟨fun i => ⟨m + i, Nat.le_add_right m i⟩, fun j => j - m,
      fun i => Nat.add_sub_cancel_left m i, fun j => Subtype.ext (Nat.add_sub_cancel' j.2)⟩
    rw [← e.tsum_eq, tsum_eq_tsum_even_add_tsum_odd]
    exact congrArg _ (tsum_congr fun i => congrArg f (by change m + (2 * i + 1) = _; omega))
  simp only [← Int.modEq_zero_iff]
  refine Smith.exists_ranks_of_tsum_Ici_le c hc hcn (fun m => ?_) fun _ => ?_
  · rw [hIci fun j => rankENat k (V j), hIci fun j => rankENat k (W j)]
    exact add_le_add (hfl m) (hfl (m + 1))
  · refine Int.modEq_zero_iff.mpr (hχ ⟨fun j => ?_, n, fun j hj => ?_⟩).symm
    · exact finiteDimensional_of_rankENat_lt_top (by rw [hc]; exact ENat.natCast_lt_top _)
    · exact Smith.subsingleton_of_rankENat_eq_zero (k := k) (by rw [hc, hcn j hj]; rfl)

end Numerical

section Floyd

variable {X F : Type u} [TopologicalSpace X] [TopologicalSpace F] {n : ℕ}

/-- **Rational spheres from the rational Floyd theorem** (Bredon, Corollary III.10.10, p. 164,
the proof of Theorem III.5.1 with Theorem III.10.9): if `X` is a rational Čech cohomology
`n`-sphere, `∑ᵢ rk Ȟᵐ⁺²ⁱ(F; ℚ) ≤ ∑ᵢ rk Ȟᵐ⁺²ⁱ(X; ℚ)` for every `m`, and `χ(X) = χ(F)` when
`Ȟ*(X; ℚ)` is finitely generated, then either `F` is empty and `n` is odd, or `F` is a rational
Čech cohomology `r`-sphere for some `r ≤ n` with `n − r` even. -/
theorem isRatCohomologySphere_of_parity_le (hS : IsRatCohomologySphere X n)
    (hfl : ∀ m, ∑' i, rankENat ℚ (cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} ℚ)
      (m + 2 * i)) ≤ ∑' i, rankENat ℚ (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} ℚ)
        (m + 2 * i)))
    (hχ : CohomologyFG X ∅ (Smith.fieldCoeff.{0, u} ℚ) →
      gradedEulerChar ℚ (fun i => cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} ℚ) i) =
        gradedEulerChar ℚ (fun i => cohomology PUnit.{1} F ∅ (Smith.fieldCoeff.{0, u} ℚ) i)) :
    (IsEmpty F ∧ Odd n) ∨ ∃ r ≤ n, IsRatCohomologySphere F r ∧ Even (n - r) := by
  obtain ⟨a, ha, hvan, hsum, hχ'⟩ := exists_ranks_of_parity_le (n := n) _ hS
    (fun j hj => by simp [show j ≠ 0 by omega, show j ≠ n by omega]) hfl hχ
  rcases Smith.sphere_ranks_or (E := IsEmpty F) Nat.prime_three
    (fun _ => rankENat_cohomology_of_isEmpty_field ℚ ∅)
    (fun he => have := not_isEmpty_iff.mp he; one_le_rankENat_cohomology_zero_field ℚ)
    ⟨a, ha, hvan, hsum, hχ' ▸ Int.ModEq.refl _⟩ with ⟨he, hn⟩ | ⟨r, hrn, hr, hpar⟩
  · exact Or.inl ⟨he, hn (by norm_num)⟩
  · exact Or.inr ⟨r, hrn, hr, hpar (by norm_num)⟩

/-- **Rational disks from the rational Floyd theorem** (Bredon, Corollary III.10.10, p. 164, the
proof of Theorem III.5.2 with Theorem III.10.9): if `(X, A)` is a rational Čech cohomology
`n`-disk, `∑ᵢ rk Ȟᵐ⁺²ⁱ(F, B; ℚ) ≤ ∑ᵢ rk Ȟᵐ⁺²ⁱ(X, A; ℚ)` for every `m`, and `χ(X, A) = χ(F, B)`
when `Ȟ*(X, A; ℚ)` is finitely generated, then `(F, B)` is a rational Čech cohomology `r`-disk for
some `r ≤ n` with `n − r` even. -/
theorem isRatCohomologyDisk_of_parity_le {A : Set X} {B : Set F}
    (hD : IsRatCohomologyDisk X A n)
    (hfl : ∀ m, ∑' i, rankENat ℚ (cohomology PUnit.{1} F B (Smith.fieldCoeff.{0, u} ℚ)
      (m + 2 * i)) ≤ ∑' i, rankENat ℚ (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ)
        (m + 2 * i)))
    (hχ : CohomologyFG X A (Smith.fieldCoeff.{0, u} ℚ) →
      gradedEulerChar ℚ (fun i => cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} ℚ) i) =
        gradedEulerChar ℚ (fun i => cohomology PUnit.{1} F B (Smith.fieldCoeff.{0, u} ℚ) i)) :
    ∃ r ≤ n, IsRatCohomologyDisk F B r ∧ Even (n - r) := by
  obtain ⟨a, ha, hvan, hsum, hχ'⟩ := exists_ranks_of_parity_le (n := n) _ hD
    (fun j hj => by simp [show j ≠ n by omega]) hfl hχ
  obtain ⟨r, hrn, hr, hpar⟩ := Smith.exists_disk_ranks Nat.prime_three
    ⟨a, ha, hvan, hsum, hχ' ▸ Int.ModEq.refl _⟩
  exact ⟨r, hrn, hr, hpar (by norm_num)⟩

end Floyd

section Semifree

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)]
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X)) {n : ℕ}

include hfree hB in
/-- **Corollary III.10.10 for a semifree circle action, spheres** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary III.10.10, p. 164, for `T` acting semifreely): if the
circle acts semifreely on a paracompact Hausdorff rational Čech cohomology `n`-sphere `X` with
finitistic orbit space, then `X^T` is empty and `n` is odd, or `X^T` is a rational Čech
cohomology `r`-sphere for some `r ≤ n` with `n − r` even. -/
theorem circle_fixed_isRatCohomologySphere_of_semifree (hS : IsRatCohomologySphere X n) :
    (IsEmpty (fixedPoints Circle X) ∧ Odd n) ∨
      ∃ r ≤ n, IsRatCohomologySphere (fixedPoints Circle X) r ∧ Even (n - r) := by
  have hA : ∀ g : Circle, g • (∅ : Set X) ⊆ ∅ := fun g => by simp
  refine isRatCohomologySphere_of_parity_le hS (fun m => ?_) (fun h => ?_)
  · have := le_add_self.trans (shiftRank_add_tsum_fixed_le (Smith.fieldCoeff.{0, u} ℚ) hfree hB
      hA isClosed_empty m)
    simpa only [fixedRank, pairRank, preimage_empty] using this
  · have := gradedEulerChar_eq_of_semifree (Smith.fieldCoeff.{0, u} ℚ) hfree hB hA
      isClosed_empty h
    simpa only [preimage_empty] using this

include hfree hB in
/-- **Corollary III.10.10 for a semifree circle action, disks** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary III.10.10, p. 164, for `T` acting semifreely): if the
circle acts semifreely on a paracompact Hausdorff space `X` with finitistic orbit space, `A ⊆ X`
is closed and invariant and `(X, A)` is a rational Čech cohomology `n`-disk, then `(X^T, A^T)` is
a rational Čech cohomology `r`-disk for some `r ≤ n` with `n − r` even. -/
theorem circle_fixed_isRatCohomologyDisk_of_semifree {A : Set X}
    (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A) (hD : IsRatCohomologyDisk X A n) :
    ∃ r ≤ n, IsRatCohomologyDisk (fixedPoints Circle X) (Subtype.val ⁻¹' A) r ∧
      Even (n - r) :=
  isRatCohomologyDisk_of_parity_le hD
    (fun m => le_add_self.trans (shiftRank_add_tsum_fixed_le (Smith.fieldCoeff.{0, u} ℚ) hfree
      hB hA hAc m))
    (gradedEulerChar_eq_of_semifree (Smith.fieldCoeff.{0, u} ℚ) hfree hB hA hAc)

end Semifree

end TopComb.Cech
