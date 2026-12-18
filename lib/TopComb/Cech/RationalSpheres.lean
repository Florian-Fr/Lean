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

* **Basic facts over a field** (`TopComb.Cech.one_le_rankENat_cohomology_zero_field`,
  `TopComb.Cech.rankENat_cohomology_of_isEmpty_field`): `Ȟ⁰(X; k) ≠ 0` for nonempty `X`, and the
  Čech cohomology of the empty space vanishes.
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

section Point

variable (k : Type) [Field k]

/-- **The Čech cohomology of a point over a field**: `Ȟ⁰(pt; k) ≠ 0`. -/
theorem one_le_rankENat_cohomology_point_field :
    1 ≤ rankENat k (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} k) 0) := by
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} k) 0)
  refine le_of_le_of_eq ?_ (rankENat_congr (asIso (colimit.ι (cohomologyDiagram PUnit.{1}
    PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} k) 0) pointCovering)).toLinearEquiv)
  rw [cohomologyDiagram_obj, GCovering.subnerve_rel, GCovering.nerveRel_empty,
    Smith.relCohomology]
  simp only [Smith.rankENat_cohomology_eq]
  exact Smith.one_le_rankENat_homology_zero _ ⟨univ, rfl, univ_nonempty⟩

/-- **A nonempty space has `Ȟ⁰(X; k) ≠ 0`** over a field `k` (Bredon, proof of Theorem III.5.1,
p. 129, in Čech cohomology). -/
theorem one_le_rankENat_cohomology_zero_field {X : Type u} [TopologicalSpace X] [Nonempty X] :
    1 ≤ rankENat k (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} k) 0) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{0, u} k) (n := 0)
    (f := fun _ : PUnit.{u + 1} => x) (g := fun _ : X => PUnit.unit) continuous_const
    (fun _ _ => rfl) continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _)).symm.trans
      (cohomologyMap_eq_id .rel _ 0 continuous_const _ (funext fun _ => rfl) (empty_subset _))
  have hmono := mono_of_mono_fac h
  refine (one_le_rankENat_cohomology_point_field k).trans
    (OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
      ((ModuleCat.mono_iff_injective _).mp hmono)))

/-- **The Čech cohomology of the empty space vanishes**, over a field `k`. -/
theorem rankENat_cohomology_of_isEmpty_field {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (A : Set X) (j : ℕ) :
    rankENat k (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} k) j) = 0 := by
  have hz : IsZero (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} k) j) := by
    refine (IsZero.iff_id_eq_zero _).mpr (cohomology_hom_ext fun 𝒰 => ?_)
    have : IsEmpty 𝒰.Vertex := ⟨fun V => isEmptyElim V.nonempty.some⟩
    have h0 : rankENat k (Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) k
        (Smith.fieldCoeff.{0, u} k) j) = 0 := by
      simp only [Smith.relCohomology, Smith.rankENat_cohomology_eq]
      have := Smith.subsingleton_homology_of_isEmpty 𝒰.nerve (k := k) (𝒰.subnerve .rel A) j
      exact rankENat_eq_zero
    have := rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h0)
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have := ModuleCat.subsingleton_of_isZero hz
  exact rankENat_eq_zero

end Point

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
  have hW0 : ∀ j, n < j → rankENat k (W j) = 0 := fun j hj => by rw [hc, hcn j hj]; rfl
  have hWsum : ∑' j, rankENat k (W j) = ((∑ j ∈ Finset.range (n + 1), c j : ℕ) : ℕ∞) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => hW0 j (by simpa using hj)]
    push_cast
    exact Finset.sum_congr rfl fun j _ => hc j
  have hV0 : ∀ j, n < j → rankENat k (V j) = 0 := fun j hj => by
    have h1 : rankENat k (V (j + 2 * 0)) ≤ ∑' i, rankENat k (V (j + 2 * i)) :=
      le_tsum (fun i => rankENat k (V (j + 2 * i))) 0
    have h2 : ∑' i, rankENat k (W (j + 2 * i)) = 0 := by
      rw [show (fun i => rankENat k (W (j + 2 * i))) = fun _ => 0 from
        funext fun i => hW0 _ (by omega), tsum_zero]
    rw [mul_zero, add_zero] at h1
    exact nonpos_iff_eq_zero.mp (h1.trans ((hfl j).trans_eq h2))
  have hVsum : ∑' j, rankENat k (V j) ≤ ∑' j, rankENat k (W j) := by
    have h0 := hfl 0
    have h1 := hfl 1
    have e0 : ∀ (U : ℕ → Type u) [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)],
        (fun i => rankENat k (U (0 + 2 * i))) = fun i => rankENat k (U (2 * i)) :=
      fun U _ _ => funext fun i => by rw [zero_add]
    have e1 : ∀ (U : ℕ → Type u) [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)],
        (fun i => rankENat k (U (1 + 2 * i))) = fun i => rankENat k (U (2 * i + 1)) :=
      fun U _ _ => funext fun i => by rw [add_comm]
    rw [e0 V, e0 W] at h0
    rw [e1 V, e1 W] at h1
    rw [tsum_eq_tsum_even_add_tsum_odd, tsum_eq_tsum_even_add_tsum_odd (fun j => rankENat k (W j))]
    exact add_le_add h0 h1
  have hVfin : ∀ j, rankENat k (V j) < ⊤ := fun j =>
    ((le_tsum (fun j => rankENat k (V j)) j).trans (hVsum.trans_eq hWsum)).trans_lt
      (ENat.natCast_lt_top _)
  have : ∀ j, FiniteDimensional k (V j) := fun j => finiteDimensional_of_rankENat_lt_top (hVfin j)
  have : ∀ j, FiniteDimensional k (W j) := fun j =>
    finiteDimensional_of_rankENat_lt_top (by rw [hc]; exact ENat.natCast_lt_top _)
  have hWf : ∀ j, Module.finrank k (W j) = c j := fun j => by
    have := hc j
    rw [rankENat_eq_finrank] at this
    exact_mod_cast this
  refine ⟨fun j => Module.finrank k (V j), fun j => rankENat_eq_finrank, fun j hj => ?_, ?_, ?_⟩
  · have := hV0 j hj
    rw [rankENat_eq_finrank] at this
    exact_mod_cast this
  · have h := hVsum.trans_eq hWsum
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => hV0 j (by simpa using hj)] at h
    simp only [rankENat_eq_finrank] at h
    exact_mod_cast h
  · have hsub : ∀ j, n < j → Subsingleton (W j) := fun j hj =>
      rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hW0 j hj))
    have hsubV : ∀ j, n + 1 ≤ j → Subsingleton (V j) := fun j hj =>
      rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hV0 j (by omega)))
    have h := hχ ⟨fun j => inferInstance, n, hsub⟩
    rw [gradedEulerChar_eq_sum (n + 1) fun j hj => hsub j (by omega),
      gradedEulerChar_eq_sum (n + 1) hsubV] at h
    simp only [hWf] at h
    exact h.symm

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
  obtain ⟨a, ha, hvan, hsum, hχ'⟩ := exists_ranks_of_parity_le (n := n)
    (fun j => (if j = 0 then 1 else 0) + (if j = n then 1 else 0)) hS
    (fun j hj => by simp [show j ≠ 0 by omega, show j ≠ n by omega]) hfl hχ
  have hc2 : ∑ j ∈ Finset.range (n + 1), ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) =
      2 := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hcχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
      (((if j = 0 then 1 else 0) + (if j = n then 1 else 0) : ℕ) : ℤ) = 1 + (-1) ^ n := by
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [hc2] at hsum
  rw [hcχ] at hχ'
  by_cases he : IsEmpty F
  · refine Or.inl ⟨he, ?_⟩
    have hz : ∀ j, a j = 0 := fun j => by
      have := (ha j).symm.trans (rankENat_cohomology_of_isEmpty_field ℚ ∅ j)
      exact_mod_cast this
    simp only [hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hχ'
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow] at hχ'
      norm_num at hχ'
    · exact hn
  · have : Nonempty F := not_isEmpty_iff.mp he
    have h0 : 1 ≤ a 0 := by
      have := (one_le_rankENat_cohomology_zero_field ℚ).trans_eq (ha 0)
      exact_mod_cast this
    obtain ⟨r, hrn, har, hpar⟩ := Smith.sphere_ranks Nat.prime_three a hvan hsum h0
      (hχ' ▸ Int.ModEq.refl _)
    exact Or.inr ⟨r, hrn, fun i => by rw [ha, har i], hpar (by norm_num)⟩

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
  obtain ⟨a, ha, hvan, hsum, hχ'⟩ := exists_ranks_of_parity_le (n := n)
    (fun j => if j = n then 1 else 0) hD (fun j hj => by simp [show j ≠ n by omega]) hfl hχ
  have hc1 : ∑ j ∈ Finset.range (n + 1), (if j = n then 1 else 0) = 1 := by
    simp [Finset.sum_ite_eq']
  have hcχ : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * ((if j = n then 1 else 0 : ℕ) : ℤ) =
      (-1) ^ n := by
    push_cast
    simp [Finset.sum_ite_eq']
  rw [hc1] at hsum
  rw [hcχ] at hχ'
  obtain ⟨r, hrn, har, hpar⟩ := Smith.disk_ranks Nat.prime_three a hvan hsum
    (hχ' ▸ Int.ModEq.refl _)
  exact ⟨r, hrn, fun i => by rw [ha, har i], hpar (by norm_num)⟩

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
