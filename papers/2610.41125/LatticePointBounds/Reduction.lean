module

public import LatticePointBounds.Defs
public import TopComb.GeometryOfNumbers.AntiBlockingReduction
public import TopComb.GeometryOfNumbers.FullyShiftedReduction
public import TopComb.GeometryOfNumbers.StandardSimplices

/-!
# Reduction to anti-blocking and fully shifted bodies

Sections 2 and 3 of arXiv:2610.41125. Bodies in the coordinate space `ℝ^n` are subsets of
`Fin n → ℝ`, the coordinates have the indices `0, …, n - 1`, and the number of integer points of `B`
is `(integerPoints B).ncard`. The lattice of integer points is `integerLattice (Fin n)`.

* `theorem_2_1`, `lemma_2_2`: the reduction of Freyer and Lucas to an anti-blocking body and the
  successive minima of such a body;
* `lemma_3_1`: the properties of the diagonal compression `C_ij B`;
* `definition_3_2_iff`: fully shifted bodies are the anti-blocking bodies fixed by all `C_ij`;
* `not_isFullyShifted_box`, `isFullyShifted_cornerSimplex`: the two examples after Definition 3.2;
* `proposition_3_3`: the reduction to a fully shifted body.
-/

@[expose] public section

open MeasureTheory Module Finset TopComb.GeometryOfNumbers
open scoped NNReal

namespace LatticePointBounds

variable {n : ℕ}

/-- **Theorem 2.1 of arXiv:2610.41125** (A. Freyer, E. Lucas), for an arbitrary lattice `Λ`: for a
convex body `K` there is an anti-blocking body `B` in `ℝ^n` with `vol B = vol K / det Λ`,
`λ_i(B_s, ℤ^n) ≤ λ_i(K_s, Λ)`, `G(B, ℤ^n) ≥ G(K, Λ)` and `G(int B, ℤ^n) ≤ G(int K, Λ)`. -/
theorem theorem_2_1 {K : Set (EuclideanSpace ℝ (Fin n))}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hK : IsConvexBody K) :
    ∃ B : Set (Fin n → ℝ), IsAntiBlocking B ∧
      volume.real B = volume.real K / ZLattice.covolume Λ ∧
      (∀ i ∈ Icc 1 n, succMin (integerLattice (Fin n)) B i ≤ succMin Λ K i) ∧
      (K ∩ Λ).ncard ≤ (integerPoints B).ncard ∧
      (integerPoints (interior B)).ncard ≤ (interior K ∩ Λ).ncard := by
  obtain ⟨hc, hconv, hi⟩ := hK
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨b, hB, hb⟩ := exists_isAntiBlocking_reduction (Λ := Λ) hc hconv hi hn
  set L := (b.ofZLatticeBasis ℝ Λ).equivFun '' K
  have hLc : IsCompact L := hc.image (b.ofZLatticeBasis ℝ Λ).equivFunL.continuous
  have hL : Convex ℝ L := hconv.linear_image (b.ofZLatticeBasis ℝ Λ).equivFun.toLinearMap
  have hLi : (interior L).Nonempty := by
    rw [← image_equivFun_interior]; exact hi.image _
  refine ⟨shakeSeq L n, hB, ?_, fun i hin => ?_, ?_, ?_⟩
  · rw [← volume_real_image_equivFun b hc.measurableSet, Measure.real, Measure.real,
      volume_shakeSeq hLc hL]
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hin
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hpos := successiveMin_halfDifference_pos (Λ := Λ) hc hconv hi (i := i) (by omega)
    refine NNReal.coe_le_coe.2 (hB.successiveMin_le hpos ⟨i, h2⟩ fun j hj => le_trans ?_ (hb j))
    have hj' : (j : ℕ) ≤ i := hj
    have hposj := successiveMin_halfDifference_pos (Λ := Λ) hc hconv hi (i := j) (by omega)
    exact div_le_div_of_nonneg_left zero_le_two (by exact_mod_cast hposj)
      (by exact_mod_cast successiveMin_halfDifference_mono hc hconv hi hj' (by omega))
  · rw [← ncard_integerPoints_image_equivFun b]
    exact ncard_integerPoints_le_shakeSeq hLc hL n
  · rw [← ncard_integerPoints_image_equivFun b, image_equivFun_interior]
    exact ncard_integerPoints_interior_shakeSeq_le hLc hL hLi n

/-- **Lemma 2.2 of arXiv:2610.41125** (A. Freyer, E. Lucas): `λ_i(B_s) = 2 / b_i` for an
anti-blocking body `B` with the axial intercepts `b_1 ≥ ⋯ ≥ b_n`. -/
theorem lemma_2_2 {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) (hb : Antitone (intercept B))
    (i : Fin n) : succMin (integerLattice (Fin n)) B (i + 1) = 2 / intercept B i :=
  hB.successiveMin_eq_two_div_intercept hb i

/-- **Lemma 3.1 of arXiv:2610.41125**: the properties of the diagonal compression `C_ij B` of an
anti-blocking body for `i < j`. The `i`-th axial intercept is the maximum of `x_i + x_j` on `B`, the
`j`-th one is `min (b_i, b_j)`, and the other ones do not change. -/
theorem lemma_3_1 {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) {i j : Fin n} (h : i < j) :
    IsAntiBlocking (compress h.ne B) ∧
      volume.real (compress h.ne B) = volume.real B ∧
      (integerPoints B).ncard ≤ (integerPoints (compress h.ne B)).ncard ∧
      (integerPoints (interior (compress h.ne B))).ncard ≤ (integerPoints (interior B)).ncard ∧
      IsGreatest ((fun x : Fin n → ℝ => x i + x j) '' B) (intercept (compress h.ne B) i) ∧
      intercept (compress h.ne B) j = min (intercept B i) (intercept B j) ∧
      (∀ k, k ≠ i → k ≠ j → intercept (compress h.ne B) k = intercept B k) ∧
      ∀ C, B ⊆ C → compress h.ne B ⊆ compress h.ne C :=
  ⟨hB.compress h.ne, congrArg ENNReal.toReal (volume_compress h.ne hB.isCompact hB.convex),
    ncard_integerPoints_le_compress h.ne hB.isCompact hB.convex,
    ncard_integerPoints_interior_compress_le h.ne hB.isCompact hB.convex hB.interior_nonempty,
    hB.isGreatest_intercept_compress h.ne, hB.intercept_compress_right h.ne,
    fun _ => hB.intercept_compress_of_ne h.ne, fun _ => compress_mono h.ne⟩

/-- **The characterization of fully shifted bodies** after Definition 3.2 of arXiv:2610.41125: an
anti-blocking body `A` is fully shifted if and only if `C_ij A = A` for all `i < j`. -/
theorem definition_3_2_iff {A : Set (Fin n → ℝ)} (hA : IsAntiBlocking A) :
    IsFullyShifted A ↔ ∀ (i j : Fin n) (h : i < j), compress h.ne A = A :=
  isFullyShifted_iff_compress hA

/-- The simplex `m Δ_n = {x ≥ 0 | ∑ i, x i ≤ m}` is fully shifted. -/
theorem isFullyShifted_cornerSimplex {m : ℝ} (hm : 0 < m) :
    IsFullyShifted (cornerSimplex (Fin n) m) where
  toIsAntiBlocking := isAntiBlocking_cornerSimplex hm
  transfer_mem x hx i j hij τ h0 hτ := by
    have h1 : ∑ k, (x + τ • (Pi.single i 1 - Pi.single j 1) : Fin n → ℝ) k = ∑ k, x k := by
      simp [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    refine ⟨fun k => ?_, h1.trans_le hx.2⟩
    have h2 : (0 : ℝ) ≤ x k := hx.1 k
    rw [add_smul_single_sub_single hij.ne]
    by_cases hki : k = i
    · subst hki; simpa using add_nonneg h2 h0
    · by_cases hkj : k = j
      · subst hkj; simpa [hki] using hτ
      · simpa [hki, hkj] using h2

/-- A box `[0, c_1] × ⋯ × [0, c_n]` with `c_i > 0` is not fully shifted for `n ≥ 2`. -/
theorem not_isFullyShifted_box (hn : 2 ≤ n) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    ¬ IsFullyShifted (Set.Icc 0 c) := fun h => by
  have h1 := h.transfer_mem c ⟨fun i => (hc i).le, le_rfl⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    (by simp [Fin.lt_def]) (c ⟨1, by omega⟩) (hc _).le le_rfl
  have h2 := h1.2 ⟨0, by omega⟩
  rw [add_smul_single_sub_single (by simp [Fin.ext_iff])] at h2
  simp only [Function.update_self] at h2
  linarith [hc ⟨1, by omega⟩]

/-- **Proposition 3.3 of arXiv:2610.41125**: for an anti-blocking body `B` there is a fully shifted
body `A` with the same volume, `G(A) ≥ G(B)` and `G(int A) ≤ G(int B)`, whose axial intercepts
satisfy `a_i ≥ b_i`, where `b_1 ≥ ⋯ ≥ b_n` are the ordered intercepts of `B`. -/
theorem proposition_3_3 {B : Set (Fin n → ℝ)} (hB : IsAntiBlocking B) :
    ∃ A, IsFullyShifted A ∧ volume.real A = volume.real B ∧
      (integerPoints B).ncard ≤ (integerPoints A).ncard ∧
      (integerPoints (interior A)).ncard ≤ (integerPoints (interior B)).ncard ∧
      ∀ b : Fin n → ℝ, Antitone b → (∃ σ : Equiv.Perm (Fin n), ∀ i, b i = intercept B (σ i)) →
        ∀ i, b i ≤ intercept A i := by
  obtain ⟨A, hA, hBA⟩ := exists_isFullyShifted hB
  obtain ⟨τ, hτ⟩ := hBA.exists_perm
  refine ⟨A, hA, congrArg ENNReal.toReal hBA.volume_eq, hBA.ncard_le, hBA.ncard_interior_le, ?_⟩
  rintro b hb ⟨σ, hσ⟩ i
  exact le_of_antitone_of_perm hb hA.antitone_intercept (σ.trans τ)
    (fun k => (hσ k).le.trans (hτ (σ k))) i

end LatticePointBounds
