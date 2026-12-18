module

public import MetricReconstruction.RotationQuotientRationalEight

import MetricReconstruction.RationalIndecomposableProducts
import MetricReconstruction.RotationQuotientRationalDuality
import TauCeti.LinearAlgebra.Exact
import TauCeti.AlgebraicTopology.Cohomology.Kunneth

@[expose] public section

/-! # Rational homology of the eight-sphere rotation quotient -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped MonoidalCategory TensorProduct

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev X := Spin 9
private abbrev beta (j : ℕ) := finrank ℚ (H X j)

private abbrev fiberRank (j : ℕ) : ℕ :=
  if j ∈ ({7, 10, 14, 18, 21} : Finset ℕ) then 2 else
    if j ∈ ({0, 3, 11, 17, 25, 28} : Finset ℕ) then 1 else 0

private abbrev relativeRank (j : ℕ) : ℕ := if j < 8 then 0 else fiberRank (j - 8)

private theorem exists_spinNine_rank_formula :
    ∃ d : ℕ → ℕ,
      (∀ j, Module.Finite ℚ (H X j)) ∧
      (∀ j, d j ≤ fiberRank j ∧ d j ≤ relativeRank (j + 1)) ∧
      (∀ j, beta j + d j + (if j = 0 then 0 else d (j - 1)) = fiberRank j + relativeRank j) := by
  obtain ⟨P, hP, hF, hlo, hhi⟩ := exists_spinOrbitPair ℚ 8 (by decide)
  change P.fst = X at hP
  have hF' (j : ℕ) : Module.Finite ℚ (H P.snd j) ∧ finrank ℚ (H P.snd j) = fiberRank j := by
    obtain ⟨e⟩ := hF j
    let e' : H P.snd j ≅ H (Spin 8) j := e
    let := finite_spinEight j
    exact ⟨Module.Finite.equiv e'.symm.toLinearEquiv,
      e'.toLinearEquiv.finrank_eq.trans (finrank_spinEightRationalHomology j)⟩
  have hR' (j : ℕ) : Module.Finite ℚ (HR P j) ∧ finrank ℚ (HR P j) = relativeRank j := by
    by_cases hj : j < 8
    · let := ModuleCat.subsingleton_of_isZero (hlo j hj)
      exact ⟨inferInstance, (ModuleCat.finrank_eq_zero_of_isZero (hlo j hj)).trans (ite_eq_left hj).symm⟩
    · obtain ⟨e⟩ := hhi (j - 8)
      rw [show j - 8 + 8 = j by omega] at e
      let e' : HR P j ≅ H (Spin 8) (j - 8) := e
      let := finite_spinEight (j - 8)
      exact ⟨Module.Finite.equiv e'.symm.toLinearEquiv,
        e'.toLinearEquiv.finrank_eq.trans ((finrank_spinEightRationalHomology (j - 8)).trans (ite_eq_right hj).symm)⟩
  let f (j : ℕ) : H P.snd j ⟶ H P.fst j := SSet.homologyMap (TopCat.toSSet.map P.map) Rat j
  let g (j : ℕ) : H P.fst j ⟶ HR P j := P.singularHomologyπ Rat j
  let δ (j : ℕ) : HR P (j + 1) ⟶ H P.snd j := P.singularHomologyδ Rat (j + 1) j rfl
  let d (j : ℕ) := finrank ℚ (δ j).hom.range
  have hfg (j : ℕ) : Function.Exact (f j).hom (g j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.singularHomology_exact_space Rat j)
  have hδf (j : ℕ) : Function.Exact (δ j).hom (f j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.singularHomology_exact_subspace Rat (j + 1) j rfl)
  have hgδ (j : ℕ) : Function.Exact (g (j + 1)).hom (δ j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.singularHomology_exact_relative Rat (j + 1) j rfl)
  have hT (j : ℕ) : Module.Finite ℚ (H P.fst j) := by
    let := (hF' j).1
    let := (hR' j).1
    exact TauCeti.finiteDimensional_of_exact (hfg j)
  refine ⟨d, fun j => hP ▸ hT j, ?_, ?_⟩
  · intro j
    rw [← (hF' j).2, ← (hR' (j + 1)).2]
    let := (hF' j).1
    let := (hR' (j + 1)).1
    exact ⟨Submodule.finrank_le _, LinearMap.finrank_range_le _⟩
  · intro j
    have hA : fiberRank j = d j + finrank ℚ (f j).hom.range := by
      let := (hF' j).1
      exact (hF' j).2.symm.trans
        (LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hδf j))
    have hB : beta j = finrank ℚ (f j).hom.range + finrank ℚ (g j).hom.range := by
      let := hT j
      have h := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hfg j)
      change finrank ℚ (H P.fst j) = _ at h
      exact (congrArg (fun Y : TopCat.{0} => finrank ℚ (H Y j)) hP).symm.trans h
    have hC : relativeRank j = finrank ℚ (g j).hom.range + (if j = 0 then 0 else d (j - 1)) := by
      cases j with
      | zero =>
        have hz : g 0 = 0 := (hlo 0 (by decide)).eq_of_tgt _ _
        have hz' : (g 0).hom = 0 := congrArg (fun u : H P.fst 0 ⟶ HR P 0 => u.hom) hz
        rw [hz', LinearMap.range_zero, finrank_bot]
        rfl
      | succ j =>
        let := (hR' (j + 1)).1
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        exact (hR' (j + 1)).2.symm.trans
          (LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hgδ j))
    omega

/-- All rational homology groups of `Spin(9)` are finite-dimensional. -/
theorem finite_spinNine (j : ℕ) : Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 9)) j) := by
  obtain ⟨_, h, _, _⟩ := exists_spinNine_rank_formula
  exact h j

/-- In each degree the rational Betti number of `Spin(9)` is bounded by
the sum of the Betti numbers of the fiber and its shift by eight. -/
theorem finrank_spinNineRationalHomology_le (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 9)) j) ≤
      finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 8)) j) +
        if j < 8 then 0 else finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 8)) (j - 8)) := by
  obtain ⟨d, _, _, h⟩ := exists_spinNine_rank_formula
  rw [finrank_spinEightRationalHomology, finrank_spinEightRationalHomology]
  change beta j ≤ fiberRank j + relativeRank j
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans_eq (h j))

private def spinQuotientIso (j : ℕ) : H X j ≅ H (TopCat.of (SimplexRotationQuotient 8)) j :=
  spinRationalHomologyIsoRotation 8 j (by decide) ≪≫ rotationQuotientRationalHomologyIso 8 j

/-- Rational dimensions of `Spin(9)` agree in complementary degrees with
respect to its manifold dimension 36. -/
theorem finrank_spinNineRationalHomology_eq_compl (p q : ℕ) (h : p + q = 36) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 9)) p) =
      finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 9)) q) :=
  (spinQuotientIso p).toLinearEquiv.finrank_eq.trans
    ((finrank_rotationQuotientRationalHomology_eq_compl 8 (by decide) p q h).trans
      (spinQuotientIso q).toLinearEquiv.finrank_eq.symm)

private theorem beta_eq_zero_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 7, 8, 10, 11, 14, 15, 17, 18, 19, 21, 22, 25, 26, 28, 29, 33, 36} : Finset ℕ)) :
    beta j = 0 := by
  have hb := finrank_spinNineRationalHomology_le j
  rw [finrank_spinEightRationalHomology, finrank_spinEightRationalHomology] at hb
  change beta j ≤ fiberRank j + relativeRank j at hb
  simp only [fiberRank, relativeRank, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  split_ifs at hb <;> omega

private theorem beta_ten_eq_eleven : beta 10 = beta 11 := by
  obtain ⟨d, _, hb, hr⟩ := exists_spinNine_rank_formula
  have h₁ := hr 10
  have h₂ := hr 11
  have h₃ := (hb 9).1
  have h₄ := (hb 11).2
  norm_num [fiberRank, relativeRank] at h₁ h₂ h₃ h₄
  omega

private theorem beta_fourteen_eq_fifteen : beta 14 = beta 15 := by
  obtain ⟨d, _, hb, hr⟩ := exists_spinNine_rank_formula
  have h₁ := hr 14
  have h₂ := hr 15
  have h₃ := (hb 13).1
  have h₄ := (hb 15).1
  norm_num [fiberRank, relativeRank] at h₁ h₂ h₃ h₄
  omega

private theorem beta_eighteen_formula : beta 18 = 2 + 2 * beta 17 := by
  obtain ⟨d, _, hb, hr⟩ := exists_spinNine_rank_formula
  have h₁ := hr 17
  have h₂ := hr 18
  have h₃ := hr 19
  have h₄ := (hb 16).1
  have h₅ := (hb 19).1
  have h₆ : beta 17 = beta 19 := finrank_spinNineRationalHomology_eq_compl 17 19 (by decide)
  norm_num [fiberRank, relativeRank] at h₁ h₂ h₃ h₄ h₅
  omega

private theorem beta_zero : beta 0 = 1 := by
  obtain ⟨d, _, hb, hr⟩ := exists_spinNine_rank_formula
  have h := hr 0
  have h' := (hb 0).2
  norm_num [fiberRank, relativeRank] at h h'
  omega

private theorem beta_three : beta 3 = 1 := by
  obtain ⟨d, _, hb, hr⟩ := exists_spinNine_rank_formula
  have h := hr 3
  have h' := (hb 3).2
  have h'' := (hb 2).2
  norm_num [fiberRank, relativeRank] at h h' h''
  omega

private theorem beta_seven : beta 7 = 1 :=
  (spinQuotientIso 7).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientSeventhRationalHomology 8 (by decide))

private theorem beta_eight : beta 8 = 0 :=
  (spinQuotientIso 8).toLinearEquiv.finrank_eq.trans
    (ModuleCat.finrank_eq_zero_of_isZero (isZero_rotationQuotientEighthRationalHomology 8 (by decide)))

private theorem beta_twentyEight : beta 28 = 0 :=
  (finrank_spinNineRationalHomology_eq_compl 28 8 (by decide)).trans beta_eight

private theorem beta_twentyNine : beta 29 = 1 :=
  (finrank_spinNineRationalHomology_eq_compl 29 7 (by decide)).trans beta_seven

private theorem beta_lower_support {j : ℕ} (hj : j < 17) (hn : beta j ≠ 0) :
    j = 0 ∨ j = 3 ∨ j = 7 ∨ j = 10 ∨ j = 11 ∨ j = 14 ∨ j = 15 := by
  have hm : j ∈ ({0, 3, 7, 8, 10, 11, 14, 15, 17, 18, 19, 21, 22, 25, 26, 28, 29, 33, 36} : Finset ℕ) := by
    by_contra h
    exact hn (beta_eq_zero_of_notMem j h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hn₈ : j ≠ 8 := fun h => hn (h ▸ beta_eight)
  omega

private instance spinNineFinite (j : ℕ) : Module.Finite ℚ (H X j) := finite_spinNine j

private instance spinNineCohomologyFinite (j : ℕ) : Module.Finite ℚ (ratCoh X j) :=
  (X.finite_singularCohomology_iff j).2 (finite_spinNine j)

private instance spinNinePathConnected : PathConnectedSpace X := by
  let : SimplyConnectedSpace X := simplyConnectedSpace_realCliffordSpinGroupZero 9 (by decide)
  infer_instance

private def spinNineMul : X ⊗ X ⟶ X :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

private theorem spinNineMul_left : leftInclusion X 1 ≫ spinNineMul = 𝟙 X := by
  unfold leftInclusion spinNineMul
  ext x
  exact congrArg Subtype.val (mul_one x)

private theorem spinNineMul_right : rightInclusion X 1 ≫ spinNineMul = 𝟙 X := by
  unfold rightInclusion spinNineMul
  ext x
  exact congrArg Subtype.val (one_mul x)

private theorem ratCoh_zero {j : ℕ} (hj : beta j = 0) (a : ratCoh X j) : a = 0 := by
  have h : finrank ℚ (ratCoh X j) = 0 := (X.finrank_singularCohomology j).trans hj
  exact (Module.finrank_zero_iff.mp h).elim a 0

private theorem beta_pos_cup {p q : ℕ} (hpq : p ≠ q)
    (hp : p = 3 ∨ p = 7 ∨ p = 11) (hq : q = 3 ∨ q = 7 ∨ q = 11)
    (h₁ : 0 < beta p) (h₂ : 0 < beta q) : 0 < beta (p + q) := by
  have hs (j : ℕ) (hj : j = 3 ∨ j = 7 ∨ j = 11) (i k : ℕ) (hi : 0 < i) (hk : 0 < k)
      (h : i + k = j) : beta i * beta k = 0 := by
    by_contra hc
    have hi' := beta_lower_support (show i < 17 by omega) (fun h => hc (by rw [h, zero_mul]))
    have hk' := beta_lower_support (show k < 17 by omega) (fun h => hc (by rw [h, mul_zero]))
    omega
  exact finrank_fieldHomology_add_pos_of_unital_mul 1 spinNineMul
    spinNineMul_left spinNineMul_right beta_zero (by omega) (by omega) hpq (hs p hp) (hs q hq) h₁ h₂

private theorem exists_nonzero_cohomology {j : ℕ} (hj : beta j = 1) :
    ∃ a : ratCoh X j, a ≠ 0 := by
  have h : finrank ℚ (ratCoh X j) = 1 := (X.finrank_singularCohomology j).trans hj
  exact Module.finrank_pos_iff_exists_ne_zero.mp (h.symm ▸ Nat.one_pos)

private theorem scalar_cohomology {j : ℕ} (hj : beta j = 1) {a : ratCoh X j} (ha : a ≠ 0)
    (b : ratCoh X j) : ∃ r : ℚ, r • a = b :=
  (finrank_eq_one_iff_of_ne_zero' a ha).mp ((X.finrank_singularCohomology j).trans hj) b

private theorem odd_square_zero {j n : ℕ} (h : j + j = n) (hj : Odd j) (a : ratCoh X j) :
    cup X h a a = 0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  exact X.singularCup_self_eq_zero_of_odd ℚ (u := (λ_ Rat).inv)
    (by simp [MonoidalCategory.unitors_inv_equal]) (μ := (λ_ Rat).hom)
    (by simp [MonoidalCategory.unitors_inv_equal]) hj h a

private theorem cup_span_three_add {s : ℕ} (hs : s = 7 ∨ s = 11) (hβ : beta s = 1)
    {a : ratCoh X 3} (ha : a ≠ 0) {b : ratCoh X s} (hb : b ≠ 0) :
    rationalCupDecomposables X (3 + s) = ℚ ∙ cup X rfl a b := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, q, hpq, c, d, hp, hq, rfl⟩
    by_cases hp' : beta p = 0
    · rw [ratCoh_zero hp' c, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    by_cases hq' : beta q = 0
    · rw [ratCoh_zero hq' d, map_zero]
      exact Submodule.zero_mem _
    have hp'' := beta_lower_support (show p < 17 by omega) hp'
    have hq'' := beta_lower_support (show q < 17 by omega) hq'
    have hcases : (p = 3 ∧ q = s) ∨ (p = s ∧ q = 3) ∨ (p = 7 ∧ q = 7) := by omega
    have hmem (u : ratCoh X 3) (v : ratCoh X s) :
        cup X (show 3 + s = 3 + s from rfl) u v ∈ ℚ ∙ cup X rfl a b := by
      obtain ⟨r, rfl⟩ := scalar_cohomology beta_three ha u
      obtain ⟨t, rfl⟩ := scalar_cohomology hβ hb v
      simp only [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem c d
    · have hc := X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
        (by simp [MonoidalCategory.unitors_inv_equal]) rfl d c
      change cup X hpq c d = _ at hc
      rw [hc, ← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (hmem d c)
    · obtain ⟨u, hu⟩ := exists_nonzero_cohomology beta_seven
      obtain ⟨r, rfl⟩ := scalar_cohomology beta_seven hu c
      obtain ⟨t, rfl⟩ := scalar_cohomology beta_seven hu d
      simp [LinearMap.smul_apply, odd_square_zero hpq (by decide : Odd 7)]
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl : w = cup X (show 3 + s = 3 + s from rfl) a b := hw
    exact Submodule.subset_span ⟨3, s, rfl, a, b, by decide, by omega, rfl⟩

private theorem cup_span_top_of_even {j : ℕ} (hj : 0 < j) (heven : Even j) (hz : beta (j + j) = 0) :
    rationalCupDecomposables X j = ⊤ := by
  apply top_unique
  intro a _
  by_contra ha
  exact cup_square_ne_zero_of_even_indecomposable (1 : X) spinNineMul spinNineMul_left spinNineMul_right
    hj heven a ha (ratCoh_zero hz _)

private theorem beta_three_add_eq_one {s : ℕ} (hs : s = 7 ∨ s = 11) (hs' : beta s = 1)
    (hz : beta ((3 + s) + (3 + s)) = 0) : beta (3 + s) = 1 := by
  have hpos := beta_pos_cup (p := 3) (q := s) (by omega) (Or.inl rfl) (by omega)
    (by rw [beta_three]; decide) (by rw [hs']; decide)
  obtain ⟨a, ha⟩ := exists_nonzero_cohomology beta_three
  obtain ⟨b, hb⟩ := exists_nonzero_cohomology hs'
  have hspan := cup_span_three_add hs hs' ha hb
  have htop : rationalCupDecomposables X (3 + s) = ⊤ := cup_span_top_of_even (by omega)
    (by rcases hs with rfl | rfl <;> decide) hz
  rw [htop] at hspan
  have hne : cup X (show 3 + s = 3 + s from rfl) a b ≠ 0 := by
    intro h
    rw [h, Submodule.span_zero_singleton] at hspan
    have hr : finrank ℚ (ratCoh X (3 + s)) = 0 := by
      rw [← finrank_top, hspan, finrank_bot]
    exact (Nat.ne_of_gt hpos) ((X.finrank_singularCohomology (3 + s)).symm.trans hr)
  exact (X.finrank_singularCohomology (3 + s)).symm.trans
    ((finrank_eq_one_iff_of_ne_zero _ hne).2 hspan.symm)

private theorem beta_ten : beta 10 = 1 :=
  beta_three_add_eq_one (s := 7) (Or.inl rfl) beta_seven
    (beta_eq_zero_of_notMem 20 (by decide))

private theorem beta_eleven : beta 11 = 1 := beta_ten_eq_eleven.symm.trans beta_ten

private theorem beta_fourteen : beta 14 = 1 :=
  beta_three_add_eq_one (s := 11) (Or.inr rfl) beta_eleven beta_twentyEight

private theorem cup_three_fourteen_zero (a : ratCoh X 3) (b : ratCoh X 14) : cup X rfl a b = 0 := by
  obtain ⟨c, hc⟩ := exists_nonzero_cohomology beta_three
  obtain ⟨d, hd⟩ := exists_nonzero_cohomology beta_eleven
  obtain ⟨r, rfl⟩ := scalar_cohomology beta_three hc a
  have hb : b ∈ ℚ ∙ cup X (show 3 + 11 = 14 from rfl) c d := by
    have h := cup_span_three_add (s := 11) (Or.inr rfl) beta_eleven hc hd
    have ht := cup_span_top_of_even (j := 14) (by decide) (by decide) beta_twentyEight
    exact (ht.symm.trans h) ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
  have h := (X.singularCup_assoc_unit ℚ (p := 3) (q := 3) (r := 11)
    (m := 6) (m' := 14) (n := 17) rfl rfl rfl rfl c c d).symm
  change cup X rfl c (cup X rfl c d) = cup X rfl (cup X rfl c c) d at h
  rw [odd_square_zero rfl (by decide : Odd 3), map_zero, LinearMap.zero_apply] at h
  simp only [map_smul, LinearMap.smul_apply, h, smul_zero]

private theorem cup_seven_ten_zero (a : ratCoh X 7) (b : ratCoh X 10) : cup X rfl a b = 0 := by
  obtain ⟨c, hc⟩ := exists_nonzero_cohomology beta_three
  obtain ⟨d, hd⟩ := exists_nonzero_cohomology beta_seven
  obtain ⟨r, rfl⟩ := scalar_cohomology beta_seven hd a
  have hb : b ∈ ℚ ∙ cup X (show 3 + 7 = 10 from rfl) c d := by
    have h := cup_span_three_add (s := 7) (Or.inl rfl) beta_seven hc hd
    have ht := cup_span_top_of_even (j := 10) (by decide) (by decide) (beta_eq_zero_of_notMem 20 (by decide))
    exact (ht.symm.trans h) ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
  have h := (X.singularCup_assoc_unit ℚ (p := 7) (q := 3) (r := 7)
    (m := 10) (m' := 10) (n := 17) rfl rfl rfl rfl d c d).symm
  change cup X rfl d (cup X rfl c d) = cup X rfl (cup X rfl d c) d at h
  have hs : cup X (show 7 + 3 = 10 from rfl) d c = -cup X (show 3 + 7 = 10 from rfl) c d := by
    have hc := X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
      (by simp [MonoidalCategory.unitors_inv_equal]) (show 3 + 7 = 10 from rfl) c d
    change cup X (show 7 + 3 = 10 from rfl) d c =
      ((-1 : ℤ) ^ (3 * 7)) • cup X (show 3 + 7 = 10 from rfl) c d at hc
    simpa only [show (-1 : ℤ) ^ (3 * 7) = -1 by decide, neg_one_zsmul] using hc
  rw [hs, map_neg, LinearMap.neg_apply, X.singularCup_assoc_unit ℚ rfl rfl rfl rfl c d d,
    odd_square_zero rfl (by decide : Odd 7), map_zero, neg_zero] at h
  simp only [map_smul, LinearMap.smul_apply, h, smul_zero]

private theorem cup_decomposables_three_or_seventeen_eq_bot {n : ℕ} (hn : n = 3 ∨ n = 17) :
    rationalCupDecomposables X n = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro w ⟨p, q, h, a, b, hp, hq, rfl⟩
  change cup X h a b ∈ (⊥ : Submodule ℚ (ratCoh X n))
  rw [Submodule.mem_bot]
  by_cases hp' : beta p = 0
  · rw [ratCoh_zero hp' a, map_zero, LinearMap.zero_apply]
  by_cases hq' : beta q = 0
  · rw [ratCoh_zero hq' b, map_zero]
  have hp'' := beta_lower_support (show p < 17 by omega) hp'
  have hq'' := beta_lower_support (show q < 17 by omega) hq'
  have hcase : n = 17 ∧ ((p = 3 ∧ q = 14) ∨ (p = 14 ∧ q = 3) ∨
      (p = 7 ∧ q = 10) ∨ (p = 10 ∧ q = 7)) := by omega
  obtain ⟨rfl, hcase⟩ := hcase
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cup_three_fourteen_zero a b
  · rw [show cup X h a b = ((-1 : ℤ) ^ (3 * 14)) • cup X rfl b a from
      X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
        (by simp [MonoidalCategory.unitors_inv_equal]) rfl b a, cup_three_fourteen_zero, zsmul_zero]
  · exact cup_seven_ten_zero a b
  · rw [show cup X h a b = ((-1 : ℤ) ^ (7 * 10)) • cup X rfl b a from
      X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
        (by simp [MonoidalCategory.unitors_inv_equal]) rfl b a, cup_seven_ten_zero, zsmul_zero]

private theorem beta_seventeen : beta 17 = 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := exists_nonzero_cohomology beta_three
  have h17 : 0 < finrank ℚ (ratCoh X 17) :=
    (X.finrank_singularCohomology (k := ℚ) 17).symm ▸ Nat.pos_of_ne_zero h
  obtain ⟨b, hb⟩ : ∃ b : ratCoh X 17, b ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.mp h17
  have ha' : a ∉ rationalCupDecomposables X 3 := by
    rw [cup_decomposables_three_or_seventeen_eq_bot (Or.inl rfl), Submodule.mem_bot]
    exact ha
  have hb' : b ∉ rationalCupDecomposables X 17 := by
    rw [cup_decomposables_three_or_seventeen_eq_bot (Or.inr rfl), Submodule.mem_bot]
    exact hb
  exact cup_ne_zero_of_indecomposable_of_ne (1 : X) spinNineMul spinNineMul_left spinNineMul_right
    (by decide) (by decide) (by decide) a b ha' hb'
      (ratCoh_zero (beta_eq_zero_of_notMem 20 (by decide)) _)


/-- The rational Betti numbers of `Spin(9)`. -/
theorem finrank_spinNineRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 9)) j) =
      if j = 18 then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 21, 22, 25, 26, 29, 33, 36} : Finset ℕ) then 1 else 0 := by
  change beta j = _
  have h₁₅ : beta 15 = 1 := beta_fourteen_eq_fifteen.symm.trans beta_fourteen
  have h₁₈ : beta 18 = 2 := by rw [beta_eighteen_formula, beta_seventeen]
  have h₁₉ : beta 19 = 0 :=
    (finrank_spinNineRationalHomology_eq_compl 19 17 (by decide)).trans beta_seventeen
  have h₂₁ : beta 21 = 1 := (finrank_spinNineRationalHomology_eq_compl 21 15 (by decide)).trans h₁₅
  have h₂₂ : beta 22 = 1 := (finrank_spinNineRationalHomology_eq_compl 22 14 (by decide)).trans beta_fourteen
  have h₂₅ : beta 25 = 1 := (finrank_spinNineRationalHomology_eq_compl 25 11 (by decide)).trans beta_eleven
  have h₂₆ : beta 26 = 1 := (finrank_spinNineRationalHomology_eq_compl 26 10 (by decide)).trans beta_ten
  have h₃₃ : beta 33 = 1 := (finrank_spinNineRationalHomology_eq_compl 33 3 (by decide)).trans beta_three
  have h₃₆ : beta 36 = 1 := (finrank_spinNineRationalHomology_eq_compl 36 0 (by decide)).trans beta_zero
  by_cases hj : j ∈ ({0, 3, 7, 8, 10, 11, 14, 15, 17, 18, 19, 21, 22, 25, 26, 28, 29, 33, 36} : Finset ℕ)
  · have hj' : j ≤ 36 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    interval_cases j <;>
      norm_num [beta_zero, beta_three, beta_seven, beta_eight, beta_ten, beta_eleven, beta_fourteen,
        h₁₅, beta_seventeen, h₁₈, h₁₉, h₂₁, h₂₂, h₂₅, h₂₆, beta_twentyEight, beta_twentyNine, h₃₃, h₃₆]
    all_goals exact beta_eq_zero_of_notMem _ (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [ite_eq_right (by omega), ite_eq_right (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)]
    exact beta_eq_zero_of_notMem j (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)

/-- The rational Betti numbers of the eight-sphere simplex rotation quotient. -/
theorem finrank_rotationQuotientEightRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 8)) j) =
      if j = 18 then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 21, 22, 25, 26, 29, 33, 36} : Finset ℕ) then 1 else 0 :=
  (spinQuotientIso j).toLinearEquiv.finrank_eq.symm.trans (finrank_spinNineRationalHomology j)

/-- The rational Betti numbers of the critical geodesic thickening of the eight-sphere. -/
theorem finrank_criticalGeodesicEightSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 8))
        (Real.arccos (-1 / ((8 : ℝ) + 1))))))).homology j) =
      if j = 27 then 2 else
      if j ∈ ({0, 12, 16, 19, 20, 23, 24, 30, 31, 34, 35, 38, 42, 45} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 8))
      (Real.arccos (-1 / ((8 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 8).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₁₀ : 10 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₁₀
    have htwo : b + 1 = 18 ↔ b + 10 = 27 := by omega
    have hone : b + 1 ∈ ({0, 3, 7, 10, 11, 14, 15, 21, 22, 25, 26, 29, 33, 36} : Finset ℕ) ↔
        b + 10 ∈ ({0, 12, 16, 19, 20, 23, 24, 30, 31, 34, 35, 38, 42, 45} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 8 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 8)) (b + 1)) = _
    simp only [finrank_rotationQuotientEightRationalHomology, htwo, hone]
  rw [ite_eq_right (by omega), ite_eq_right (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 8)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The rational Betti numbers of the critical chordal thickening of the eight-sphere. -/
theorem finrank_criticalChordalEightSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 8)
        (Real.sqrt (2 + 2 / ((8 : ℝ) + 1))))))).homology j) =
      if j = 27 then 2 else
      if j ∈ ({0, 12, 16, 19, 20, 23, 24, 30, 31, 34, 35, 38, 42, 45} : Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 8).trans (theorem_5_4_geodesic 8).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicEightSphereRationalHomology j)

end MetricReconstruction
