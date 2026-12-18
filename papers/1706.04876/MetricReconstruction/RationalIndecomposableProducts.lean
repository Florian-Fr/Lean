module

public import MetricReconstruction.RationalLowDegreeProducts

import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

@[expose] public section

/-! # Products detected by indecomposable rational classes -/

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Module TauCeti
open scoped DirectSum MonoidalCategory TensorProduct

namespace MetricReconstruction

private abbrev Rat := 𝟙_ (ModuleCat.{0} ℚ)

private abbrev crossCup (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (a : ratCoh X p) (b : ratCoh X q) : ratCoh (X ⊗ X) n :=
  cup (X ⊗ X) h (leftPull X p a) (rightPull X q b)

/-- The span of cup products with two positive-degree factors. -/
def rationalCupDecomposables (X : TopCat.{0}) (n : ℕ) : Submodule ℚ (ratCoh X n) :=
  Submodule.span ℚ {w | ∃ (p q : ℕ) (h : p + q = n) (a : ratCoh X p) (b : ratCoh X q),
    0 < p ∧ 0 < q ∧ w = cup X h a b}

private def mixedCupSpan (X : TopCat.{0}) (n : ℕ) : Submodule ℚ (ratCoh (X ⊗ X) n) :=
  Submodule.span ℚ {w | ∃ (p q : ℕ) (h : p + q = n) (a : ratCoh X p) (b : ratCoh X q),
    0 < p ∧ 0 < q ∧ w = crossCup X h a b}

private theorem crossCup_span_eq_top (X : TopCat.{0}) (n : ℕ)
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] :
    Submodule.span ℚ {w : ratCoh (X ⊗ X) n |
      ∃ (p q : ℕ) (h : p + q = n) (a : ratCoh X p) (b : ratCoh X q), w = crossCup X h a b} = ⊤ := by
  classical
  let ι (p : ℕ) := Module.Free.ChooseBasisIndex ℚ (ratCoh X p)
  let b (p : ℕ) : Module.Basis (ι p) ℚ (ratCoh X p) := Module.Free.chooseBasis ℚ (ratCoh X p)
  let L := TopCat.lerayHirschProd X X n b
  have hsurj : Function.Surjective L := (TopCat.lerayHirschProd_bijective X b
    (fun p _ => inferInstanceAs (Module.Finite ℚ (fieldHomology ℚ X p)))).2
  apply top_unique
  intro w hw
  clear hw
  obtain ⟨v, rfl⟩ := hsurj w
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | of i v =>
    obtain ⟨⟨⟨p, q⟩, h⟩, i⟩ := i
    have hw : crossCup X (p := q) (q := p) (by omega) v (b p i) ∈
        Submodule.span ℚ {w : ratCoh (X ⊗ X) n |
          ∃ (p q : ℕ) (h : p + q = n) (a : ratCoh X p) (b : ratCoh X q), w = crossCup X h a b} :=
      Submodule.subset_span ⟨q, p, by omega, v, b p i, rfl⟩
    exact (TopCat.lerayHirschProd_lof X X n b p q h i v).symm ▸ hw
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

private theorem pull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℕ)
    (a : ratCoh Z j) : pull f j (pull g j a) = pull (f ≫ g) j a :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (R := Rat) (M := Rat) (k := ℚ) f g j) a).symm

private theorem pull_id (X : TopCat.{0}) (j : ℕ) (a : ratCoh X j) :
    pull (𝟙 X) j a = a :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id
    (R := Rat) (M := Rat) (k := ℚ) X j) a

private theorem pull_const (X Y : TopCat.{0}) (e : Y) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh Y j) :
    pull (TopCat.ofHom (ContinuousMap.const X e)) j a = 0 :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    (R := Rat) (M := Rat) (k := ℚ) (f := TopCat.ofHom (ContinuousMap.const X e))
    ⟨e, ⟨ContinuousMap.Homotopy.refl _⟩⟩ hj) a

private theorem pull_left_left (X : TopCat.{0}) (e : X) (j : ℕ) (a : ratCoh X j) :
    pull (leftInclusion X e) j (leftPull X j a) = a := by
  rw [pull_comp, leftInclusion, CartesianMonoidalCategory.lift_fst, pull_id]

private theorem pull_right_right (X : TopCat.{0}) (e : X) (j : ℕ) (a : ratCoh X j) :
    pull (rightInclusion X e) j (rightPull X j a) = a := by
  rw [pull_comp, rightInclusion, CartesianMonoidalCategory.lift_snd, pull_id]

private theorem pull_left_right (X : TopCat.{0}) (e : X) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh X j) : pull (leftInclusion X e) j (rightPull X j a) = 0 := by
  rw [pull_comp, leftInclusion, CartesianMonoidalCategory.lift_snd, pull_const X X e hj]

private theorem pull_right_left (X : TopCat.{0}) (e : X) {j : ℕ} (hj : j ≠ 0)
    (a : ratCoh X j) : pull (rightInclusion X e) j (leftPull X j a) = 0 := by
  rw [pull_comp, rightInclusion, CartesianMonoidalCategory.lift_fst, pull_const X X e hj]

private theorem pull_one {X Y : TopCat.{0}} (f : X ⟶ Y) :
    pull f 0 (Y.singularCohomologyZeroOne (k := ℚ)) = X.singularCohomologyZeroOne := by
  apply singularCohomologyZero_ext
  intro x
  change singularCohomologyZeroEval x (TopCat.singularCohomologyMap f 0 _) = _
  rw [singularCohomologyZeroEval_naturality]
  simp only [singularCohomologyZeroEval_singularCohomologyZeroOne]

private theorem pull_mul_decomp {X : TopCat.{0}} [PathConnectedSpace X]
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {n : ℕ} (hn : n ≠ 0) (a : ratCoh X n) :
    ∃ w ∈ mixedCupSpan X n, pull m n a = leftPull X n a + rightPull X n a + w := by
  let P := X ⊗ X
  let l := pull (leftInclusion X e) n
  let r := pull (rightInclusion X e) n
  let R : ratCoh P n →ₗ[ℚ] ratCoh P n :=
    LinearMap.id - ((leftPull X n).comp l + (rightPull X n).comp r)
  have hR (z : ratCoh P n) : R z = z - (leftPull X n (l z) + rightPull X n (r z)) := rfl
  have hL (c : ratCoh X n) : R (leftPull X n c) = 0 := by
    rw [hR, show l (leftPull X n c) = c from pull_left_left X e n c,
      show r (leftPull X n c) = 0 from pull_right_left X e hn c, map_zero, add_zero, sub_self]
  have hR' (c : ratCoh X n) : R (rightPull X n c) = 0 := by
    rw [hR, show l (rightPull X n c) = 0 from pull_left_right X e hn c,
      show r (rightPull X n c) = c from pull_right_right X e n c, map_zero, zero_add, sub_self]
  have hmem : ∀ z, R z ∈ mixedCupSpan X n := by
    intro z
    have htop := crossCup_span_eq_top X n
    have hz : z ∈ Submodule.span ℚ {w : ratCoh P n |
      ∃ (p q : ℕ) (h : p + q = n) (b : ratCoh X p) (c : ratCoh X q), w = crossCup X h b c} :=
      htop.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, q, h, b, c, rfl⟩ := hz
      by_cases hp : p = 0
      · subst p
        obtain rfl : q = n := by omega
        rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne e b]
        simp only [crossCup, map_smul, LinearMap.smul_apply]
        rw [show leftPull X 0 (X.singularCohomologyZeroOne (k := ℚ)) = P.singularCohomologyZeroOne from
          pull_one (CartesianMonoidalCategory.fst X X)]
        rw [TopCat.singularCup_singularCohomologyZeroOne_left, hR', smul_zero]
        exact Submodule.zero_mem _
      by_cases hq : q = 0
      · subst q
        obtain rfl : p = n := by omega
        rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne e c]
        simp only [crossCup, map_smul]
        rw [show rightPull X 0 (X.singularCohomologyZeroOne (k := ℚ)) = P.singularCohomologyZeroOne from
          pull_one (CartesianMonoidalCategory.snd X X)]
        rw [TopCat.singularCup_singularCohomologyZeroOne_right, hL, smul_zero]
        exact Submodule.zero_mem _
      have hl : l (crossCup X h b c) = 0 := by
        change pull (leftInclusion X e) n (cup P h (leftPull X p b) (rightPull X q c)) = 0
        rw [cup_natural, pull_left_right X e hq, map_zero]
      have hr : r (crossCup X h b c) = 0 := by
        change pull (rightInclusion X e) n (cup P h (leftPull X p b) (rightPull X q c)) = 0
        rw [cup_natural, pull_right_left X e hp, map_zero, LinearMap.zero_apply]
      rw [hR, hl, hr, map_zero, map_zero, add_zero, sub_zero]
      exact Submodule.subset_span ⟨p, q, h, b, c, Nat.pos_of_ne_zero hp, Nat.pos_of_ne_zero hq, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb
  refine ⟨R (pull m n a), hmem _, ?_⟩
  rw [hR, show l (pull m n a) = a from by
    change pull (leftInclusion X e) n (pull m n a) = a
    rw [pull_comp, hm₁, pull_id],
    show r (pull m n a) = a from by
      change pull (rightInclusion X e) n (pull m n a) = a
      rw [pull_comp, hm₂, pull_id]]
  abel

private theorem cup_assoc (X : TopCat.{0}) {p q r t u n : ℕ}
    (h₁ : p + q = t) (h₂ : t + r = n) (h₃ : q + r = u) (h₄ : p + u = n)
    (a : ratCoh X p) (b : ratCoh X q) (c : ratCoh X r) :
    cup X h₂ (cup X h₁ a b) c = cup X h₄ a (cup X h₃ b c) :=
  X.singularCup_assoc_unit ℚ h₁ h₂ h₃ h₄ a b c

private theorem cup_swap (X : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n) (a : ratCoh X p) (b : ratCoh X q) :
    cup X h' b a = ((-1 : ℤ) ^ (p * q)) • cup X h a b :=
  X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
    (by simp [MonoidalCategory.unitors_inv_equal]) h a b

private theorem crossCup_right_unit (X : TopCat.{0}) {n : ℕ} (a : ratCoh X n) :
    crossCup X (Nat.add_zero n) a (X.singularCohomologyZeroOne (k := ℚ)) = leftPull X n a := by
  change cup (X ⊗ X) (Nat.add_zero n) (leftPull X n a) (rightPull X 0 X.singularCohomologyZeroOne) = _
  rw [pull_one (CartesianMonoidalCategory.snd X X), TopCat.singularCup_singularCohomologyZeroOne_right]

private theorem crossCup_left_unit (X : TopCat.{0}) {n : ℕ} (a : ratCoh X n) :
    crossCup X (Nat.zero_add n) (X.singularCohomologyZeroOne (k := ℚ)) a = rightPull X n a := by
  change cup (X ⊗ X) (Nat.zero_add n) (leftPull X 0 X.singularCohomologyZeroOne) (rightPull X n a) = _
  rw [pull_one (CartesianMonoidalCategory.fst X X), TopCat.singularCup_singularCohomologyZeroOne_left]

private theorem crossCup_mul (X : TopCat.{0}) {a b c d p q n : ℕ}
    (h₁ : a + b = p) (h₂ : c + d = q) (h : p + q = n)
    (A : ratCoh X a) (B : ratCoh X b) (C : ratCoh X c) (D : ratCoh X d) :
    cup (X ⊗ X) h (crossCup X h₁ A B) (crossCup X h₂ C D) =
      ((-1 : ℤ) ^ (c * b)) • crossCup X (p := a + c) (q := b + d) (by omega)
        (cup X rfl A C) (cup X rfl B D) := by
  let P := X ⊗ X
  let W := leftPull X a A
  let T := rightPull X b B
  let U := leftPull X c C
  let V := rightPull X d D
  have hswap : cup P (show b + c = c + b by omega) T U =
      ((-1 : ℤ) ^ (c * b)) • cup P rfl U T := cup_swap P rfl (by omega) U T
  have h₃ : b + q = b + (c + d) := by omega
  have h₄ : a + (b + (c + d)) = n := by omega
  have h₅ : (c + b) + d = b + (c + d) := by omega
  have h₆ : c + (b + d) = b + (c + d) := by omega
  have h₇ : (a + c) + (b + d) = n := by omega
  change cup P h (cup P h₁ W T) (cup P h₂ U V) =
    ((-1 : ℤ) ^ (c * b)) • cup P h₇
      (leftPull X (a + c) (cup X rfl A C)) (rightPull X (b + d) (cup X rfl B D))
  rw [cup_assoc P h₁ h h₃ h₄, ← cup_assoc P (show b + c = c + b by omega) h₅ h₂ h₃,
    hswap, map_zsmul, LinearMap.smul_apply, map_zsmul, cup_assoc P rfl h₅ rfl h₆,
    ← cup_assoc P rfl h₇ h₆ h₄]
  rw [cup_natural (CartesianMonoidalCategory.fst X X), cup_natural (CartesianMonoidalCategory.snd X X)]

private def bidegreeCycle (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) : fieldHomology ℚ (X ⊗ X) n :=
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ Rat).inv).app
    (TopCat.toSSet.obj (X ⊗ X))
  (asIso (homologyMap e n)).toLinearEquiv.symm
    (X.singularHomologyCross X Rat Rat p q n h (x ⊗ₜ y))

private def bidegreeEval (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) : ratCoh (X ⊗ X) n →ₗ[ℚ] ℚ :=
  (Module.Dual.eval ℚ _ (bidegreeCycle X h x y)).comp
    ((X ⊗ X).singularCohomologyDualEquiv n).toLinearMap

private theorem bidegreeEval_crossCup_aux (X : TopCat.{0}) {p q i j n : ℕ}
    (h : p + q = n) (h' : i + j = n)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) (a : ratCoh X i) (b : ratCoh X j) :
    bidegreeEval X h x y (crossCup X h' a b) =
      (X ⊗ X).singularKronecker ℚ n (TauCeti.singularCross ℚ X X (λ_ Rat).hom i j n h' a b)
        (X.singularHomologyCross X Rat Rat p q n h (x ⊗ₜ y)) := by
  let P := X ⊗ X
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ Rat).inv).app (TopCat.toSSet.obj P)
  let w := X.singularHomologyCross X Rat Rat p q n h (x ⊗ₜ y)
  let z := bidegreeCycle X h x y
  have hz : homologyMap e n z = w := (asIso (homologyMap e n)).toLinearEquiv.apply_symm_apply w
  have hc := TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross ℚ X X (λ_ Rat).inv
    (λ_ Rat).hom i j n h' a b
  change crossCup X h' a b = _ at hc
  change (P.singularCohomologyDualEquiv n (crossCup X h' a b)) z = _
  rw [TopCat.singularCohomologyDualEquiv_apply, hc, TopCat.singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) z).trans ?_
  rw [TopCat.singularKronecker_def]
  let k := TauCeti.ChainComplex.kronecker ℚ _ Rat n
    (TauCeti.singularCross ℚ X X (λ_ Rat).hom i j n h' a b)
  exact congrArg (fun z' => k z') hz

private theorem bidegreeEval_crossCup (X : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n) (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q)
    (a : ratCoh X p) (b : ratCoh X q) :
    bidegreeEval X h x y (crossCup X h a b) =
      X.singularKronecker ℚ p a x * X.singularKronecker ℚ q b y := by
  rw [bidegreeEval_crossCup_aux]
  have he := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_singularKronecker_singularCross
      (μ := (λ_ Rat).hom) (k := ℚ) X X p q n h a b) (x ⊗ₜ y)
  simpa [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] using he

private theorem bidegreeEval_crossCup_of_ne (X : TopCat.{0}) {p q i j n : ℕ}
    (h : p + q = n) (h' : i + j = n) (hp : p ≠ i)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) (a : ratCoh X i) (b : ratCoh X j) :
    bidegreeEval X h x y (crossCup X h' a b) = 0 := by
  rw [bidegreeEval_crossCup_aux]
  have he := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_singularKronecker_singularCross_of_ne
      (μ := (λ_ Rat).hom) (k := ℚ) X X p q h h' hp a b) (x ⊗ₜ y)
  simpa [ConcreteCategory.comp_apply] using he

private theorem exists_cycle_separating_submodule (X : TopCat.{0}) {j : ℕ}
    [Module.Finite ℚ (fieldHomology ℚ X j)]
    (S : Submodule ℚ (ratCoh X j)) (a : ratCoh X j) (ha : a ∉ S) :
    ∃ x : fieldHomology ℚ X j, X.singularKronecker ℚ j a x ≠ 0 ∧
      ∀ b ∈ S, X.singularKronecker ℚ j b x = 0 := by
  let W := S.map (X.singularCohomologyDualEquiv j).toLinearMap
  let A := X.singularCohomologyDualEquiv j a
  have hA : A ∉ W := by
    rintro ⟨a', h, ha'⟩
    exact ha ((X.singularCohomologyDualEquiv j).injective ha' ▸ h)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator] at hA
  push Not at hA
  obtain ⟨x, hx, hax⟩ := hA
  refine ⟨x, ?_, fun b hb => ?_⟩
  · simpa only [A, TopCat.singularCohomologyDualEquiv_apply] using hax
  · have h := ((Submodule.mem_dualCoannihilator x).mp hx) (X.singularCohomologyDualEquiv j b)
      ⟨b, hb, rfl⟩
    simpa only [TopCat.singularCohomologyDualEquiv_apply] using h

private theorem exists_annihilating_cycle (X : TopCat.{0}) {j : ℕ}
    [Module.Finite ℚ (fieldHomology ℚ X j)] (a : ratCoh X j) (ha : a ∉ rationalCupDecomposables X j) :
    ∃ x : fieldHomology ℚ X j, X.singularKronecker ℚ j a x ≠ 0 ∧
      ∀ b ∈ rationalCupDecomposables X j, X.singularKronecker ℚ j b x = 0 :=
  exists_cycle_separating_submodule X _ a ha

private theorem bidegreeEval_cup_of_mixed_left (X : TopCat.{0})
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] {p q i j n : ℕ}
    (h : p + q = n) (h' : i + j = n) (hj : 0 < j)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q)
    (hx : ∀ a ∈ rationalCupDecomposables X p, X.singularKronecker ℚ p a x = 0)
    (hy : ∀ b ∈ rationalCupDecomposables X q, X.singularKronecker ℚ q b y = 0)
    (u : ratCoh (X ⊗ X) i) (hu : u ∈ mixedCupSpan X i) (v : ratCoh (X ⊗ X) j) :
    bidegreeEval X h x y (cup (X ⊗ X) h' u v) = 0 := by
  let P := X ⊗ X
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, hab, A, B, ha, hb, rfl⟩ := hu
    have hv := crossCup_span_eq_top X j
    have hv' : v ∈ Submodule.span ℚ {v : ratCoh P j |
        ∃ (c d : ℕ) (h : c + d = j) (C : ratCoh X c) (D : ratCoh X d),
          v = crossCup X h C D} := hv.symm ▸ Submodule.mem_top
    induction hv' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, d, hcd, C, D, rfl⟩ := hv
      rw [crossCup_mul, map_zsmul]
      refine (congrArg (fun t : ℚ => ((-1 : ℤ) ^ (c * b)) • t) ?_).trans (zsmul_zero _)
      by_cases he : p = a + c
      · have he' : q = b + d := by omega
        subst p
        subst q
        rw [bidegreeEval_crossCup]
        by_cases hc : 0 < c
        · rw [hx _ (Submodule.subset_span ⟨a, c, rfl, A, C, ha, hc, rfl⟩), zero_mul]
        · have hd : 0 < d := by omega
          rw [hy _ (Submodule.subset_span ⟨b, d, rfl, B, D, hb, hd, rfl⟩), mul_zero]
      · exact bidegreeEval_crossCup_of_ne X h _ he x y _ _
    | zero => rw [map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | smul t v _ hv => rw [map_smul, map_smul, hv, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_zero]
  | smul a b _ hb => rw [map_smul, LinearMap.smul_apply, map_smul, hb, smul_zero]

private theorem bidegreeEval_cup_of_mixed_right (X : TopCat.{0})
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] {p q i j n : ℕ}
    (h : p + q = n) (h' : i + j = n) (hi : 0 < i)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q)
    (hx : ∀ a ∈ rationalCupDecomposables X p, X.singularKronecker ℚ p a x = 0)
    (hy : ∀ b ∈ rationalCupDecomposables X q, X.singularKronecker ℚ q b y = 0)
    (u : ratCoh (X ⊗ X) i) (v : ratCoh (X ⊗ X) j) (hv : v ∈ mixedCupSpan X j) :
    bidegreeEval X h x y (cup (X ⊗ X) h' u v) = 0 := by
  rw [cup_swap (X ⊗ X) (by omega : j + i = n) h', map_zsmul,
    bidegreeEval_cup_of_mixed_left X h (by omega : j + i = n) hi x y hx hy v hv u, zsmul_zero]

private theorem bidegreeEval_pull_cup (X : TopCat.{0}) [PathConnectedSpace X]
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {p q n : ℕ} (h : p + q = n) (hp : 0 < p) (hq : 0 < q)
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q)
    (hx : ∀ a ∈ rationalCupDecomposables X p, X.singularKronecker ℚ p a x = 0)
    (hy : ∀ b ∈ rationalCupDecomposables X q, X.singularKronecker ℚ q b y = 0)
    (a : ratCoh X p) (b : ratCoh X q) :
    bidegreeEval X h x y (pull m n (cup X h a b)) =
      X.singularKronecker ℚ p a x * X.singularKronecker ℚ q b y +
        ((-1 : ℤ) ^ (q * p)) • bidegreeEval X h x y (crossCup X (by omega : q + p = n) b a) := by
  let P := X ⊗ X
  let L := leftPull X p a
  let R := rightPull X p a
  let L' := leftPull X q b
  let R' := rightPull X q b
  let F := bidegreeEval X h x y
  obtain ⟨w, hw, hma⟩ := pull_mul_decomp e m hm₁ hm₂ hp.ne' a
  obtain ⟨v, hv, hmb⟩ := pull_mul_decomp e m hm₁ hm₂ hq.ne' b
  have hLL : F (cup P h L L') = 0 := by
    change F (cup P h (leftPull X p a) (leftPull X q b)) = 0
    rw [← cup_natural, ← crossCup_right_unit X]
    exact bidegreeEval_crossCup_of_ne X h (Nat.add_zero n) (by omega) x y _ _
  have hRR : F (cup P h R R') = 0 := by
    change F (cup P h (rightPull X p a) (rightPull X q b)) = 0
    rw [← cup_natural, ← crossCup_left_unit X]
    exact bidegreeEval_crossCup_of_ne X h (Nat.zero_add n) hp.ne' x y _ _
  have hLR : F (cup P h L R') = X.singularKronecker ℚ p a x * X.singularKronecker ℚ q b y :=
    bidegreeEval_crossCup X h x y a b
  have hRL : F (cup P h R L') =
      ((-1 : ℤ) ^ (q * p)) • F (crossCup X (by omega : q + p = n) b a) := by
    rw [cup_swap P (by omega : q + p = n) h, map_zsmul]
  have hW (z : ratCoh P q) : F (cup P h w z) = 0 :=
    bidegreeEval_cup_of_mixed_left X h h hq x y hx hy w hw z
  have hV (z : ratCoh P p) : F (cup P h z v) = 0 :=
    bidegreeEval_cup_of_mixed_right X h h hp x y hx hy z v hv
  rw [cup_natural, hma, hmb]
  change F (cup P h (L + R + w) (L' + R' + v)) = _
  simp only [map_add, LinearMap.add_apply, hW, hV, hLL, hRR, hLR, hRL, zero_add, add_zero]
  exact add_comm _ _

/-- Nonzero indecomposable classes in distinct positive degrees have nonzero
cup product on a rationally finite-type space with a unital multiplication. -/
theorem cup_ne_zero_of_indecomposable_of_ne {X : TopCat.{0}} [PathConnectedSpace X]
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (a : ratCoh X p) (b : ratCoh X q)
    (ha : a ∉ rationalCupDecomposables X p) (hb : b ∉ rationalCupDecomposables X q) :
    cup X rfl a b ≠ 0 := by
  obtain ⟨x, hax, hx⟩ := exists_annihilating_cycle X a ha
  obtain ⟨y, hby, hy⟩ := exists_annihilating_cycle X b hb
  have h := bidegreeEval_pull_cup X e m hm₁ hm₂ rfl hp hq x y hx hy a b
  rw [bidegreeEval_crossCup_of_ne X rfl (by omega : q + p = p + q) hpq, zsmul_zero, add_zero] at h
  intro hz
  rw [hz, map_zero, map_zero] at h
  let u : ℚ := X.singularKronecker ℚ p a x
  let v : ℚ := X.singularKronecker ℚ q b y
  have hu : u ≠ 0 := hax
  have hv : v ≠ 0 := hby
  have huv : 0 = u * v := h
  exact mul_ne_zero hu hv huv.symm

/-- An indecomposable class in a positive even degree has nonzero rational
cup square on a finite-type space with a unital multiplication. -/
theorem cup_square_ne_zero_of_even_indecomposable {X : TopCat.{0}} [PathConnectedSpace X]
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {p : ℕ} (hp : 0 < p) (heven : Even p) (a : ratCoh X p)
    (ha : a ∉ rationalCupDecomposables X p) : cup X rfl a a ≠ 0 := by
  obtain ⟨x, hax, hx⟩ := exists_annihilating_cycle X a ha
  have h := bidegreeEval_pull_cup X e m hm₁ hm₂ rfl hp hp x x hx hx a a
  rw [bidegreeEval_crossCup, (heven.mul_right p).neg_one_pow, one_smul] at h
  intro hz
  rw [hz, map_zero, map_zero] at h
  let u : ℚ := X.singularKronecker ℚ p a x
  have hu : u ≠ 0 := hax
  have hh : 0 = (2 : ℚ) * (u * u) := by
    rw [two_mul]
    exact h
  exact mul_ne_zero two_ne_zero (mul_ne_zero hu hu) hh.symm

private theorem left_cup_mixed_zero (X : TopCat.{0}) {p q : ℕ}
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) (a : ratCoh X p)
    (w : ratCoh (X ⊗ X) q) (hw : w ∈ mixedCupSpan X q) :
    bidegreeEval X rfl x y (cup (X ⊗ X) rfl (leftPull X p a) w) = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, j, hij, u, v, hi, _, rfl⟩ := hw
    rw [← crossCup_right_unit X, crossCup_mul, map_zsmul]
    rw [bidegreeEval_crossCup_of_ne X rfl _ (by omega : p ≠ p + i), zsmul_zero]
  | zero => rw [map_zero, map_zero]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | smul r v _ hv => rw [map_smul, map_smul, hv, smul_zero]

private theorem right_cup_eval_zero (X : TopCat.{0})
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] {p q : ℕ}
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ X q) (a : ratCoh X p)
    (hy : ∀ (j : ℕ) (hj : p + j = q) (c : ratCoh X j), X.singularKronecker ℚ q (cup X hj a c) y = 0)
    (v : ratCoh (X ⊗ X) q) :
    bidegreeEval X rfl x y (cup (X ⊗ X) rfl (rightPull X p a) v) = 0 := by
  have hv : v ∈ Submodule.span ℚ {w : ratCoh (X ⊗ X) q |
      ∃ (i j : ℕ) (h : i + j = q) (u : ratCoh X i) (z : ratCoh X j), w = crossCup X h u z} :=
    (crossCup_span_eq_top X q).symm ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, j, hij, u, z, rfl⟩ := hv
    rw [← crossCup_left_unit X, crossCup_mul, map_zsmul]
    by_cases he : p = 0 + i
    · rw [Nat.zero_add] at he
      subst i
      have he : p = 0 + p := (Nat.zero_add p).symm
      subst q
      have hz (k : ℕ) (hk : p = k) (h : k + (p + j) = p + (p + j)) (c : ratCoh X k) :
          bidegreeEval X rfl x y (crossCup X h c (cup X rfl a z)) = 0 := by
        subst k
        rw [bidegreeEval_crossCup, hy j rfl z, mul_zero]
      rw [hz _ he, zsmul_zero]
    · rw [bidegreeEval_crossCup_of_ne X rfl _ he, zsmul_zero]
  | zero => rw [map_zero, map_zero]
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | smul r v _ hv => rw [map_smul, map_smul, hv, smul_zero]

private theorem exists_cycle_annihilating_multiples (X : TopCat.{0}) {p q : ℕ}
    [Module.Finite ℚ (fieldHomology ℚ X q)] (a : ratCoh X p) (b : ratCoh X q)
    (hb : b ≠ 0) (h : ¬ ∃ (j : ℕ) (hj : p + j = q) (c : ratCoh X j), cup X hj a c = b) :
    ∃ y : fieldHomology ℚ X q, X.singularKronecker ℚ q b y ≠ 0 ∧
      ∀ (j : ℕ) (hj : p + j = q) (c : ratCoh X j), X.singularKronecker ℚ q (cup X hj a c) y = 0 := by
  by_cases hpq : p ≤ q
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have hm : b ∉ LinearMap.range (cup X rfl a : ratCoh X k →ₗ[ℚ] ratCoh X (p + k)) := by
      rintro ⟨c, hc⟩
      exact h ⟨k, rfl, c, hc⟩
    obtain ⟨y, hy, hz⟩ := exists_cycle_separating_submodule X _ b hm
    refine ⟨y, hy, fun j hj c => ?_⟩
    obtain rfl : j = k := Nat.add_left_cancel hj
    exact hz _ ⟨c, rfl⟩
  · obtain ⟨y, hy, _⟩ := exists_cycle_separating_submodule X ⊥ b (by simpa using hb)
    exact ⟨y, hy, fun j hj _ => by omega⟩

/-- In a connected rationally finite-type space with a unital multiplication,
the annihilator of a nonzero primitive class is contained in its principal ideal.
In degrees below the class, multiplication is injective. -/
theorem exists_cup_of_primitive_cup_eq_zero {X : TopCat.{0}} [PathConnectedSpace X]
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {p q : ℕ} (a : ratCoh X p) (ha : a ≠ 0)
    (hma : pull m p a = leftPull X p a + rightPull X p a)
    (b : ratCoh X q) (h : cup X rfl a b = 0) :
    b = 0 ∨ ∃ (j : ℕ) (hj : p + j = q) (c : ratCoh X j), cup X hj a c = b := by
  by_cases hq : q = 0
  · subst q
    left
    rw [eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne e b] at h ⊢
    rw [map_smul] at h
    change (singularCohomologyZeroEval e b) • cup X (show p + 0 = p from rfl) a (X.singularCohomologyZeroOne (k := ℚ)) = 0 at h
    unfold cup at h
    rw [TopCat.singularCup_singularCohomologyZeroOne_right] at h
    rw [(smul_eq_zero.mp h).resolve_right ha, zero_smul]
  by_contra! hbad
  obtain ⟨x, hx, _⟩ := exists_cycle_separating_submodule X ⊥ a (by simpa using ha)
  obtain ⟨y, hy, hz⟩ := exists_cycle_annihilating_multiples X a b hbad.1
    (fun ⟨j, hj, c, hc⟩ => hbad.2 j hj c hc)
  let F := bidegreeEval X rfl x y
  let P := X ⊗ X
  obtain ⟨w, hw, hmb⟩ := pull_mul_decomp e m hm₁ hm₂ hq b
  have hL : F (cup P rfl (leftPull X p a) (pull m q b)) =
      X.singularKronecker ℚ p a x * X.singularKronecker ℚ q b y := by
    rw [hmb, map_add, map_add, map_add, map_add, ← cup_natural, h, map_zero,
      map_zero, zero_add, show F (cup P rfl (leftPull X p a) w) = 0 from
        left_cup_mixed_zero X x y a w hw, add_zero]
    exact bidegreeEval_crossCup X rfl x y a b
  have hR : F (cup P rfl (rightPull X p a) (pull m q b)) = 0 :=
    right_cup_eval_zero X x y a hz _
  have he := congrArg F (cup_natural m rfl a b)
  rw [h, map_zero, map_zero, hma, map_add, LinearMap.add_apply, map_add, hL, hR, add_zero] at he
  exact (mul_ne_zero (M₀ := ℚ) hx hy) he.symm

/-- Multiplication by an odd rational cohomology class has square zero. -/
theorem cup_primitive_twice_eq_zero (X : TopCat.{0}) {p q : ℕ} (hp : Odd p)
    (a : ratCoh X p) (b : ratCoh X q) : cup X rfl a (cup X rfl a b) = 0 := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  have hs : cup X rfl a a = 0 :=
    X.singularCup_self_eq_zero_of_odd ℚ (u := (λ_ Rat).inv)
      (by simp [MonoidalCategory.unitors_inv_equal]) (μ := (λ_ Rat).hom)
      (by simp [MonoidalCategory.unitors_inv_equal]) hp rfl a
  rw [← cup_assoc X rfl (Nat.add_assoc p p q) rfl rfl, hs, map_zero, LinearMap.zero_apply]

end MetricReconstruction
