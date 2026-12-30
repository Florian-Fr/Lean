module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalFour

import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

@[expose] public section

/-!
# Rational cup products of primitive classes

The field Künneth formula identifies degrees in which every class is primitive
under multiplication. The Kronecker pairing on homology cross products detects
products of primitive classes and powers of even primitive classes.
-/

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Module TauCeti
open scoped MonoidalCategory TensorProduct

namespace TopComb.CriticalSphere

private abbrev Rat := 𝟙_ (ModuleCat.{0} ℚ)

private theorem exists_kronecker_ne_zero {X : TopCat.{0}} {j : ℕ} (a : ratCoh X j)
    (ha : a ≠ 0) : ∃ x : fieldHomology ℚ X j, X.singularKronecker ℚ j a x ≠ 0 := by
  by_contra! h
  have hf : X.singularCohomologyDualEquiv j a = 0 := by
    ext x
    simpa only [TopCat.singularCohomologyDualEquiv_apply, LinearMap.zero_apply] using h x
  exact ha ((X.singularCohomologyDualEquiv j).injective (hf.trans (map_zero _).symm))

private theorem exists_rational_cross_pairing (X Y : TopCat.{0}) {p q p' q' n : ℕ}
    (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    (a : ratCoh X p) (b : ratCoh Y q) (a' : ratCoh X p') (b' : ratCoh Y q')
    (x : fieldHomology ℚ X p) (y : fieldHomology ℚ Y q) :
    ∃ z : fieldHomology ℚ (X ⊗ Y) n,
      (X ⊗ Y).singularKronecker ℚ n
        (cup (X ⊗ Y) h (pull (CartesianMonoidalCategory.fst X Y) p a)
          (pull (CartesianMonoidalCategory.snd X Y) q b)) z =
        X.singularKronecker ℚ p a x * Y.singularKronecker ℚ q b y ∧
      (X ⊗ Y).singularKronecker ℚ n
        (cup (X ⊗ Y) h' (pull (CartesianMonoidalCategory.fst X Y) p' a')
          (pull (CartesianMonoidalCategory.snd X Y) q' b')) z = 0 := by
  let P := X ⊗ Y
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ Rat).inv).app
    (TopCat.toSSet.obj P)
  let w := TopCat.singularHomologyCross X Y Rat Rat p q n h (x ⊗ₜ y)
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap e n)).2 w
  have htransport {i j : ℕ} (hij : i + j = n) (u : ratCoh X i) (v : ratCoh Y j) :
      P.singularKronecker ℚ n (cup P hij (pull (CartesianMonoidalCategory.fst X Y) i u)
        (pull (CartesianMonoidalCategory.snd X Y) j v)) z =
      P.singularKronecker ℚ n (TauCeti.singularCross ℚ X Y (λ_ Rat).hom i j n hij u v) w := by
    have hc := TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross ℚ X Y (λ_ Rat).inv
      (λ_ Rat).hom i j n hij u v
    change cup P hij (pull (CartesianMonoidalCategory.fst X Y) i u)
      (pull (CartesianMonoidalCategory.snd X Y) j v) = _ at hc
    rw [hc, TopCat.singularKronecker_def]
    refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e n _) z).trans ?_
    rw [ConcreteCategory.comp_apply, hz, TopCat.singularKronecker_def]
    rfl
  refine ⟨z, (htransport h a b).trans ?_, (htransport h' a' b').trans ?_⟩
  · have he := ConcreteCategory.congr_hom
      (TopCat.singularHomologyCross_comp_singularKronecker_singularCross
        (μ := (λ_ Rat).hom) (k := ℚ) X Y p q n h a b) (x ⊗ₜ y)
    simpa [P, w, ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply] using he
  · have he := ConcreteCategory.congr_hom
      (TopCat.singularHomologyCross_comp_singularKronecker_singularCross_of_ne
        (μ := (λ_ Rat).hom) (k := ℚ) X Y p q h h' hp a' b') (x ⊗ₜ y)
    simpa [P, w, ConcreteCategory.comp_apply] using he

private theorem pull_mul_eq_projection_sum {X : TopCat.{0}} (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    {j : ℕ} (hj : j ≠ 0) [Module.Finite ℚ (ratCoh (X ⊗ X) j)]
    (hdim : finrank ℚ (ratCoh (X ⊗ X) j) ≤ finrank ℚ (ratCoh X j) + finrank ℚ (ratCoh X j))
    (a : ratCoh X j) : pull m j a = leftPull X j a + rightPull X j a := by
  obtain ⟨w, hw, ha⟩ := exists_pull_mul_decomposition e m hm₁ hm₂ hj ⊥
    (fun w hw => by rw [(Submodule.mem_bot ℚ).mp hw, map_zero])
    (fun w hw => by rw [(Submodule.mem_bot ℚ).mp hw, map_zero])
    (by simpa only [finrank_bot, add_zero] using hdim) a
  simpa only [(Submodule.mem_bot ℚ).mp hw, add_zero] using ha

/-- A positive degree is primitive when each mixed field Künneth summand vanishes. -/
theorem pull_mul_eq_projection_sum_of_noMixed {X : TopCat.{0}} (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (h₀ : finrank ℚ (fieldHomology ℚ X 0) = 1)
    {j : ℕ} (hj : 0 < j)
    (hsplit : ∀ i k : ℕ, 0 < i → 0 < k → i + k = j →
      finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X k) = 0)
    (a : ratCoh X j) : pull m j a = leftPull X j a + rightPull X j a := by
  let P := X ⊗ X
  let : Module.Finite ℚ (ratCoh P j) :=
    (P.finite_singularCohomology_iff j).2 (finite_finrank_fieldHomology_prod ℚ X X j).1
  apply pull_mul_eq_projection_sum e m hm₁ hm₂ hj.ne' _ a
  have hP : finrank ℚ (ratCoh P j) = finrank ℚ (fieldHomology ℚ P j) := P.finrank_singularCohomology j
  have hX : finrank ℚ (ratCoh X j) = finrank ℚ (fieldHomology ℚ X j) := X.finrank_singularCohomology j
  rw [hP, hX, (finite_finrank_fieldHomology_prod ℚ X X j).2,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (i : ℕ) := finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X (j - i))
  calc
    ∑ i ∈ Finset.range (j + 1), f i = ∑ i ∈ ({0, j} : Finset ℕ), f i := by
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp
      · intro i hi hin
        have hil := Finset.mem_range.mp hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hin
        exact hsplit i (j - i) (by omega) (by omega) (by omega)
    _ ≤ finrank ℚ (fieldHomology ℚ X j) + finrank ℚ (fieldHomology ℚ X j) := by
      rw [Finset.sum_insert (by simpa using hj.ne), Finset.sum_singleton]
      have hlast : finrank ℚ (fieldHomology ℚ X (j - j)) = 1 :=
        (congrArg (fun n => finrank ℚ (fieldHomology ℚ X n)) (Nat.sub_self j)).trans h₀
      simp [f, h₀, hlast]

private theorem cup_swap (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (a : ratCoh X p) (b : ratCoh X q) :
    cup X h' b a = (((-1 : ℤ) ^ (p * q) : ℤ) : ℚ) • cup X h a b := by
  rw [Int.cast_smul_eq_zsmul]
  exact X.singularCup_gradedComm_tensorUnit ℚ (μ := (λ_ Rat).hom)
    (by simp [← MonoidalCategory.unitors_equal]) h a b

private theorem cup_swap_even (X : TopCat.{0}) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (heven : Even (p * q)) (a : ratCoh X p) (b : ratCoh X q) :
    cup X h' b a = cup X h a b := by
  rw [cup_swap X h h', heven.neg_one_pow, Int.cast_one, one_smul]

private theorem cross_projection_mix_ne_zero (X : TopCat.{0}) {p q p' q' n : ℕ}
    (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p')
    (a : ratCoh X p) (b : ratCoh X q) (ha : a ≠ 0) (hb : b ≠ 0)
    (a' : ratCoh X p') (b' : ratCoh X q') (r s : ℚ) (hr : r ≠ 0) :
    r • cup (X ⊗ X) h (leftPull X p a) (rightPull X q b) +
      s • cup (X ⊗ X) h' (leftPull X p' a') (rightPull X q' b') ≠ 0 := by
  intro hz0
  let P := X ⊗ X
  obtain ⟨x, hx⟩ := exists_kronecker_ne_zero a ha
  obtain ⟨y, hy⟩ := exists_kronecker_ne_zero b hb
  obtain ⟨z, hz, hz'⟩ := exists_rational_cross_pairing X X h h' hp a b a' b' x y
  have hf := congrArg (fun c : ratCoh P n => P.singularCohomologyDualEquiv n c z) hz0
  let u : ℚ := X.singularKronecker ℚ p a x
  let v : ℚ := X.singularKronecker ℚ q b y
  have hz₁ : (P.singularKronecker ℚ n (cup (X ⊗ X) h (leftPull X p a) (rightPull X q b))).hom z = u * v := hz
  have hz₂ : (P.singularKronecker ℚ n (cup (X ⊗ X) h' (leftPull X p' a') (rightPull X q' b'))).hom z = 0 := hz'
  have hzero : r * (u * v) = 0 := by
    simpa only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      TopCat.singularCohomologyDualEquiv_apply, hz₁, hz₂, mul_zero, add_zero, smul_eq_mul] using hf
  exact (mul_ne_zero hr (mul_ne_zero (show u ≠ 0 from hx) (show v ≠ 0 from hy))) hzero

/-- The cup product of nonzero primitive classes in two distinct degrees is not primitive. -/
theorem cup_not_primitive_of_primitive {X : TopCat.{0}} (m : X ⊗ X ⟶ X) {p q : ℕ} (hpq : p ≠ q)
    (a : ratCoh X p) (b : ratCoh X q) (ha : a ≠ 0) (hb : b ≠ 0)
    (hma : pull m p a = leftPull X p a + rightPull X p a)
    (hmb : pull m q b = leftPull X q b + rightPull X q b) :
    pull m (p + q) (cup X rfl a b) ≠
      leftPull X (p + q) (cup X rfl a b) + rightPull X (p + q) (cup X rfl a b) := by
  intro hab
  let P := X ⊗ X
  let h : p + q = p + q := rfl
  have h' : q + p = p + q := Nat.add_comm q p
  let s : ℚ := (((-1 : ℤ) ^ (q * p) : ℤ) : ℚ)
  have hRL : cup P h (rightPull X p a) (leftPull X q b) =
      s • cup P h' (leftPull X q b) (rightPull X p a) :=
    cup_swap P h' h (leftPull X q b) (rightPull X p a)
  have he := (cup_natural m h a b).symm
  rw [hab, hma, hmb] at he
  change cup P h (leftPull X p a + rightPull X p a) (leftPull X q b + rightPull X q b) =
    leftPull X (p + q) (cup X h a b) + rightPull X (p + q) (cup X h a b) at he
  unfold leftPull rightPull at he
  rw [cup_natural, cup_natural] at he
  simp only [map_add, LinearMap.add_apply] at he
  apply cross_projection_mix_ne_zero X h h' hpq a b ha hb b a 1 s one_ne_zero
  rw [one_smul, ← hRL]
  unfold leftPull rightPull
  linear_combination (norm := abel) he

/-- The cup product of nonzero primitive classes in two distinct degrees is nonzero. -/
theorem cup_ne_zero_of_primitive {X : TopCat.{0}} (m : X ⊗ X ⟶ X) {p q : ℕ} (hpq : p ≠ q)
    (a : ratCoh X p) (b : ratCoh X q) (ha : a ≠ 0) (hb : b ≠ 0)
    (hma : pull m p a = leftPull X p a + rightPull X p a)
    (hmb : pull m q b = leftPull X q b + rightPull X q b) : cup X rfl a b ≠ 0 := by
  intro hab
  apply cup_not_primitive_of_primitive m hpq a b ha hb hma hmb
  rw [hab, map_zero, map_zero, map_zero, zero_add]

/-- The Betti number in the sum of two distinct positive primitive degrees is
positive when the two individual Betti numbers are positive. -/
theorem finrank_fieldHomology_add_pos_of_unital_mul {X : TopCat.{0}} (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (h₀ : finrank ℚ (fieldHomology ℚ X 0) = 1)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hsplitP : ∀ i k : ℕ, 0 < i → 0 < k → i + k = p →
      finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X k) = 0)
    (hsplitQ : ∀ i k : ℕ, 0 < i → 0 < k → i + k = q →
      finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X k) = 0)
    (hP : 0 < finrank ℚ (fieldHomology ℚ X p)) (hQ : 0 < finrank ℚ (fieldHomology ℚ X q)) :
    0 < finrank ℚ (fieldHomology ℚ X (p + q)) := by
  let : Nontrivial (ratCoh X p) := Module.nontrivial_of_finrank_pos (R := ℚ)
    ((X.finrank_singularCohomology (k := ℚ) p).symm ▸ hP)
  let : Nontrivial (ratCoh X q) := Module.nontrivial_of_finrank_pos (R := ℚ)
    ((X.finrank_singularCohomology (k := ℚ) q).symm ▸ hQ)
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh X p)
  obtain ⟨b, hb⟩ := exists_ne (0 : ratCoh X q)
  have hma := pull_mul_eq_projection_sum_of_noMixed e m hm₁ hm₂ h₀ hp hsplitP a
  have hmb := pull_mul_eq_projection_sum_of_noMixed e m hm₁ hm₂ h₀ hq hsplitQ b
  let : Module.Finite ℚ (ratCoh X (p + q)) := (X.finite_singularCohomology_iff (p + q)).2 inferInstance
  have hX : finrank ℚ (ratCoh X (p + q)) = finrank ℚ (fieldHomology ℚ X (p + q)) :=
    X.finrank_singularCohomology (p + q)
  rw [← hX]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, cup_ne_zero_of_primitive m hpq a b ha hb hma hmb⟩

/-- A nonzero primitive class in a positive even degree has nonzero square. -/
theorem cup_square_ne_zero_of_even_primitive {X : TopCat.{0}} (m : X ⊗ X ⟶ X) {j : ℕ}
    (hj : 0 < j) (heven : Even j) (a : ratCoh X j) (ha : a ≠ 0)
    (hprim : pull m j a = leftPull X j a + rightPull X j a) : cup X rfl a a ≠ 0 := by
  intro hz
  let P := X ⊗ X
  let h : j + j = j + j := rfl
  have hLL : cup P h (leftPull X j a) (leftPull X j a) = 0 := by
    rw [← cup_natural, hz, map_zero]
  have hRR : cup P h (rightPull X j a) (rightPull X j a) = 0 := by
    rw [← cup_natural, hz, map_zero]
  have hRL : cup P h (rightPull X j a) (leftPull X j a) =
      cup P h (leftPull X j a) (rightPull X j a) :=
    cup_swap_even P h h (heven.mul_right j) (leftPull X j a) (rightPull X j a)
  have he := (cup_natural m h a a).symm
  rw [hz, map_zero, hprim] at he
  change cup P h (leftPull X j a + rightPull X j a) (leftPull X j a + rightPull X j a) = 0 at he
  simp only [map_add, LinearMap.add_apply, hLL, hRR, hRL, zero_add, add_zero] at he
  apply cross_projection_mix_ne_zero X h (Nat.zero_add (j + j)) hj.ne' a a ha ha
    (0 : ratCoh X 0) (0 : ratCoh X (j + j)) 2 0 two_ne_zero
  simpa only [zero_smul, add_zero, two_smul] using he

/-- A nonzero primitive class in a positive even degree has nonzero cube. -/
theorem cup_cube_ne_zero_of_even_primitive {X : TopCat.{0}} (m : X ⊗ X ⟶ X) {j : ℕ}
    (hj : 0 < j) (heven : Even j) (a : ratCoh X j) (ha : a ≠ 0)
    (hprim : pull m j a = leftPull X j a + rightPull X j a) :
    cup X rfl a (cup X rfl a a) ≠ 0 := by
  intro hc
  let P := X ⊗ X
  let b := cup X (show j + j = j + j from rfl) a a
  have hb : b ≠ 0 := cup_square_ne_zero_of_even_primitive m hj heven a ha hprim
  let h : j + (j + j) = j + (j + j) := rfl
  have h' : (j + j) + j = j + (j + j) := Nat.add_comm _ _
  change cup X h a b = 0 at hc
  let L := leftPull X j a
  let R := rightPull X j a
  let F := cup P (show j + j = j + j from rfl)
  let G := cup P h
  let G' := cup P h'
  let A := cup P h L (rightPull X (j + j) b)
  let B := cup P h' (leftPull X (j + j) b) R
  have hswap : F R L = F L R := cup_swap_even P rfl rfl (heven.mul_right j) L R
  have hassoc (u v w : ratCoh P j) : G' (F u v) w = G u (F v w) :=
    P.singularCup_assoc_unit ℚ rfl h' rfl h u v w
  have hleft : F L L = leftPull X (j + j) b := (cup_natural _ rfl a a).symm
  have hright : F R R = rightPull X (j + j) b := (cup_natural _ rfl a a).symm
  have hLLL : G L (F L L) = 0 := by
    rw [hleft]
    change cup P h (leftPull X j a) (leftPull X (j + j) b) = 0
    rw [← cup_natural, hc, map_zero]
  have hRRR : G R (F R R) = 0 := by
    rw [hright]
    change cup P h (rightPull X j a) (rightPull X (j + j) b) = 0
    rw [← cup_natural, hc, map_zero]
  have hLRR : G L (F R R) = A := by rw [hright]
  have hLLR : G L (F L R) = B := by rw [← hassoc, hleft]
  have hRLL : G R (F L L) = B := by
    calc
      _ = G' (F L L) R := cup_swap_even P h' h (heven.mul_left (j + j)) (F L L) R
      _ = _ := by rw [hleft]
  have hRLR : G R (F L R) = A := by
    rw [← hassoc, hswap, hassoc, hLRR]
  have hs : pull m (j + j) b = F (L + R) (L + R) := by
    change pull m (j + j) b = cup P rfl (leftPull X j a + rightPull X j a) (leftPull X j a + rightPull X j a)
    rw [← hprim, ← cup_natural]
  have htotal := (cup_natural m h a b).symm
  rw [hc, map_zero, hprim, hs] at htotal
  change G (L + R) (F (L + R) (L + R)) = 0 at htotal
  simp only [map_add, LinearMap.add_apply, hswap, hLLL, hRRR, hLRR, hLLR, hRLL, hRLR,
    zero_add, add_zero] at htotal
  have hz : (3 : ℚ) • A + (3 : ℚ) • B = 0 := by
    rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
    convert htotal using 1
    abel
  exact (cross_projection_mix_ne_zero X h h' (by omega) a b ha hb b a 3 3 (by norm_num)) hz

/-- A positive even primitive degree vanishes if either twice or three times
that degree has zero rational Betti number. -/
theorem finrank_fieldHomology_eq_zero_of_even_unital_mul {X : TopCat.{0}} (e : X) (m : X ⊗ X ⟶ X)
    (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)] (h₀ : finrank ℚ (fieldHomology ℚ X 0) = 1)
    {j : ℕ} (hj : 0 < j) (heven : Even j)
    (hsplit : ∀ i k : ℕ, 0 < i → 0 < k → i + k = j →
      finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X k) = 0)
    (hvanish : finrank ℚ (fieldHomology ℚ X (j + j)) = 0 ∨
      finrank ℚ (fieldHomology ℚ X (j + (j + j))) = 0) : finrank ℚ (fieldHomology ℚ X j) = 0 := by
  by_contra h
  let : Nontrivial (ratCoh X j) := Module.nontrivial_of_finrank_pos (R := ℚ)
    ((X.finrank_singularCohomology (k := ℚ) j).symm ▸ Nat.pos_of_ne_zero h)
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh X j)
  have hprim := pull_mul_eq_projection_sum_of_noMixed e m hm₁ hm₂ h₀ hj hsplit a
  have hzero (n : ℕ) (hn : finrank ℚ (fieldHomology ℚ X n) = 0) (c : ratCoh X n) : c = 0 := by
    let : Module.Finite ℚ (ratCoh X n) := (X.finite_singularCohomology_iff n).2 inferInstance
    have hf : finrank ℚ (ratCoh X n) = 0 := (X.finrank_singularCohomology n).trans hn
    exact (Module.finrank_zero_iff.mp hf).elim c 0
  rcases hvanish with hs | hc
  · exact cup_square_ne_zero_of_even_primitive m hj heven a ha hprim (hzero (j + j) hs _)
  · exact cup_cube_ne_zero_of_even_primitive m hj heven a ha hprim (hzero (j + (j + j)) hc _)

/-- For a unital multiplication with `b₀ = 1` and `b₁ = b₂ = b₄ = 0`,
nonzero third and fifth rational homology imply nonzero eighth rational homology. -/
theorem finrank_fieldHomology_eight_pos_of_unital_mul {X : TopCat.{0}} (e : X)
    (m : X ⊗ X ⟶ X) (hm₁ : leftInclusion X e ≫ m = 𝟙 X) (hm₂ : rightInclusion X e ≫ m = 𝟙 X)
    [∀ j, Module.Finite ℚ (fieldHomology ℚ X j)]
    (h₀ : finrank ℚ (fieldHomology ℚ X 0) = 1)
    (h₁ : finrank ℚ (fieldHomology ℚ X 1) = 0) (h₂ : finrank ℚ (fieldHomology ℚ X 2) = 0)
    (h₄ : finrank ℚ (fieldHomology ℚ X 4) = 0)
    (h₃ : 0 < finrank ℚ (fieldHomology ℚ X 3)) (h₅ : 0 < finrank ℚ (fieldHomology ℚ X 5)) :
    0 < finrank ℚ (fieldHomology ℚ X 8) := by
  have hsplit {j : ℕ} (hj : j = 3 ∨ j = 5) (i k : ℕ) (hi : 0 < i) (hk : 0 < k)
      (hij : i + k = j) : finrank ℚ (fieldHomology ℚ X i) * finrank ℚ (fieldHomology ℚ X k) = 0 := by
    have hh : i = 1 ∨ i = 2 ∨ i = 4 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h₁, h₂, h₄]
  exact finrank_fieldHomology_add_pos_of_unital_mul e m hm₁ hm₂ h₀ (p := 3) (q := 5)
    (by decide) (by decide) (by decide) (hsplit (Or.inl rfl)) (hsplit (Or.inr rfl)) h₃ h₅

end TopComb.CriticalSphere
