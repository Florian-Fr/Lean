module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing

/-!
# The cohomology classes of even degree

Let `K` be a commutative ring and `X` a space. The sums of classes of even degree form a subalgebra
`TopComb.EvenCohomology K X` of the cohomology ring `H*(X; K)`, and this algebra is commutative.

* `TopComb.mul_homogeneous_apply`: the components of a product with a homogeneous class;
* `TopComb.evenClass`: a class of even degree as an element of `EvenCohomology K X`;
* `TopComb.evenMap`: the algebra homomorphism of a continuous map;
* `TopComb.EvenCohomology.mul_apply`: the components of a product.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum

namespace TopComb

variable {K : Type} [CommRing K] {X Y Z : TopCat.{0}}

/-! ### Components of products -/

theorem cohomologyOf_apply_same (n : ℕ) (a : CohomologyGroup K X n) :
    cohomologyOf n a n = a := DirectSum.of_eq_same _ _

theorem cohomologyOf_apply_of_ne {m n : ℕ} (h : n ≠ m) (a : CohomologyGroup K X m) :
    cohomologyOf m a n = 0 := DirectSum.of_eq_of_ne _ _ _ h

/-- The components of a product with a homogeneous class. -/
theorem mul_homogeneous_apply {p q n : ℕ} (h : p + q = n) (y : CohomologyRing K X)
    (z : CohomologyGroup K X q) : (y * cohomologyOf q z) n = cohomologyCup h (y p) z := by
  induction y using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      LinearMap.zero_apply]
  | add y y' hy hy' => rw [add_mul, DirectSum.add_apply, hy, hy', DirectSum.add_apply, map_add,
      LinearMap.add_apply]
  | of m a =>
    change (cohomologyOf m a * cohomologyOf q z) n = cohomologyCup h (cohomologyOf m a p) z
    by_cases hm : p = m
    · subst hm
      rw [cohomologyOf_mul h, cohomologyOf_apply_same, cohomologyOf_apply_same]
    · rw [cohomologyOf_mul rfl, cohomologyOf_apply_of_ne (by omega), cohomologyOf_apply_of_ne hm,
        map_zero, LinearMap.zero_apply]

theorem mul_cohomologyOf_apply_of_lt {q n : ℕ} (h : n < q) (y : CohomologyRing K X)
    (z : CohomologyGroup K X q) : (y * cohomologyOf q z) n = 0 := by
  induction y using DirectSum.induction_on with
  | zero => rw [zero_mul, DirectSum.zero_apply]
  | add y y' hy hy' => rw [add_mul, DirectSum.add_apply, hy, hy', add_zero]
  | of m a =>
    change (cohomologyOf m a * cohomologyOf q z) n = 0
    rw [cohomologyOf_mul rfl, cohomologyOf_apply_of_ne (by omega)]

/-- Two elements of the cohomology ring with the same components are equal. -/
theorem cohomologyRing_ext {x y : CohomologyRing K X} (h : ∀ n, x n = y n) : x = y :=
  DFinsupp.ext h

/-- An element with only one component is homogeneous. -/
theorem eq_cohomologyOf {x : CohomologyRing K X} {n : ℕ} (h : ∀ m, m ≠ n → x m = 0) :
    x = cohomologyOf n (x n) := cohomologyRing_ext fun m ↦ by
  by_cases hm : m = n
  · subst hm
    exact (cohomologyOf_apply_same _ _).symm
  · rw [h m hm, cohomologyOf_apply_of_ne hm]

/-! ### The even part -/

variable (K X) in
/-- The subalgebra of the cohomology ring of the sums of classes of even degree. -/
def evenPart : Subalgebra K (CohomologyRing K X) where
  carrier := {x | ∀ n, Odd n → x n = 0}
  add_mem' hx hy n hn := by
    rw [DirectSum.add_apply, hx n hn, hy n hn, add_zero]
  algebraMap_mem' r n hn := cohomologyOf_apply_of_ne (by rintro rfl; simp at hn) _
  mul_mem' := by
    classical
    intro x y hx hy n hn
    rw [← DirectSum.sum_support_of y, Finset.mul_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    change (x * cohomologyOf q (y q)) n = 0
    rcases Nat.even_or_odd q with hq | hq
    · by_cases hqn : q ≤ n
      · have hp : Odd (n - q) := (Nat.odd_sub hqn).2 ⟨fun _ ↦ hq, fun _ ↦ hn⟩
        rw [mul_homogeneous_apply (Nat.sub_add_cancel hqn), hx _ hp, map_zero,
          LinearMap.zero_apply]
      · exact mul_cohomologyOf_apply_of_lt (not_le.1 hqn) _ _
    · rw [hy q hq, map_zero, mul_zero, DirectSum.zero_apply]

variable (K X) in
/-- **The even cohomology** `H^{ev}(X; K)`: the commutative ring of the sums of classes of even
degree. -/
def EvenCohomology : Type := evenPart K X

namespace EvenCohomology

instance : Ring (EvenCohomology K X) := inferInstanceAs (Ring (evenPart K X))

/-- The inclusion into the cohomology ring. -/
def val : EvenCohomology K X →+* CohomologyRing K X := (evenPart K X).val.toRingHom

theorem val_injective : Function.Injective (val : EvenCohomology K X → _) := Subtype.val_injective

@[simp] theorem val_apply_of_odd (x : EvenCohomology K X) {n : ℕ} (hn : Odd n) : x.val n = 0 :=
  x.2 n hn

/-- Classes of even degree commute with all classes. -/
theorem commute_val (x : EvenCohomology K X) (y : CohomologyRing K X) : Commute y x.val := by
  classical
  rw [← DirectSum.sum_support_of x.val]
  refine Commute.sum_right _ _ _ fun n _ ↦ ?_
  rcases Nat.even_or_odd n with hn | hn
  · exact commute_of_even hn _ _
  · rw [x.val_apply_of_odd hn, map_zero]
    exact Commute.zero_right _

instance : CommRing (EvenCohomology K X) :=
  { (inferInstance : Ring (EvenCohomology K X)) with
    mul_comm := fun x y ↦ val_injective (by rw [map_mul, map_mul]; exact commute_val y x.val) }

instance : Algebra K (EvenCohomology K X) := inferInstanceAs (Algebra K (evenPart K X))

theorem val_smul (a : K) (x : EvenCohomology K X) : (a • x).val = a • x.val := rfl

theorem val_algebraMap (a : K) :
    (algebraMap K (EvenCohomology K X) a).val = algebraMap K (CohomologyRing K X) a := rfl

theorem ext {x y : EvenCohomology K X} (h : ∀ i, x.val (2 * i) = y.val (2 * i)) : x = y :=
  val_injective (cohomologyRing_ext fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
    · exact h i
    · rw [x.val_apply_of_odd ⟨i, rfl⟩, y.val_apply_of_odd ⟨i, rfl⟩])

/-- The components of a product with an element of the even cohomology. -/
theorem val_mul_apply (x : EvenCohomology K X) (y : CohomologyRing K X) (k : ℕ) :
    (x.val * y) (2 * k) = ∑ ij : Finset.antidiagonal k,
      cohomologyCup (p := 2 * ij.1.1) (q := 2 * ij.1.2) (n := 2 * k)
        (by rw [← mul_add, Finset.mem_antidiagonal.1 ij.2]) (x.val (2 * ij.1.1))
          (y (2 * ij.1.2)) := by
  induction y using DirectSum.induction_on with
  | zero =>
    rw [mul_zero, DirectSum.zero_apply]
    exact (Finset.sum_eq_zero fun _ _ ↦ map_zero _).symm
  | add y y' hy hy' =>
    rw [mul_add, DirectSum.add_apply, hy, hy', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_add _ _ _).symm
  | of m a =>
    change (x.val * cohomologyOf m a) (2 * k) = ∑ ij : Finset.antidiagonal k,
      cohomologyCup _ (x.val (2 * ij.1.1)) (cohomologyOf m a (2 * ij.1.2))
    have h0 (hm : ∀ ij : Finset.antidiagonal k, 2 * ij.1.2 ≠ m) : ∑ ij : Finset.antidiagonal k,
        cohomologyCup (p := 2 * ij.1.1) (q := 2 * ij.1.2) (n := 2 * k)
          (by rw [← mul_add, Finset.mem_antidiagonal.1 ij.2]) (x.val (2 * ij.1.1))
            (cohomologyOf m a (2 * ij.1.2)) = 0 :=
      Finset.sum_eq_zero fun ij _ ↦ by rw [cohomologyOf_apply_of_ne (hm ij), map_zero]
    by_cases hm : m ≤ 2 * k
    · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + j := ⟨k - j, by omega⟩
        rw [mul_homogeneous_apply (p := 2 * i) (by ring), Finset.sum_eq_single
          (⟨(i, j), Finset.mem_antidiagonal.2 rfl⟩ : Finset.antidiagonal (i + j))]
        · rw [cohomologyOf_apply_same]
        · rintro ⟨⟨i', j'⟩, h⟩ - hij
          have h' : i' + j' = i + j := Finset.mem_antidiagonal.1 h
          rw [cohomologyOf_apply_of_ne, map_zero]
          rintro hj
          obtain rfl : j' = j := by simp only at hj; omega
          obtain rfl : i' = i := by omega
          exact hij rfl
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · rw [h0 fun ij ↦ by omega, mul_homogeneous_apply (p := 2 * k - (2 * j + 1)) (by omega),
          x.val_apply_of_odd (Nat.odd_iff.2 (by omega)), map_zero, LinearMap.zero_apply]
    · rw [mul_cohomologyOf_apply_of_lt (not_le.1 hm), h0 fun ij ↦ by
        have := Finset.mem_antidiagonal.1 ij.2
        omega]

/-- **The components of a product** in the even cohomology. -/
theorem mul_apply (x y : EvenCohomology K X) (k : ℕ) : (x * y).val (2 * k) =
    ∑ ij : Finset.antidiagonal k, cohomologyCup (p := 2 * ij.1.1) (q := 2 * ij.1.2) (n := 2 * k)
      (by rw [← mul_add, Finset.mem_antidiagonal.1 ij.2]) (x.val (2 * ij.1.1))
        (y.val (2 * ij.1.2)) := val_mul_apply x y.val k

end EvenCohomology

/-- A class of even degree as an element of the even cohomology. -/
def evenClass {n : ℕ} (hn : Even n) : CohomologyGroup K X n →ₗ[K] EvenCohomology K X :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (evenPart K X)) (cohomologyOf n) fun a m hm ↦
    cohomologyOf_apply_of_ne (by rintro rfl; exact Nat.not_even_iff_odd.2 hm hn) a

@[simp] theorem val_evenClass {n : ℕ} (hn : Even n) (a : CohomologyGroup K X n) :
    (evenClass hn a).val = cohomologyOf n a := rfl

theorem evenClass_mul {p q n : ℕ} (hp : Even p) (hq : Even q) (hn : Even n) (h : p + q = n)
    (a : CohomologyGroup K X p) (b : CohomologyGroup K X q) :
    evenClass hp a * evenClass hq b = evenClass hn (cohomologyCup h a b) :=
  EvenCohomology.val_injective (cohomologyOf_mul h a b)

theorem evenClass_injective {n : ℕ} (hn : Even n) :
    Function.Injective (evenClass hn : CohomologyGroup K X n → EvenCohomology K X) :=
  fun _ _ h ↦ DirectSum.of_injective n (congrArg EvenCohomology.val h)

theorem evenClass_one : evenClass Even.zero (cohomologyOne (K := K) (X := X)) = 1 := rfl

/-- The algebra homomorphism of a continuous map on the even cohomology. -/
def evenMap (f : X ⟶ Y) : EvenCohomology K Y →ₐ[K] EvenCohomology K X :=
  ((cohomologyRingMap f).comp (evenPart K Y).val).codRestrict (evenPart K X) fun x n hn ↦ by
    change cohomologyRingMap f x.1 n = 0
    rw [cohomologyRingMap_apply, x.2 n hn, map_zero]

@[simp] theorem val_evenMap (f : X ⟶ Y) (x : EvenCohomology K Y) :
    (evenMap f x).val = cohomologyRingMap f x.val := rfl

@[simp] theorem evenMap_evenClass (f : X ⟶ Y) {n : ℕ} (hn : Even n) (a : CohomologyGroup K Y n) :
    evenMap f (evenClass hn a) = evenClass hn (cohomologyMap f n a) :=
  EvenCohomology.val_injective (cohomologyRingMap_of f n a)

theorem evenMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : EvenCohomology K Z) :
    evenMap (f ≫ g) x = evenMap f (evenMap g x) :=
  EvenCohomology.val_injective (cohomologyRingMap_comp f g x.val)

@[simp] theorem evenMap_id (x : EvenCohomology K X) : evenMap (𝟙 X) x = x :=
  EvenCohomology.val_injective (cohomologyRingMap_id x.val)

end TopComb
