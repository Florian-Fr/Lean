module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.Cohomology.ModTwo.CupProducts
public import TopComb.Cohomology.Singular

/-!
# The commutative cohomology ring with coefficients in `𝔽₂`

The cohomology ring `H*(X; 𝔽₂)` of `TopComb.CohomologyRing` is commutative, because signs are
trivial in characteristic two.

* `Height.HRing X`: the ring `H*(X; 𝔽₂)`, with the instance `CommRing`;
* `Height.cls n a`: a class of degree `n` as an element of the ring; `Height.cls_mul` and
  `Height.cls_mono` compare products and powers with `Height.cup` and `Height.mono`;
* `Height.pullRing f`: the ring homomorphism induced by a map;
* `Height.mul_cls_apply`, `Height.mul_apply_antidiagonal`: the components of a product.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open TopComb.Postnikov (pull pull_comp pull_id pull_homotopic)

namespace TopComb.Height

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Homogeneous classes with coefficients in `𝔽₂` commute. -/
theorem cohomologyRing_mul_comm {X : TopCat.{0}} (x y : CohomologyRing F X) : x * y = y * x := by
  have two : ∀ z : CohomologyRing F X, -z = z := fun z => by
    rw [← neg_one_smul F z, show (-1 : F) = 1 by decide, one_smul]
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add y y' hy hy' => rw [add_mul, mul_add, hy, hy']
    | of q b =>
      refine (of_mul_of_comm b a).trans ?_
      rcases neg_one_pow_eq_or ℤ (q * p) with h | h <;> rw [h]
      · exact one_zsmul _
      · exact (neg_one_zsmul _).trans (two _)

/-- The cohomology ring with coefficients in `𝔽₂` is commutative. -/
instance (X : TopCat.{0}) : CommRing (CohomologyRing F X) where
  __ := (inferInstance : Ring (CohomologyRing F X))
  mul_comm := cohomologyRing_mul_comm

/-- The commutative ring `H*(X; 𝔽₂)`. -/
abbrev HRing (X : Type) [TopologicalSpace X] := CohomologyRing F (TopCat.of X)

/-- A class of degree `n`, as an element of the cohomology ring. -/
def cls (n : ℕ) : H X n →ₗ[F] HRing X := cohomologyOf (K := F) (X := TopCat.of X) n

theorem cls_injective (n : ℕ) : Function.Injective (cls (X := X) n) :=
  DirectSum.of_injective (β := fun n => CohomologyGroup F (TopCat.of X) n) n

/-- The component of a homogeneous class in its degree. -/
@[simp] theorem cls_apply_same (n : ℕ) (a : H X n) : (cls n a : HRing X) n = a :=
  DirectSum.of_eq_same _ _

/-- The other components of a homogeneous class are zero. -/
theorem cls_apply_ne {n m : ℕ} (h : m ≠ n) (a : H X n) : (cls n a : HRing X) m = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

/-- Classes in equal degrees. -/
theorem cls_congr {n m : ℕ} (h : n = m) (x : HRing X) : cls n (x n) = cls m (x m) := by rw [h]

/-- The product of homogeneous classes is the cup product. -/
theorem cls_mul {p q n : ℕ} (h : p + q = n) (a : H X p) (b : H X q) :
    cls p a * cls q b = cls n (cup h a b) :=
  cohomologyOf_mul h a b

/-- The unit of the cohomology ring. -/
theorem cls_one : cls 0 (one X) = 1 := rfl

/-- The powers of a class of degree one. -/
theorem cls_mono (a : H X 1) (n : ℕ) : cls n (mono a n) = cls 1 a ^ n := by
  induction n with
  | zero => exact cls_one
  | succ n ih => rw [pow_succ', ← ih, cls_mul (show 1 + n = n + 1 by omega), ← mono_succ]

/-- The sum of an element with itself is zero. -/
theorem hRing_add_self (z : HRing X) : z + z = 0 := by
  rw [← two_smul F z, show (2 : F) = 0 by decide, zero_smul]

/-- Every element is its own negative. -/
theorem hRing_neg (z : HRing X) : -z = z := neg_eq_of_add_eq_zero_left (hRing_add_self z)

/-- The cohomology ring of the empty space is zero. -/
theorem subsingleton_hRing [IsEmpty X] : Subsingleton (HRing X) :=
  ⟨fun _ _ => DFinsupp.ext fun n =>
    (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty R F R
      (TopCat.of X) n)).elim _ _⟩

/-- The ring homomorphism induced by a map. -/
def pullRing (f : C(X, Y)) : HRing Y →+* HRing X :=
  (cohomologyRingMap (K := F) (TopCat.ofHom f)).toRingHom

@[simp] theorem pullRing_cls (f : C(X, Y)) (n : ℕ) (a : H Y n) :
    pullRing f (cls n a) = cls n (pull f R n a) :=
  cohomologyRingMap_of (TopCat.ofHom f) n a

@[simp] theorem pullRing_apply (f : C(X, Y)) (z : HRing Y) (n : ℕ) :
    pullRing f z n = pull f R n (z n) :=
  cohomologyRingMap_apply (TopCat.ofHom f) z n

theorem pullRing_comp (f : C(X, Y)) (g : C(Y, Z)) (z : HRing Z) :
    pullRing (g.comp f) z = pullRing f (pullRing g z) :=
  cohomologyRingMap_comp (TopCat.ofHom f) (TopCat.ofHom g) z

@[simp] theorem pullRing_id (z : HRing X) : pullRing (.id X) z = z := cohomologyRingMap_id z

/-- Homotopic maps induce the same ring homomorphism. -/
theorem pullRing_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : pullRing f = pullRing g :=
  RingHom.ext fun z => DFinsupp.ext fun n => by
    change pullRing f z n = pullRing g z n
    rw [pullRing_apply, pullRing_apply, pull_homotopic h]

/-- The component of degree `n` of the product of `z` with a class of degree `i`. -/
theorem mul_cls_apply (z : HRing X) {i : ℕ} (b : H X i) (n : ℕ) :
    (z * cls i b) n = if h : i ≤ n then cup (Nat.sub_add_cancel h) (z (n - i)) b else 0 := by
  induction z using DirectSum.induction_on with
  | zero =>
    rw [zero_mul]
    split_ifs
    · change 0 = cup _ (0 : H X (n - i)) b
      rw [map_zero, LinearMap.zero_apply]
    · rfl
  | add z z' hz hz' =>
    rw [add_mul, DirectSum.add_apply, hz, hz']
    split_ifs
    · rw [DirectSum.add_apply, map_add, LinearMap.add_apply]
    · exact add_zero _
  | of p a =>
    change (cls p a * cls i b : HRing X) n = _
    rw [cls_mul rfl]
    split_ifs with h
    · by_cases hp : n - i = p
      · subst hp
        have h1 := congrArg (fun z : HRing X => z n) ((cls_mul (X := X) rfl a b).symm.trans
          (cls_mul (Nat.sub_add_cancel h) a b))
        refine h1.trans ((cls_apply_same n _).trans ?_)
        exact congrArg (fun a' => cup (Nat.sub_add_cancel h) a' b) (cls_apply_same (n - i) a).symm
      · rw [cls_apply_ne (by omega)]
        change 0 = cup _ ((cls p a : HRing X) (n - i)) b
        rw [cls_apply_ne hp, map_zero, LinearMap.zero_apply]
    · exact cls_apply_ne (by omega) _

/-- The components of a product in the cohomology ring. -/
theorem mul_apply_antidiagonal (z z' : HRing X) (n : ℕ) :
    (z * z') n = ∑ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
      cup (Finset.mem_antidiagonal.1 p.2) (z p.1.1) (z' p.1.2) := by
  induction z' using DirectSum.induction_on with
  | zero =>
    rw [mul_zero]
    exact (Finset.sum_eq_zero fun p _ => map_zero (cup _ (z p.1.1))).symm
  | add y y' hy hy' =>
    rw [mul_add, DirectSum.add_apply, hy, hy', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (map_add (cup _ (z p.1.1)) _ _).symm
  | of i b =>
    refine (mul_cls_apply z b n).trans ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨(n - i, i), Finset.mem_antidiagonal.2 (Nat.sub_add_cancel h)⟩]
      · exact congrArg _ (cls_apply_same i b).symm
      · rintro ⟨⟨p, q⟩, hp⟩ _ hne
        have hq : q ≠ i := by
          rintro rfl
          have := Finset.mem_antidiagonal.1 hp
          exact hne (Subtype.ext (Prod.ext (by simp only at this ⊢; omega) rfl))
        exact (congrArg _ (cls_apply_ne hq b)).trans (map_zero _)
      · exact fun h => (h (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun p _ => ?_).symm
      have := Finset.mem_antidiagonal.1 p.2
      exact (congrArg _ (cls_apply_ne (by omega) b)).trans (map_zero _)

end TopComb.Height
