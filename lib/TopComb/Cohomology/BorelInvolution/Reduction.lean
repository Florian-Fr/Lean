module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Reduction modulo two and the Bockstein homomorphism on cochains

Let `R` be a commutative ring without elements of additive order two and `R → 𝔽₂` a ring
homomorphism with kernel `2R`, for example `R = ℤ` or the ring `ℤ_(2)` of integers localized at two
(`TopComb.ResidueTwo`). For a space `X` let `Hⁿ(X; R)` be singular cohomology. Working with the
values of cochains on singular simplices we construct

* the reduction `ResidueTwo.reduce : Hⁿ(X; R) → Hⁿ(X; 𝔽₂)`, a multiplicative map whose kernel
  consists of the multiples of two (`ResidueTwo.exists_eq_two_nsmul`);
* the Bockstein homomorphism `ResidueTwo.bockstein : Hⁿ(X; 𝔽₂) → Hⁿ⁺¹(X; R)`, which vanishes on
  reductions of classes and has values of order two;
* the composition `ResidueTwo.square` of the two maps, which is a derivation for the cup product
  (`ResidueTwo.square_cup`) and is the cup square in degree one (`ResidueTwo.square_one`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial TauCeti

namespace TopComb

/-- A ring homomorphism from `R` to the field with two elements whose kernel consists of the
multiples of two, where `R` has no elements of additive order two. -/
structure ResidueTwo (R : Type) [CommRing R] where
  /-- The reduction modulo two. -/
  red : R →+* ZMod 2
  eq_two_mul : ∀ r, red r = 0 → ∃ r', r = 2 * r'
  eq_zero_of_two_mul : ∀ r : R, 2 * r = 0 → r = 0

/-- The integers with the reduction modulo two. -/
def intResidueTwo : ResidueTwo ℤ where
  red := Int.castRingHom (ZMod 2)
  eq_two_mul r h := (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).1 h
  eq_zero_of_two_mul r h := by omega

namespace ResidueTwo

section Cochains

variable {R : Type} [CommRing R] {X Y : TopCat.{0}} {n : ℕ}

/-- The singular cochain complex of `X` with values in the ring `R`. -/
abbrev Cochains (R : Type) [CommRing R] (X : TopCat.{0}) : CochainComplex (ModuleCat.{0} R) ℕ :=
  X.singularCochainComplex (𝟙_ (ModuleCat.{0} R)) R (𝟙_ (ModuleCat.{0} R))

/-- Singular cohomology `Hⁿ(X; R)`. -/
abbrev Coho (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) : Type :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} R)) R (𝟙_ (ModuleCat.{0} R)) n

/-- Cochains as functions on singular simplices. -/
def values : (Cochains R X).X n ≃+ ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
  (cochainValuesEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n).toAddEquiv

/-- Cochains with the same values are equal. -/
theorem ext_values {c c' : (Cochains R X).X n} (h : ∀ σ, values c σ = values c' σ) : c = c' :=
  values.injective (funext h)

/-- The coboundary in terms of the values. -/
theorem values_d (c : (Cochains R X).X n) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    values ((Cochains R X).d n (n + 1) c) σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • values c ((TopCat.toSSet.obj X).δ i σ) :=
  cochainValuesEquiv_linearYonedaObj_d R (ModuleCat.of R R) (TopCat.toSSet.obj X) n c σ

/-- The values of a multiple of a cochain. -/
theorem values_smul (r : R) (c : (Cochains R X).X n) (σ) : values (r • c) σ = r * values c σ := by
  have h := congrFun ((cochainValuesLinearEquiv R (ModuleCat.of R R)
    (TopCat.toSSet.obj X) n).map_smul r c) σ
  rw [coe_cochainValuesLinearEquiv] at h
  exact h

/-- The composition of two coboundary maps is zero. -/
theorem d_d (m : ℕ) (c : (Cochains R X).X m) :
    (Cochains R X).d n (n + 1) ((Cochains R X).d m n c) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  rfl

/-- The class of a cocycle. -/
def cls (c : (Cochains R X).X n) (hc : (Cochains R X).d n (n + 1) c = 0) : Coho R X n :=
  (Cochains R X).homologyπ n ((Cochains R X).moduleCatCyclesMk c (n + 1) (by simp) hc)

/-- Every cohomology class is represented by a cocycle. -/
theorem exists_cls (z : Coho R X n) : ∃ c hc, cls (R := R) (X := X) (n := n) c hc = z :=
  (Cochains R X).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) z

/-- Two cocycles have the same class if and only if they differ by a coboundary. -/
theorem cls_eq_iff {c c' : (Cochains R X).X n} (hc hc') :
    cls c hc = cls c' hc' ↔
      ∃ y, (Cochains R X).d ((ComplexShape.up ℕ).prev n) n y = c - c' := by
  have h := (Cochains R X).moduleCat_homologyπ_eq_iff (n := n) rfl
    ((Cochains R X).moduleCatCyclesMk c (n + 1) (by simp) hc)
    ((Cochains R X).moduleCatCyclesMk c' (n + 1) (by simp) hc')
  rwa [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at h

/-- Equal cocycles have equal classes. -/
theorem cls_congr {c c' : (Cochains R X).X n} (h : c = c') (hc hc') : cls c hc = cls c' hc' := by
  subst h
  rfl

/-- The class of a sum of cocycles. -/
theorem cls_add {c c' : (Cochains R X).X n} (hc hc') :
    cls c hc + cls c' hc' = cls (c + c') (by rw [map_add, hc, hc', add_zero]) := by
  rw [cls, cls, ← map_add]
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The class of a multiple of a cocycle. -/
theorem cls_smul (r : R) {c : (Cochains R X).X n} (hc) :
    r • cls c hc = cls (r • c) (by rw [map_smul, hc, smul_zero]) := by
  rw [cls, cls, ← map_smul]
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The class of the zero cocycle is zero. -/
theorem cls_eq_zero {c : (Cochains R X).X n} (hc) (h : c = 0) : cls c hc = 0 := by
  subst h
  have := cls_smul (0 : R) (c := (0 : (Cochains R X).X n)) hc
  rw [zero_smul] at this
  exact (cls_congr (zero_smul _ _).symm _ _).trans this.symm

/-- Pullback of cochains. -/
abbrev pullC (f : X ⟶ Y) (c : (Cochains R Y).X n) : (Cochains R X).X n :=
  (TopCat.singularCochainComplexMap f).f n c

/-- The values of the pullback of a cochain. -/
theorem values_pullC (f : X ⟶ Y) (c : (Cochains R Y).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    values (pullC f c) σ = values c ((TopCat.toSSet.map f).app _ σ) :=
  cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) _ _ _ _ _

/-- The pullback of cochains commutes with the coboundary. -/
theorem d_pullC (f : X ⟶ Y) (c : (Cochains R Y).X n) :
    (Cochains R X).d n (n + 1) (pullC f c) = pullC f ((Cochains R Y).d n (n + 1) c) :=
  HomologicalComplex.Hom.comm_apply _ _ _ _

/-- The pullback of the zero cochain is zero. -/
theorem pullC_zero (f : X ⟶ Y) : pullC f (0 : (Cochains R Y).X n) = 0 :=
  map_zero ((TopCat.singularCochainComplexMap f).f n).hom

/-- The pullback in cohomology on classes of cocycles. -/
theorem map_cls (f : X ⟶ Y) (c : (Cochains R Y).X n) (hc) :
    TopCat.singularCohomologyMap f n (cls c hc) =
      cls (pullC f c) (by rw [d_pullC, hc, pullC_zero]) :=
  HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (TopCat.singularCochainComplexMap f) c (n + 1) (by simp) hc

/-- The cup product of cochains. -/
def cupC {i j n : ℕ} (h : i + j = n) (a : (Cochains R X).X i) (b : (Cochains R X).X j) :
    (Cochains R X).X n :=
  TauCeti.ChainComplex.cupCochain R (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom i j n h a b

/-- The values of a cup product are the products of the values on the front and the back face. -/
theorem values_cupC {i j n : ℕ} (h : i + j = n) (a : (Cochains R X).X i)
    (b : (Cochains R X).X j) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    values (cupC h a b) σ =
      values a ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 i (by omega)).op σ) *
        values b ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval i j (by omega)).op σ) :=
  TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal X R i j n h a b σ

/-- The cup product with the zero cochain on the left is zero. -/
theorem cupC_zero_left {i j n : ℕ} (h : i + j = n) (b : (Cochains R X).X j) :
    cupC h (0 : (Cochains R X).X i) b = 0 :=
  ext_values fun σ => by rw [values_cupC, map_zero, map_zero, Pi.zero_apply, zero_mul]; rfl

/-- The cup product with the zero cochain on the right is zero. -/
theorem cupC_zero_right {i j n : ℕ} (h : i + j = n) (a : (Cochains R X).X i) :
    cupC h a (0 : (Cochains R X).X j) = 0 :=
  ext_values fun σ => by rw [values_cupC, map_zero, map_zero, Pi.zero_apply, mul_zero]; rfl

/-- The Leibniz rule. -/
theorem d_cupC {i j n : ℕ} (h : i + j = n) (a : (Cochains R X).X i) (b : (Cochains R X).X j) :
    (Cochains R X).d n (n + 1) (cupC h a b) =
      cupC (by omega) ((Cochains R X).d i (i + 1) a) b +
        (-1 : ℤ) ^ i • cupC (by omega) a ((Cochains R X).d j (j + 1) b) :=
  TauCeti.ChainComplex.d_comp_cupCochain (k := R) (X.alexanderWhitneyDiagonal (λ_ _).inv)
    (λ_ (𝟙_ (ModuleCat.{0} R))).hom i j n h a b

/-- The cup product `Hⁱ(X; R) × Hʲ(X; R) → Hⁿ(X; R)`, `i + j = n`. -/
abbrev cupH {i j n : ℕ} (h : i + j = n) : Coho R X i →ₗ[R] Coho R X j →ₗ[R] Coho R X n :=
  X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom i j n h

/-- The cup product of two cocycles is a cocycle. -/
theorem d_cupC_eq_zero {i j n : ℕ} (h : i + j = n) {a : (Cochains R X).X i}
    {b : (Cochains R X).X j} (ha : (Cochains R X).d i (i + 1) a = 0)
    (hb : (Cochains R X).d j (j + 1) b = 0) :
    (Cochains R X).d n (n + 1) (cupC h a b) = 0 := by
  rw [d_cupC, ha, hb, cupC_zero_left, cupC_zero_right, smul_zero, add_zero]

/-- The cup product of classes is the class of the cup product of cocycles. -/
theorem cup_cls {i j n : ℕ} (h : i + j = n) (a : (Cochains R X).X i) (b : (Cochains R X).X j)
    (ha hb) : cupH h (cls a ha) (cls b hb) = cls (cupC h a b) (d_cupC_eq_zero h ha hb) := by
  unfold cls cupH
  rw [TopCat.singularCup_homologyπ]
  refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, TauCeti.ChainComplex.iCycles_cupCycles,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

end Cochains

section Reduce

variable {R : Type} [CommRing R] (π : ResidueTwo R) {X Y : TopCat.{0}} {n : ℕ}

include π in
/-- Multiplication by two is injective on cochains. -/
theorem eq_of_two_nsmul_eq {c c' : (Cochains R X).X n} (h : 2 • c = 2 • c') : c = c' := by
  refine ext_values fun σ => sub_eq_zero.1 (π.eq_zero_of_two_mul _ ?_)
  have := congrFun (congrArg values h) σ
  rw [map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at this
  rw [mul_sub, sub_eq_zero]
  exact_mod_cast this

/-- Reduction modulo two of the values of a cochain. -/
def redC : (Cochains R X).X n →+ (Cochains (ZMod 2) X).X n :=
  (values.symm.toAddMonoidHom.comp
    (AddMonoidHom.compLeft π.red.toAddMonoidHom ((TopCat.toSSet.obj X) _⦋n⦌))).comp
      values.toAddMonoidHom

/-- The values of the reduction of a cochain. -/
theorem values_redC (c : (Cochains R X).X n) (σ) : values (π.redC c) σ = π.red (values c σ) :=
  congrFun (values.apply_symm_apply _) σ

/-- The reduction of cochains commutes with the coboundary. -/
theorem redC_d (c : (Cochains R X).X n) :
    π.redC ((Cochains R X).d n (n + 1) c) = (Cochains (ZMod 2) X).d n (n + 1) (π.redC c) := by
  refine ext_values fun σ => ?_
  rw [values_redC, values_d, values_d, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, values_redC]

/-- The reduction of cochains commutes with the coboundary, for arbitrary degrees. -/
theorem redC_d' (m : ℕ) (c : (Cochains R X).X m) :
    π.redC ((Cochains R X).d m n c) = (Cochains (ZMod 2) X).d m n (π.redC c) := by
  by_cases h : m + 1 = n
  · subst h
    exact π.redC_d c
  · rw [(Cochains R X).shape m n h, (Cochains (ZMod 2) X).shape m n h]
    exact map_zero _

/-- The reduction of cochains commutes with pullbacks. -/
theorem redC_pullC (f : X ⟶ Y) (c : (Cochains R Y).X n) :
    π.redC (pullC f c) = pullC f (π.redC c) :=
  ext_values fun σ => by rw [values_redC, values_pullC, values_pullC, values_redC]

/-- The reduction of cochains preserves cup products. -/
theorem redC_cupC {i j : ℕ} (h : i + j = n) (a : (Cochains R X).X i) (b : (Cochains R X).X j) :
    π.redC (cupC h a b) = cupC h (π.redC a) (π.redC b) :=
  ext_values fun σ => by
    rw [values_redC, values_cupC, values_cupC, map_mul, values_redC, values_redC]

/-- Every cochain modulo two is a reduction. -/
theorem exists_redC (c : (Cochains (ZMod 2) X).X n) : ∃ b, π.redC (X := X) b = c := by
  refine ⟨values.symm fun σ => ((values c σ).val : R), ext_values fun σ => ?_⟩
  rw [values_redC, AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]

/-- A cochain with zero reduction is divisible by two. -/
theorem exists_two_nsmul {c : (Cochains R X).X n} (h : π.redC c = 0) : ∃ b, 2 • b = c := by
  have h' : ∀ σ, ∃ r, values c σ = 2 * r := fun σ => π.eq_two_mul _ (by
    rw [← values_redC, h, map_zero]
    rfl)
  choose b hb using h'
  refine ⟨values.symm b, ext_values fun σ => ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul, hb]
  norm_cast

/-- The reduction of twice a cochain is zero. -/
theorem redC_two_nsmul (c : (Cochains R X).X n) : π.redC (2 • c) = 0 := by
  rw [map_nsmul, two_nsmul]
  exact ext_values fun σ => by
    rw [map_add, map_zero, Pi.add_apply, CharTwo.add_self_eq_zero]
    rfl

/-- The reduction of a cocycle is a cocycle. -/
theorem d_redC_eq_zero {c : (Cochains R X).X n} (hc : (Cochains R X).d n (n + 1) c = 0) :
    (Cochains (ZMod 2) X).d n (n + 1) (π.redC c) = 0 := by
  rw [← redC_d, hc, map_zero]

/-- The class of the reduction depends only on the class of the cocycle. -/
theorem cls_redC_congr {c c' : (Cochains R X).X n} (hc hc') (h : cls c hc = cls c' hc') :
    cls (π.redC c) (π.d_redC_eq_zero hc) = cls (π.redC c') (π.d_redC_eq_zero hc') := by
  obtain ⟨y, hy⟩ := (cls_eq_iff hc hc').1 h
  exact (cls_eq_iff _ _).2 ⟨π.redC y, by rw [← redC_d', hy, map_sub]⟩

/-- **Reduction modulo two** in cohomology, `Hⁿ(X; R) → Hⁿ(X; 𝔽₂)`. -/
def reduce (X : TopCat.{0}) (n : ℕ) : Coho R X n →+ Coho (ZMod 2) X n :=
  AddMonoidHom.mk' (fun z => cls (π.redC (exists_cls z).choose)
    (π.d_redC_eq_zero (exists_cls z).choose_spec.choose)) fun z w => by
      rw [cls_add]
      refine (π.cls_redC_congr (exists_cls (z + w)).choose_spec.choose (by
        rw [map_add, (exists_cls z).choose_spec.choose, (exists_cls w).choose_spec.choose,
          add_zero]) ?_).trans (cls_congr (map_add _ _ _) _ _)
      rw [(exists_cls (z + w)).choose_spec.choose_spec, ← cls_add
        (exists_cls z).choose_spec.choose (exists_cls w).choose_spec.choose,
        (exists_cls z).choose_spec.choose_spec, (exists_cls w).choose_spec.choose_spec]

/-- The reduction of the class of a cocycle. -/
theorem reduce_cls (c : (Cochains R X).X n) (hc) :
    π.reduce X n (cls c hc) = cls (π.redC c) (π.d_redC_eq_zero hc) :=
  π.cls_redC_congr _ hc (exists_cls (cls c hc)).choose_spec.choose_spec

/-- Reduction is natural. -/
theorem reduce_map (f : X ⟶ Y) (z : Coho R Y n) :
    π.reduce X n (TopCat.singularCohomologyMap f n z) =
      TopCat.singularCohomologyMap f n (π.reduce Y n z) := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  rw [map_cls, reduce_cls, reduce_cls, map_cls]
  exact cls_congr (π.redC_pullC f c) _ _

/-- Reduction preserves cup products. -/
theorem reduce_cup {i j : ℕ} (h : i + j = n) (a : Coho R X i) (b : Coho R X j) :
    π.reduce X n (cupH h a b) = cupH h (π.reduce X i a) (π.reduce X j b) := by
  obtain ⟨a, ha, rfl⟩ := exists_cls a
  obtain ⟨b, hb, rfl⟩ := exists_cls b
  rw [cup_cls, reduce_cls, reduce_cls, reduce_cls, cup_cls]
  exact cls_congr (π.redC_cupC h a b) _ _

/-- Reduction is linear over the reduction of coefficients. -/
theorem reduce_smul (r : R) (z : Coho R X n) :
    π.reduce X n (r • z) = π.red r • π.reduce X n z := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  rw [cls_smul, reduce_cls, reduce_cls, cls_smul]
  refine cls_congr (ext_values fun σ => ?_) _ _
  rw [values_redC, values_smul, values_smul, values_redC, map_mul]

/-- **The kernel of the reduction modulo two** consists of the multiples of two. -/
theorem exists_eq_two_nsmul (z : Coho R X n) (hz : π.reduce X n z = 0) : ∃ w, z = 2 • w := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  rw [reduce_cls, ← cls_eq_zero (map_zero _) rfl, cls_eq_iff] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y, rfl⟩ := π.exists_redC y
  rw [sub_zero, ← redC_d', ← sub_eq_zero, ← map_sub] at hy
  obtain ⟨b, hb⟩ := π.exists_two_nsmul hy
  have hb0 : (Cochains R X).d n (n + 1) b = 0 := π.eq_of_two_nsmul_eq (by
    rw [← map_nsmul, hb, map_sub, hc, sub_zero, smul_zero, d_d])
  refine ⟨-cls b hb0, ?_⟩
  rw [two_nsmul, ← neg_add, cls_add, eq_neg_iff_add_eq_zero, cls_add,
    ← cls_eq_zero (map_zero _) rfl, cls_eq_iff]
  exact ⟨y, by rw [sub_zero, ← two_nsmul, hb, add_sub_cancel]⟩

end Reduce

section Bockstein

variable {R : Type} [CommRing R] (π : ResidueTwo R) {X Y : TopCat.{0}} {n : ℕ}

/-- If the reduction of `c` is a cocycle, then the coboundary of `c` is divisible by two. -/
theorem exists_half {c : (Cochains R X).X n}
    (hc : (Cochains (ZMod 2) X).d n (n + 1) (π.redC c) = 0) :
    ∃ e, 2 • e = (Cochains R X).d n (n + 1) c :=
  π.exists_two_nsmul (by rw [redC_d, hc])

include π in
/-- Half of a coboundary is a cocycle. -/
theorem d_half {c : (Cochains R X).X n} {e : (Cochains R X).X (n + 1)}
    (he : 2 • e = (Cochains R X).d n (n + 1) c) : (Cochains R X).d (n + 1) (n + 1 + 1) e = 0 :=
  π.eq_of_two_nsmul_eq (by rw [← map_nsmul, he, smul_zero, d_d])

/-- The class of half of the coboundary depends on the class modulo two only. -/
theorem cls_half_congr {c c' : (Cochains R X).X n} {e e' : (Cochains R X).X (n + 1)}
    (he : 2 • e = (Cochains R X).d n (n + 1) c) (he' : 2 • e' = (Cochains R X).d n (n + 1) c')
    (hc hc') (h : cls (π.redC c) hc = cls (π.redC c') hc') :
    cls e (π.d_half he) = cls e' (π.d_half he') := by
  obtain ⟨y, hy⟩ := (cls_eq_iff _ _).1 h
  obtain ⟨y, rfl⟩ := π.exists_redC y
  rw [← redC_d', ← map_sub, ← sub_eq_zero, ← map_sub] at hy
  obtain ⟨g, hg⟩ := π.exists_two_nsmul hy
  refine (cls_eq_iff _ _).2 ?_
  rw [CochainComplex.prev_nat_succ]
  refine ⟨-g, π.eq_of_two_nsmul_eq ?_⟩
  rw [← map_nsmul, smul_neg, hg, smul_sub, he, he', neg_sub, map_sub, map_sub,
    d_d, sub_zero]

/-- Every class modulo two is the class of the reduction of a cochain whose coboundary is
divisible by two. -/
theorem exists_lift (z : Coho (ZMod 2) X n) :
    ∃ (c : (Cochains R X).X n) (e : (Cochains R X).X (n + 1)) (hc : _),
      2 • e = (Cochains R X).d n (n + 1) c ∧ cls (π.redC c) hc = z := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  obtain ⟨c, rfl⟩ := π.exists_redC c
  obtain ⟨e, he⟩ := π.exists_half hc
  exact ⟨c, e, hc, he, rfl⟩

/-- If the coboundary of `c` is divisible by two, then the reduction of `c` is a cocycle. -/
theorem d_redC_of_half {c : (Cochains R X).X n} {e : (Cochains R X).X (n + 1)}
    (he : 2 • e = (Cochains R X).d n (n + 1) c) :
    (Cochains (ZMod 2) X).d n (n + 1) (π.redC c) = 0 := by
  rw [← redC_d, ← he, redC_two_nsmul]

/-- **The Bockstein homomorphism** `Hⁿ(X; 𝔽₂) → Hⁿ⁺¹(X; R)`: half of the coboundary of a lift. -/
def bockstein (X : TopCat.{0}) (n : ℕ) : Coho (ZMod 2) X n →+ Coho R X (n + 1) :=
  AddMonoidHom.mk' (fun z => cls (π.exists_lift z).choose_spec.choose
    (π.d_half (π.exists_lift z).choose_spec.choose_spec.choose_spec.1)) fun z w => by
      obtain ⟨hz, hz1, hz2⟩ := (π.exists_lift z).choose_spec.choose_spec
      obtain ⟨hw, hw1, hw2⟩ := (π.exists_lift w).choose_spec.choose_spec
      obtain ⟨hzw, hzw1, hzw2⟩ := (π.exists_lift (z + w)).choose_spec.choose_spec
      rw [cls_add]
      have he : 2 • ((π.exists_lift z).choose_spec.choose +
          (π.exists_lift w).choose_spec.choose) = (Cochains R X).d n (n + 1)
            ((π.exists_lift z).choose + (π.exists_lift w).choose) := by
        rw [smul_add, hz1, hw1, map_add]
      exact π.cls_half_congr hzw1 he hzw (π.d_redC_of_half he) (hzw2.trans
        ((congrArg₂ (· + ·) hz2 hw2).symm.trans ((cls_add hz hw).trans
          (cls_congr (map_add π.redC _ _).symm _ (π.d_redC_of_half he)))))

/-- The Bockstein homomorphism on the reduction of a cochain. -/
theorem bockstein_cls {c : (Cochains R X).X n} {e : (Cochains R X).X (n + 1)}
    (he : 2 • e = (Cochains R X).d n (n + 1) c) :
    π.bockstein X n (cls (π.redC c) (π.d_redC_of_half he)) = cls e (π.d_half he) :=
  π.cls_half_congr (π.exists_lift _).choose_spec.choose_spec.choose_spec.1 he
    (π.exists_lift _).choose_spec.choose_spec.choose (π.d_redC_of_half he)
    (π.exists_lift _).choose_spec.choose_spec.choose_spec.2

/-- The Bockstein homomorphism is natural. -/
theorem bockstein_map (f : X ⟶ Y) (z : Coho (ZMod 2) Y n) :
    π.bockstein X n (TopCat.singularCohomologyMap f n z) =
      TopCat.singularCohomologyMap f (n + 1) (π.bockstein Y n z) := by
  obtain ⟨c, e, hc, he, rfl⟩ := π.exists_lift z
  have he' : 2 • pullC f e = (Cochains R X).d n (n + 1) (pullC f c) := by
    rw [d_pullC, ← he]
    exact (map_nsmul ((TopCat.singularCochainComplexMap f).f (n + 1)).hom 2 e).symm
  rw [map_cls, bockstein_cls π he, map_cls, ← bockstein_cls π he']
  exact congrArg _ (cls_congr (π.redC_pullC f c).symm _ _)

/-- The values of the Bockstein homomorphism have order two. -/
theorem two_nsmul_bockstein (z : Coho (ZMod 2) X n) : 2 • π.bockstein X n z = 0 := by
  obtain ⟨c, e, hc, he, rfl⟩ := π.exists_lift z
  rw [bockstein_cls π he, two_nsmul, cls_add, ← cls_eq_zero (map_zero _) rfl, cls_eq_iff,
    CochainComplex.prev_nat_succ]
  exact ⟨c, by rw [← he, two_nsmul, sub_zero]⟩

/-- The Bockstein homomorphism vanishes on reductions. -/
theorem bockstein_reduce (z : Coho R X n) : π.bockstein X n (π.reduce X n z) = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_cls z
  have he : 2 • (0 : (Cochains R X).X (n + 1)) = (Cochains R X).d n (n + 1) c := by
    rw [hc, smul_zero]
  rw [reduce_cls]
  exact (π.bockstein_cls he).trans (cls_eq_zero _ rfl)

/-- **The Bockstein operation modulo two**, `Hⁿ(X; 𝔽₂) → Hⁿ⁺¹(X; 𝔽₂)`. -/
def square (X : TopCat.{0}) (n : ℕ) : Coho (ZMod 2) X n →+ Coho (ZMod 2) X (n + 1) :=
  (π.reduce X (n + 1)).comp (π.bockstein X n)

/-- The Bockstein operation is the Bockstein homomorphism followed by the reduction. -/
theorem square_apply (z : Coho (ZMod 2) X n) :
    π.square X n z = π.reduce X (n + 1) (π.bockstein X n z) := rfl

/-- The Bockstein operation is natural. -/
theorem square_map (f : X ⟶ Y) (z : Coho (ZMod 2) Y n) :
    π.square X n (TopCat.singularCohomologyMap f n z) =
      TopCat.singularCohomologyMap f (n + 1) (π.square Y n z) := by
  rw [square_apply, bockstein_map, reduce_map, square_apply]

/-- The Bockstein operation is zero on reductions. -/
theorem square_reduce (z : Coho R X n) : π.square X n (π.reduce X n z) = 0 := by
  rw [square_apply, bockstein_reduce, map_zero]

/-- The composition of the Bockstein operation with itself is zero. -/
theorem square_square (z : Coho (ZMod 2) X n) : π.square X (n + 1) (π.square X n z) = 0 :=
  π.square_reduce _

/-- Multiples in the first factor of a cup product of cochains. -/
theorem nsmul_cupC_left {i j : ℕ} (h : i + j = n) (m : ℕ) (a : (Cochains R X).X i)
    (b : (Cochains R X).X j) : cupC h (m • a) b = m • cupC h a b :=
  ext_values fun σ => by
    rw [values_cupC, map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, values_cupC,
      smul_mul_assoc]

/-- Multiples in the second factor of a cup product of cochains. -/
theorem nsmul_cupC_right {i j : ℕ} (h : i + j = n) (m : ℕ) (a : (Cochains R X).X i)
    (b : (Cochains R X).X j) : cupC h a (m • b) = m • cupC h a b :=
  ext_values fun σ => by
    rw [values_cupC, map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, values_cupC,
      mul_smul_comm]

/-- **The Bockstein operation is a derivation** for the cup product. -/
theorem square_cup {i j : ℕ} (h : i + j = n) (x : Coho (ZMod 2) X i) (y : Coho (ZMod 2) X j) :
    π.square X n (cupH h x y) =
      cupH (show i + 1 + j = n + 1 by omega) (π.square X i x) y +
        cupH (show i + (j + 1) = n + 1 by omega) x (π.square X j y) := by
  obtain ⟨a, e, ha, he, rfl⟩ := π.exists_lift x
  obtain ⟨b, f, hb, hf, rfl⟩ := π.exists_lift y
  have hab : 2 • (cupC (show i + 1 + j = n + 1 by omega) e b +
      (-1 : ℤ) ^ i • cupC (show i + (j + 1) = n + 1 by omega) a f) =
        (Cochains R X).d n (n + 1) (cupC h a b) := by
    rw [d_cupC, ← he, ← hf, nsmul_cupC_left, nsmul_cupC_right, smul_add, smul_comm (2 : ℕ)]
  rw [cup_cls, square_apply, square_apply, square_apply, bockstein_cls π he, bockstein_cls π hf]
  refine (congrArg (fun z => π.reduce X (n + 1) (π.bockstein X n z))
    (cls_congr (π.redC_cupC h a b).symm _ (π.d_redC_of_half hab))).trans ?_
  rw [bockstein_cls π hab, reduce_cls, reduce_cls, reduce_cls, cup_cls, cup_cls, cls_add]
  refine cls_congr (ext_values fun σ => ?_) _ _
  rw [map_add, map_zsmul, redC_cupC, redC_cupC, map_add, map_add, map_zsmul]
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, add_right_inj]
  rcases neg_one_pow_eq_or ℤ i with hs | hs <;> rw [hs]
  · rw [one_smul]
  · rw [neg_smul, one_smul, CharTwo.neg_eq]

/-- **The Bockstein operation in degree one** is the cup square. -/
theorem square_one (x : Coho (ZMod 2) X 1) : π.square X 1 x = cupH rfl x x := by
  obtain ⟨c, hc, rfl⟩ := exists_cls x
  let b : (Cochains R X).X 1 := values.symm fun σ => ((values c σ).val : R)
  have hb : π.redC b = c := ext_values fun σ => by
    rw [values_redC, AddEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
  have he : 2 • cupC (show 1 + 1 = 2 from rfl) b b = (Cochains R X).d 1 2 b := by
    refine ext_values fun σ => ?_
    have h0 := congrFun (congrArg values hc) σ
    rw [values_d, map_zero, Pi.zero_apply, Fin.sum_univ_three] at h0
    rw [values_d, map_nsmul, Pi.smul_apply, Fin.sum_univ_three]
    have h1 : values (cupC (show 1 + 1 = 2 from rfl) b b) σ =
        values b ((TopCat.toSSet.obj X).δ 2 σ) * values b ((TopCat.toSSet.obj X).δ 0 σ) :=
      TopCat.cochainValuesEquiv_cupCochain_one_one X R b b σ
    rw [h1]
    simp only [b, AddEquiv.apply_symm_apply]
    generalize values c ((TopCat.toSSet.obj X).δ 0 σ) = u at h0 ⊢
    generalize values c ((TopCat.toSSet.obj X).δ 1 σ) = v at h0 ⊢
    generalize values c ((TopCat.toSSet.obj X).δ 2 σ) = w at h0 ⊢
    have key : (2 : ℤ) * (w.val * u.val) = u.val - v.val + w.val := by
      revert h0
      revert u v w
      decide
    have := congrArg (Int.cast (R := R)) key
    push_cast at this
    simpa [sub_eq_add_neg] using this
  have h1 : cls c hc = cls (π.redC b) (π.d_redC_of_half he) := cls_congr hb.symm _ _
  rw [h1, square_apply, bockstein_cls π he, reduce_cls, cup_cls]
  exact cls_congr (π.redC_cupC _ b b) _ _

end Bockstein

end ResidueTwo

end TopComb
