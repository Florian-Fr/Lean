module

public import TopComb.Cech.CircleProduct
public import TopComb.Cech.SphereHalves
public import TopComb.Cech.Homotopy
public import TopComb.TransformationGroups.UnitaryOverDiskClutching

/-!
# Integral Čech cohomology of the circle and of the torus

Used for Example V.5.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), pp. 251–252.

* `TopComb.Cech.intPull f i`: the map `f^* : Ȟⁱ(Z; ℤ) → Ȟⁱ(Y; ℤ)` of `f : Y → Z`.
* `TopComb.Cech.circleClass`: a generator `ω` of `Ȟ¹(S¹; ℤ) ≅ ℤ`; `Ȟⁱ(S¹; ℤ) = 0` for `i ≥ 2`.
* `TopComb.Cech.torusLoops`: `Ȟ¹(S¹ × S¹; ℤ) ≅ ℤ²` by the two circles `S¹ × 1` and `1 × S¹`.
* `TopComb.Cech.intPull_mul_circleClass`: `(f g)^* ω = f^* ω + g^* ω` for `f, g : Y → S¹`.
* `TopComb.Cech.intPull_circleClass`: `f^* ω = deg(f) ω` for `f : S¹ → S¹`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

namespace TopComb.Cech

/-- The integral Čech cohomology group `Ȟⁱ(Y; ℤ)`. -/
def IntCohomology (Y : Type) [TopologicalSpace Y] (i : ℕ) : Type :=
  cohomology PUnit.{1} Y ∅ intCoeff.{0} i

instance (Y : Type) [TopologicalSpace Y] (i : ℕ) : AddCommGroup (IntCohomology Y i) :=
  inferInstanceAs (AddCommGroup (cohomology PUnit.{1} Y ∅ intCoeff.{0} i))

section Pull

variable {Y Z V : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace V]

/-- **The map `f^* : Ȟⁱ(Z; ℤ) → Ȟⁱ(Y; ℤ)`** of a map `f : Y → Z`. -/
def intPull (f : C(Y, Z)) (i : ℕ) : IntCohomology Z i →+ IntCohomology Y i :=
  (cohomologyMap .rel intCoeff.{0} i f.continuous (fun _ _ => rfl)
    (empty_subset _)).hom.toAddMonoidHom

theorem intPull_comp (g : C(Z, V)) (f : C(Y, Z)) (i : ℕ) (x : IntCohomology V i) :
    intPull (g.comp f) i x = intPull f i (intPull g i x) :=
  (cohomologyMap_cohomologyMap_apply intCoeff.{0} i f.continuous g.continuous
    (g.comp f).continuous (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _) x).symm

theorem intPull_id (i : ℕ) (x : IntCohomology Y i) : intPull (.id Y) i x = x := by
  have h := cohomologyMap_id (G := PUnit.{1}) (X := Y) (A := ∅) (k := .rel) (M := intCoeff.{0})
    (n := i) continuous_id (fun _ _ => rfl) (empty_subset _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

theorem intPull_eq_of_homotopic [T2Space Y] [ParacompactSpace Y] {f g : C(Y, Z)}
    (h : f.Homotopic g) (i : ℕ) : intPull f i = intPull g i := by
  obtain ⟨H⟩ := h
  exact congrArg (fun φ => φ.hom.toAddMonoidHom) (cohomologyMap_eq_of_homotopy (k := .rel) (A := ∅)
    (B := ∅)
    (M := intCoeff.{0}) (n := i) H (fun _ _ h => h.elim) (empty_subset _) (empty_subset _))

end Pull

/-! ### The circle -/

section Circle

/-- `Ȟⁱ(Y; ℤ) ≅ Ȟⁱ(Z; ℤ)` for a homeomorphism `Y ≅ Z`. -/
def intCohomologyEquiv {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (i : ℕ) : IntCohomology Y i ≃+ IntCohomology Z i :=
  (cohomologyIsoOfHomeomorph .rel intCoeff.{0} i e
    preimage_empty).toLinearEquiv.toAddEquiv.symm

theorem intCohomologyEquiv_symm_apply {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (i : ℕ) (x : IntCohomology Z i) :
    (intCohomologyEquiv e i).symm x = intPull (e : C(Y, Z)) i x :=
  rfl

theorem intPull_intCohomologyEquiv {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (i : ℕ) (x : IntCohomology Y i) :
    intPull (e : C(Y, Z)) i (intCohomologyEquiv e i x) = x :=
  (intCohomologyEquiv e i).symm_apply_apply x

/-- The circle group is the unit circle of `ℂ`. -/
def circleHomeoSphere : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
  invFun z := ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 z.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- **`Ȟⁱ⁺¹(Y × S¹; ℤ) ≅ Ȟⁱ⁺¹(Y; ℤ) × Ȟⁱ(Y; ℤ)`.** -/
def prodCircleEquiv (Y : Type) [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y] (i : ℕ) :
    IntCohomology (Y × Circle) (i + 1) ≃+ IntCohomology Y (i + 1) × IntCohomology Y i :=
  letI : Module ℤ (cohomology PUnit.{1} Y ∅ intCoeff.{0} (i + 1) ×
    cohomology PUnit.{1} Y ∅ intCoeff.{0} i) := Prod.instModule
  (intCohomologyEquiv ((Homeomorph.refl Y).prodCongr circleHomeoSphere) (i + 1)).trans
    (circleProductEquiv intCoeff.{0} i).toAddEquiv

/-- **`Ȟ⁰(Y × S¹; ℤ) ≅ Ȟ⁰(Y; ℤ)`.** -/
def prodCircleEquivZero (Y : Type) [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y] :
    IntCohomology (Y × Circle) 0 ≃+ IntCohomology Y 0 :=
  (intCohomologyEquiv ((Homeomorph.refl Y).prodCongr circleHomeoSphere) 0).trans
    (circleProductEquivZero intCoeff.{0}).toAddEquiv

/-- `Ȟ⁰(pt; ℤ) ≅ ℤ`. -/
def pointZeroEquiv : IntCohomology PUnit.{1} 0 ≃+ ℤ :=
  ((pointEquiv (R := ℤ) intCoeff.{0}).trans ULift.moduleEquiv).toAddEquiv

instance subsingleton_intCohomology_point (i : ℕ) :
    Subsingleton (IntCohomology PUnit.{1} (i + 1)) :=
  ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{0} i)

/-- `Ȟ⁰(S¹; ℤ) ≅ ℤ`. -/
def circleZeroEquiv : IntCohomology Circle 0 ≃+ ℤ :=
  (intCohomologyEquiv (Homeomorph.punitProd Circle).symm 0).trans
    ((prodCircleEquivZero PUnit.{1}).trans pointZeroEquiv)

/-- **`Ȟ¹(S¹; ℤ) ≅ ℤ`.** -/
def circleOneEquiv : IntCohomology Circle 1 ≃+ ℤ :=
  haveI : Unique (IntCohomology PUnit.{1} (0 + 1)) := uniqueOfSubsingleton 0
  (intCohomologyEquiv (Homeomorph.punitProd Circle).symm 1).trans
    ((prodCircleEquiv PUnit.{1} 0).trans (AddEquiv.uniqueProd.trans pointZeroEquiv))

/-- **`Ȟⁱ(S¹; ℤ) = 0` for `i ≥ 2`.** -/
instance subsingleton_intCohomology_circle (i : ℕ) :
    Subsingleton (IntCohomology Circle (i + 2)) :=
  ((intCohomologyEquiv (Homeomorph.punitProd Circle).symm (i + 2)).trans
    (prodCircleEquiv PUnit.{1} (i + 1))).toEquiv.subsingleton

/-- **The generator `ω` of `Ȟ¹(S¹; ℤ)`.** -/
def circleClass : IntCohomology Circle 1 := circleOneEquiv.symm 1

@[simp] theorem circleOneEquiv_circleClass : circleOneEquiv circleClass = 1 :=
  circleOneEquiv.apply_symm_apply 1

theorem eq_smul_circleClass (x : IntCohomology Circle 1) : x = circleOneEquiv x • circleClass := by
  apply circleOneEquiv.injective
  rw [map_zsmul, circleOneEquiv_circleClass, smul_eq_mul, mul_one]

/-- A constant map induces `0` in positive degrees. -/
theorem intPull_const {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (z : Z) (i : ℕ)
    (x : IntCohomology Z (i + 1)) : intPull (.const Y z) (i + 1) x = 0 := by
  have h : ContinuousMap.const Y z =
      (ContinuousMap.const PUnit.{1} z).comp (ContinuousMap.const Y PUnit.unit) := rfl
  rw [h, intPull_comp, Subsingleton.elim (intPull (.const PUnit.{1} z) (i + 1) x) 0, map_zero]

end Circle

/-! ### The torus -/

section Torus

/-- The circle `S¹ × 1` of the torus. -/
def torusFst : C(Circle, Circle × Circle) :=
  ⟨fun z => (z, 1), continuous_id.prodMk continuous_const⟩

/-- The circle `1 × S¹` of the torus. -/
def torusSnd : C(Circle, Circle × Circle) :=
  ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩

/-- The restriction of `Ȟ¹(S¹ × S¹; ℤ)` to the two circles `S¹ × 1` and `1 × S¹`. -/
def torusLoopsHom : IntCohomology (Circle × Circle) 1 →+ ℤ × ℤ :=
  (circleOneEquiv.toAddMonoidHom.comp (intPull torusFst 1)).prod
    (circleOneEquiv.toAddMonoidHom.comp (intPull torusSnd 1))

theorem torusLoopsHom_apply (x : IntCohomology (Circle × Circle) 1) :
    torusLoopsHom x =
      (circleOneEquiv (intPull torusFst 1 x), circleOneEquiv (intPull torusSnd 1 x)) :=
  rfl

theorem torusLoopsHom_fst : torusLoopsHom (intPull ContinuousMap.fst 1 circleClass) = (1, 0) := by
  have h₁ : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp torusFst = .id _ := rfl
  have h₂ : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp torusSnd = .const _ 1 := rfl
  rw [torusLoopsHom_apply, ← intPull_comp, ← intPull_comp, h₁, h₂, intPull_id, intPull_const,
    circleOneEquiv_circleClass, map_zero]

theorem torusLoopsHom_snd : torusLoopsHom (intPull ContinuousMap.snd 1 circleClass) = (0, 1) := by
  have h₁ : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp torusFst = .const _ 1 := rfl
  have h₂ : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp torusSnd = .id _ := rfl
  rw [torusLoopsHom_apply, ← intPull_comp, ← intPull_comp, h₁, h₂, intPull_id, intPull_const,
    circleOneEquiv_circleClass, map_zero]

theorem bijective_torusLoopsHom : Function.Bijective torusLoopsHom := by
  have hs : Function.Surjective torusLoopsHom := fun p => by
    refine ⟨p.1 • intPull ContinuousMap.fst 1 circleClass +
      p.2 • intPull ContinuousMap.snd 1 circleClass, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, torusLoopsHom_fst, torusLoopsHom_snd]
    ext <;> simp
  refine ⟨?_, hs⟩
  let E : IntCohomology (Circle × Circle) 1 ≃+ ℤ × ℤ :=
    (prodCircleEquiv Circle 0).trans (circleOneEquiv.prodCongr circleZeroEquiv)
  have h := OrzechProperty.injective_of_surjective_endomorphism
    (torusLoopsHom.comp E.symm.toAddMonoidHom).toIntLinearMap (hs.comp E.symm.surjective)
  intro x y hxy
  apply E.injective
  apply h
  simpa using hxy

/-- **`Ȟ¹(S¹ × S¹; ℤ) ≅ ℤ²`**, by the restrictions to `S¹ × 1` and `1 × S¹`. -/
def torusLoops : IntCohomology (Circle × Circle) 1 ≃+ ℤ × ℤ :=
  AddEquiv.ofBijective torusLoopsHom bijective_torusLoopsHom

theorem torusLoops_apply (x : IntCohomology (Circle × Circle) 1) :
    torusLoops x =
      (circleOneEquiv (intPull torusFst 1 x), circleOneEquiv (intPull torusSnd 1 x)) :=
  rfl

/-- **`Ȟ²(S¹ × S¹; ℤ) ≅ ℤ`.** -/
def torusTwoEquiv : IntCohomology (Circle × Circle) 2 ≃+ ℤ :=
  haveI : Unique (IntCohomology Circle (1 + 1)) := uniqueOfSubsingleton 0
  (prodCircleEquiv Circle 1).trans (AddEquiv.uniqueProd.trans circleOneEquiv)

/-- **Additivity**: `(f g)^* ω = f^* ω + g^* ω` for maps `f, g : Y → S¹`. -/
theorem intPull_mul_circleClass {Y : Type} [TopologicalSpace Y] (f g : C(Y, Circle)) :
    intPull (f * g) 1 circleClass = intPull f 1 circleClass + intPull g 1 circleClass := by
  let μ : C(Circle × Circle, Circle) := ⟨fun p => p.1 * p.2, continuous_mul⟩
  have h : intPull μ 1 circleClass = intPull ContinuousMap.fst 1 circleClass +
      intPull ContinuousMap.snd 1 circleClass := by
    apply bijective_torusLoopsHom.1
    have h₁ : μ.comp torusFst = .id _ := ContinuousMap.ext fun z => mul_one z
    have h₂ : μ.comp torusSnd = .id _ := ContinuousMap.ext fun z => one_mul z
    rw [map_add, torusLoopsHom_fst, torusLoopsHom_snd, torusLoopsHom_apply, ← intPull_comp,
      ← intPull_comp, h₁, h₂, intPull_id, circleOneEquiv_circleClass]
    rfl
  have e : f * g = μ.comp (f.prodMk g) := rfl
  rw [e, intPull_comp, h, map_add, ← intPull_comp, ← intPull_comp]
  rfl

/-- **`f^* ω = deg(f) ω`** for `f : S¹ → S¹`. -/
theorem intPull_circleClass (f : C(Circle, Circle)) :
    intPull f 1 circleClass = f.circleDegree • circleClass := by
  let P : ℤ → C(Circle, Circle) := fun n => ⟨(· ^ n), continuous_zpow n⟩
  have hadd (m n : ℤ) : intPull (P (m + n)) 1 circleClass =
      intPull (P m) 1 circleClass + intPull (P n) 1 circleClass := by
    have h : P (m + n) = P m * P n := ContinuousMap.ext fun z => zpow_add z m n
    rw [h, intPull_mul_circleClass]
  let φ : ℤ →+ IntCohomology Circle 1 :=
    AddMonoidHom.mk' (fun n => intPull (P n) 1 circleClass) hadd
  have h1 : φ 1 = circleClass := by
    have h : P 1 = .id _ := ContinuousMap.ext fun z => zpow_one z
    change intPull (P 1) 1 circleClass = _
    rw [h, intPull_id]
  have hP (n : ℤ) : intPull (P n) 1 circleClass = n • circleClass := by
    have h : φ (n • 1) = n • φ 1 := map_zsmul φ n 1
    rw [h1, smul_eq_mul, mul_one] at h
    exact h
  have hf : f.Homotopic (P f.circleDegree) :=
    ContinuousMap.homotopic_iff_circleDegree_eq.2 (ContinuousMap.circleDegree_zpow _).symm
  rw [intPull_eq_of_homotopic hf, hP]

theorem circleOneEquiv_intPull (f : C(Circle, Circle)) :
    circleOneEquiv (intPull f 1 circleClass) = f.circleDegree := by
  rw [intPull_circleClass, map_zsmul, circleOneEquiv_circleClass, smul_eq_mul, mul_one]

end Torus

end TopComb.Cech
