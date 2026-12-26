module

public import TopComb.MiddleDimension.SphereClasses
public import TopComb.MiddleDimension.MiddleForm
public import TopComb.FramedManifolds.ProductPowers
public import TopComb.FramedManifolds.SphereLoops
public import TopComb.Dimension.Sphere
public import TopComb.FramedSurgery.HomotopyGroups

@[expose] public section

/-!
# The cup product form of `Sᵐ × Sᵐ`

Let `m ≥ 4` be even and let `y ∈ H₂ₘ(Sᵐ × Sᵐ; ℤ)`. With the classes `σ₁ = [Sᵐ × pt]` and
`σ₂ = [pt × Sᵐ]` in `Hₘ(Sᵐ × Sᵐ; ℤ)` there is an integer `ε` with

`⟨a ⌣ b, y⟩ = ε (⟨a, σ₁⟩ ⟨b, σ₂⟩ + ⟨a, σ₂⟩ ⟨b, σ₁⟩)`,  `a, b ∈ Hᵐ(Sᵐ × Sᵐ; ℤ)`,

and `ε` is odd if a class in `H²ᵐ(Sᵐ × Sᵐ; ℤ/2)` has a nonzero value on `y`
(`TopComb.MiddleDimension.exists_sphere_prod_form`).
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology TopologicalSpace Metric Module
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.MiddleDimension

section Reduction

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {p q n : ℕ}

/-- The class `s'` with coefficients in `k` is the image of the integral class `s`. -/
def IsReduction (s : AbsH ℤ X n) (s' : AbsH k X n) : Prop :=
  ∃ φ : Sing (TopCat.of X) n → ℤ, Represents (k := ℤ) (M := ModuleCat.of ℤ ℤ) φ s ∧
    Represents (k := k) (M := ModuleCat.of k k) (fun σ ↦ (φ σ : k)) s'

theorem exists_isReduction (s : AbsH ℤ X n) : ∃ s' : AbsH k X n, IsReduction s s' := by
  obtain ⟨φ, hφ⟩ := exists_represents (k := ℤ) (M := ModuleCat.of ℤ ℤ) s
  obtain ⟨s', h⟩ := (isCocycle_cast (k := k) hφ.isCocycle).exists_represents (k := k)
    (M := ModuleCat.of k k)
  exact ⟨s', φ, hφ, h⟩

theorem IsReduction.absEval_eq_cast {s : AbsH ℤ X n} {s' : AbsH k X n} (h : IsReduction s s')
    (x : AbsHomology X n) : absEval x s' = ((absEval x s : ℤ) : k) := by
  obtain ⟨φ, h₁, h₂⟩ := h
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  refine (absEval_eq h₂ _).trans (Eq.trans ?_
    (congrArg (Int.cast : ℤ → k) (absEval_eq h₁ _).symm))
  rw [cycleValue_homologyπ h₂.isCocycle, cycleValue_homologyπ h₁.isCocycle, chainValue_cast]

theorem IsReduction.absPull {s : AbsH ℤ Y n} {s' : AbsH k Y n} (h : IsReduction s s')
    (f : C(X, Y)) : IsReduction (absPull f n s) (absPull f n s') := by
  obtain ⟨φ, h₁, h₂⟩ := h
  exact ⟨_, h₁.push (TopCat.ofHom f), h₂.push (TopCat.ofHom f)⟩

theorem IsReduction.cup {s : AbsH ℤ X p} {s' : AbsH k X p} {t : AbsH ℤ X q} {t' : AbsH k X q}
    (hs : IsReduction s s') (ht : IsReduction t t') (h : p + q = n) :
    IsReduction (cohomologyCup h s t) (cohomologyCup h s' t') := by
  obtain ⟨φ, h₁, h₂⟩ := hs
  obtain ⟨ψ, h₃, h₄⟩ := ht
  refine ⟨_, h₁.cup h₃ h, ?_⟩
  have h5 := h₂.cup h₄ h
  have h6 : (fun σ ↦ ((prod (smulAddHom ℤ (ModuleCat.of ℤ ℤ)) h φ ψ σ : ℤ) : k)) =
      prod (smulAddHom k (ModuleCat.of k k)) h (fun σ ↦ (φ σ : k)) fun σ ↦ (ψ σ : k) :=
    funext fun σ ↦ Int.cast_mul _ _
  exact h6 ▸ h5

end Reduction

section Spheres

theorem isNConnected_unitSphere (n : ℕ) : IsNConnected (n + 1) (UnitSphere (n + 2)) :=
  isConnBelow_succ_iff_isNConnected'.1 (isConnBelow_sphere_of_finrank (by simp))

theorem subsingleton_homology_unitSphere {n j : ℕ} (hj : 0 < j) (hn : j ≠ n) :
    Subsingleton (AbsHomology (UnitSphere n) j) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := ((isZero_reducedSingularHomologyFunctor_sphere_of_ne
    (E := EuclideanSpace ℝ (Fin (n + 1))) (R := intObj) (n := n) (k := j + 1) (by simp) hn).of_iso
      ((reducedSingularHomologySuccIso intObj j).app (TopCat.of (UnitSphere n))).symm)
  exact ModuleCat.subsingleton_of_isZero h

/-- The coordinate of a class with respect to the generator. -/
theorem exists_generator_value (n : ℕ) :
    ∃ s : AbsH ℤ (UnitSphere (n + 1)) (n + 1), absEval (sphereGen n) s = 1 := by
  let e := inv (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1)))
  let l : AbsHomology (UnitSphere (n + 1)) (n + 1) →+ ℤ :=
    e.hom.toAddMonoidHom.comp (absIso _ (n + 1)).hom.hom.toAddMonoidHom
  obtain ⟨s, hs⟩ := exists_absEval_eq l
  refine ⟨s, (hs _).trans ?_⟩
  refine (congrArg e.hom ((Iso.inv_hom_id_apply (absIso (UnitSphere (n + 1)) (n + 1)) _).trans
    (HomotopyGroup.hurewiczIntHom_mk (sphereGenLoop (n + 1))))).trans ?_
  exact IsIso.hom_inv_id_apply (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 1))) 1

theorem zsmul_sphereGen_eq_zero {n : ℕ} {a : ℤ} (h : a • sphereGen n = 0) : a = 0 := by
  obtain ⟨s, hs⟩ := exists_generator_value n
  have h1 := congrArg (absEvalHom s) h
  rwa [map_zsmul, absEvalHom_apply, hs, smul_eq_mul, mul_one, map_zero] at h1

variable (n : ℕ)

/-- The base point of the sphere. -/
abbrev pole : UnitSphere n := TauCeti.sphereNorthPole n

/-- The class `[Sᵐ × pt]` in `Hₘ(Sᵐ × Sᵐ; ℤ)`, `m = n + 2`. -/
def firstSphere : AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2) :=
  homMap ((ContinuousMap.id _).prodMk (.const _ (pole _))) (n + 2) (sphereGen (n + 1))

/-- The class `[pt × Sᵐ]` in `Hₘ(Sᵐ × Sᵐ; ℤ)`, `m = n + 2`. -/
def secondSphere : AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2) :=
  homMap ((ContinuousMap.const _ (pole _)).prodMk (.id _)) (n + 2) (sphereGen (n + 1))

variable {n}

theorem homMap_fst_firstSphere :
    homMap ContinuousMap.fst (n + 2) (firstSphere n) = sphereGen (n + 1) :=
  (homMap_comp _ _ _ _).symm.trans (homMap_id _ _)

theorem homMap_snd_secondSphere :
    homMap ContinuousMap.snd (n + 2) (secondSphere n) = sphereGen (n + 1) :=
  (homMap_comp _ _ _ _).symm.trans (homMap_id _ _)

theorem homMap_snd_firstSphere : homMap ContinuousMap.snd (n + 2) (firstSphere n) = 0 :=
  (homMap_comp _ _ _ _).symm.trans (homMap_const (by omega) (pole _) _)

theorem homMap_fst_secondSphere : homMap ContinuousMap.fst (n + 2) (secondSphere n) = 0 :=
  (homMap_comp _ _ _ _).symm.trans (homMap_const (by omega) (pole _) _)

/-- The classes `[Sᵐ × pt]` and `[pt × Sᵐ]` generate `Hₘ(Sᵐ × Sᵐ; ℤ)`. -/
theorem exists_eq_add (v : AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2)) :
    ∃ a b : ℤ, v = a • firstSphere n + b • secondSphere n := by
  obtain ⟨a, ha⟩ := exists_zsmul_sphereGen (homMap ContinuousMap.fst (n + 2) v)
  obtain ⟨b, hb⟩ := exists_zsmul_sphereGen (homMap ContinuousMap.snd (n + 2) v)
  refine ⟨a, b, ?_⟩
  rw [homMap_prod (isNConnected_unitSphere n) (isNConnected_unitSphere n) (pole _) (pole _) v,
    ha, hb, map_zsmul, map_zsmul]
  rfl

section Forms

variable {k : Type} [CommRing k]

theorem absEval_homMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {j : ℕ} (f : C(X, Y))
    (v : AbsHomology X j) (a : AbsH k Y j) :
    absEval (homMap f j v) a = absEval v (absPull f j a) :=
  (absEval_absPull f a v).symm

theorem subsingleton_homology_prod {j : ℕ} (hj : 0 < j) (hn : j < n + 2) :
    Subsingleton (AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) j) :=
  ModuleCat.subsingleton_of_isZero ((IsConnBelow.isZero_homology
    (isConnBelow_succ_iff_isNConnected'.2 (isNConnected_prod (isNConnected_unitSphere n)
      (isNConnected_unitSphere n))) hj (by omega)).of_iso (absIso _ j))

variable {s : AbsH k (UnitSphere (n + 2)) (n + 2)}

/-- The classes `pr₁^* s` and `pr₂^* s` form a basis of `Hᵐ(Sᵐ × Sᵐ; k)`. -/
theorem eq_smul_add_smul (hs : absEval (sphereGen (n + 1)) s = 1)
    (a : AbsH k (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2)) :
    a = absEval (firstSphere n) a • absPull ContinuousMap.fst (n + 2) s +
      absEval (secondSphere n) a • absPull ContinuousMap.snd (n + 2) s := by
  have : Projective (AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 1)) :=
    projective_of_subsingleton (subsingleton_homology_prod (by omega) (by omega))
  have h₁ : absEval (firstSphere n) (absPull ContinuousMap.fst (n + 2) s) = 1 := by
    rw [← absEval_homMap, homMap_fst_firstSphere, hs]
  have h₂ : absEval (secondSphere n) (absPull ContinuousMap.snd (n + 2) s) = 1 := by
    rw [← absEval_homMap, homMap_snd_secondSphere, hs]
  have h₃ : absEval (firstSphere n) (absPull ContinuousMap.snd (n + 2) s) = 0 := by
    rw [← absEval_homMap, homMap_snd_firstSphere]
    exact map_zero (absEvalHom s)
  have h₄ : absEval (secondSphere n) (absPull ContinuousMap.fst (n + 2) s) = 0 := by
    rw [← absEval_homMap, homMap_fst_secondSphere]
    exact map_zero (absEvalHom s)
  refine sub_eq_zero.1 (eq_zero_of_absEval fun v ↦ ?_)
  obtain ⟨i, j, rfl⟩ := exists_eq_add v
  set c := a - (absEval (firstSphere n) a • absPull ContinuousMap.fst (n + 2) s +
    absEval (secondSphere n) a • absPull ContinuousMap.snd (n + 2) s) with hc
  have h₅ : absEval (firstSphere n) c = 0 := by
    rw [hc, map_sub, map_add, map_smul, map_smul, h₁, h₃]
    simp
  have h₆ : absEval (secondSphere n) c = 0 := by
    rw [hc, map_sub, map_add, map_smul, map_smul, h₂, h₄]
    simp
  have h₇ := map_add (absEvalHom c) (i • firstSphere n) (j • secondSphere n)
  rw [map_zsmul, map_zsmul, absEvalHom_apply, absEvalHom_apply, absEvalHom_apply, h₅, h₆,
    smul_zero, smul_zero, add_zero] at h₇
  exact h₇

/-- The cup product form of `Sᵐ × Sᵐ`, `m` even. -/
theorem absEval_cup_eq (hn : Even n) (hs : absEval (sphereGen (n + 1)) s = 1)
    (y : AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2 + (n + 2)))
    (a b : AbsH k (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2)) :
    absEval y (cohomologyCup rfl a b) =
      absEval y (cohomologyCup rfl (absPull ContinuousMap.fst (n + 2) s)
        (absPull ContinuousMap.snd (n + 2) s)) *
      (absEval (firstSphere n) a * absEval (secondSphere n) b +
        absEval (secondSphere n) a * absEval (firstSphere n) b) := by
  have h0 : Subsingleton (AbsHomology (UnitSphere (n + 2)) (n + 2 + (n + 2))) :=
    subsingleton_homology_unitSphere (by omega) (by omega)
  have h1 (f : C(UnitSphere (n + 2) × UnitSphere (n + 2), UnitSphere (n + 2))) :
      absEval y (cohomologyCup rfl (absPull f (n + 2) s) (absPull f (n + 2) s)) = 0 := by
    rw [← cohomologyMap_cup (TopCat.ofHom f) (rfl : n + 2 + (n + 2) = _), ← absEval_homMap,
      Subsingleton.elim (homMap f _ y) 0]
    exact map_zero (absEvalHom _)
  have h2 : cohomologyCup rfl (absPull ContinuousMap.snd (n + 2) s)
      (absPull ContinuousMap.fst (n + 2) s) =
      cohomologyCup (rfl : n + 2 + (n + 2) = _) (absPull ContinuousMap.fst (n + 2) s)
        (absPull ContinuousMap.snd (n + 2) s) := by
    rw [cohomologyCup_comm (p := n + 2) (q := n + 2) rfl rfl, Even.neg_one_pow, one_smul]
    exact (hn.add even_two).mul_right _
  conv_lhs => rw [eq_smul_add_smul hs a, eq_smul_add_smul hs b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, smul_eq_mul]
  ring

/-- Every class in the top degree of `Sᵐ × Sᵐ` over a field is a product. -/
theorem exists_cup_eq {k : Type} [Field k]
    (e : AbsH k (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2 + (n + 2))) :
    ∃ a b, e = cohomologyCup rfl a b := by
  have : PathConnectedSpace (UnitSphere (n + 2)) := pathConnectedSpace_unitSphere (by omega)
  have hS := hasSphereCohomology_sph (k := k) (n + 2) (by omega)
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_pairH_generator (by omega) (pole (n + 2))
  have h1 := bijective_sliceClass (B := UnitSphere (n + 2)) hσ hσ'
    (fun q hq ↦ hS.subsingleton_pairH (pole (n + 2)) hq) (rfl : n + 2 + (n + 2) = _)
  let F : Set (UnitSphere (n + 2) × UnitSphere (n + 2)) := Prod.snd ⁻¹' {pole (n + 2)}
  let q : F ≃ₜ UnitSphere (n + 2) :=
    { toFun := fun z ↦ z.1.1
      invFun := fun b ↦ ⟨(b, pole (n + 2)), rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.2.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 := hS.subsingleton (n + 2 + (n + 2)) (by omega) (by omega)
  have h3 : Subsingleton (AbsH k F (n + 2 + (n + 2))) :=
    (bijective_absPull_homeomorph (k := k) q _).2.subsingleton
  obtain ⟨c, hc⟩ := (absPull_val_eq_zero_iff F _ e).1 (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := h1.2 c
  exact ⟨_, _, hc.symm.trans (toAbs_sliceClass σ rfl a)⟩

theorem two_mul_add_two (n : ℕ) : n + 2 + (n + 2) = n + 2 + (n + 1) + 1 := rfl

/-- **The cup product form of `Sᵐ × Sᵐ`.** Let `m ≥ 2` be even and `y ∈ H₂ₘ(Sᵐ × Sᵐ; ℤ)`. There is
an integer `ε` with `⟨a ⌣ b, y⟩ = ε (⟨a, σ₁⟩ ⟨b, σ₂⟩ + ⟨a, σ₂⟩ ⟨b, σ₁⟩)` for `a, b` in
`Hᵐ(Sᵐ × Sᵐ; ℤ)`, `σ₁ = [Sᵐ × pt]`, `σ₂ = [pt × Sᵐ]`. If a class with coefficients in `ℤ/2` has a
nonzero value on `y`, then `ε` is odd. -/
theorem exists_sphere_prod_form (hn : Even n)
    (y : AbsHomology (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2 + (n + 1) + 1)) :
    ∃ ε : ℤ, (∀ a b : AbsH ℤ (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2),
      absEval y (cohomologyCup (two_mul_add_two n) a b) =
        ε * (absEval (firstSphere n) a * absEval (secondSphere n) b +
          absEval (secondSphere n) a * absEval (firstSphere n) b)) ∧
      ((∃ e : AbsH (ZMod 2) (UnitSphere (n + 2) × UnitSphere (n + 2)) (n + 2 + (n + 1) + 1),
        absEval y e ≠ 0) → Odd ε) := by
  obtain ⟨s, hs⟩ := exists_generator_value (n + 1)
  refine ⟨_, absEval_cup_eq hn hs y, fun ⟨e, he⟩ ↦ ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s', hs'⟩ := exists_isReduction (k := ZMod 2) s
  obtain ⟨a, b, rfl⟩ := exists_cup_eq e
  have h1 : absEval (sphereGen (n + 1)) s' = 1 := by rw [hs'.absEval_eq_cast, hs, Int.cast_one]
  rw [absEval_cup_eq hn h1 y, ((hs'.absPull _).cup (hs'.absPull _) rfl).absEval_eq_cast] at he
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even]
  exact left_ne_zero_of_mul he

end Forms

end Spheres

end TopComb.MiddleDimension
