module

public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.InvolutionSquaresCylinder
public import TopComb.CechBorel.InvolutionSquaresFour

/-!
# The degree of a self-map of a sphere whose mapping cone has a nonzero `Sq¹`

Let `f : Z → Z` be a self-map of a sphere of dimension `p`, and suppose that
`Sq¹ : Ȟᵖ(M_f, Z; ℤ₂) → Ȟᵖ⁺¹(M_f, Z; ℤ₂)` is not zero. Then `f^*` is the multiplication by an
integer `D ≡ 2 (mod 4)` on `Ȟᵖ(Z; ℤ)` (`Cech.exists_degree_of_sq_one_ne_zero`).

**Proof.** The restriction `Ȟᵖ(M_f, Z; ℤ₂) → Ȟᵖ(Z; ℤ₂)` to the base is injective, and its image is
the kernel of `f^*`; so `f^*` is not injective on `Ȟᵖ(Z; ℤ₂) = ℤ₂`, and `D` is even. If `4 ∣ D`,
then `f^*` is zero on `Ȟᵖ(Z; ℤ₄)`, all classes of `Ȟᵖ(M_f, Z; ℤ₂)` lift to the coefficients `ℤ₄`,
and `Sq¹` is zero on them.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module Set
open TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

attribute [local instance 2000] ModuleCat.instLinear

section Coefficients

universe u

/-- The reduction `ℤ → ℤ₄` of the coefficients. -/
def intToFour : intCoeff.{u} ⟶ fourCoeff.{u} :=
  ModuleCat.ofHom (AddMonoidHom.mk' (fun x : ULift.{u} ℤ =>
    (⟨((x.down : ℤ) : ZMod 4)⟩ : ULift.{u} (ZMod 4))) fun x y => ULift.ext
      (Int.cast_add x.down y.down)).toIntLinearMap

/-- The sequence of the coefficients `0 → ℤ → ℤ → ℤ₄ → 0`, with the multiplication by `4`. -/
def intFourShortComplex : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (4 • 𝟙 intCoeff.{u}) intToFour.{u} (by
    ext (x : ULift.{u} ℤ)
    change (((4 • x.down : ℤ)) : ZMod 4) = 0
    rw [nsmul_eq_mul, Int.cast_mul]
    exact (congrArg (· * _) (show (((4 : ℕ) : ℤ) : ZMod 4) = 0 by decide)).trans (zero_mul _))

theorem intFourShortComplex_shortExact : intFourShortComplex.{u}.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ULift.{u} ℤ) hx
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.down 4).1 (congrArg ULift.down hx)
    refine ⟨(⟨c⟩ : ULift.{u} ℤ), ULift.ext ?_⟩
    change (4 • (⟨c⟩ : ULift.{u} ℤ)).down = x.down
    rw [ULift.smul_down, nsmul_eq_mul, hc]
  · rw [ModuleCat.mono_iff_injective]
    intro (x : ULift.{u} ℤ) (y : ULift.{u} ℤ) hxy
    have h : 4 • x.down = 4 • y.down := congrArg ULift.down hxy
    exact ULift.ext (by simpa using h)
  · rw [ModuleCat.epi_iff_surjective]
    intro (y : ULift.{u} (ZMod 4))
    exact ⟨(⟨(y.down.val : ℤ)⟩ : ULift.{u} ℤ), ULift.ext ((Int.cast_natCast _).trans
      (ZMod.natCast_zmod_val y.down))⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The reduction `ℤ₄ → ℤ₂` of the coefficients is natural.** -/
theorem fourReduceHom_cohomologyMap {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y}
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) (x : cohomology PUnit.{1} Y B fourCoeff.{u} n) :
    fourReduceHom A n ((cohomologyMap .rel fourCoeff.{u} n hf (punit_equivariant f) hAB).hom x) =
      (cohomologyMap .rel (fieldCoeff.{0, u} (ZMod 2)) n hf (punit_equivariant f) hAB).hom
        (fourReduceHom B n x) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (A := A) (B := B) (n := n)
      (g := fourToTwo.{u}) hf (fun _ _ => rfl) hAB)) x
  have h2 := ConcreteCategory.congr_hom (modCohomologyIso_naturality (G := PUnit.{1}) 2
    (k := .rel) (A := A) (B := B) (n := n) hf (fun _ _ => rfl) hAB) (fourReduceHom B n x)
  have h3 : (modCohomologyIso (G := PUnit.{1}) 2 .rel B n).hom (fourReduceHom B n x) =
      (coefficientMap .rel B fourToTwo.{u} n).hom x :=
    ConcreteCategory.congr_hom (modCohomologyIso (G := PUnit.{1}) 2 .rel B n).inv_hom_id _
  have h4 := h2.trans ((congrArg (fun z => (cohomologyMap .rel (modCoeff.{u} 2) n hf
    (fun _ _ => rfl) hAB).hom z) h3).trans h1.symm)
  exact (congrArg (fun z => (modCohomologyIso (G := PUnit.{1}) 2 .rel A n).inv z)
    h4.symm).trans (ConcreteCategory.congr_hom
      (modCohomologyIso (G := PUnit.{1}) 2 .rel A n).hom_inv_id _)

/-- **The reduction `ℤ₄ → ℤ₂` of the coefficients is onto** if `Ȟⁿ⁺¹(X, A; ℤ₂) = 0`. -/
theorem surjective_fourReduceHom {A : Set X} {n : ℕ}
    (h : Subsingleton (cohomology PUnit.{1} X A (fieldCoeff.{0, u} (ZMod 2)) (n + 1))) :
    Function.Surjective (fourReduceHom A n) := by
  intro y
  have h' : Subsingleton (cohomology PUnit.{1} X A (modCoeff.{u} 2) (n + 1)) :=
    @Equiv.subsingleton _ _
      (modCohomologyIso (G := PUnit.{1}) 2 .rel A (n + 1)).symm.toLinearEquiv.toEquiv h
  obtain ⟨x, hx⟩ := (exact_coefficientMap_g_connecting (G := PUnit.{1})
    fourShortComplex_shortExact.{u} .rel A n ((modCohomologyIso (G := PUnit.{1}) 2 .rel A n).hom
      y)).1 (@Subsingleton.elim _ h' _ _)
  refine ⟨x, (congrArg (fun z => (modCohomologyIso (G := PUnit.{1}) 2 .rel A n).inv z)
    hx).trans ?_⟩
  exact ConcreteCategory.congr_hom (modCohomologyIso (G := PUnit.{1}) 2 .rel A n).hom_inv_id _

/-- **The reduction `ℤ → ℤ₄` of the coefficients is onto** if `Ȟⁿ⁺¹(X, A; ℤ) = 0`. -/
theorem surjective_intToFour {A : Set X} {n : ℕ}
    (h : Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} (n + 1))) :
    Function.Surjective (coefficientMap (G := PUnit.{1}) .rel A intToFour.{u} n).hom := fun y =>
  (exact_coefficientMap_g_connecting (G := PUnit.{1}) intFourShortComplex_shortExact.{u} .rel A n
    y).1 (@Subsingleton.elim _ h _ _)

/-- The reduction `ℤ₄ → ℤ₂` commutes with the restriction of the pair of a mapping cylinder to its
base. -/
theorem fourReduceHom_cylinderBase (f : C(X, Y)) (n : ℕ)
    (x : cohomology PUnit.{1} (MappingCylinder f) (range (incl f)) fourCoeff.{u} n) :
    fourReduceHom ∅ n ((cylinderBase f fourCoeff.{u} n).hom x) =
      (cylinderBase f (fieldCoeff.{0, u} (ZMod 2)) n).hom (fourReduceHom _ n x) := by
  have h1 := fourReduceHom_cohomologyMap continuous_id
    (empty_subset (id ⁻¹' range (incl f))) n x
  rw [cohomologyMap_id_eq_cohomologyMapOfSubset _ _ (empty_subset _),
    cohomologyMap_id_eq_cohomologyMapOfSubset _ _ (empty_subset _)] at h1
  exact (fourReduceHom_cohomologyMap (mkBase f).continuous (empty_subset _) n _).trans
    (congrArg _ h1)

/-- `4 y = 0` for the classes with coefficients `ℤ₄`. -/
theorem four_smul_eq_zero {A : Set X} {n : ℕ} (y : cohomology PUnit.{1} X A fourCoeff.{u} n) :
    (4 : ℤ) • y = 0 := by
  have h0 : 4 • 𝟙 fourCoeff.{u} = 0 := by
    ext (x : ULift.{u} (ZMod 4))
    exact (by decide : ∀ a : ZMod 4, 4 • a = 0) x.down
  have h1 := (coefficientMap_nsmul_id (G := PUnit.{1}) (k := .rel) (A := A) (n := n)
    (M := fourCoeff.{u}) 4)
  have h2 : 4 • 𝟙 fourCoeff.{u} = 0 • 𝟙 fourCoeff.{u} := h0.trans (zero_smul ℕ _).symm
  rw [h2, coefficientMap_nsmul_id] at h1
  have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) y
  have h4 : (0 : ℕ) • y = (4 : ℕ) • y := h3
  rw [zero_smul] at h4
  exact (natCast_zsmul y 4).trans h4.symm

end Coefficients

section Spheres

variable {Z : Type} [TopologicalSpace Z] {p : ℕ}
  (hZ : Z ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
  {R : Type} [CommRing R] (M : ModuleCat.{0} R)

include hZ in
/-- **The top cohomology of a sphere** of dimension `p ≥ 1`: `Ȟᵖ(Sᵖ; M) ≅ M`. -/
theorem nonempty_sphere_top_equiv (hp : p ≠ 0) :
    Nonempty (cohomology PUnit.{1} Z ∅ M p ≃ₗ[R] M) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1 := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin (p + 1))) := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (p + 1))) zero_le_one
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  let H := (onePointHyperplaneHomeoUnitSphere hv).trans hZ.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  exact ⟨(cohomologyIsoOfHomeomorph .rel M (j + 1) H (A := ∅) (B := (∅ : Set Z))
    rfl).toLinearEquiv.trans ((LinearEquiv.ofBijective _ (bijective_restrictMap_singleton M
      (OnePoint.infty : OnePoint (Submodule.span ℝ {v})ᗮ) j)).symm.trans
        (onePointSphereEquiv M (Submodule.finrank_orthogonal_span_singleton hv0)))⟩

include hZ in
/-- The groups `Ȟⁱ(Sᵖ; M)` are zero for `i ≥ 1`, `i ≠ p`. -/
theorem subsingleton_sphere {i : ℕ} (hi : i ≠ 0) (hip : i ≠ p) :
    Subsingleton (cohomology PUnit.{1} Z ∅ M i) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1 := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin (p + 1))) := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (p + 1))) zero_le_one
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  let H := (onePointHyperplaneHomeoUnitSphere hv).trans hZ.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h1 := subsingleton_cohomology_onePoint M
    (Submodule.finrank_orthogonal_span_singleton hv0) hip
  exact @Equiv.subsingleton _ _ ((cohomologyIsoOfHomeomorph .rel M (j + 1) H (A := ∅)
    (B := (∅ : Set Z)) rfl).toLinearEquiv.trans (LinearEquiv.ofBijective _
      (bijective_restrictMap_singleton M (OnePoint.infty : OnePoint (Submodule.span ℝ {v})ᗮ)
        j)).symm).toEquiv h1

variable (f : C(Z, Z))

include hZ in
/-- **The degree**: a self-map of a sphere of dimension `p ≥ 1` induces the multiplication by an
integer on `Ȟᵖ(Sᵖ; ℤ)`. -/
theorem exists_degree (hp : p ≠ 0) : ∃ D : ℤ, ∀ x : cohomology PUnit.{1} Z ∅ intCoeff.{0} p,
    (cohomologyMap .rel intCoeff.{0} p f.continuous (punit_equivariant f)
      (empty_subset _)).hom x = D • x := by
  obtain ⟨e⟩ := nonempty_sphere_top_equiv hZ intCoeff.{0} hp
  let φ := (cohomologyMap .rel intCoeff.{0} p f.continuous (punit_equivariant f)
    (empty_subset (f ⁻¹' ∅))).hom
  let g : ULift.{0} ℤ := ⟨1⟩
  have hg : ∀ y : ULift.{0} ℤ, y = y.down • g := fun y =>
    ULift.ext (show y.down = y.down • (1 : ℤ) by rw [smul_eq_mul, mul_one])
  refine ⟨(e (φ (e.symm g)) : ULift.{0} ℤ).down, fun x => e.injective ?_⟩
  have h1 : x = (e x : ULift.{0} ℤ).down • e.symm g :=
    e.injective ((hg (e x)).trans (by rw [map_zsmul, e.apply_symm_apply]))
  have h2 : e (φ x) = (e x : ULift.{0} ℤ).down • e (φ (e.symm g)) :=
    (congrArg (fun z => e (φ z)) h1).trans (by rw [map_zsmul, map_zsmul])
  refine h2.trans (Eq.trans ?_ (map_zsmul e _ x).symm)
  refine ULift.ext ?_
  exact mul_comm _ _

variable [T2Space Z] [CompactSpace Z]

include hZ in
/-- **Self-maps of spheres with nonzero `Sq¹` on the mapping cone have degree `≡ 2 (mod 4)`**: if
`Sq¹` is not zero on `Ȟᵖ(M_f, Z; ℤ₂)`, where `Z` is a sphere of dimension `p`, then `f^*` is the
multiplication by an integer `D ≡ 2 (mod 4)` on `Ȟᵖ(Z; ℤ)`. -/
theorem exists_degree_of_sq_one_ne_zero
    (hSq : sq (range (incl f)) 1 p (p + 1) (Nat.add_comm 1 p) ≠ 0) :
    ∃ D : ℤ, D ≡ 2 [ZMOD 4] ∧ ∀ x : cohomology PUnit.{1} Z ∅ intCoeff.{0} p,
      (cohomologyMap .rel intCoeff.{0} p f.continuous (punit_equivariant f)
        (empty_subset _)).hom x = D • x := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    subst h
    exact hSq (sq_eq_zero _ Nat.zero_lt_one)
  obtain ⟨D, hD⟩ := exists_degree hZ f (Nat.succ_ne_zero m)
  refine ⟨D, ?_, hD⟩
  obtain ⟨z, hz⟩ : ∃ z, (sq (range (incl f)) 1 (m + 1) (m + 1 + 1)
      (Nat.add_comm 1 _)).hom z ≠ 0 := by
    by_contra hcon
    refine hSq (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact not_not.1 fun h0 => hcon ⟨x, h0⟩
  -- the action of `f^*` on the groups with coefficients `ℤ₄` and `ℤ₂`
  have h₄ : ∀ y : cohomology PUnit.{1} Z ∅ fourCoeff.{0} (m + 1), (cohomologyMap .rel fourCoeff.{0}
      (m + 1) f.continuous (punit_equivariant f) (empty_subset (f ⁻¹' ∅))).hom y = D • y := by
    intro y
    obtain ⟨x, rfl⟩ := surjective_intToFour (subsingleton_sphere hZ intCoeff.{0}
      (Nat.succ_ne_zero (m + 1)) (Nat.succ_ne_self (m + 1))) y
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (A := (∅ : Set Z))
        (B := (∅ : Set Z)) (n := m + 1) (g := intToFour.{0}) f.continuous (fun _ _ => rfl)
          (empty_subset _))) x
    refine h1.symm.trans ((congrArg (coefficientMap (G := PUnit.{1}) .rel (∅ : Set Z) intToFour.{0}
      (m + 1)).hom (hD x)).trans ?_)
    exact map_zsmul (coefficientMap (G := PUnit.{1}) .rel (∅ : Set Z) intToFour.{0} (m + 1)).hom D x
  have hsurj := surjective_fourReduceHom (subsingleton_sphere hZ (fieldCoeff.{0, 0} (ZMod 2))
    (Nat.succ_ne_zero (m + 1)) (Nat.succ_ne_self (m + 1)))
  -- the restriction to the base is injective with coefficients `ℤ₂`
  have hinj : Function.Injective (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) (m + 1)).hom := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨s, rfl⟩ := (exact_cylinder₃ f (fieldCoeff.{0, 0} (ZMod 2)) m y).1 hy
    refine (exact_cylinder₂ f (fieldCoeff.{0, 0} (ZMod 2)) m s).2 ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hr := (finrank_sphere hZ 0).2
      rw [sphereRank, ite_eq_right (Nat.succ_ne_zero _), ite_eq_left rfl,
        ite_eq_right (by omega)] at hr
      obtain ⟨x⟩ : Nonempty Z := ⟨hZ.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
      have : Nonempty Z := ⟨x⟩
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (one PUnit.{1} Z (ZMod 2))
        (one_ne_zero_of_nonempty (k := ZMod 2) (Y := Z))).1 hr s
      refine ⟨c • one PUnit.{1} Z (ZMod 2), ?_⟩
      rw [_root_.map_smul, ← hc]
      exact congrArg (c • ·) (groupMap_one (R := ZMod 2) f.continuous)
    · have := subsingleton_sphere hZ (fieldCoeff.{0, 0} (ZMod 2)) hm.ne' (Nat.succ_ne_self m).symm
      exact ⟨0, Subsingleton.elim _ _⟩
  set b := (cylinderBase f (fieldCoeff.{0, 0} (ZMod 2)) (m + 1)).hom z with hb
  have hb0 : b ≠ 0 := fun h0 => hz (by
    rw [hinj (h0.trans (map_zero _).symm), map_zero])
  have hfb := (exact_cylinder₁ f (fieldCoeff.{0, 0} (ZMod 2)) (m + 1) b).2 ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := hsurj b
  have hDb : D • b = 0 := by
    rw [← hfb, ← hy, ← map_zsmul, ← h₄ y]
    exact fourReduceHom_cohomologyMap f.continuous (empty_subset _) (m + 1) y
  have heven : (2 : ℤ) ∣ D := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2) D b] at hDb
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd D 2).1 ((smul_eq_zero.1 hDb).resolve_right hb0)
  have hfour : ¬ (4 : ℤ) ∣ D := by
    rintro ⟨d, rfl⟩
    have h1 := h₄ y
    rw [mul_zsmul', four_smul_eq_zero, zsmul_zero] at h1
    obtain ⟨w, rfl⟩ := (exact_cylinder₁ f fourCoeff.{0} (m + 1) y).1 h1
    refine hz ?_
    have h2 : z = fourReduceHom _ (m + 1) w := by
      refine hinj (hy.symm.trans ?_)
      exact fourReduceHom_cylinderBase f (m + 1) w
    rw [h2]
    exact sq_one_fourReduceHom _ w
  obtain ⟨d, rfl⟩ := heven
  rw [Int.modEq_iff_dvd]
  omega

end Spheres

end TopComb.Cech
