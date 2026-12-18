module

public import MetricReconstruction.RotationQuotientSecondAll
public import MetricReconstruction.RotationQuotientSecondExact
import MetricReconstruction.RotationQuotientCoverChains
import MetricReconstruction.RotationQuotientIntegralCohomology
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

public section

/-!
# Second homology and its complementary degree with arbitrary coefficients

The first two integral homology groups in positive degree vanish from
sphere dimension six on. In the complementary degrees, the integral
homology is zero in codimension two and free in codimension three.
Poincaré duality and the universal coefficient theorem give both vanishings
with arbitrary abelian coefficients.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti

namespace MetricReconstruction

open RegularFrame

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev U := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev X (n : ℕ) := TopCat.of (SimplexRotationQuotient n)

private def coeffIso (n j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj U).obj (X n) ≅
      ((singularChains ℤ).obj (X n)).homology j :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (X n)

-- The orientation uses the integer action from preadditivity. The Kronecker
-- equivalence uses the scalar action on homomorphisms of integer modules.
private def changeLinear (n j : ℕ) (M : ModuleCat.{0} ℤ) :
    @TopCat.singularCohomology _ _ _ _ U ℤ _ Linear.preadditiveIntLinear M (X n) j ≅
    @TopCat.singularCohomology _ _ _ _ U ℤ _ ModuleCat.instLinear M (X n) j := by
  let F := fun L : Linear ℤ (ModuleCat.{0} ℤ) =>
    @TopCat.singularCohomology _ _ _ _ U ℤ _ L M (X n) j
  have unique (a b : Linear ℤ (ModuleCat.{0} ℤ)) : a = b := by
    cases a with
    | mk f _ _ =>
      cases b with
      | mk g _ _ =>
        have h : f = g := funext fun _ => funext fun _ => Subsingleton.elim _ _
        cases h
        rfl
  exact eqToIso (congrArg F (unique _ _))

/-- In sphere dimensions at least six, the second homology vanishes for
every abelian coefficient group. -/
theorem isZero_rotationQuotientSecondHomology_coefficients (n : ℕ) (hn : 6 ≤ n)
    (M : ModuleCat.{0} ℤ) : IsZero ((TopCat.toSSet.obj (TopCat.of
      (SimplexRotationQuotient n))).homology M 2) := by
  let d := (n + 1).choose 2
  have hd : 6 ≤ d := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let k := d - 3
  obtain ⟨e⟩ := rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le n hn
  let eZ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj U).obj (X n) ≅ Z :=
    coeffIso n k ≪≫ e.toIntLinearEquiv.toModuleIso
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj U).obj (X n)) :=
    Projective.of_iso eZ.symm inferInstance
  have hz := isZero_rotationQuotientCodimensionTwoHomology n (by omega)
  rw [show (n + 1).choose 2 - 2 = k + 1 by omega] at hz
  let pd := (rotationQuotientPoincareDualityIso n (by omega) M (k + 1) 2 (by omega)).symm
  exact ((X n).isZero_singularCohomology_succ_of_projective_homology U M k
    (hz.of_iso (coeffIso n (k + 1)))).of_iso (pd ≪≫ changeLinear n (k + 1) M)

/-- In sphere dimensions at least six, homology two degrees below the top
vanishes for every abelian coefficient group. -/
theorem isZero_rotationQuotientCodimensionTwoHomology_coefficients (n : ℕ) (hn : 6 ≤ n)
    (M : ModuleCat.{0} ℤ) : IsZero ((TopCat.toSSet.obj (TopCat.of
      (SimplexRotationQuotient n))).homology M ((n + 1).choose 2 - 2)) := by
  have hd : 6 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj U).obj (X n)) :=
    ((isZero_rotationQuotientFirstHomology n (by omega)).of_iso (coeffIso n 1)).projective
  have hz := (isZero_rotationQuotientSecondHomology_of_six_le n hn).of_iso (coeffIso n 2)
  let pd := (rotationQuotientPoincareDualityIso n (by omega) M 2 ((n + 1).choose 2 - 2) (by omega)).symm
  exact ((X n).isZero_singularCohomology_succ_of_projective_homology U M 1 hz).of_iso
    (pd ≪≫ changeLinear n 2 M)

private def evalOneThree (M : ModuleCat.{0} ℤ) :
    (ModuleCat.of ℤ (ZMod 3) ⟶ M) ≃+ AddSubgroup.torsionBy M 3 := by
  let ev : (ModuleCat.of ℤ (ZMod 3) ⟶ M) →+ AddSubgroup.torsionBy M 3 :=
    { toFun := fun f => ⟨f 1, (AddSubgroup.torsionBy.nsmul_iff (n := 3)).mpr (by
        rw [← map_nsmul, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide, map_zero])⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply AddEquiv.ofBijective ev
  constructor
  · intro f g he
    have he' : f 1 = g 1 := congrArg Subtype.val he
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := 3) x
    change f (k : ZMod 3) = g (k : ZMod 3)
    rw [← zsmul_one, map_zsmul, map_zsmul, he']
  · intro x
    let u : {f : ℤ →+ M // f (3 : ℕ) = 0} :=
      ⟨zmultiplesHom M x.val, x.property⟩
    let f : ZMod 3 →ₗ[ℤ] M :=
      { ZMod.lift 3 u with
        map_smul' := fun k y => by
          exact (map_zsmul (ZMod.lift 3 u) k y).trans (int_smul_eq_zsmul M.isModule k _).symm }
    refine ⟨ModuleCat.ofHom f, Subtype.ext ?_⟩
    change ZMod.lift 3 u 1 = x.val
    simpa only [Int.cast_one, u, zmultiplesHom_apply, one_zsmul] using ZMod.lift_coe 3 u 1

/-- For sphere dimensions four and five, the homology two degrees below
the top with coefficients in `M` is the subgroup of `M` killed by three. -/
theorem rotationQuotientCodimensionTwoHomology_equiv_threeTorsion (n : ℕ) (hn : n = 4 ∨ n = 5)
    (M : ModuleCat.{0} ℤ) : Nonempty
    (↥((TopCat.toSSet.obj (TopCat.of (SimplexRotationQuotient n))).homology M ((n + 1).choose 2 - 2))
      ≃+ AddSubgroup.torsionBy M 3) := by
  have hd : 6 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj U).obj (X n)) :=
    ((isZero_rotationQuotientFirstHomology n (by omega)).of_iso (coeffIso n 1)).projective
  let pd := ((rotationQuotientPoincareDualityIso n (by omega) M 2 ((n + 1).choose 2 - 2)
    (by omega)).symm ≪≫ changeLinear n 2 M).toLinearEquiv
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let A := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj U).obj (X n)
  let : Module ℤ (A ⟶ M) := Linear.homModule A M
  let : Module ℤ (ModuleCat.of ℤ (ZMod 3) ⟶ M) := Linear.homModule _ M
  let kr := (X n).singularKroneckerEquivSuccOfProjectiveHomology U M 1
  obtain ⟨e⟩ := rotationQuotientSecondHomology_cyclicThree n hn
  let ec := Linear.homCongr ℤ (coeffIso n 2 ≪≫ e.toModuleIso) (Iso.refl M)
  exact ⟨pd.toAddEquiv.trans (kr.toAddEquiv.trans (ec.toAddEquiv.trans (evalOneThree M)))⟩

end MetricReconstruction
