module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientSecondHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientTopHomology
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Sphere.Equator

public section

/-!
# Integral homology in codimension one of the simplex rotation quotient

Reduction modulo a prime is surjective in top degree by the local homology
of the quotient and its integral fundamental class. The coefficient sequence
then makes multiplication by the prime injective in codimension one. The
sphere bundle of `SO(n+1)` and the Mayer–Vietoris sequence for complements
of antipodal points give vanishing over the rationals. It follows that the
integral group is zero.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Metric Module Set TauCeti TopComb
  TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory

namespace TopComb.CriticalSphere

open RegularFrame

/-- Multiplication by `p` followed by reduction modulo `p` on integral coefficients. -/
abbrev modCoefficients (p : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ModuleCat.shortComplexOfCompEqZero
    (p • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (Int.castAddHom (ZMod p)).toIntLinearMap (by
      apply LinearMap.ext
      intro x
      change ((p • x : ℤ) : ZMod p) = 0
      simp)

/-- The integral coefficient sequence for reduction modulo a nonzero natural number is short exact. -/
theorem modCoefficients_shortExact (p : ℕ) (hp : p ≠ 0) :
    (modCoefficients p).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ZMod.intCast_surjective
  · intro x
    change (↑(x : ℤ) : ZMod p) = 0 ↔ ∃ y : ℤ, p • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((p : ℤ) ∣ x) ↔ ∃ y : ℤ, (p : ℤ) * y = x
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
  · intro x y h
    change (p : ℤ) * (x : ℤ) = p * (y : ℤ) at h
    exact mul_left_cancel₀ (by exact_mod_cast hp) h

/-- Prime multiplication is injective one degree below the top of a compact connected
manifold whose top integral homology is infinite cyclic. -/
theorem codimensionOne_mul_prime_injective {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] (x : M)
    (topEquiv : ((singularChains ℤ).obj (TopCat.of M)).homology (d + 1) ≃ₗ[ℤ] ℤ)
    (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective fun z : ((singularChains ℤ).obj (TopCat.of M)).homology d => p • z := by
  let X := TopCat.of M
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let Z := ModuleCat.of ℤ ℤ
  let A := ModuleCat.of ℤ (ZMod p)
  let hS := modCoefficients_shortExact p hp.out.ne_zero
  let Htop (R : ModuleCat.{0} ℤ) := ((singularHomologyFunctor _ (d + 1)).obj R).obj X
  let f : Htop Z ⟶ Htop A := ((singularHomologyFunctor _ (d + 1)).map (modCoefficients p).g).app X
  let δ := X.singularHomologyBockstein hS (d + 1) d
  let μ : Htop Z := topEquiv.symm 1
  have hmul (k : ℕ) : ((singularHomologyFunctor _ k).map (modCoefficients p).f).app X =
      p • 𝟙 (((singularHomologyFunctor _ k).obj Z).obj X) := by
    let H := singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
      (evaluation _ _).obj X ⋙ HomologicalComplex.homologyFunctor _ _ k
    change H.map (p • 𝟙 Z) = p • 𝟙 (H.obj Z)
    rw [Functor.map_nsmul, H.map_id]
  have hμ : f μ ≠ 0 := by
    intro h
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (X.singularHomology_exact_coefficient₂ hS (d + 1)) μ h
    change ((singularHomologyFunctor _ (d + 1)).map (modCoefficients p).f).app X w = μ at hw
    rw [hmul] at hw
    have he := congrArg topEquiv hw
    change topEquiv (p • w) = topEquiv (topEquiv.symm 1) at he
    rw [map_nsmul, LinearEquiv.apply_symm_apply, nsmul_eq_mul] at he
    exact hp.out.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ⟨_, he.symm⟩))
  let e := singularHomologyComplSingletonIsoOfFinrankEq (n := d) A (chartAt E x)
    (mem_chart_source E x) (by simp [E])
  let g : Htop A →ₗ[ℤ] ZMod p :=
    e.toLinearEquiv.toLinearMap.comp (singularHomologyToLocalHomology A x (d + 1))
  have hg : Function.Injective g := e.toLinearEquiv.injective.comp
    (singularHomologyToLocalHomology_injective A (E := E) (by simp [E] : finrank ℝ E = d + 1) x)
  have hz : g (f μ) ≠ 0 := by
    rw [← g.map_zero]
    exact hg.ne hμ
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (g a / g (f μ))
    refine ⟨t • μ, hg ?_⟩
    let u := g.comp f.hom
    change u (t • μ) = g a
    rw [map_zsmul]
    change t • (g (f μ) : ZMod p) = g a
    rw [← Int.cast_smul_eq_zsmul (R := ZMod p), smul_eq_mul, ht, div_mul_cancel₀ _ hz]
  have hδ : δ = 0 := by
    let : Epi f := (ModuleCat.epi_iff_surjective f).mpr hf
    apply (cancel_epi f).mp
    rw [comp_zero]
    exact X.comp_singularHomologyBockstein hS (d + 1) d
  have h : Function.Injective
      (((singularHomologyFunctor _ d).map (modCoefficients p).f).app X) := by
    apply (ModuleCat.mono_iff_injective _).mp
    apply (X.singularHomology_exact_coefficient₁ hS (d + 1) d).mono_g
    exact hδ
  rw [hmul] at h
  exact h

/-- The integral homology in codimension one of the simplex rotation quotient is torsion-free. -/
theorem rotationQuotientCodimensionOne_nsmul_injective (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : m ≠ 0) : Function.Injective fun z :
    ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1) => m • z := by
  let M := SimplexRotationQuotient n
  let : T2Space M := (simplexModuliHomeomorph n).symm.t2Space
  let : CompactSpace M := by
    let := compactSpace_rotation n
    exact inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  let : PathConnectedSpace M :=
    inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  let x : M := QuotientGroup.mk (1 : Rotation n)
  let d := (n + 1).choose 2 - 1
  have hdim : (n + 1).choose 2 = d + 1 := by
    have h : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
    dsimp [d]
    omega
  let : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M :=
    hdim ▸ rotationQuotientChartedSpace n
  have e := rotationQuotientTopHomologyLinearEquiv n
  rw [hdim] at e
  change Function.Injective fun z : ((singularChains ℤ).obj (TopCat.of M)).homology d => m • z
  induction m using Nat.recOnMul with
  | zero => exact (hm rfl).elim
  | one =>
    intro a b h
    simpa only [one_nsmul] using h
  | prime p hp =>
    let : Fact p.Prime := ⟨hp⟩
    exact codimensionOne_mul_prime_injective x e p
  | mul a b ha hb =>
    have ha' : a ≠ 0 := fun h => hm (h ▸ zero_mul b)
    have hb' : b ≠ 0 := fun h => hm (h ▸ mul_zero a)
    intro u v h
    exact ha ha' (hb hb' (by simpa only [mul_nsmul] using h))

private abbrev R := ModuleCat.of ℚ ℚ

private def singularHomologyRatIso (X : TopCat.{0}) (j : ℕ) :
    (ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (((singularChains ℤ).obj X).homology j) ≅
      ((singularChains ℚ).obj X).homology j := by
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X)
  let scalars := ModuleCat.extendScalars (Int.castRingHom ℚ)
  exact scalars.mapIso e.symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (Int.castRingHom ℚ) j

private theorem isZero_rotationRationalHomology_of_dim_lt (n j : ℕ)
    (hj : (n + 1).choose 2 < j) :
    IsZero (((singularChains ℚ).obj (TopCat.of (Rotation n))).homology j) :=
  let X := TopCat.of (SimplexRotationQuotient n)
  let f := ModuleCat.extendScalars (Int.castRingHom ℚ)
  (Functor.map_isZero f (isZero_rotationQuotientHomology_of_dim_lt n j hj)).of_iso
    (rotationQuotientRationalHomologyIso n j ≪≫ (singularHomologyRatIso X j).symm)

private theorem isZero_singularHomologyRat_prod {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (j : ℕ)
    (hz : ∀ p q, p + q = j → IsZero (((singularChains ℚ).obj (TopCat.of X)).homology p) ∨
      IsZero (((singularChains ℚ).obj (TopCat.of Y)).homology q)) :
    IsZero (((singularChains ℚ).obj (TopCat.of (X × Y))).homology j) := by
  refine IsZero.of_iso ?_ (TopCat.singularHomologyKunnethUnitIso (k := ℚ)
    (TopCat.of X) (TopCat.of Y) j).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq => IsZero.eq_of_src ?_ _ _
  rcases hz p q hpq with h | h
  · change IsZero (((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (TopCat.of X)) at h
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight,
      h.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
  · change IsZero (((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (TopCat.of Y)) at h
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id,
      h.eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]

private theorem isZero_rotationRationalHomology_codimensionOne_step (n : ℕ) (hn : 2 ≤ n)
    (ih : IsZero (((singularChains ℚ).obj (TopCat.of (Rotation n))).homology
      ((n + 1).choose 2 - 1))) :
    IsZero (((singularChains ℚ).obj (TopCat.of
      (specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ))).homology (((n + 1 + 1).choose 2) - 1)) := by
  let E := EuclideanSpace ℝ (Fin (1 + (n + 1)))
  let F := Rotation n
  let B := sphere (0 : E) 1
  let K := specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let p : K → B := specialOrthogonalSphereMap (n + 1)
  let v : B := p 1
  let A : Set B := {-v}ᶜ
  let C : Set B := {v}ᶜ
  let U : Set K := p ⁻¹' A
  let V : Set K := p ⁻¹' C
  let d := (n + 1).choose 2
  let j := (n + 1 + 1).choose 2 - 1
  have hd : (n + 1 + 1).choose 2 = d + (n + 1) := by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, Nat.add_comm]
  have hj : j = d + n := by dsimp [j]; omega
  have hj' : j - 1 + 1 = j := by omega
  have hp : Continuous p := continuous_specialOrthogonalSphereMap _
  have hU : IsOpen U := isOpen_compl_singleton.preimage hp
  have hV : IsOpen V := isOpen_compl_singleton.preimage hp
  have hUV : U ∪ V = univ := by
    have : HasUniqueDiv E := .of_isTorsionFree ℝ E
    rw [show U ∪ V = p ⁻¹' ({v}ᶜ ∪ {-v}ᶜ) by rw [preimage_union, union_comm],
      compl_singleton_union_compl_singleton_neg one_ne_zero v, preimage_univ]
  obtain ⟨e, he⟩ := exists_trivialization_specialOrthogonalSphereMap v
  obtain ⟨e', he'⟩ := exists_trivialization_specialOrthogonalSphereMap (-v)
  have hA : A ⊆ e.baseSet := by rw [he]
  have hC : C ⊆ e'.baseSet := by rw [he', neg_neg]
  let eu : U ≃ₕ F := (e.preimageHomeomorph hA).toHomotopyEquiv.trans
    ((Homeomorph.prodComm A F).toHomotopyEquiv.trans (by
      let : ContractibleSpace A := contractibleSpace_sphere_compl_singleton (-v)
      exact ContinuousMap.HomotopyEquiv.prodContractible F A))
  let ev : V ≃ₕ F := (e'.preimageHomeomorph hC).toHomotopyEquiv.trans
    ((Homeomorph.prodComm C F).toHomotopyEquiv.trans (by
      let : ContractibleSpace C := contractibleSpace_sphere_compl_singleton v
      exact ContinuousMap.HomotopyEquiv.prodContractible F C))
  have hzF : IsZero (((singularChains ℚ).obj (TopCat.of F)).homology j) :=
    isZero_rotationRationalHomology_of_dim_lt n j (by omega)
  have hzu := hzF.of_iso (eu.singularHomologyIso R j)
  have hzv := hzF.of_iso (ev.singularHomologyIso R j)
  let Eq := (ℝ ∙ (v : E))ᗮ
  let EqSphere := sphere (0 : Eq) 1
  let eqe : (U ∩ V : Set K) ≃ₕ EqSphere × F :=
    (e.preimageHomeomorph (inter_subset_left.trans hA)).toHomotopyEquiv.trans
      (((Homeomorph.setCongr (inter_comm A C)).toHomotopyEquiv.trans
        (equatorHomotopyEquiv v)).prodCongr (ContinuousMap.HomotopyEquiv.refl F))
  have hEq : finrank ℝ Eq = n + 1 := by
    let : Fact (finrank ℝ E = (n + 1) + 1) := ⟨by simp [E, Nat.add_comm]⟩
    -- The equator of `S^(n+1)` has ambient dimension `n+1`.
    exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)
  have hprod : IsZero (((singularChains ℚ).obj (TopCat.of (EqSphere × F))).homology (j - 1)) := by
    apply isZero_singularHomologyRat_prod
    intro a b hab
    by_cases ha : a = 0
    · right
      exact isZero_rotationRationalHomology_of_dim_lt n b (by omega)
    by_cases ha' : a = n
    · right
      obtain rfl : b = d - 1 := by omega
      exact ih
    left
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne R hEq ha').of_iso
      ((reducedSingularHomologySuccIso R a).app _).symm
  have hze := hprod.of_iso (eqe.singularHomologyIso R (j - 1))
  exact (TopCat.mayerVietoris_exact₃ (X := TopCat.of K) R hU hV hUV j (j - 1) hj').isZero_of_both_isZero
    ((biprod_isZero_iff _ _).mpr ⟨hzu, hzv⟩) hze

private theorem isZero_rotationRationalHomology_codimensionOne (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (Rotation n))).homology ((n + 1).choose 2 - 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 1
    · subst n
      exact (isZero_rotationQuotientSecondRationalHomology 2 (by decide)).of_iso
        (rotationQuotientRationalHomologyIso 2 2)
    have hn' : 2 ≤ n := by omega
    have hs := isZero_rotationRationalHomology_codimensionOne_step n hn' (ih hn')
    rw [Nat.add_comm 1 (n + 1)] at hs
    exact hs

/-- Rational homology in codimension one vanishes for the simplex rotation quotient when `n ≥ 2`. -/
theorem isZero_rotationQuotientCodimensionOneRationalHomology (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1)) :=
  (isZero_rotationRationalHomology_codimensionOne n hn).of_iso
    (rotationQuotientRationalHomologyIso n ((n + 1).choose 2 - 1)).symm

/-- Integral homology in codimension one vanishes for the simplex rotation quotient when `n ≥ 2`. -/
theorem isZero_rotationQuotientCodimensionOneHomology (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 1)) := by
  let X := TopCat.of (SimplexRotationQuotient n)
  let j := (n + 1).choose 2 - 1
  let H := ((singularChains ℤ).obj X).homology j
  have h := (isZero_rotationQuotientCodimensionOneRationalHomology n hn).of_iso
    (singularHomologyRatIso X j)
  have hz := ModuleCat.isZero_iff_subsingleton.mp h
  have hQ : Subsingleton (TensorProduct ℤ ℚ H) := hz
  have ht : IsAddTorsion H := isAddTorsion_iff_isTorsion_int.mpr <| by
    intro x
    obtain ⟨m, hm, hmx⟩ := (IsLocalizedModule.subsingleton_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ H 1)).mp hQ x
    refine ⟨⟨m, hm⟩, ?_⟩
    change (m : ℤ) • x = 0
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ H) m x).symm.trans hmx
  apply ModuleCat.isZero_iff_subsingleton.mpr
  suffices ∀ x : H, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨m, hm, hx⟩ := (ht x).exists_nsmul_eq_zero
  exact rotationQuotientCodimensionOne_nsmul_injective n (by omega) m hm.ne'
    (hx.trans (nsmul_zero m).symm)

private theorem codimensionOne_degree_eq (n : ℕ) (hn : 2 ≤ n) :
    (n + 1).choose 2 - 1 = ((n + 1).choose 2 - 2) + 1 := by
  have h : 3 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 3 ≤ n + 1)
  omega

/-- The integral codimension-one homology of the critical geodesic thickening vanishes. -/
theorem isZero_criticalGeodesicSphereCodimensionOneHomology (n : ℕ) (hn : 1 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n)) := by
  by_cases he : n = 1
  · subst n
    exact (isZero_criticalGeodesicSphereReducedHomology 1 2 (by decide)).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app _).symm
  have hn' : 2 ≤ n := by omega
  let k := (n + 1).choose 2 - 2
  have hd : (n + 1).choose 2 - 1 = k + 1 := codimensionOne_degree_eq n hn'
  have hj : (n + 1).choose 2 + n = k + (n + 1) + 1 := by omega
  rw [hj]
  have hz := isZero_rotationQuotientCodimensionOneHomology n hn'
  rw [hd] at hz
  exact hz.of_iso (criticalGeodesicSphereHomologySuccIso n k)

/-- The integral codimension-one homology of the critical chordal thickening vanishes. -/
theorem isZero_criticalChordalSphereCodimensionOneHomology (n : ℕ) (hn : 1 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n)) := by
  by_cases he : n = 1
  · subst n
    exact (isZero_criticalChordalSphereReducedHomology 1 2 (by decide)).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app _).symm
  have hn' : 2 ≤ n := by omega
  let k := (n + 1).choose 2 - 2
  have hd : (n + 1).choose 2 - 1 = k + 1 := codimensionOne_degree_eq n hn'
  have hj : (n + 1).choose 2 + n = k + (n + 1) + 1 := by omega
  rw [hj]
  have hz := isZero_rotationQuotientCodimensionOneHomology n hn'
  rw [hd] at hz
  exact hz.of_iso (criticalChordalSphereHomologySuccIso n k)

end TopComb.CriticalSphere
