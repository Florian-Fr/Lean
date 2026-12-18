module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

@[expose] public section

/-!
# Degree under product with the identity

The cross product of fundamental classes generates the top homology of a product manifold.
Naturality of the cross product then gives `degree_prodMap_id`. The statement allows arbitrary
orientations and chart models on the product manifolds.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct Module TauCeti

namespace TopComb.SphereDegree

private abbrev coeff : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

private abbrev integralHomology (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj coeff

private def coeffTensorEquiv : (coeff ⊗ coeff : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
  (TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans (TensorProduct.lid ℤ ℤ)

private def coeffTensorIso : coeff ⊗ coeff ≅ coeff :=
  (coeffTensorEquiv.trans ULift.moduleEquiv.symm).toModuleIso

private def crossCoeffIso (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso coeffTensorIso

private def cross (X Y : TopCat.{0}) (n p : ℕ)
    (a : (integralHomology n).obj X) (b : (integralHomology p).obj Y) :
    (integralHomology (n + p)).obj (X ⊗ Y) :=
  ((crossCoeffIso (n + p)).hom.app (X ⊗ Y)).hom
    ((TopCat.singularHomologyCross X Y coeff coeff n p (n + p) rfl).hom (a ⊗ₜ[ℤ] b))

private theorem cross_zsmul_left (X Y : TopCat.{0}) (n p : ℕ) (c : ℤ)
    (a : (integralHomology n).obj X) (b : (integralHomology p).obj Y) :
    cross X Y n p (c • a) b = c • cross X Y n p a b := by
  have ht : ((c • a) ⊗ₜ[ℤ] b) = c • (a ⊗ₜ[ℤ] b) := by
    let T : (integralHomology n).obj X →+ _ := {
      toFun z := z ⊗ₜ[ℤ] b
      map_zero' := zero_tmul _ _
      map_add' z z' := add_tmul z z' b }
    exact map_zsmul T c a
  simp only [cross, ht, map_zsmul]

private theorem map_cross {X Y Z : TopCat.{0}} (f : X ⟶ Y) (n p : ℕ)
    (a : (integralHomology n).obj X) (b : (integralHomology p).obj Z) :
    ((integralHomology (n + p)).map (f ⊗ₘ 𝟙 Z)).hom (cross X Z n p a b) =
      cross Y Z n p (((integralHomology n).map f).hom a) b := by
  unfold cross
  rw [← NatTrans.naturality_apply (crossCoeffIso (n + p)).hom]
  have h := TopCat.singularHomologyCross_naturality f (𝟙 Z) coeff coeff n p (n + p) rfl
  have he := congrArg (fun t => ModuleCat.Hom.hom t (a ⊗ₜ[ℤ] b)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  have hid : (((integralHomology p).map (𝟙 Z)).hom) b = b := by
    rw [CategoryTheory.Functor.map_id (integralHomology p) Z]
    rfl
  rw [← he, hid]

section Manifolds

variable {M N Z E F G P Q : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ChartedSpace P (M × Z)]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [ChartedSpace Q (N × Z)]
  {n p : ℕ}

private theorem cross_fundamentalClass (hE : finrank ℝ E = n) (hG : finrank ℝ G = p)
    (hP : finrank ℝ P = n + p) (oM : HomologicalOrientation M E n)
    (oZ : HomologicalOrientation Z G p) (oP : HomologicalOrientation (M × Z) P (n + p)) :
    ∃ c : ℤ, IsUnit c ∧
      cross (TopCat.of M) (TopCat.of Z) n p (oM.fundamentalClass hE) (oZ.fundamentalClass hG) =
        c • oP.fundamentalClass hP := by
  let X := TopCat.of M
  let Y := TopCat.of Z
  let a := oM.fundamentalClass hE
  let b := oZ.fundamentalClass hG
  let w := (TopCat.singularHomologyCross X Y coeff coeff n p (n + p) rfl).hom (a ⊗ₜ[ℤ] b)
  have hw : IsFundamentalClass w := (oM.isFundamentalClass_fundamentalClass hE).singularHomologyCross
    ULift.moduleEquiv ULift.moduleEquiv hE hG (oZ.isFundamentalClass_fundamentalClass hG)
  obtain ⟨e, he⟩ := hw.exists_linearEquiv_isUnit hP coeffTensorEquiv
  let T := ((crossCoeffIso (n + p)).app (X ⊗ Y)).toLinearEquiv
  let φ := T.trans (oP.fundamentalClassEquiv hP).symm
  have hunit : IsUnit (φ w) := φ.span_singleton_eq_top_iff_isUnit.mp
    (e.span_singleton_eq_top_iff_isUnit.mpr he)
  refine ⟨φ w, hunit, ?_⟩
  rw [← oP.fundamentalClassEquiv_apply hP]
  exact ((oP.fundamentalClassEquiv hP).apply_symm_apply (T w)).symm

/-- Taking the product with an identity map preserves the degree up to the orientations. -/
theorem degree_prodMap_id (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (hG : finrank ℝ G = p) (hP : finrank ℝ P = n + p) (hQ : finrank ℝ Q = n + p)
    (oM : HomologicalOrientation M E n) (oN : HomologicalOrientation N F n)
    (oZ : HomologicalOrientation Z G p) (oP : HomologicalOrientation (M × Z) P (n + p))
    (oQ : HomologicalOrientation (N × Z) Q (n + p)) (f : C(M, N)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      oP.degree oQ hP (f.prodMap (ContinuousMap.id Z)) = ε * oM.degree oN hE f := by
  obtain ⟨c, hc, hcP⟩ := cross_fundamentalClass hE hG hP oM oZ oP
  obtain ⟨d, hd, hdQ⟩ := cross_fundamentalClass hF hG hQ oN oZ oQ
  have h := map_cross (TopCat.ofHom f) n p (oM.fundamentalClass hE) (oZ.fundamentalClass hG)
  have hfprod : TopCat.ofHom f ⊗ₘ 𝟙 (TopCat.of Z) =
      TopCat.ofHom (f.prodMap (ContinuousMap.id Z)) := by
    apply TopCat.ext
    intro x
    simp only [TopCat.tensor_apply, ConcreteCategory.id_apply]
    rfl
  rw [hcP, hfprod, ← oM.mapFundamentalClass_def hE f] at h
  let fH := ((integralHomology (n + p)).map (TopCat.ofHom (f.prodMap (ContinuousMap.id Z)))).hom
  have hmap : c • oP.mapFundamentalClass hP (f.prodMap (ContinuousMap.id Z)) =
      cross (TopCat.of N) (TopCat.of Z) n p
        (oM.mapFundamentalClass hE f) (oZ.fundamentalClass hG) := by
    rw [oP.mapFundamentalClass_def hP]
    exact (map_zsmul fH c (oP.fundamentalClass hP)).symm.trans h
  rw [oM.mapFundamentalClass_eq_degree_smul oN hE hF] at hmap
  have hs := hmap.trans (cross_zsmul_left (TopCat.of N) (TopCat.of Z) n p (oM.degree oN hE f)
    (oN.fundamentalClass hF) (oZ.fundamentalClass hG))
  rw [hdQ, oP.mapFundamentalClass_eq_degree_smul oQ hP hQ] at hs
  have ht : (c * oP.degree oQ hP (f.prodMap (ContinuousMap.id Z))) • oQ.fundamentalClass hQ =
      (oM.degree oN hE f * d) • oQ.fundamentalClass hQ :=
    (mul_zsmul _ _ _).trans (hs.trans (mul_zsmul _ _ _).symm)
  have hscalar := (oQ.fundamentalClassEquiv hQ).injective
    ((oQ.fundamentalClassEquiv_apply hQ _).trans (ht.trans
      (oQ.fundamentalClassEquiv_apply hQ _).symm))
  refine ⟨c * d, Int.isUnit_iff.mp (hc.mul hd), ?_⟩
  rcases Int.isUnit_iff.mp hc with rfl | rfl <;> simp_all <;> linarith

end Manifolds

end TopComb.SphereDegree
