module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
public import TopComb.Index.BoundaryDegree

/-!
# Integral orientations and degrees of products

A global integral fundamental class specifies a homological orientation. Apply this
construction to the cross product with coefficients identified by multiplication.
Naturality gives the product rule of Kushkuley–Balanov, Lemma 1.13, with the exact sign.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct Module TauCeti

namespace TopComb.EquivHopf

abbrev intCoeff : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

abbrev intHomology (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj intCoeff

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The local generators of a fundamental class are invariant under transport. -/
def orientationOfFundamentalClass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} {u : (intHomology n).obj (TopCat.of M)}
    (hu : IsFundamentalClass u) : HomologicalOrientation M E n :=
  (BoundaryDegree.exists_orientation_of_isFundamentalClass (G := E) hu).choose

/-- Multiplication on the two copies of the integer coefficients. -/
def tensorInt : (intCoeff ⊗ intCoeff : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
  (TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans (TensorProduct.lid ℤ ℤ)

def crossChange (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (tensorInt.trans ULift.moduleEquiv.symm).toModuleIso

/-- The integer cross product, with coefficients in the same module as TauCeti's degrees. -/
def intCross {X Y : TopCat.{0}} {n p : ℕ}
    (a : (intHomology n).obj X) (b : (intHomology p).obj Y) : (intHomology (n + p)).obj (X ⊗ Y) :=
  ((crossChange (n + p)).hom.app (X ⊗ Y)).hom
    ((TopCat.singularHomologyCross X Y intCoeff intCoeff n p (n + p) rfl).hom (a ⊗ₜ[ℤ] b))

theorem intCross_smul {X Y : TopCat.{0}} {n p : ℕ} (c d : ℤ)
    (a : (intHomology n).obj X) (b : (intHomology p).obj Y) :
    intCross (c • a) (d • b) = (c * d) • intCross a b := by
  unfold intCross
  have h₁ : ((c • a) ⊗ₜ[ℤ] (d • b)) = c • (a ⊗ₜ[ℤ] (d • b)) :=
    map_zsmul (show (intHomology n).obj X →+ _ from
      ⟨⟨fun t => t ⊗ₜ[ℤ] (d • b), zero_tmul _ _⟩, fun _ _ => add_tmul _ _ _⟩) c a
  have h₂ : a ⊗ₜ[ℤ] (d • b) = d • (a ⊗ₜ[ℤ] b) :=
    map_zsmul (show (intHomology p).obj Y →+ _ from
      ⟨⟨fun t => a ⊗ₜ[ℤ] t, tmul_zero _ _⟩, fun _ _ => tmul_add _ _ _⟩) d b
  rw [h₁, h₂, ← mul_zsmul, map_zsmul, map_zsmul]

theorem intCross_natural {X Y Z W : TopCat.{0}} (f : X ⟶ Y) (g : Z ⟶ W) {n p : ℕ}
    (a : (intHomology n).obj X) (b : (intHomology p).obj Z) :
    ((intHomology (n + p)).map (f ⊗ₘ g)).hom (intCross a b) =
      intCross (((intHomology n).map f).hom a) (((intHomology p).map g).hom b) := by
  unfold intCross
  rw [← NatTrans.naturality_apply (crossChange (n + p)).hom]
  have he := congrArg (fun t => ModuleCat.Hom.hom t (a ⊗ₜ[ℤ] b))
    (TopCat.singularHomologyCross_naturality f g intCoeff intCoeff n p (n + p) rfl)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at he
  rw [← he]

variable {E Z G : Type} [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Z]
  {n p : ℕ} (hE : finrank ℝ E = n) (hG : finrank ℝ G = p)
  (oM : HomologicalOrientation M E n) (oZ : HomologicalOrientation Z G p)

local instance prodModel : ChartedSpace (E × G) (M × Z) := prodChartedSpace E M G Z

/-- The cross product of two fundamental classes, with integer coefficients. -/
theorem isFundamentalClass_intCross :
    IsFundamentalClass (intCross (oM.fundamentalClass hE) (oZ.fundamentalClass hG)) := by
  let h : finrank ℝ (E × G) = n + p := by rw [Module.finrank_prod, hE, hG]
  have hc := (oM.isFundamentalClass_fundamentalClass hE).singularHomologyCross
    ULift.moduleEquiv ULift.moduleEquiv hE hG (oZ.isFundamentalClass_fundamentalClass hG)
  obtain ⟨e, he⟩ := hc.exists_linearEquiv_isUnit h tensorInt
  let t := ((crossChange (n + p)).app (TopCat.of M ⊗ TopCat.of Z)).toLinearEquiv
  let a := intCross (oM.fundamentalClass hE) (oZ.fundamentalClass hG)
  have hu : IsUnit (t.symm.trans e a) := by
    change IsUnit (e (t.symm (t _)))
    rwa [LinearEquiv.symm_apply_apply]
  have ha : a ≠ 0 := fun ha => hu.ne_zero (by rw [ha, map_zero])
  refine (isFundamentalClass_iff _).mpr fun x => ?_
  let j := LinearEquiv.ofBijective _ (singularHomologyToLocalHomology_bijective_of_ne_zero
    intCoeff ULift.moduleEquiv h x ha)
  apply (j.symm.trans (t.symm.trans e)).span_singleton_eq_top_iff_isUnit.mpr
  change IsUnit ((t.symm.trans e) (j.symm (j a)))
  erw [j.symm_apply_apply a]
  exact hu

/-- The product orientation defined by the ordered cross product, in factor order. -/
def prodOrientation : HomologicalOrientation (M × Z) (E × G) (n + p) :=
  orientationOfFundamentalClass (E × G) (isFundamentalClass_intCross hE hG oM oZ)

theorem fundamentalClass_prodOrientation (h : finrank ℝ (E × G) = n + p) :
    (prodOrientation hE hG oM oZ).fundamentalClass h =
      intCross (oM.fundamentalClass hE) (oZ.fundamentalClass hG) :=
  ((prodOrientation hE hG oM oZ).eq_fundamentalClass h (fun x =>
    ((BoundaryDegree.exists_orientation_of_isFundamentalClass (G := E × G)
      (isFundamentalClass_intCross hE hG oM oZ)).choose_spec x).symm)).symm

variable {N W F H : Type}
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H W]

/-- Degree of a product map between closed connected oriented manifolds. -/
theorem degree_prodMap (hF : finrank ℝ F = n) (hH : finrank ℝ H = p)
    (oN : HomologicalOrientation N F n) (oW : HomologicalOrientation W H p)
    (f : C(M, N)) (g : C(Z, W)) :
    (prodOrientation hE hG oM oZ).degree (prodOrientation hF hH oN oW)
      (by rw [Module.finrank_prod, hE, hG]) (f.prodMap g) =
        oM.degree oN hE f * oZ.degree oW hG g := by
  have hP : finrank ℝ (E × G) = n + p := by rw [Module.finrank_prod, hE, hG]
  have hQ : finrank ℝ (F × H) = n + p := by rw [Module.finrank_prod, hF, hH]
  let oP := prodOrientation hE hG oM oZ
  let oQ := prodOrientation hF hH oN oW
  have he := intCross_natural (TopCat.ofHom f) (TopCat.ofHom g)
    (oM.fundamentalClass hE) (oZ.fundamentalClass hG)
  rw [← fundamentalClass_prodOrientation hE hG oM oZ hP] at he
  have hprod : TopCat.ofHom f ⊗ₘ TopCat.ofHom g = TopCat.ofHom (f.prodMap g) := by
    apply TopCat.ext
    intro x
    simp only [TopCat.tensor_apply]
    rfl
  erw [hprod, ← oP.mapFundamentalClass_def hP (f.prodMap g), ← oM.mapFundamentalClass_def hE,
    ← oZ.mapFundamentalClass_def hG] at he
  erw [oP.mapFundamentalClass_eq_degree_smul oQ hP hQ,
    oM.mapFundamentalClass_eq_degree_smul oN hE hF,
    oZ.mapFundamentalClass_eq_degree_smul oW hG hH, intCross_smul,
    ← fundamentalClass_prodOrientation hF hH oN oW hQ] at he
  apply (oQ.fundamentalClassEquiv hQ).injective
  rw [oQ.fundamentalClassEquiv_apply hQ, oQ.fundamentalClassEquiv_apply hQ]
  exact he

end TopComb.EquivHopf
