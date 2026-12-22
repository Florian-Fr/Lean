module

public import TopComb.Cohomology.BorelSpecializationBaseChange

/-!
# Recovery of the cohomology of the fixed points by specialization

For a trivial action the Künneth map identifies classes on the Borel construction with sums of
products of classes on the base and on the fiber. Evaluating the first factor at `η` is inverse
after specialization to pulling back from the fiber. Combined with fixed point localization this
gives the absolute cyclic group case of tom Dieck, *Transformation Groups*, III.(4.15).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

section Trivial

variable {F : Type} [TopologicalSpace F] [MulAction (Cg p) F]
  (hF : ∀ (g : Cg p) (x : F), g • x = x)

/-- Total ordinary cohomology. -/
abbrev TotalOrdinary (F : Type) [TopologicalSpace F] := ⨁ i, H p (TopCat.of F) i

/-- Inclusion of the degree-`i` summand in ordinary cohomology. -/
abbrev inclOrdinary (F : Type) [TopologicalSpace F] (i : ℕ) :=
  DirectSum.lof (ZMod p) ℕ (H p (TopCat.of F)) i

/-- For a trivial action pull back a class of the fiber along `F_G ≅ BG × F → F`. -/
def fromFiber (i : ℕ) : H p (TopCat.of F) i →ₗ[ZMod p] H p (Base p F) i :=
  (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p)
    ((borelTrivialIso hF).hom ≫ snd (BG p) (TopCat.of F)) i).hom

/-- Pure tensors in a homogeneous piece of the Künneth decomposition. -/
abbrev pureSummand {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of F) b) :
    Volovikov.KSource (ZMod p) (BG p) (TopCat.of F) c :=
  DirectSum.lof (ZMod p) _
    (fun uv : {uv : ℕ × ℕ // uv.1 + uv.2 = c} =>
      Coh p uv.1.1 ⊗[ZMod p] H p (TopCat.of F) uv.1.2) ⟨(a, b), h⟩ (x ⊗ₜ y)

lemma kunneth_pureSummand {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of F) b) :
    borelTrivialKunneth (ZMod p) hF c (pureSummand p h x y) =
      action p F x b c h (fromFiber p hF b y) := by
  have hp : (borelTrivialIso hF).hom ≫ fst (BG p) (TopCat.of F) = projB p F := by
    refine TopCat.ext fun z => ?_
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
    exact (borelBaseProj_mk e w).symm
  rw [borelTrivialKunneth, LinearMap.comp_apply, pureSummand, Volovikov.kunnethCup_lof]
  unfold action fromFiber
  rw [← hp, TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
  exact (TopCat.singularCup_naturality (borelTrivialIso hF).hom (ZMod p) (λ_ (Fp p)).inv
    (λ_ (Fp p)).hom a b c h (TopCat.singularCohomologyMap (fst (BG p) (TopCat.of F)) a x)
    (TopCat.singularCohomologyMap (snd (BG p) (TopCat.of F)) b y)).symm

/-- It suffices to compare linear maps on products of homogeneous classes from the two factors. -/
theorem trivial_ext {N : Type} [AddCommGroup N] [Module (ZMod p) N] {c : ℕ}
    {f g : H p (Base p F) c →ₗ[ZMod p] N}
    (he : ∀ (a b : ℕ) (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of F) b),
      f (action p F x b c h (fromFiber p hF b y)) =
        g (action p F x b c h (fromFiber p hF b y))) : f = g := by
  have h : f.comp (borelTrivialKunneth (ZMod p) hF c) =
      g.comp (borelTrivialKunneth (ZMod p) hF c) := by
    refine DirectSum.linearMap_ext _ fun ⟨⟨a, b⟩, h⟩ => TensorProduct.ext' fun x y => ?_
    change f (borelTrivialKunneth (ZMod p) hF c (pureSummand p h x y)) =
      g (borelTrivialKunneth (ZMod p) hF c (pureSummand p h x y))
    rw [kunneth_pureSummand, he]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (bijective_borelTrivialKunneth (ZMod p) hF c).2 z
  exact LinearMap.congr_fun h w

variable (χ : ∀ a, Coh p a →ₗ[ZMod p] ZMod p)

/-- Apply a family of linear functionals to the first Künneth factor. -/
def contract (c : ℕ) : H p (Base p F) c →ₗ[ZMod p] TotalOrdinary p F :=
  (DirectSum.toModule (ZMod p) _ _ fun uv : {uv : ℕ × ℕ // uv.1 + uv.2 = c} =>
    TensorProduct.lift ((LinearMap.lsmul (ZMod p) (TotalOrdinary p F)).compl₁₂
      (χ uv.1.1) (inclOrdinary p F uv.1.2))).comp
        (LinearEquiv.ofBijective _ (bijective_borelTrivialKunneth (ZMod p) hF c)).symm.toLinearMap

theorem contract_action {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of F) b) :
    contract p hF χ c (action p F x b c h (fromFiber p hF b y)) =
      χ a x • inclOrdinary p F b y := by
  rw [← kunneth_pureSummand, contract, LinearMap.comp_apply]
  have h₁ := (LinearEquiv.ofBijective _ (bijective_borelTrivialKunneth (ZMod p) hF c)).symm_apply_apply
    (pureSummand p h x y)
  rw [show (LinearEquiv.ofBijective _ (bijective_borelTrivialKunneth (ZMod p) hF c)).symm.toLinearMap
    (borelTrivialKunneth (ZMod p) hF c (pureSummand p h x y)) = _ from h₁, pureSummand,
    DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

lemma contract_eta_action (a b c : ℕ) (h : a + b = c) (u : Coh p a) (z : H p (Base p F) b) :
    contract p hF (eta p ht hs) c (action p F u b c h z) =
      eta p ht hs a u • contract p hF (eta p ht hs) b z := by
  have h₁ : (contract p hF (eta p ht hs) c).comp (action p F u b c h) =
      eta p ht hs a u • contract p hF (eta p ht hs) b := by
    refine trivial_ext p hF fun i j hij x y => ?_
    subst b
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (action p F u _ _ h),
      ← action_mul p F rfl (by omega), contract_action, eta_cup, LinearMap.smul_apply,
      contract_action, mul_smul]
  exact LinearMap.congr_fun h₁ z

/-- Evaluation on the first factor of the Künneth decomposition, after specialization. -/
def evalTrivial : Specialized p ht hs F →ₗ[ZMod p] TotalOrdinary p F :=
  liftSpecialized p ht hs F (contract p hF (eta p ht hs)) (contract_eta_action p ht hs hF)

/-- The inverse on ordinary cohomology, induced by pullback from the second factor. -/
def fiberToSpecialized : TotalOrdinary p F →ₗ[ZMod p] Specialized p ht hs F :=
  DirectSum.toModule _ _ _ fun i => (specialize p ht hs F i).comp (fromFiber p hF i)

lemma evalTrivial_apply {a b c : ℕ} (h : a + b = c) (x : Coh p a) (y : H p (TopCat.of F) b) :
    evalTrivial p ht hs hF (specialize p ht hs F c (action p F x b c h (fromFiber p hF b y))) =
      eta p ht hs a x • inclOrdinary p F b y := by
  rw [evalTrivial, liftSpecialized_apply, contract_action]

lemma fiberToSpecialized_apply (i : ℕ) (x : H p (TopCat.of F) i) :
    fiberToSpecialized p ht hs hF (inclOrdinary p F i x) =
      specialize p ht hs F i (fromFiber p hF i x) := by
  rw [fiberToSpecialized, inclOrdinary, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- On a trivial action evaluation and pullback from the fiber are mutually inverse. -/
theorem bijective_evalTrivial : Function.Bijective (evalTrivial p ht hs hF) := by
  have h₁ : (fiberToSpecialized p ht hs hF).comp (evalTrivial p ht hs hF) = LinearMap.id := by
    refine specialized_ext p ht hs F fun i z => ?_
    have e : ((fiberToSpecialized p ht hs hF).comp (evalTrivial p ht hs hF)).comp
        (specialize p ht hs F i) = specialize p ht hs F i := by
      refine trivial_ext p hF fun a b h x y => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, evalTrivial_apply, map_smul,
        fiberToSpecialized_apply, specialize_action]
    exact LinearMap.congr_fun e z
  have h₂ : (evalTrivial p ht hs hF).comp (fiberToSpecialized p ht hs hF) = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    change evalTrivial p ht hs hF (fiberToSpecialized p ht hs hF (inclOrdinary p F i x)) =
      inclOrdinary p F i x
    have h₀ : action p F (one p) i i (zero_add i) = LinearMap.id := by
      rw [← zeroOne_eq_one]
      exact action_one p F i
    have e := evalTrivial_apply p ht hs hF (zero_add i) (one p) x
    rw [h₀, LinearMap.id_apply, eta_one, one_smul] at e
    rwa [fiberToSpecialized_apply]
  exact ⟨Function.LeftInverse.injective (g := fiberToSpecialized p ht hs hF)
      fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := fiberToSpecialized p ht hs hF)
      fun y => LinearMap.congr_fun h₂ y⟩

end Trivial

section Fixed

variable (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

local notation "F" => (fixedSetSubMulAction (Cg p) X)

/-- Restrict to fixed points and evaluate on the `BG` factor. -/
def toFixed : Specialized p ht hs X →ₗ[ZMod p] TotalOrdinary p F :=
  (evalTrivial p ht hs («F» := F)
    (fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g))).comp
      (restrictSpecialized p ht hs X)

/-- **tom Dieck III.(4.15)**, cyclic prime order case. The cohomology of the fixed space
is recovered from the total Borel cohomology by scalar extension along `η`. -/
def fixedEquiv [ContinuousConstSMul (Cg p) X] [T2Space X]
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    Specialized p ht hs X ≃ₗ[ZMod p] TotalOrdinary p F :=
  LinearEquiv.ofBijective (toFixed p ht hs X)
    ((bijective_evalTrivial p ht hs («F» := F)
      (fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g))).comp
        (bijective_restrictSpecialized p ht hs X
          (borelLocalization_fixedPoints_zmod p (Fp p) htaut hfin)))

/-- **tom Dieck III.(4.10)**. The singular cohomological bound passes to the fixed space.
In degree `i + 2`, multiplication by `t` is onto, but cannot hit any nonzero class of
bidegree `(1, i + 1)` in the Künneth decomposition. -/
theorem vanishing_fixed [ContinuousConstSMul (Cg p) X] [T2Space X]
    {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i)) {t : Coh p 2} (ht : t ≠ 0)
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    ∀ j, n < j → Subsingleton (H p (TopCat.of F) j) := by
  rintro (_ | i) hi
  · omega
  have hF : ∀ (g : Cg p) (x : F), g • x = x :=
    fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)
  have hr : Function.Surjective (resF p X (i + 2)) :=
    (high_degree_fixed p X hX ht htaut hfin (i + 2)).2 (by omega)
  have ht' : Function.Surjective (action p X t i (i + 2) (add_comm 2 i)) :=
    (high_degree p X hX ht i).2 (by omega)
  have hsur : Function.Surjective (action p F t i (i + 2) (add_comm 2 i)) := by
    intro z
    obtain ⟨w, rfl⟩ := hr z
    obtain ⟨x, rfl⟩ := ht' w
    exact ⟨resF p X i x, (fixedRestriction_action p X _ t x).symm⟩
  have : Nontrivial (Coh p 1) := (Module.finrank_pos_iff (R := ZMod p)).mp
    (by rw [finrank_coh]; exact one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : Coh p 1)
  let χ : ∀ a, Coh p a →ₗ[ZMod p] ZMod p
    | 0 => 0
    | 1 => (coordinate p hv).symm.toLinearMap
    | _ + 2 => 0
  have hc : (contract p hF χ (i + 2)).comp (action p F t i (i + 2) (add_comm 2 i)) = 0 := by
    refine trivial_ext p hF fun a b h x y => ?_
    subst i
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (action p F t _ _ _),
      ← action_mul p F (add_comm 2 a) (by omega), contract_action, LinearMap.zero_apply]
    exact zero_smul _ _
  have hy : ∀ y : H p (TopCat.of F) (i + 1), y = 0 := by
    intro y
    obtain ⟨z, hz⟩ := hsur (action p F v (i + 1) (i + 2) (by omega) (fromFiber p hF _ y))
    have e := LinearMap.congr_fun hc z
    rw [LinearMap.comp_apply, hz, contract_action, LinearMap.zero_apply,
      show χ 1 v = 1 from coordinate_self p hv, one_smul] at e
    exact DirectSum.of_injective (β := H p (TopCat.of F)) (i + 1) (e.trans (map_zero _).symm)
  exact ⟨fun x y => (hy x).trans (hy y).symm⟩

end Fixed

end TopComb.BorelCyclicDegrees
