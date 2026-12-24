module

public import Mathlib.Analysis.Matrix.Normed
public import TopComb.BurnsideRing.CartanContinuousComparison
public import TopComb.KTheory.Clutching.Riesz
public import TopComb.KTheory.EquivariantPairs.BundleMorphisms

/-!
# Idempotents near a given element

Let `t` be an element of a complex Banach algebra with `‖t² - t‖ < 1/6`. The Riesz projection of the
pencil `z + 1 - t` for the circle `|z| = 1/2` is an idempotent `TopComb.nearIdem t`. It depends
continuously on `t`, it is natural for continuous algebra homomorphisms, and `nearIdem t = t` if `t`
is an idempotent.

For equivariant bundles this gives the extension of a bundle from a closed subspace to a
neighbourhood: let `t` be an endomorphism of a product bundle on `X` and let `j : Y → X` be a
`G`-map into the open subset where `t² - t` is small. Then there is an idempotent on `Y` which
agrees with `t` at all points `y` for which `t` is an idempotent at `j(y)`
(`TopComb.BurnsideRing.exists_idempotent_of_near`). In the same way a morphism of bundles is an
isomorphism on the open subset on which it is an isomorphism of the fibres
(`TopComb.BurnsideRing.isIso_of_endDet_comp`).
-/

@[expose] public section

noncomputable section

open Complex Metric Set Topology
open scoped Real

namespace TopComb

open KTheory

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The Riesz projection of the pencil `z + 1 - t` for the circle `|z| = 1/2`. -/
def nearIdem (t : A) : A := rieszProj 1 (1 - t) (1 / 2)

theorem pencilUnitOn_near {t : A} (ht : ‖t * t - t‖ < 1 / 6) :
    PencilUnitOn 1 (1 - t) (1 / 3) (1 / 2) := by
  intro w h1 h2
  -- the product with `w + t` is `w(w + 1) - (t² - t)`
  have h3 : 1 / 6 ≤ ‖w * (w + 1)‖ := by
    rw [norm_mul]
    have h4 : 1 - ‖w‖ ≤ ‖w + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      rwa [norm_one, norm_neg, sub_neg_eq_add, add_comm (1 : ℂ)] at this
    nlinarith [norm_nonneg (w + 1), norm_nonneg w]
  have h0 : w * (w + 1) ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hu : IsUnit ((w * (w + 1)) • (1 : A) - (t * t - t)) := by
    have h5 : IsUnit (1 - (w * (w + 1))⁻¹ • (t * t - t)) := by
      refine isUnit_one_sub_of_norm_lt_one ?_
      rw [norm_smul, norm_inv, inv_mul_lt_one₀ (by linarith)]
      linarith
    have h6 : (w * (w + 1)) • (1 : A) - (t * t - t) =
        algebraMap ℂ A (w * (w + 1)) * (1 - (w * (w + 1))⁻¹ • (t * t - t)) := by
      rw [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [h6]
    exact ((isUnit_iff_ne_zero.2 h0).map _).mul h5
  have h7 : (w • (1 : A) + (1 - t)) * (w • 1 + t) = (w * (w + 1)) • (1 : A) - (t * t - t) := by
    simp only [mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_smul,
      add_smul, smul_add, smul_sub]
    abel
  have h8 : Commute (w • (1 : A) + (1 - t)) (w • 1 + t) := by
    refine Commute.add_left ?_ ?_
    · exact (Commute.one_left _).smul_left w
    · refine Commute.sub_left (Commute.one_left _) ?_
      exact ((Commute.one_right t).smul_right w).add_right (Commute.refl t)
  rw [← h7] at hu
  exact (h8.isUnit_mul_iff.1 hu).1

theorem nearIdem_mul_self {t : A} (ht : ‖t * t - t‖ < 1 / 6) :
    nearIdem t * nearIdem t = nearIdem t := by
  have h := pencilUnitOn_near ht
  have h1 : rieszProj 1 (1 - t) (1 / 3) = nearIdem t :=
    (rieszProj_eq_of_le h (by norm_num) le_rfl (by norm_num) le_rfl).symm
  have h2 := rieszProj_mul_rieszProj h (by norm_num) (by norm_num)
  rw [h1] at h2
  exact h2

theorem nearIdem_of_idem {t : A} (ht : t * t = t) : nearIdem t = t := by
  have h (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (1 / 2)) :
      pencilInv 1 (1 - t) z * 1 = (z - 0)⁻¹ • t + (z - (-1))⁻¹ • (1 - t) := by
    rw [mem_sphere_zero_iff_norm] at hz
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 : z + 1 ≠ 0 := by
      intro h
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hz
      norm_num at hz
    have hu : IsUnit (z • (1 : A) + (1 - t)) := pencilUnitOn_near (t := t) (by simp [ht]) z
      (by rw [hz]; norm_num) hz.le
    rw [mul_one, sub_zero, sub_neg_eq_add]
    refine hu.mul_left_cancel ?_
    rw [mul_pencilInv hu]
    have e1 : (z • (1 : A) + (1 - t)) * t = z • t := by
      rw [add_mul, sub_mul, ht, one_mul, sub_self, add_zero, smul_mul_assoc, one_mul]
    have e2 : (z • (1 : A) + (1 - t)) * (1 - t) = (z + 1) • (1 - t) := by
      have : (1 - t) * (1 - t) = 1 - t := by
        rw [mul_sub, mul_one, sub_mul, one_mul, ht, sub_self, sub_zero]
      rw [add_mul, this, smul_mul_assoc, one_mul, add_smul, one_smul]
    rw [mul_add, mul_smul_comm, mul_smul_comm, e1, e2, smul_smul, smul_smul, inv_mul_cancel₀ h0,
      inv_mul_cancel₀ h1, one_smul, one_smul, add_sub_cancel]
  have hc (c : ℂ) (hc : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z - c ≠ 0) (a : A) :
      CircleIntegrable (fun z ↦ (z - c)⁻¹ • a) 0 (1 / 2) :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hc).smul
      continuousOn_const).circleIntegrable (by norm_num)
  have h0 : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z - 0 ≠ 0 := fun z hz h ↦ by
    rw [sub_zero] at h
    subst h
    norm_num at hz
  have h1 : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z - (-1) ≠ 0 := fun z hz h ↦ by
    rw [sub_eq_zero] at h
    subst h
    norm_num at hz
  have i0 : (∮ z in C(0, 1 / 2), (z - 0)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_center_inv 0 (by norm_num)
  have i1 : (∮ z in C(0, 1 / 2), (z - (-1))⁻¹) = 0 := by
    have h := circleIntegral_sub_inv_swap_of_lt (μ := -1) (r := 1 / 2) (by norm_num) (by norm_num)
    have h' : (∮ z in C(0, 1 / 2), (z - (-1))⁻¹) = -∮ z in C(0, 1 / 2), (-1 - z)⁻¹ := by
      rw [← neg_one_smul ℂ (∮ z in C(0, 1 / 2), (-1 - z)⁻¹), ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr (by norm_num) fun z _ ↦ ?_
      change _ = (-1 : ℂ) • _
      rw [neg_one_smul, ← inv_neg, neg_sub]
    rw [h', h, neg_zero]
  rw [nearIdem, rieszProj, circleIntegral.integral_congr (by norm_num) h,
    circleIntegral.integral_add (hc 0 h0 _) (hc (-1) h1 _), circleIntegral.integral_smul_const,
    circleIntegral.integral_smul_const, i0, i1, zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ KTheory.two_pi_I_ne_zero, one_smul]

/-- The projection `nearIdem` is natural for continuous algebra homomorphisms. -/
theorem map_nearIdem {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (L : A →L[ℂ] B) (h1 : L 1 = 1) (hL : ∀ a b, L (a * b) = L a * L b) {t : A}
    (ht : ‖t * t - t‖ < 1 / 6) : L (nearIdem t) = nearIdem (L t) := by
  have h := pencilUnitOn_near ht
  rw [nearIdem, nearIdem, rieszProj, rieszProj, map_smul, ← circleIntegral_clm_comm L
    (circleIntegrable_pencilInv_mul h (by norm_num) (by norm_num) le_rfl 1)]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hz
  have hu := h z (by rw [hz]; norm_num) hz.le
  let L' : A →* B := ⟨⟨L, h1⟩, hL⟩
  have h2 : L (z • 1 + (1 - t)) = z • 1 + (1 - L t) := by
    rw [map_add, map_smul, map_sub, h1]
  have hu' : IsUnit (z • (1 : B) + (1 - L t)) := h2 ▸ hu.map L'
  change L (pencilInv 1 (1 - t) z * 1) = pencilInv 1 (1 - L t) z * 1
  rw [mul_one, mul_one]
  refine hu'.mul_left_cancel ?_
  rw [mul_pencilInv hu', ← h2, ← hL, mul_pencilInv hu, h1]

/-- The projection `nearIdem` is natural for conjugations. -/
theorem nearIdem_conj {a b t : A} (hab : a * b = 1) (hba : b * a = 1) (ht : ‖t * t - t‖ < 1 / 6) :
    nearIdem (a * (t * b)) = a * (nearIdem t * b) := by
  let L : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A a).comp ((ContinuousLinearMap.mul ℂ A).flip b)
  refine (map_nearIdem L ?_ (fun c d ↦ ?_) ht).symm
  · change a * (1 * b) = 1
    rw [one_mul, hab]
  · change a * (c * d * b) = a * (c * b) * (a * (d * b))
    calc a * (c * d * b) = a * (c * 1 * (d * b)) := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← hba]; simp only [mul_assoc]

/-- The projection `nearIdem` is continuous. -/
theorem continuousOn_nearIdem : ContinuousOn (nearIdem : A → A) {t | ‖t * t - t‖ < 1 / 6} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun q : {t : A | ‖t * t - t‖ < 1 / 6} × ℝ ↦
      deriv (circleMap 0 (1 / 2)) q.2 •
        (pencilInv 1 (1 - q.1.1) (circleMap 0 (1 / 2) q.2) * 1) := by
    simp only [mul_one]
    refine Continuous.smul ?_ (continuous_iff_continuousAt.2 fun q ↦ ?_)
    · simp only [deriv_circleMap]
      fun_prop
    · have hz : ‖circleMap 0 (1 / 2) q.2‖ = 1 / 2 := by
        rw [norm_circleMap_zero, abs_of_pos (by norm_num)]
      have hu := pencilUnitOn_near q.1.2 (circleMap 0 (1 / 2) q.2) (by rw [hz]; norm_num) hz.le
      exact ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt hu.unit)
        (by fun_prop : Continuous fun q : {t : A | ‖t * t - t‖ < 1 / 6} × ℝ ↦
          circleMap 0 (1 / 2) q.2 • (1 : A) + (1 - q.1.1)).continuousAt hu.unit_spec.symm
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0
    (2 * π)).const_smul (2 * π * I : ℂ)⁻¹

end Banach

namespace BurnsideRing

open CategoryTheory Limits TauCeti
open scoped Classical Matrix.Norms.Operator

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

/-! ### Idempotents of product bundles -/

section Endomorphisms

variable {U : FGModuleCat.{0} ℂ}

/-- The size of `t² - t` for an endomorphism `t` of a finite-dimensional vector space. -/
def defect (t : U ⟶ U) : ℝ :=
  ‖Regular.matrix U t * Regular.matrix U t - Regular.matrix U t‖

theorem defect_eq_zero_iff (t : U ⟶ U) : defect t = 0 ↔ t ≫ t = t := by
  rw [defect, norm_eq_zero, sub_eq_zero, ← Regular.matrix_comp,
    (Regular.matrix U).injective.eq_iff]

theorem continuous_defect {f : X → (U ⟶ U)} (hf : MatrixContinuous f) :
    Continuous fun x ↦ defect (f x) := by
  have h := (Regular.matrix_continuous_iff U f).1 hf
  exact ((h.mul h).sub h).norm

/-- The idempotent near an endomorphism with a small defect. -/
def nearIdemHom (t : U ⟶ U) : U ⟶ U := (Regular.matrix U).symm (nearIdem (Regular.matrix U t))

theorem matrix_nearIdemHom (t : U ⟶ U) :
    Regular.matrix U (nearIdemHom t) = nearIdem (Regular.matrix U t) :=
  LinearEquiv.apply_symm_apply _ _

theorem nearIdemHom_comp_self {t : U ⟶ U} (ht : defect t < 1 / 6) :
    nearIdemHom t ≫ nearIdemHom t = nearIdemHom t := by
  apply (Regular.matrix U).injective
  rw [Regular.matrix_comp, matrix_nearIdemHom]
  exact nearIdem_mul_self ht

theorem nearIdemHom_of_idem {t : U ⟶ U} (ht : t ≫ t = t) : nearIdemHom t = t := by
  apply (Regular.matrix U).injective
  rw [matrix_nearIdemHom]
  exact nearIdem_of_idem (by rw [← Regular.matrix_comp, ht])

/-- The idempotent near `t` is natural for the conjugation with an automorphism. -/
theorem nearIdemHom_conj {t : U ⟶ U} (ht : defect t < 1 / 6) (a : U ≅ U) :
    nearIdemHom (a.inv ≫ t ≫ a.hom) = a.inv ≫ nearIdemHom t ≫ a.hom := by
  let M := Regular.matrix U
  have h1 : M a.hom * M a.inv = 1 := by
    rw [← Regular.matrix_comp, a.inv_hom_id, Regular.matrix_id]
  have h2 : M a.inv * M a.hom = 1 := by
    rw [← Regular.matrix_comp, a.hom_inv_id, Regular.matrix_id]
  have key (b : U ⟶ U) : M (a.inv ≫ b ≫ a.hom) = M a.hom * (M b * M a.inv) := by
    rw [← Regular.matrix_comp, ← Regular.matrix_comp, Category.assoc]
  apply M.injective
  rw [key, matrix_nearIdemHom, matrix_nearIdemHom, key]
  exact nearIdem_conj h1 h2 ht

theorem matrixContinuous_nearIdemHom {f : X → (U ⟶ U)} (hf : MatrixContinuous f)
    (h : ∀ x, defect (f x) < 1 / 6) : MatrixContinuous fun x ↦ nearIdemHom (f x) := by
  rw [Regular.matrix_continuous_iff]
  simp only [matrix_nearIdemHom]
  exact continuousOn_nearIdem.comp_continuous ((Regular.matrix_continuous_iff U f).1 hf) h

end Endomorphisms

/-- The automorphism of a representation given by an element of the group. -/
def actionIso (V : FDRep ℂ G) (g : G) : V.V ≅ V.V where
  hom := actionHom V g
  inv := actionHom V g⁻¹
  hom_inv_id := actionHom_comp_inv V g
  inv_hom_id := actionHom_inv_comp V g

/-- **Idempotents near an endomorphism of a product bundle.** Let `t` be an equivariant family of
endomorphisms of a representation `V` on `X` and let `j : Y → X` be a `G`-map into the open subset
on which the defect of `t` is small. There is an idempotent `p` of the product bundle on `Y` with
`p(y) = t(j(y))` whenever `t(j(y))` is an idempotent. -/
theorem exists_idempotent_of_near {V : FDRep ℂ G}
    {t : (fromPointBundle ℂ G X).obj V ⟶ (fromPointBundle ℂ G X).obj V} (ht : Regular t)
    (j : Y →[G] X) (hj : Continuous j) (h : ∀ y, defect (fibreMap t (j y)) < 1 / 6) :
    ∃ p : (fromPointBundle ℂ G Y).obj V ⟶ (fromPointBundle ℂ G Y).obj V, Regular p ∧ p ≫ p = p ∧
      ∀ y, fibreMap t (j y) ≫ fibreMap t (j y) = fibreMap t (j y) →
        fibreMap p y = fibreMap t (j y) := by
  have hG (g : G) (y : Y) : actionHom V g ≫ nearIdemHom (fibreMap t (j (g • y))) =
      nearIdemHom (fibreMap t (j y)) ≫ actionHom V g := by
    have h1 : fibreMap t (j (g • y)) =
        (actionIso V g).inv ≫ fibreMap t (j y) ≫ (actionIso V g).hom := by
      rw [Iso.eq_inv_comp, map_smul]
      exact fibreMap_naturality t g (j y)
    rw [h1, nearIdemHom_conj (h y)]
    exact (actionIso V g).hom_inv_id_assoc _
  refine ⟨homOfFun (fun y ↦ nearIdemHom (fibreMap t (j y))) hG, ?_, ?_, fun y hy ↦ ?_⟩
  · exact matrixContinuous_nearIdemHom ((matrixContinuous_fibreMap ht).pull hj) h
  · exact fibreMap_ext fun y ↦ nearIdemHom_comp_self (h y)
  · exact nearIdemHom_of_idem hy

/-! ### Isomorphisms on open subsets -/

open ContinuousBundle

variable {E F : ContinuousBundle G X}

/-- The extension of an endomorphism of a bundle to the ambient product bundle by the identity of
the complement. -/
def extendEnd (u : E ⟶ E) :
    (fromPointBundle ℂ G X).obj E.ambient ⟶ (fromPointBundle ℂ G X).obj E.ambient :=
  ambientHom u + (𝟙 _ - E.proj ≫ E.incl)

theorem regular_extendEnd (u : E ⟶ E) : Regular (extendEnd u) := by
  rw [extendEnd, sub_eq_add_neg]
  exact (regular_ambientHom u).add ((MatrixContinuous.const (𝟙 E.ambient.V)).add E.regular.neg)

/-- The determinant of an endomorphism of a bundle. -/
def endDet (u : E ⟶ E) (x : X) : ℂ := Regular.det (extendEnd u) x

theorem continuous_endDet (u : E ⟶ E) : Continuous (endDet u) :=
  Regular.continuous_det _ (regular_extendEnd u)

theorem isIso_of_endDet (u : E ⟶ E) (h : ∀ x, endDet u x ≠ 0) : IsIso u := by
  have hr := regular_extendEnd u
  have : IsIso (extendEnd u) := Regular.isIso _ h
  have hi : Regular (inv (extendEnd u)) := Regular.inverse _ hr h
  have h1 : (E.proj ≫ E.incl) ≫ extendEnd u = extendEnd u ≫ E.proj ≫ E.incl := by
    simp only [extendEnd, ambientHom, Preadditive.comp_add, Preadditive.add_comp,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, ContinuousBundle.retract_assoc,
      Category.id_comp, Category.comp_id, sub_self]
  obtain ⟨b, hb⟩ := restrict_iso E.retract E.retract (asIso (extendEnd u)) h1
  have h2 : (liftIso b (asIso (extendEnd u)) hr hi hb).hom = u := by
    refine Subtype.ext ?_
    change b.hom = u.val
    have h3 : b.hom = (b.hom ≫ E.incl) ≫ E.proj := by
      rw [Category.assoc, E.retract, Category.comp_id]
    rw [h3, hb, asIso_hom, extendEnd]
    simp only [ambientHom, Preadditive.comp_add, Preadditive.comp_sub,
      Category.assoc, ContinuousBundle.retract_assoc, ContinuousBundle.retract,
      Category.comp_id, sub_self, add_zero]
  rw [← h2]
  infer_instance

theorem endDet_id (x : X) : endDet (𝟙 E) x = 1 := by
  have h : extendEnd (𝟙 E) = 𝟙 _ := by
    change E.proj ≫ 𝟙 _ ≫ E.incl + (𝟙 _ - E.proj ≫ E.incl) = _
    rw [Category.id_comp, add_sub_cancel]
  rw [endDet, h]
  exact (congrArg Matrix.det (Regular.matrix_id _)).trans Matrix.det_one

/-- The determinant is natural. -/
theorem endDet_pull (j : Y →[G] X) (hj : Continuous j) (u : E ⟶ E) (y : Y) :
    endDet ((pull j hj).map u) y = endDet u (j y) := rfl

/-- Two morphisms whose composites have a nonzero determinant are isomorphisms. -/
theorem isIso_of_endDet_comp (φ : E ⟶ F) (ψ : F ⟶ E) (h1 : ∀ x, endDet (φ ≫ ψ) x ≠ 0)
    (h2 : ∀ x, endDet (ψ ≫ φ) x ≠ 0) : IsIso φ := by
  have := isIso_of_endDet _ h1
  have := isIso_of_endDet _ h2
  have : IsSplitMono φ := ⟨⟨⟨ψ ≫ inv (φ ≫ ψ), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have : IsSplitEpi φ := ⟨⟨⟨inv (ψ ≫ φ) ≫ ψ, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi φ

end BurnsideRing

end TopComb
