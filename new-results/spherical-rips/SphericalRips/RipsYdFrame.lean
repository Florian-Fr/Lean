import SphericalRips.RipsPentRec
import SphericalRips.RipsMonoFrame

/-!
# Rotations carrying the reference simplex to a labelled regular simplex

For an inscribed regular simplex with labelled vertices `a : Fin (d+1) → ℝ^d` (`IsRegU a`) and a
relabelling `π`, the matrix

  `frameM π a = (d/(d+1)) ∑ᵢ a(π i) ⊗ eᵢ`

(`eᵢ` the vertices of the reference simplex) sends `eᵢ` to `a (π i)` (`frameM_mulVec`). It is the
library's orthogonal `frameMatrix` (`frameM_eq_frameMatrix`), it depends continuously on `a`, and
relabelling `a` multiplies it on the right by a relabelling of the reference simplex
(`frameM_comp_perm`). A continuous family of regular simplices with one positively oriented frame
therefore lifts to a continuous path of rotations (`liftRot`), and the class of `frameM π a` in
`Q_d = SO(d)/A_{d+1}` is the regular simplex `a` (`qmk_eq_law`). This is the frame lift used to
compute frame monodromies (Section `sec:conn`).
-/

noncomputable section

open Finset Topology Matrix TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
  TopComb.Rips.Plateau TopComb.Discontinuity
open scoped RealInnerProductSpace

namespace SphericalRips.Yd

open SphericalRips.Law SphericalRips.Mono

variable {n : ℕ}

/-! ## The frame matrix -/

/-- The linear map sending the `i`-th vertex of the reference simplex to `a (π i)`. -/
def frameM (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2) → Eu (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (((n : ℝ) + 1) / ((n : ℝ) + 2)) •
    ∑ i, vecMulVec (a (π i)).ofLp ((reference n).ambient i).ofLp

theorem sum_of_isRegU {a : Fin (n + 2) → Eu (n + 1)} (h : IsRegU a) : ∑ k, a k = 0 := by
  have := LabelledSimplex.sum_vertex (card_fin_vert n) (mkLab a h)
  simpa using this

theorem isRegU_comp {a : Fin (n + 2) → Eu (n + 1)} (h : IsRegU a) (σ : Equiv.Perm (Fin (n + 2))) :
    IsRegU (a ∘ σ) := fun k l => by
  simp only [Function.comp_apply]
  rw [h (σ k) (σ l)]
  simp only [σ.injective.eq_iff]

theorem isRegU_iso {a : Fin (n + 2) → Eu (n + 1)} (h : IsRegU a)
    (L : Eu (n + 1) →ₗᵢ[ℝ] Eu (n + 1)) :
    IsRegU fun k => L (a k) := fun k l => by
  rw [LinearIsometry.inner_map_map]; exact h k l

theorem dotProduct_ambient (i j : Fin (n + 2)) :
    ((reference n).ambient i).ofLp ⬝ᵥ ((reference n).ambient j).ofLp =
      if i = j then 1 else -1 / ((n : ℝ) + 1) := by
  rw [← inner_ambient (reference n) i j]
  rw [inner_eq_sum, dotProduct]

/-- **`frameM π a` sends the `j`-th reference vertex to `a (π j)`.** -/
theorem frameM_mulVec (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) (j : Fin (n + 2)) :
    frameM π a *ᵥ ((reference n).ambient j).ofLp = (a (π j)).ofLp := by
  have hsum : ∑ i, (a (π i)).ofLp = 0 := by
    rw [Equiv.sum_comp π (fun k => (a k).ofLp), ← WithLp.ofLp_sum, sum_of_isRegU h]; rfl
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [frameM, smul_mulVec, sum_mulVec]
  simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_ambient]
  have e : ∀ i, (if i = j then (1 : ℝ) else -1 / ((n : ℝ) + 1)) • (a (π i)).ofLp =
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) • (if i = j then (a (π i)).ofLp else 0) -
        (1 / ((n : ℝ) + 1)) • (a (π i)).ofLp := by
    intro i
    split_ifs
    · rw [← sub_smul]; congr 1; field_simp; ring
    · rw [smul_zero, zero_sub, ← neg_smul]; congr 1; ring
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← smul_sum, ← smul_sum, hsum,
    smul_zero, sub_zero, sum_ite_eq' univ j]
  simp only [mem_univ, ite_true, smul_smul]
  rw [show ((n : ℝ) + 1) / ((n : ℝ) + 2) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) = 1 by
    field_simp, one_smul]

theorem toEuclideanLin_frameM (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) (j : Fin (n + 2)) :
    toEuclideanLin (frameM π a) ((reference n).ambient j) = a (π j) := by
  change WithLp.toLp 2 (frameM π a *ᵥ ((reference n).ambient j).ofLp) = _
  rw [frameM_mulVec π h]

/-- Two matrices agreeing on the reference vertices are equal. -/
theorem matrix_ext_ref {M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ i, toEuclideanLin M ((reference n).ambient i) =
      toEuclideanLin M' ((reference n).ambient i)) : M = M' :=
  toEuclideanLin.injective (frameMap_ext (reference n) h)

/-- The labelled regular simplex `a` as a frame of the library. -/
def regFrame (a : Fin (n + 2) → Eu (n + 1)) (h : IsRegU a) : RegularFrame n := by
  classical
  exact ⟨(mkLab a h).vertex, (mkLab a h).vertex_injective,
    LabelledSimplex.isRegularSphereSimplex (card_fin_vert n) (mkLab a h)⟩

theorem frameM_eq_frameMatrix (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) : frameM π a = frameMatrix (reference n) (regFrame a h) π := by
  refine matrix_ext_ref fun i => ?_
  rw [toEuclideanLin_frameM π h, toEuclideanLin_frameMatrix, frameMap_vertex]
  rfl

theorem frameM_mem_orthogonal (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) : frameM π a ∈ orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [frameM_eq_frameMatrix π h]; exact frameMatrix_mem_orthogonal _ _ _

theorem det_frameM (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) : (frameM π a).det = 1 ∨ (frameM π a).det = -1 := by
  rw [frameM_eq_frameMatrix π h]; exact det_frameMatrix_eq _ _ _

theorem det_frameMatrix_ref (τ : Equiv.Perm (Fin (n + 2))) :
    (frameMatrix (reference n) (reference n) τ).det = (Equiv.Perm.sign τ : ℝ) := by
  rw [det_frameMatrix, det_frameMap_perm]

/-- **Relabelling the simplex**: `frameM π (a ∘ σ⁻¹) = frameM π a · a(π⁻¹ σ⁻¹ π)`. -/
theorem frameM_comp_perm (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) (σ : Equiv.Perm (Fin (n + 2))) :
    frameM π (a ∘ σ.symm) =
      frameM π a * frameMatrix (reference n) (reference n) (π⁻¹ * σ⁻¹ * π) := by
  refine matrix_ext_ref fun i => ?_
  rw [toEuclideanLin_frameM π (isRegU_comp h σ.symm), toEuclideanLin_mul, LinearMap.comp_apply,
    toEuclideanLin_frameMatrix, frameMap_vertex, toEuclideanLin_frameM π h]
  simp [Equiv.Perm.mul_apply]

/-- **Rotating the simplex**: `g · frameM π a = frameM π (g a)`. -/
theorem rot_mul_frameM (π : Equiv.Perm (Fin (n + 2))) {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) (g : Rotation n) :
    g.1 * frameM π a = frameM π fun k => rotationIsometry g (a k) := by
  refine matrix_ext_ref fun i => ?_
  rw [toEuclideanLin_frameM π (isRegU_iso h (rotationIsometry g)), toEuclideanLin_mul,
    LinearMap.comp_apply, toEuclideanLin_frameM π h]
  rfl

theorem exists_perm_det_frameM {a : Fin (n + 2) → Eu (n + 1)} (h : IsRegU a) :
    ∃ π : Equiv.Perm (Fin (n + 2)), (frameM π a).det = 1 := by
  rcases det_frameM 1 h with h1 | h1
  · exact ⟨1, h1⟩
  · refine ⟨Equiv.swap 0 1, ?_⟩
    have hm := frameMatrix_mul (reference n) (reference n) (regFrame a h) 1 (Equiv.swap 0 1)
    rw [one_mul] at hm
    rw [frameM_eq_frameMatrix _ h, ← hm, det_mul, ← frameM_eq_frameMatrix _ h, h1,
      det_frameMatrix_ref, Equiv.Perm.sign_swap (by
        intro e; have := congrArg Fin.val e; simp at this)]
    norm_num

theorem continuous_frameM (π : Equiv.Perm (Fin (n + 2))) :
    Continuous fun a : Fin (n + 2) → Eu (n + 1) => frameM π a := by
  have hs : Continuous fun a : Fin (n + 2) → Eu (n + 1) =>
      ∑ i, vecMulVec (a (π i)).ofLp ((reference n).ambient i).ofLp :=
    continuous_finsetSum _ fun i _ => Continuous.matrix_vecMulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_apply (π i))) continuous_const
  exact hs.const_smul (((n : ℝ) + 1) / ((n : ℝ) + 2))

/-! ## The class in `Q_d` -/

/-- **The rotation `frameM π a` represents the regular simplex `a` in `Q_d`.** -/
theorem qmk_eq_law {π : Equiv.Perm (Fin (n + 2))} {a : Fin (n + 2) → Eu (n + 1)}
    (h : IsRegU a) (g : Rotation n) (hg : g.1 = frameM π a) :
    qmk n g = (simplexModuliHomeomorph n).symm
      (LabelledSimplex.law (card_fin_vert n) (mkLab a h)) := by
  classical
  rw [Homeomorph.eq_symm_apply]
  change rotateLaw g (referenceUniformLaw n) = _
  refine zeroMean_eq_of_support_eq ?_
  have hu : (referenceUniformLaw n).1.1.weights.support =
      Finset.univ.image (reference n).vertex := support_regularUniformLawOfFace _ _ _ _
  rw [support_rotateLaw, hu, LabelledSimplex.support_law, image_image]
  have hv : ∀ i, (rotatePoint g ∘ (reference n).vertex) i = (mkLab a h).vertex (π i) := by
    intro i
    refine AngSphere.ext ?_
    simp only [Function.comp_apply, coe_rotatePoint, hg, mkLab_vertex]
    exact toEuclideanLin_frameM π h i
  rw [show rotatePoint g ∘ (reference n).vertex = (mkLab a h).vertex ∘ π from funext hv,
    ← image_image, image_univ_equiv]

/-! ## Lifting families of simplices to paths of rotations -/

/-- **A continuous family of regular simplices lifts to a path of rotations**, once the frame
at time `0` is positively oriented. -/
def liftRot (π : Equiv.Perm (Fin (n + 2))) (A : C(unitInterval, Fin (n + 2) → Eu (n + 1)))
    (hA : ∀ t, IsRegU (A t)) (h0 : (frameM π (A 0)).det = 1) : C(unitInterval, Rotation n) where
  toFun t := ⟨frameM π (A t), mem_specialOrthogonalGroup_iff.mpr
    ⟨frameM_mem_orthogonal π (hA t), by
      rcases det_frameM π (hA t) with h1 | h1
      · exact h1
      · exfalso
        have hc : Continuous fun s => (frameM π (A s)).det :=
          ((continuous_frameM π).comp A.continuous).matrix_det
        have hmem : (0 : ℝ) ∈ Set.Icc ((frameM π (A t)).det) ((frameM π (A 0)).det) := by
          rw [h1, h0]; norm_num
        obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc hmem
        simp only at hs
        rcases det_frameM π (hA s) with h2 | h2 <;> rw [h2] at hs <;> norm_num at hs⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_frameM π).comp A.continuous) _

@[simp] theorem liftRot_apply (π : Equiv.Perm (Fin (n + 2)))
    (A : C(unitInterval, Fin (n + 2) → Eu (n + 1))) (hA : ∀ t, IsRegU (A t))
    (h0 : (frameM π (A 0)).det = 1) (t : unitInterval) :
    (liftRot π A hA h0 t).1 = frameM π (A t) := rfl

/-! ## Pointwise relations along concatenated paths -/

theorem Path.trans_rel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (R : X → Y → Prop) {x₁ x₂ x₃ : X} {y₁ y₂ y₃ : Y} {P₁ : Path x₁ x₂} {P₂ : Path x₂ x₃}
    {Q₁ : Path y₁ y₂} {Q₂ : Path y₂ y₃} (h₁ : ∀ t, R (P₁ t) (Q₁ t)) (h₂ : ∀ t, R (P₂ t) (Q₂ t))
    (t : unitInterval) : R ((P₁.trans P₂) t) ((Q₁.trans Q₂) t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

end SphericalRips.Yd
