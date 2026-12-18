module

public import TopComb.Index.Dihedral.Homotopy
public import TopComb.Index.Dihedral.Strata
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Smooth maps on the product of spheres in ambient coordinates -/

noncomputable section

open Function Set TopComb.Dihedral
open scoped ContDiff

namespace TransversalEquipartitions

/-- The linear action on the Walsh coordinates of the map on the product. -/
def dihedralCrdAct (n m e : ℕ) : D4Act (Amb n) (Crd m e) where
  A₀ := ambNeg n 0
  A₁ := ambNeg n 1
  Aτ := ambSwap n
  T₀ := crdNeg m e 0
  T₁ := crdNeg m e 1
  Tτ := crdSwap m e
  A₀_A₀ := (dihedralAct n m e).A₀_A₀
  A₁_A₁ := (dihedralAct n m e).A₁_A₁
  Aτ_Aτ := (dihedralAct n m e).Aτ_Aτ
  A₀_A₁ := (dihedralAct n m e).A₀_A₁
  Aτ_A₀ := (dihedralAct n m e).Aτ_A₀
  T₀_T₀ v := congrArg Prod.snd ((dihedralAct n m e).T₀_T₀ (0, v))
  T₁_T₁ v := congrArg Prod.snd ((dihedralAct n m e).T₁_T₁ (0, v))
  Tτ_Tτ v := congrArg Prod.snd ((dihedralAct n m e).Tτ_Tτ (0, v))
  T₀_T₁ v := congrArg Prod.snd ((dihedralAct n m e).T₀_T₁ (0, v))
  Tτ_T₀ v := congrArg Prod.snd ((dihedralAct n m e).Tτ_T₀ (0, v))

variable {n m e : ℕ}

private abbrev factorL (n : ℕ) (i : Fin 2) :
    Amb n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := ContinuousLinearMap.proj i

/-- Both sphere equations, with the unit product given by the zero level. -/
def sphereConstraints (n : ℕ) (z : Amb n) : ℝ × ℝ :=
  (‖z 0‖ ^ 2 - 1, ‖z 1‖ ^ 2 - 1)

/-- Embed a pair of unit vectors into their ambient vector space. -/
def pointsAmbient (p : Pt n) : Amb n := fun i => p i

theorem sphereConstraints_eq_zero_iff (z : Amb n) :
    sphereConstraints n z = 0 ↔ ‖z 0‖ = 1 ∧ ‖z 1‖ = 1 := by
  constructor
  · intro h
    have h₀ : ‖z 0‖ ^ 2 - 1 = 0 := congrArg Prod.fst h
    have h₁ : ‖z 1‖ ^ 2 - 1 = 0 := congrArg Prod.snd h
    constructor <;> nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  · rintro ⟨h₀, h₁⟩
    simp [sphereConstraints, h₀, h₁]

theorem sphereConstraints_pointsAmbient (p : Pt n) :
    sphereConstraints n (pointsAmbient p) = 0 := by
  simp [sphereConstraints, pointsAmbient]

theorem ptOf_pointsAmbient (p : Pt n) : ptOf (pointsAmbient p) = p := by
  funext i
  have hnorm : ‖(p i : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hne : (p i : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    intro h
    simp [h] at hnorm
  apply Subtype.ext
  simp [pointsAmbient, ptOf, normalize_coe hne, hnorm]

theorem pointsAmbient_ptOf {z : Amb n} (hz : sphereConstraints n z = 0) :
    pointsAmbient (ptOf z) = z := by
  obtain ⟨h₀, h₁⟩ := (sphereConstraints_eq_zero_iff z).mp hz
  funext i
  have hi : ‖z i‖ = 1 := (Fin.forall_fin_two (p := fun i => ‖z i‖ = 1)).mpr ⟨h₀, h₁⟩ i
  have hi' : z i ≠ 0 := by
    intro hz₀
    simp [hz₀] at hi
  simp [pointsAmbient, ptOf, normalize_coe hi', hi]

theorem isCompact_sphereConstraints (n : ℕ) :
    IsCompact {z : Amb n | sphereConstraints n z = 0} := by
  have hc : Continuous (pointsAmbient (n := n)) := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  have hRange : Set.range (pointsAmbient (n := n)) = {z | sphereConstraints n z = 0} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact sphereConstraints_pointsAmbient p
    · intro hz
      exact ⟨ptOf z, pointsAmbient_ptOf hz⟩
  rw [← hRange]
  exact isCompact_range hc

theorem contDiff_sphereConstraints (n : ℕ) : ContDiff ℝ ∞ (sphereConstraints n) := by
  exact (((factorL n 0).contDiff.norm_sq ℝ).sub contDiff_const).prodMk
    (((factorL n 1).contDiff.norm_sq ℝ).sub contDiff_const)

private theorem hasFDerivAt_factorNormSq (z : Amb n) (i : Fin 2) :
    HasFDerivAt (fun w : Amb n => ‖w i‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (z i)).comp (ContinuousLinearMap.proj i))) z := by
  let L : Amb n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := ContinuousLinearMap.proj i
  convert L.hasFDerivAt.inner ℝ L.hasFDerivAt using 1
  · funext w
    exact (real_inner_self_eq_norm_sq (w i)).symm
  · ext v
    change 2 * inner ℝ (z i) (v i) = inner ℝ (z i) (v i) + inner ℝ (v i) (z i)
    rw [real_inner_comm (v i) (z i), two_mul]

theorem surjective_fderiv_sphereConstraints_of_ne {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    Surjective (fderiv ℝ (sphereConstraints n) z) := by
  intro y
  let v : Amb n := fun i => (![y.1, y.2] i / (2 * ‖z i‖ ^ 2)) • z i
  refine ⟨v, ?_⟩
  have hd (i : Fin 2) := (hasFDerivAt_factorNormSq z i).sub_const (1 : ℝ)
  rw [show sphereConstraints n = (fun w : Amb n => (‖w 0‖ ^ 2 - 1, ‖w 1‖ ^ 2 - 1)) from rfl,
    ((hd 0).prodMk (hd 1)).fderiv]
  ext <;> simp [v] <;>
    field_simp [norm_ne_zero_iff.mpr hz₀, norm_ne_zero_iff.mpr hz₁]

/-- The sphere equation of the join and its equal-radius equation. -/
def joinConstraints (n : ℕ) (z : Amb n) : ℝ × ℝ :=
  (jn z - 1, ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2)

theorem contDiff_joinConstraints (n : ℕ) : ContDiff ℝ ∞ (joinConstraints n) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun z : Amb n => ‖z i‖ ^ 2) :=
    (factorL n i).contDiff.norm_sq ℝ
  exact (((h 0).add (h 1)).sub contDiff_const).prodMk ((h 0).sub (h 1))

theorem surjective_fderiv_joinConstraints {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    Surjective (fderiv ℝ (joinConstraints n) z) := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (P + Q).prod (P - Q)
  have hL : Surjective L := by
    rintro ⟨a, b⟩
    refine ⟨((a + b) / 2, (a - b) / 2), ?_⟩
    ext <;> simp [L, P, Q] <;> ring
  have hd : DifferentiableAt ℝ (sphereConstraints n) z :=
    ((contDiff_sphereConstraints n).differentiable (by simp)).differentiableAt
  have hderiv := (L.hasFDerivAt.comp z hd.hasFDerivAt).add_const (1, 0)
  have h : (fun x => L (sphereConstraints n x) + (1, 0)) = joinConstraints n := by
    funext x
    ext
    · simp [L, P, Q, sphereConstraints, joinConstraints, jn]
      ring
    · simp [L, P, Q, sphereConstraints, joinConstraints, jn]
  change HasFDerivAt (fun x => L (sphereConstraints n x) + (1, 0)) _ z at hderiv
  rw [h] at hderiv
  rw [hderiv.fderiv]
  exact hL.comp (surjective_fderiv_sphereConstraints_of_ne hz₀ hz₁)

/-- Extend the product map continuously to the ambient space, using the radial factor of the
joined map. On the product of unit spheres, this is the original map in Walsh coordinates. -/
def ambientCrdMap (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) (z : Amb n) : Crd m e := (joinMap F G z).2

theorem continuous_ambientCrdMap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) : Continuous (ambientCrdMap F G) :=
  (continuous_joinMap h.continuous_F h.continuous_G).snd

theorem equivariant_ambientCrdMap {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (h : IsD4Map F G) :
    (dihedralCrdAct n m e).Equivariant (fun p : ℝ × Amb n => ambientCrdMap F G p.2) where
  map_A₀ _ z := congrArg Prod.snd (joinMap_update_neg h z 0)
  map_A₁ _ z := congrArg Prod.snd (joinMap_update_neg h z 1)
  map_Aτ _ z := congrArg Prod.snd (joinMap_comp_swap h z)

theorem ambientCrdMap_eq_of_sphereConstraints {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} {z : Amb n} (hz : sphereConstraints n z = 0) :
    ambientCrdMap F G z = coordMap F G (ptOf z) := by
  obtain ⟨h₀, h₁⟩ := (sphereConstraints_eq_zero_iff z).mp hz
  simp [ambientCrdMap, joinMap, h₀, h₁]

/-- Radial projection into the ambient space of the product of spheres. -/
def radialProduct (z : Amb n) : Amb n := fun i => ‖z i‖⁻¹ • z i

theorem contDiffAt_radialProduct {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    ContDiffAt ℝ ∞ (radialProduct (n := n)) z := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hzi : z i ≠ 0 := (Fin.forall_fin_two (p := fun i => z i ≠ 0)).mpr ⟨hz₀, hz₁⟩ i
  have hc : ContDiffAt ℝ ∞ (fun w : Amb n => w i) z :=
    (factorL n i).contDiff.contDiffAt
  exact (((hc.norm ℝ hzi).inv (norm_ne_zero_iff.mpr hzi)).smul hc)

theorem radialProduct_eq_pointsAmbient {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    radialProduct z = pointsAmbient (ptOf z) := by
  funext i
  exact (normalize_coe ((Fin.forall_fin_two (p := fun i => z i ≠ 0)).mpr ⟨hz₀, hz₁⟩ i)).symm

/-- Radially extend a smooth product map to the join, retaining the `W₂` equation. -/
def smoothJoinMap (f : Amb n → Crd m e) (z : Amb n) : Tgt m e :=
  (‖z 0‖ ^ 2 - ‖z 1‖ ^ 2,
    (‖z 0‖ * ‖z 1‖) • f (radialProduct z))

theorem contDiffAt_joinWeight {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : Amb n => ‖w 0‖ * ‖w 1‖) z := by
  have hn i : ContDiffAt ℝ ∞ (fun w : Amb n => ‖w i‖) z :=
    (factorL n i).contDiff.contDiffAt.norm ℝ
      ((Fin.forall_fin_two (p := fun i => z i ≠ 0)).mpr ⟨hz₀, hz₁⟩ i)
  exact (hn 0).mul (hn 1)

theorem contDiffAt_smoothJoinMap {f : Amb n → Crd m e} (hf : ContDiff ℝ ∞ f) {z : Amb n}
    (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) : ContDiffAt ℝ ∞ (smoothJoinMap f) z := by
  have hc i : ContDiffAt ℝ ∞ (fun w : Amb n => w i) z :=
    (factorL n i).contDiff.contDiffAt
  exact (((hc 0).norm_sq ℝ).sub ((hc 1).norm_sq ℝ)).prodMk
    ((contDiffAt_joinWeight hz₀ hz₁).smul (hf.contDiffAt.comp z (contDiffAt_radialProduct hz₀ hz₁)))

end TransversalEquipartitions
