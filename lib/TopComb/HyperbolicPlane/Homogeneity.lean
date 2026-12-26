module

public import TopComb.HyperbolicPlane.Lines

/-!
# Homogeneity of the hyperbolic plane

A metric space is *fully homogeneous* if every isometry between two subsets extends to an isometry
of the space. A metric space is *isotropic* with respect to a group of isometries if the group acts
transitively on the geodesic rays. The hyperbolic plane has both properties.

## Main definitions and results

* `IsFullyHomogeneous`, `IsIsotropic`; `IsFullyHomogeneous.of_isometryEquiv`,
  `IsIsotropic.of_isometryEquiv`.
* `isFullyHomogeneous_upperHalfPlane`, `isIsotropic_upperHalfPlane`: the hyperbolic plane; the
  orientation-preserving isometries suffice for the rays.
* `existsUnique_orientationPreserving_ray`, `existsUnique_orientationReversing_ray`: exactly one
  isometry of each kind maps a given ray to a given ray.
* `exists_isometryEquiv_triangle`: triangles with the same sides are congruent.
* `not_isFullyHomogeneous_prod`: the plane `ℝ × ℝ` with the maximum metric is homogeneous but not
  fully homogeneous.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Definitions 5.3.12 and
  5.3.16.
-/

@[expose] public section

open Set TauCeti TauCeti.UpperHalfPlane UpperHalfPlane TopComb.LengthSpaces
  TopComb.MetricConvergence
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Definitions -/

section Defs

variable {X Y : Type*}

/-- A metric space is **fully homogeneous** if every distance-preserving map from a subset to the
space extends to an isometry of the space. -/
def IsFullyHomogeneous (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ (A : Set X) (f : A → X), Isometry f → ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a

/-- A metric space is **isotropic** with respect to a group `G` of isometries if for every two
geodesic rays, parametrized by arc length, some element of `G` maps the first ray to the second. -/
def IsIsotropic [PseudoMetricSpace X] (G : Subgroup (X ≃ᵢ X)) : Prop :=
  ∀ γ δ : ℝ → X, IsLocalGeodesicOn γ (Ici 0) → IsLocalGeodesicOn δ (Ici 0) →
    ∃ F ∈ G, ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t

theorem IsFullyHomogeneous.of_isometryEquiv [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : IsFullyHomogeneous X) (e : X ≃ᵢ Y) : IsFullyHomogeneous Y := by
  intro A f hf
  obtain ⟨F, hF⟩ := hX (e ⁻¹' A) (fun x ↦ e.symm (f ⟨e x, x.2⟩))
    (e.symm.isometry.comp (hf.comp fun x y ↦ e.isometry x y))
  refine ⟨e.symm.trans (F.trans e), fun a ↦ ?_⟩
  have h := hF ⟨e.symm a, by simp [a.2]⟩
  change e (F (e.symm a)) = f a
  rw [h, e.apply_symm_apply]
  congr 1
  exact Subtype.ext (e.apply_symm_apply _)

/-- In a fully homogeneous space the isometry group acts transitively on the points. -/
theorem IsFullyHomogeneous.exists_eq [PseudoEMetricSpace X] (hX : IsFullyHomogeneous X) (x y : X) :
    ∃ F : X ≃ᵢ X, F x = y := by
  obtain ⟨F, hF⟩ := hX {x} (fun _ ↦ y) (fun a b ↦ by
    rw [Subsingleton.elim a b, edist_self, edist_self])
  exact ⟨F, hF ⟨x, rfl⟩⟩

/-- In a fully homogeneous space two families of points with the same distances are mapped to each
other by an isometry. -/
theorem IsFullyHomogeneous.exists_forall_eq [MetricSpace X] (hX : IsFullyHomogeneous X)
    {ι : Type*} {x y : ι → X} (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ F : X ≃ᵢ X, ∀ i, F (x i) = y i := by
  choose k hk using fun a : range x ↦ a.2
  obtain ⟨F, hF⟩ := hX (range x) (fun a ↦ y (k a)) (Isometry.of_dist_eq fun a b ↦ by
    rw [← h, hk, hk]; rfl)
  refine ⟨F, fun i ↦ (hF ⟨x i, i, rfl⟩).trans (dist_eq_zero.1 ?_)⟩
  rw [← h, hk, dist_self]

theorem _root_.Isometry.isLocalGeodesicOn_comp [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {γ : ℝ → X} {s : Set ℝ} (h : IsLocalGeodesicOn γ s) :
    IsLocalGeodesicOn (f ∘ γ) s := fun t ht ↦ by
  obtain ⟨ε, hε, h'⟩ := h t ht
  exact ⟨ε, hε, fun u hu v hv ↦ (hf.dist_eq _ _).trans (h' u hu v hv)⟩

theorem IsIsotropic.of_isometryEquiv [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : IsIsotropic (⊤ : Subgroup (X ≃ᵢ X))) (e : X ≃ᵢ Y) :
    IsIsotropic (⊤ : Subgroup (Y ≃ᵢ Y)) := by
  intro γ δ hγ hδ
  obtain ⟨F, -, hF⟩ := hX _ _ (e.symm.isometry.isLocalGeodesicOn_comp hγ)
    (e.symm.isometry.isLocalGeodesicOn_comp hδ)
  refine ⟨e.symm.trans (F.trans e), Subgroup.mem_top _, fun t ht ↦ ?_⟩
  change e (F (e.symm (γ t))) = δ t
  rw [show F (e.symm (γ t)) = e.symm (δ t) from hF t ht, e.apply_symm_apply]

end Defs

/-! ### The hyperbolic plane -/

/-- **The hyperbolic plane is fully homogeneous.** -/
theorem isFullyHomogeneous_upperHalfPlane : IsFullyHomogeneous ℍ := by
  classical
  intro A f hf
  have h1 (x : ℍ) (hx : x ∈ A) : (if h : x ∈ A then f ⟨x, h⟩ else x) = f ⟨x, hx⟩ :=
    dite_eq_left hx
  obtain ⟨g, hg | hg⟩ := exists_smul_or_smul_J_of_dist_eq (A := A)
    (f := fun x ↦ if h : x ∈ A then f ⟨x, h⟩ else x) (fun x hx y hy ↦ by
      rw [h1 x hx, h1 y hy, hf.dist_eq]; rfl)
  · refine ⟨IsometryEquiv.constSMul g, fun a ↦ ?_⟩
    have h2 := hg a a.2
    rw [h1 a a.2] at h2
    exact h2.symm
  · refine ⟨imaginaryAxisReflection.trans (IsometryEquiv.constSMul g), fun a ↦ ?_⟩
    have h2 := hg a a.2
    rw [h1 a a.2, ← imaginaryAxisReflection_apply] at h2
    exact h2.symm

/-- For every two geodesic rays some orientation-preserving isometry maps the first ray to the
second. -/
theorem isIsotropic_orientationPreserving : IsIsotropic orientationPreservingIsometries := by
  intro γ δ hγ hδ
  obtain ⟨g, hg⟩ := exists_eqOn_geodesicLine ordConnected_Ici hγ
  obtain ⟨h, hh⟩ := exists_eqOn_geodesicLine ordConnected_Ici hδ
  refine ⟨smulIsometryHom PSL(2, ℝ) ℍ (h * g⁻¹), ⟨_, rfl⟩, fun t ht ↦ ?_⟩
  rw [smulIsometryHom_apply, hg ht, hh ht, smul_geodesicLine, inv_mul_cancel_right]

/-- **The hyperbolic plane is isotropic** with respect to its isometry group. -/
theorem isIsotropic_upperHalfPlane : IsIsotropic (⊤ : Subgroup (ℍ ≃ᵢ ℍ)) := by
  intro γ δ hγ hδ
  obtain ⟨F, -, hF⟩ := isIsotropic_orientationPreserving γ δ hγ hδ
  exact ⟨F, Subgroup.mem_top F, hF⟩

/-- Exactly one orientation-preserving isometry maps a given geodesic ray to a given geodesic
ray. -/
theorem existsUnique_orientationPreserving_ray {γ δ : ℝ → ℍ} (hγ : IsLocalGeodesicOn γ (Ici 0))
    (hδ : IsLocalGeodesicOn δ (Ici 0)) :
    ∃! F : ℍ ≃ᵢ ℍ, IsOrientationPreserving F ∧ ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t := by
  obtain ⟨F, hF, h⟩ := isIsotropic_orientationPreserving γ δ hγ hδ
  refine ⟨F, ⟨mem_orientationPreservingIsometries.1 hF, h⟩, ?_⟩
  rintro F' ⟨hF', h'⟩
  obtain ⟨g, hg⟩ := exists_eqOn_geodesicLine ordConnected_Ici hγ
  obtain ⟨a, rfl⟩ := hF
  obtain ⟨b, hb⟩ := (isOrientationPreserving_iff_exists_smul F'.isometry).1 hF'
  have key (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : geodesicLine (b * g) t = geodesicLine (a * g) t := by
    rw [← smul_geodesicLine, ← smul_geodesicLine, ← hg ht, ← hb, h' t ht, ← h t ht]
    rfl
  have h1 := mul_right_cancel (geodesicLine_eq_of_eq zero_ne_one (key 0 self_mem_Ici)
    (key 1 (mem_Ici.2 zero_le_one)))
  exact IsometryEquiv.ext fun z ↦ (hb z).trans (by rw [h1]; rfl)

/-- Exactly one isometry that does not preserve the orientation maps a given geodesic ray to a given
geodesic ray. -/
theorem existsUnique_orientationReversing_ray {γ δ : ℝ → ℍ} (hγ : IsLocalGeodesicOn γ (Ici 0))
    (hδ : IsLocalGeodesicOn δ (Ici 0)) :
    ∃! F : ℍ ≃ᵢ ℍ, ¬IsOrientationPreserving F ∧ ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t := by
  obtain ⟨g, hg⟩ := exists_eqOn_geodesicLine ordConnected_Ici hγ
  obtain ⟨h, hh⟩ := exists_eqOn_geodesicLine ordConnected_Ici hδ
  have hJ (t : ℝ) : J • geodesicLine g t = geodesicLine (pslConjJ g) t := by
    rw [geodesicLine_pslConjJ, imaginaryAxisReflection_apply]
  refine ⟨imaginaryAxisReflection.trans (IsometryEquiv.constSMul (h * (pslConjJ g)⁻¹)),
    ⟨?_, fun t ht ↦ ?_⟩, ?_⟩
  · have : ⇑(imaginaryAxisReflection.trans (IsometryEquiv.constSMul (h * (pslConjJ g)⁻¹))) =
        fun z : ℍ ↦ (h * (pslConjJ g)⁻¹) • J • z :=
      funext fun z ↦ congrArg ((h * (pslConjJ g)⁻¹) • ·) (imaginaryAxisReflection_apply z)
    rw [this]
    exact not_isOrientationPreserving_smul_J_smul _
  · change (h * (pslConjJ g)⁻¹) • imaginaryAxisReflection (γ t) = δ t
    rw [imaginaryAxisReflection_apply, hg ht, hh ht, hJ, smul_geodesicLine, inv_mul_cancel_right]
  · rintro F' ⟨hF', h'⟩
    obtain ⟨b, hb | hb⟩ := isometry_iff_exists_smul.1 F'.isometry
    · exact absurd ((isOrientationPreserving_iff_exists_smul F'.isometry).2 ⟨b, hb⟩) hF'
    have key (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        geodesicLine (b * pslConjJ g) t = geodesicLine h t := by
      rw [← smul_geodesicLine, ← hJ, ← hg ht, ← hb, h' t ht, hh ht]
    have h1 := geodesicLine_eq_of_eq zero_ne_one (key 0 self_mem_Ici)
      (key 1 (mem_Ici.2 zero_le_one))
    refine IsometryEquiv.ext fun z ↦ (hb z).trans ?_
    change _ = (h * (pslConjJ g)⁻¹) • imaginaryAxisReflection z
    rw [imaginaryAxisReflection_apply, ← h1, mul_inv_cancel_right]

/-- **Congruence of triangles by their sides.** -/
theorem exists_isometryEquiv_triangle {A B C A' B' C' : ℍ} (h1 : dist A B = dist A' B')
    (h2 : dist B C = dist B' C') (h3 : dist C A = dist C' A') :
    ∃ F : ℍ ≃ᵢ ℍ, F A = A' ∧ F B = B' ∧ F C = C' := by
  obtain ⟨F, hF⟩ := isFullyHomogeneous_upperHalfPlane.exists_forall_eq (x := ![A, B, C])
    (y := ![A', B', C']) (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [h1, h2, h3, dist_comm B A, dist_comm B' A', dist_comm C B, dist_comm C' B',
          dist_comm A C, dist_comm A' C'])
  exact ⟨F, hF 0, hF 1, hF 2⟩

/-! ### An example -/

/-- **A homogeneous space that is not fully homogeneous**: the plane `ℝ × ℝ` with the maximum
metric. The points `(0, 0)` and `(2, 0)` have the same distance as `(0, 0)` and `(2, 2)`, but only
the second pair has a unique midpoint. -/
theorem not_isFullyHomogeneous_prod :
    (∀ x y : ℝ × ℝ, ∃ F : ℝ × ℝ ≃ᵢ ℝ × ℝ, F x = y) ∧ ¬IsFullyHomogeneous (ℝ × ℝ) := by
  refine ⟨fun x y ↦ ⟨IsometryEquiv.addRight (y - x), add_sub_cancel x y⟩, fun h ↦ ?_⟩
  obtain ⟨F, hF⟩ := h.exists_forall_eq (x := ![((0 : ℝ), (0 : ℝ)), (2, 0)])
    (y := ![(0, 0), (2, 2)]) (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Prod.dist_eq])
  have h0 : F (0, 0) = (0, 0) := hF 0
  have h1 : F (2, 0) = (2, 2) := hF 1
  -- Every midpoint of `(0, 0)` and `(2, 0)` is mapped to `(1, 1)`.
  have key (m : ℝ × ℝ) (hm : dist m (0, 0) ≤ 1) (hm' : dist m (2, 0) ≤ 1) : F m = (1, 1) := by
    rw [← F.dist_eq, h0, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
      at hm
    rw [← F.dist_eq, h1, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
      at hm'
    exact Prod.ext (by linarith [hm.1.2, hm'.1.1]) (by linarith [hm.2.2, hm'.2.1])
  have h2 := (key (1, 0) (by simp [Prod.dist_eq])
    (by simp [Prod.dist_eq, Real.dist_eq]; norm_num)).trans
    (key (1, 1) (by simp [Prod.dist_eq]) (by simp [Prod.dist_eq, Real.dist_eq]; norm_num)).symm
  exact zero_ne_one (congrArg Prod.snd (F.injective h2))

end TopComb.HyperbolicPlane
