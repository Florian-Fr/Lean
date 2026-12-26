module

public import TopComb.HyperbolicPlane.DiscMotions
public import TopComb.HyperbolicPlane.Homogeneity

/-!
# Chapter 5, Section 3: the group of motions of the hyperbolic plane

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.3.2, pp. 165–167. The
hyperbolic plane is Mathlib's upper half-plane `ℍ`; the model in the disc is
`ScaledSpace 2 PoincareDisc` with the inclusion `discCoe` in the complex plane.
-/

@[expose] public section

open Set TauCeti TauCeti.UpperHalfPlane TopComb TopComb.HyperbolicPlane TopComb.LengthSpaces
  TopComb.MetricConvergence
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

noncomputable section

namespace MetricGeometry

/-- **Exercise 5.3.10** (p. 165): a map `T(z) = (az + b) / (cz + d)` with `ad - bc = 1` satisfies
`Im T(z) = Im z / |cz + d|²`, it preserves the lengths of all curves, and it is an isometry of the
hyperbolic plane. -/
theorem exercise_5_3_10 {a b c d : ℝ} (h : a * d - b * c = 1) {T : ℍ → ℍ}
    (hT : ∀ z : ℍ, (T z : ℂ) = (a * z + b) / (c * z + d)) :
    (∀ z, (T z).im = z.im / ‖(c : ℂ) * z + d‖ ^ 2) ∧
      (∀ (γ : ℝ → ℍ) (s : Set ℝ), eVariationOn (T ∘ γ) s = eVariationOn γ s) ∧ Isometry T := by
  have hi : Isometry T := isometry_iff_exists_formula.2 (.inl ⟨a, b, c, d, h, hT⟩)
  refine ⟨fun z ↦ ?_, fun γ s ↦ ?_, hi⟩
  · rw [← UpperHalfPlane.coe_im, hT, Complex.div_im, ← Complex.normSq_eq_norm_sq, div_sub_div_same]
    congr 1
    simp
    linear_combination z.im * h
  · simp only [eVariationOn, Function.comp_apply, hi.edist_eq]

/-- **Exercise 5.3.11** (p. 165): the composition of two maps `z ↦ (az + b) / (cz + d)` with
determinant one belongs to the product of the matrices. -/
theorem exercise_5_3_11 {a b c d a' b' c' d' : ℝ} (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) {T T' : ℍ → ℍ}
    (hT : ∀ z : ℍ, (T z : ℂ) = (a * z + b) / (c * z + d))
    (hT' : ∀ z : ℍ, (T' z : ℂ) = (a' * z + b') / (c' * z + d')) :
    (a * a' + b * c') * (c * b' + d * d') - (a * b' + b * d') * (c * a' + d * c') = 1 ∧
      ∀ z : ℍ, ((T ∘ T') z : ℂ) =
        ((a * a' + b * c' : ℝ) * z + (a * b' + b * d' : ℝ)) /
          ((c * a' + d * c' : ℝ) * z + (c * b' + d * d' : ℝ)) := by
  refine ⟨by linear_combination (a' * d' - b' * c') * h + h', fun z ↦ ?_⟩
  have h1 : (c' : ℂ) * z + d' ≠ 0 := by
    intro h0
    have h2 := congrArg Complex.im h0
    have h3 := congrArg Complex.re h0
    simp [z.im_ne_zero] at h2 h3
    simp [h2] at h3
    simp [h2, h3] at h'
  rw [Function.comp_apply, hT, hT', mul_div_assoc', mul_div_assoc', div_add' _ _ _ h1,
    div_add' _ _ _ h1, div_div_div_cancel_right₀ h1]
  push_cast
  congr 1 <;> ring

/-- **Exercise 5.3.11** (p. 165): the group of the orientation-preserving motions of the hyperbolic
plane is isomorphic to `PSL(2, ℝ)`, the group of the real matrices of determinant one modulo
`±1`; the class of a matrix acts as the map `z ↦ (az + b) / (cz + d)`. -/
theorem exercise_5_3_11_group :
    (∀ F : ℍ ≃ᵢ ℍ, F ∈ orientationPreservingIsometries ↔ IsOrientationPreserving F) ∧
      ∃ e : PSL(2, ℝ) ≃* orientationPreservingIsometries, ∀ (A : SL(2, ℝ)) (z : ℍ),
        (((e A : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = ((A 0 0 : ℝ) * z + (A 0 1 : ℝ)) /
          ((A 1 0 : ℝ) * z + (A 1 1 : ℝ)) :=
  ⟨fun _ ↦ mem_orientationPreservingIsometries, pslEquivOrientationPreserving, fun A z ↦ by
    rw [pslEquivOrientationPreserving_apply, UpperHalfPlane.pslMk_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp⟩

/-- **Definition 5.3.12** (p. 166): a space is isotropic with respect to a group `G` of motions if
for every two geodesic rays some element of `G` maps the first ray to the second. -/
theorem definition_5_3_12 {X : Type*} [PseudoMetricSpace X] {G : Subgroup (X ≃ᵢ X)} :
    IsIsotropic G ↔ ∀ γ δ : ℝ → X, IsLocalGeodesicOn γ (Ici 0) → IsLocalGeodesicOn δ (Ici 0) →
      ∃ F ∈ G, ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t :=
  Iff.rfl

/-- **Proposition 5.3.13** (p. 166): the hyperbolic plane is isotropic with respect to the group of
all its isometries. -/
theorem proposition_5_3_13 : IsIsotropic (⊤ : Subgroup (ℍ ≃ᵢ ℍ)) :=
  isIsotropic_upperHalfPlane

/-- **Proposition 5.3.13** (p. 166), for the model in the disc. -/
theorem proposition_5_3_13_disc :
    IsIsotropic (⊤ : Subgroup (ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc)) :=
  isIsotropic_disc

/-- **Lemma 5.3.14** (p. 166): for two points of the disc model there is a motion that maps them
to two points of one diameter of the disc. -/
theorem lemma_5_3_14 (p q : ScaledSpace 2 PoincareDisc) :
    ∃ (F : ScaledSpace 2 PoincareDisc ≃ᵢ ScaledSpace 2 PoincareDisc) (v : ℂ), ‖v‖ = 1 ∧
      ∃ s t : ℝ, discCoe (F p) = s * v ∧ discCoe (F q) = t * v := by
  obtain ⟨F, hp, r, -, hq⟩ := exists_isometryEquiv_disc_diameter p q
  exact ⟨F, 1, norm_one, 0, r, by simp [hp], by simp [hq]⟩

/-- **Exercise 5.3.15, 1** (p. 166): in the upper half-plane the orientation-preserving motions act
transitively on the rays. -/
theorem exercise_5_3_15_1 : IsIsotropic orientationPreservingIsometries :=
  isIsotropic_orientationPreserving

/-- **Exercise 5.3.15, 2** (p. 166): exactly one orientation-preserving isometry maps a given ray to
a given ray, and exactly one isometry that does not preserve the orientation does. -/
theorem exercise_5_3_15_2 {γ δ : ℝ → ℍ} (hγ : IsLocalGeodesicOn γ (Ici 0))
    (hδ : IsLocalGeodesicOn δ (Ici 0)) :
    (∃! F : ℍ ≃ᵢ ℍ, IsOrientationPreserving F ∧ ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t) ∧
      ∃! F : ℍ ≃ᵢ ℍ, ¬IsOrientationPreserving F ∧ ∀ t ∈ Ici (0 : ℝ), F (γ t) = δ t :=
  ⟨existsUnique_orientationPreserving_ray hγ hδ, existsUnique_orientationReversing_ray hγ hδ⟩

/-- **Exercise 5.3.15, 3** (p. 166): the list of the motions of the upper half-plane is complete.
Every distance-preserving map of the hyperbolic plane to itself is a composition of
translations along the `x`-axis, reflections in vertical lines, homotheties and inversions with
centre on the `x`-axis. -/
theorem exercise_5_3_15_3 {f : ℍ → ℍ} (hf : Isometry f) :
    ∃ F ∈ Subgroup.closure {F : ℍ ≃ᵢ ℍ | (∃ b : ℝ, ∀ z, (F z : ℂ) = z + b) ∨
      (∃ a : ℝ, ∀ z, (F z : ℂ) = 2 * a - conj (z : ℂ)) ∨
      (∃ a c : ℝ, 0 < c ∧ ∀ z, (F z : ℂ) = a + c * (z - a)) ∨
      ∃ a R : ℝ, 0 < R ∧ ∀ z, (F z : ℂ) = EuclideanGeometry.inversion (a : ℂ) R z}, ⇑F = f := by
  have h : Function.Surjective f := by
    obtain ⟨g, hg | hg⟩ := isometry_iff_exists_smul.1 hf
    · exact fun w ↦ ⟨g⁻¹ • w, by rw [hg, smul_inv_smul]⟩
    · exact fun w ↦ ⟨UpperHalfPlane.J • g⁻¹ • w, by rw [hg, J_smul_J_smul, smul_inv_smul]⟩
  refine ⟨IsometryEquiv.mk (Equiv.ofBijective f ⟨hf.injective, h⟩) hf, ?_, rfl⟩
  have := closure_elementaryMotions
  unfold elementaryMotions at this
  rw [this]
  exact Subgroup.mem_top _

/-- **Definition 5.3.16** (p. 166): a metric space `X` is fully homogeneous if every
distance-preserving map from a subset `A` to `X`, that is, every isometry of `A` onto a subset
`B`, extends to an isometry of `X`. -/
theorem definition_5_3_16 {X : Type*} [MetricSpace X] :
    IsFullyHomogeneous X ↔
      ∀ (A B : Set X) (f : A ≃ᵢ B), ∃ F : X ≃ᵢ X, ∀ a : A, F a = f a := by
  constructor
  · intro h A B f
    exact h A (fun a ↦ f a) (isometry_subtype_coe.comp f.isometry)
  · intro h A f hf
    exact h A (range f) hf.isometryEquivOnRange

/-- **Exercise 5.3.17** (p. 167): the plane `ℝ × ℝ` with the maximum metric is homogeneous but not
fully homogeneous. -/
theorem exercise_5_3_17 :
    (∀ x y : ℝ × ℝ, ∃ F : ℝ × ℝ ≃ᵢ ℝ × ℝ, F x = y) ∧ ¬IsFullyHomogeneous (ℝ × ℝ) :=
  not_isFullyHomogeneous_prod

/-- **Exercise 5.3.18** (p. 167): the hyperbolic plane is fully homogeneous. -/
theorem exercise_5_3_18 : IsFullyHomogeneous ℍ :=
  isFullyHomogeneous_upperHalfPlane

/-- **Exercise 5.3.18** (p. 167): for two triangles in the hyperbolic plane with equal sides there
is a motion that maps the first to the second. -/
theorem exercise_5_3_18_triangle {A B C A' B' C' : ℍ} (h1 : dist A B = dist A' B')
    (h2 : dist B C = dist B' C') (h3 : dist C A = dist C' A') :
    ∃ F : ℍ ≃ᵢ ℍ, F A = A' ∧ F B = B' ∧ F C = C' :=
  exists_isometryEquiv_triangle h1 h2 h3

end MetricGeometry
