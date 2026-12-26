module

public import TopComb.InvolutionInvariant.NormalGerms
public import TopComb.NormalFieldCuts.NormalFields
public import TopComb.BaseBordism.LinearProducts

@[expose] public section

/-!
# Normal coordinates at a zero of a normal field

Let `T` be a smooth involution of a manifold `M`, let `ν` be the normal bundle of its fixed set, and
let `ξ` be a transverse section of `ν` with the zero set `Y`. At a point `y ∈ Y` the tangent space
of `M` is the sum of `T_yY` and of two copies of `ν_y`: the derivative of `ξ` identifies the normal
space of `Y` in the fixed set with `ν_y`. Normal coordinates at `y`
(`TopComb.InvolutionInvariant.NormalCoordinates`) are a map `κ` to `ℝʳ × ℝʳ` with the zero set `Y`
near `y` that realizes this identification, together with a retraction `ρ` to `Y`.

The value of `ρ^*α ⌣ κ^*Λ` at `y` does not depend on the normal coordinates
(`TopComb.InvolutionInvariant.NormalCoordinates.localValue_eq`).
-/

noncomputable section

open Set Topology Filter Function Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature
open TopComb.NormalFieldCuts

namespace TopComb.InvolutionInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section LinearAlgebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : E →L[ℝ] E}

/-- Two isomorphisms `j`, `j'` of the `(-1)`-eigenspace of `L` with `F` differ by an automorphism
of `F`. -/
theorem exists_det_ne_zero {j j' : E →L[ℝ] F} (hj : BijOn j {v | L v = -v} univ)
    (hj' : BijOn j' {v | L v = -v} univ) :
    ∃ B : F →L[ℝ] F, B.det ≠ 0 ∧ ∀ v, L v = -v → B (j v) = j' v := by
  let N : Submodule ℝ E := LinearMap.eqLocus (L : E →ₗ[ℝ] E) (-LinearMap.id)
  have hN (v) : v ∈ N ↔ L v = -v := Iff.rfl
  have key {i : E →L[ℝ] F} (hi : BijOn i {v | L v = -v} univ) :
      Bijective ((i : E →ₗ[ℝ] F).domRestrict N) :=
    ⟨fun v w h ↦ Subtype.ext (hi.injOn v.2 w.2 h), fun z ↦ by
      obtain ⟨v, hv, rfl⟩ := hi.surjOn (mem_univ z)
      exact ⟨⟨v, hv⟩, rfl⟩⟩
  let e := (LinearEquiv.ofBijective _ (key hj)).symm.trans (LinearEquiv.ofBijective _ (key hj'))
  refine ⟨LinearMap.toContinuousLinearMap e.toLinearMap, ?_, fun v hv ↦ ?_⟩
  · exact (LinearEquiv.isUnit_det' e).ne_zero
  · exact congrArg (LinearEquiv.ofBijective _ (key hj'))
      ((LinearEquiv.ofBijective _ (key hj)).symm_apply_apply ⟨v, hv⟩)

/-- **The two copies of the normal space**: maps `K`, `K'` to `F × F` with the values
`(j(D v), 0)`, `G(j'(D v), 0)` on the fixed vectors and `(0, j v)`, `G(0, j' v)` on the
`(-1)`-eigenvectors of an involution differ by an automorphism with a positive determinant. -/
theorem exists_det_pos {j j' : E →L[ℝ] F} (hL : ∀ v, L (L v) = v)
    (hj : BijOn j {v | L v = -v} univ) (hj' : BijOn j' {v | L v = -v} univ) {D : E →L[ℝ] E}
    (hD : ∀ v, L v = v → L (D v) = -D v) {G : F × F →L[ℝ] F × F} (hG : 0 < G.det)
    {K K' : E →L[ℝ] F × F} (h₁ : ∀ v, L v = v → K v = (j (D v), 0))
    (h₂ : ∀ v, L v = -v → K v = (0, j v)) (h₁' : ∀ v, L v = v → K' v = G (j' (D v), 0))
    (h₂' : ∀ v, L v = -v → K' v = G (0, j' v)) :
    ∃ A : F × F →L[ℝ] F × F, 0 < A.det ∧ K' = A ∘L K := by
  obtain ⟨B, hB, hBj⟩ := exists_det_ne_zero hj hj'
  refine ⟨G ∘L B.prodMap B, ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
  · change 0 < LinearMap.det ((G : F × F →ₗ[ℝ] F × F) ∘ₗ
      (B : F →ₗ[ℝ] F).prodMap (B : F →ₗ[ℝ] F))
    rw [LinearMap.det_comp, LinearMap.det_prodMap]
    exact mul_pos hG (mul_self_pos.2 hB)
  · have h₃ : v = (2⁻¹ : ℝ) • (v + L v) + (2⁻¹ : ℝ) • (v - L v) := by module
    have h₄ : L ((2⁻¹ : ℝ) • (v + L v)) = (2⁻¹ : ℝ) • (v + L v) := by
      rw [map_smul, map_add, hL, add_comm]
    have h₅ : L ((2⁻¹ : ℝ) • (v - L v)) = -((2⁻¹ : ℝ) • (v - L v)) := by
      rw [map_smul, map_sub, hL, ← smul_neg, neg_sub]
    rw [h₃, map_add, map_add, h₁' _ h₄, h₂' _ h₅]
    change _ = G (B.prodMap B (K _)) + G (B.prodMap B (K _))
    rw [h₁ _ h₄, h₂ _ h₅, ← hBj _ (hD _ h₄), ← hBj _ h₅]
    simp

end LinearAlgebra

section Charts

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The strict derivative of a `C¹`-map in the chart at an interior point. -/
theorem hasStrictFDerivAt_extChartAt {κ : M → F} {y : M} (hy : I.IsInteriorPoint y)
    (h : ContMDiffAt I 𝓘(ℝ, F) 1 κ y) :
    HasStrictFDerivAt (κ ∘ (extChartAt I y).symm) (mvfderiv I κ y : E →L[ℝ] F)
      (extChartAt I y y) := by
  have h₁ : range I ∈ 𝓝 (extChartAt I y y) := mem_interior_iff_mem_nhds.1 hy
  have h₂ : ContDiffAt ℝ 1 (κ ∘ (extChartAt I y).symm) (extChartAt I y y) :=
    (contMDiffAt_iff.1 h).2.contDiffAt h₁
  have h₃ : (mvfderiv I κ y : E →L[ℝ] F) =
      fderiv ℝ (κ ∘ (extChartAt I y).symm) (extChartAt I y y) := by
    ext v
    rw [← fderivWithin_of_mem_nhds h₁]
    exact congrArg (fun L : E →L[ℝ] F ↦ L v) (h.mdifferentiableAt one_ne_zero).mfderiv
  rw [h₃]
  exact h₂.hasStrictFDerivAt (h₂.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

/-- **Regular maps of a manifold with the same zero set and proportional derivatives**: near `y` no
map of the segment from `A ∘ κ` to `κ'` has further zeros. -/
theorem eventually_segment_of_mvfderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {κ κ' : M → F} {y : M} (hy : I.IsInteriorPoint y) (h : ContMDiffAt I 𝓘(ℝ, F) 1 κ y)
    (h' : ContMDiffAt I 𝓘(ℝ, F) 1 κ' y) {A : F →L[ℝ] F} (hA : 0 < A.det)
    (hd : (mvfderiv I κ' y : E →L[ℝ] F) = A ∘L (mvfderiv I κ y : E →L[ℝ] F))
    (hs : Surjective (mvfderiv I κ y)) (h₀ : κ y = 0) (hz : ∀ᶠ x in 𝓝 y, κ x = 0 → κ' x = 0) :
    ∀ᶠ x in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • A (κ x) + t • κ' x = 0 → κ x = 0 := by
  let φ := extChartAt I y
  have hAi (v : F) (hv : A v = 0) : v = 0 :=
    (A.toContinuousLinearEquivOfDetNeZero hA.ne').map_eq_zero_iff.1 hv
  have h₁ := A.hasStrictFDerivAt.comp _ (hasStrictFDerivAt_extChartAt hy h)
  have h₂ := hasStrictFDerivAt_extChartAt hy h'
  rw [hd] at h₂
  have hφ : φ.symm (φ y) = y := extChartAt_to_inv y
  have h₃ : (A ∘L (mvfderiv I κ y : E →L[ℝ] F)).range = ⊤ :=
    LinearMap.range_eq_top.2 (((A.toContinuousLinearEquivOfDetNeZero hA.ne').surjective).comp hs)
  have h₄ : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := continuousAt_extChartAt_symm (I := I) y
    rwa [ContinuousAt, hφ] at this
  have h₅ := eventually_segment_eq_zero h₁ h₂ h₃ (by simp [h₀])
    ((h₄.eventually hz).mono fun x hx h ↦ hx (hAi _ h))
  have h₆ := (continuousAt_extChartAt (I := I) y).eventually h₅
  filter_upwards [h₆, extChartAt_source_mem_nhds (I := I) y] with x hx hxs t ht hxt
  have h₇ : φ.symm (φ x) = x := φ.left_inv hxs
  have h₈ := hx t ht (by simpa only [comp_apply, φ, h₇] using hxt)
  exact hAi _ (by simpa only [comp_apply, φ, h₇] using h₈)

end Charts

section Coordinates

variable (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Normal coordinates** at a point `y` of the zero set `Y` of a normal field `ξ` on the fixed set
of the involution `T`. The space `ν_y = {v | dT(v) = -v}` is identified with `ℝʳ` by `frame`. On a
neighbourhood `dom` of `y` there are a retraction `retr` to `Y` and a map `coord` to `ℝʳ × ℝʳ` with
the zero set `Y`. The derivative of `coord` is `v ↦ D_y ξ(v)` on the tangent space
`{v | dT(v) = v}` of the fixed set, with values in the first copy of `ν_y`, and the identity of
`ν_y` with values in the second copy. So `T_yM = T_yY ⊕ ν_y ⊕ ν_y`. -/
structure NormalCoordinates (T : M → M) (ξ : ∀ x : M, TangentSpace I x) {Y : Set M} (r : ℕ)
    (y : Y) where
  /-- the neighbourhood of `y` -/
  dom : Set M
  isOpen_dom : IsOpen dom
  mem_dom : y.1 ∈ dom
  /-- the retraction to `Y` -/
  retr : C(dom, Y)
  retr_apply : ∀ (x : dom) (h : x.1 ∈ Y), retr x = ⟨x, h⟩
  /-- the coordinates normal to `Y` -/
  coord : M → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)
  continuousOn : ContinuousOn coord dom
  contMDiffAt : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) 1 coord y
  coord_eq_zero : ∀ x ∈ dom, coord x = 0 ↔ x ∈ Y
  /-- the isomorphism of `ν_y` with `ℝʳ` -/
  frame : E →L[ℝ] EuclideanSpace ℝ (Fin r)
  frame_bijOn : BijOn frame {v | (mfderiv I I T y v : E) = -v} univ
  deriv_fixed : ∀ v : E, (mfderiv I I T y v : E) = v →
    mvfderiv I coord y v = (frame (fieldDeriv I ξ y v), 0)
  deriv_normal : ∀ v : E, (mfderiv I I T y v : E) = -v → mvfderiv I coord y v = (0, frame v)

variable {I} {T : M → M} {ξ : ∀ x : M, TangentSpace I x} {Y : Set M} {r : ℕ} {y : Y}

namespace NormalCoordinates

/-- The coordinates as a map on the domain. -/
def coordMap (D : NormalCoordinates I T ξ r y) :
    C(D.dom, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :=
  ⟨D.dom.domRestrict D.coord, D.continuousOn.domRestrict⟩

theorem mem_of_coordMap (D : NormalCoordinates I T ξ r y) (x : D.dom) (h : D.coordMap x = 0) :
    x.1 ∈ Y := (D.coord_eq_zero x x.2).1 h

theorem singleton_subset (D : NormalCoordinates I T ξ r y) : ({y.1}ᶜ : Set M)ᶜ ⊆ D.dom := by
  rw [compl_compl, singleton_subset_iff]
  exact D.mem_dom

variable [T2Space M]

/-- **The product germ** `ρ^*α ⌣ κ^*Λ` of normal coordinates `(ρ, κ)`. -/
def germ (D : NormalCoordinates I T ξ r y) {d t n : ℕ} (h : d + t = n)
    (α : PairH ℝ Y {y}ᶜ d)
    (Λ : PairH ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) {0}ᶜ t) :
    PairH ℝ D.dom (trace D.dom {y.1}ᶜ) n :=
  germClass D.retr_apply D.mem_of_coordMap h α Λ

omit [T2Space M] in
/-- The derivative of normal coordinates of a transverse field is onto. -/
theorem surjective_mvfderiv (D : NormalCoordinates I T ξ r y) (hξ : IsTransverseField I T ξ)
    (hy : y.1 ∈ zeroSet I T ξ) : Surjective (mvfderiv I D.coord y) := by
  rintro ⟨a, b⟩
  obtain ⟨w, hw, rfl⟩ := D.frame_bijOn.surjOn (mem_univ b)
  obtain ⟨w', hw', rfl⟩ := D.frame_bijOn.surjOn (mem_univ a)
  obtain ⟨v, hv, rfl⟩ := hξ y hy w' hw'
  let v' : E := v
  refine ⟨v' + w, (map_add _ _ _).trans ?_⟩
  rw [D.deriv_fixed v hv, D.deriv_normal w hw, Prod.mk_add_mk, add_zero, zero_add]

variable [FiniteDimensional ℝ E]

/-- **The local value does not depend on the normal coordinates.** Let `D` be normal coordinates at
`y`, and let `ρ'`, `κ'` be a retraction and a map with the zero set `Y` near `y` whose derivative is
that of normal coordinates, up to an automorphism `G` of `ℝʳ × ℝʳ` with a positive determinant. Then
the values of `ρ^*α ⌣ κ^*Λ` and `ρ'^*α ⌣ κ'^*Λ` at `y` are equal. -/
theorem localValue_eq_of_deriv (D : NormalCoordinates I T ξ r y) (hI : I.IsInteriorPoint y.1)
    {G₀ : Type} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [ChartedSpace G₀ Y]
    (hξ : IsTransverseField I T ξ) (hy : y.1 ∈ zeroSet I T ξ)
    (hT : ∀ v : E, (mfderiv I I T y (mfderiv I I T y v : E) : E) = v)
    (hν : ∀ v : E, (mfderiv I I T y v : E) = v →
      (mfderiv I I T y (fieldDeriv I ξ y v) : E) = -(fieldDeriv I ξ y v : E))
    {O : Set M} (hO : IsOpen O) (hyO : ({y.1}ᶜ : Set M)ᶜ ⊆ O) {ρ : C(O, Y)}
    {κ : M → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)} {κ' : C(O, _)}
    (hκκ : ∀ x : O, κ' x = κ x) (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩)
    (hκ₀ : ∀ x : O, κ' x = 0 ↔ x.1 ∈ Y)
    (hκ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) 1 κ y)
    {G : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) →L[ℝ]
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)} (hG : 0 < G.det)
    {j : E →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hj : BijOn j {v | (mfderiv I I T y v : E) = -v} univ)
    (h₁ : ∀ v : E, (mfderiv I I T y v : E) = v →
      mvfderiv I κ y v = G (j (fieldDeriv I ξ y v), 0))
    (h₂ : ∀ v : E, (mfderiv I I T y v : E) = -v → mvfderiv I κ y v = G (0, j v))
    {B : Set M} {n d t : ℕ} (μ : PairH ℝ M B n →ₗ[ℝ] ℝ) (hB : B ⊆ {y.1}ᶜ) (h : d + t = n)
    (α : PairH ℝ Y {y}ᶜ d)
    (Λ : PairH ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) {0}ᶜ t) :
    localValue μ hB isOpen_compl_singleton D.isOpen_dom D.singleton_subset (D.germ h α Λ) =
      localValue μ hB isOpen_compl_singleton hO hyO
        (germClass hρ (fun x ↦ (hκ₀ x).1) h α Λ) := by
  have hyO' : y.1 ∈ O := by rwa [compl_compl, singleton_subset_iff] at hyO
  let L : E →L[ℝ] E := mfderiv I I T y
  let K : E →L[ℝ] EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) := mvfderiv I D.coord y
  let K' : E →L[ℝ] EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) := mvfderiv I κ y
  obtain ⟨A, hA, hKA⟩ := exists_det_pos (L := L) (K := K) (K' := K') hT D.frame_bijOn hj hν hG
    D.deriv_fixed D.deriv_normal h₁ h₂
  have hz : ∀ᶠ x in 𝓝 y.1, D.coord x = 0 → κ x = 0 := by
    filter_upwards [D.isOpen_dom.mem_nhds D.mem_dom, hO.mem_nhds hyO'] with x hx hx' h
    rw [← hκκ ⟨x, hx'⟩, hκ₀]
    exact (D.coord_eq_zero x hx).1 h
  have hs := eventually_segment_of_mvfderiv hI D.contMDiffAt hκ hA hKA
    (D.surjective_mvfderiv hξ hy) ((D.coord_eq_zero y D.mem_dom).2 y.2) hz
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hs
  refine localValue_germClass_eq (G := G₀) D.isOpen_dom hO D.mem_dom hyO' D.retr_apply
    D.mem_of_coordMap hρ (fun x ↦ (hκ₀ x).1) hA hWo hyW (fun x hx hx' hxW s hs hsx ↦ ?_) μ hB h _ _
    α Λ
  rw [hκκ] at hsx
  exact (D.coord_eq_zero x hx).1 (hW x hxW s hs hsx)

end NormalCoordinates

end Coordinates

end TopComb.InvolutionInvariant
