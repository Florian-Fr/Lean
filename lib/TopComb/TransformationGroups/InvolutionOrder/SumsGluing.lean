module

public import TopComb.TransformationGroups.InvolutionOrder.SumsData
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section

/-!
# The pieces of a connected sum and maps out of it

* `TopComb.IsSumGluing φ₁ φ₂ j₁ j₂`: the manifold `S` is the union of `j₁(S₁ ∖ φ₁(0))` and
  `j₂(S₂ ∖ φ₂(0))`, glued along the punctured charts by the inversion;
* `TopComb.IsSumGluing.exists_glue`: maps on `S₁` and `S₂` without the open unit balls that agree
  on the unit spheres define a map on `S`;
* `TopComb.IsAdaptedChart.exists_fill`: a map `w : S → ℝⁿ` that extends the inversion on the unit
  sphere of an adapted chart, such that `ℓ(w(y))` is a positive multiple of `γ(y)`.
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution (inversion)

section Gluing

variable {n : ℕ} {S₁ S₂ S : Type*} [TopologicalSpace S₁] [ChartedSpace (Euc n) S₁]
  [TopologicalSpace S₂] [ChartedSpace (Euc n) S₂] [TopologicalSpace S] [ChartedSpace (Euc n) S]

/-- **Gluing data of a connected sum** along charts `φ₁`, `φ₂`: local diffeomorphisms `j₁`, `j₂` of
`S₁ ∖ φ₁(0)`, `S₂ ∖ φ₂(0)` onto open sets that cover `S`, with `j₁(φ₁(v)) = j₂(φ₂(v'))` for `v ≠ 0`
and its image `v'` under the inversion, and no other identifications. -/
structure IsSumGluing (φ₁ : Euc n → S₁) (φ₂ : Euc n → S₂) (j₁ : S₁ → S) (j₂ : S₂ → S) : Prop where
  isLocalDiffeomorph₁ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ₁
  isLocalDiffeomorph₂ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ₂
  injective₁ : Function.Injective φ₁
  injective₂ : Function.Injective φ₂
  isLocalDiffeomorphAt₁ : ∀ x ≠ φ₁ 0, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j₁ x
  isLocalDiffeomorphAt₂ : ∀ y ≠ φ₂ 0, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j₂ y
  injOn₁ : InjOn j₁ {φ₁ 0}ᶜ
  injOn₂ : InjOn j₂ {φ₂ 0}ᶜ
  glue : ∀ v, v ≠ 0 → j₁ (φ₁ v) = j₂ (φ₂ (inversion n v))
  exists_of_eq : ∀ x y, x ≠ φ₁ 0 → y ≠ φ₂ 0 → j₁ x = j₂ y →
    ∃ v, v ≠ 0 ∧ φ₁ v = x ∧ φ₂ (inversion n v) = y
  union_eq_univ : j₁ '' {φ₁ 0}ᶜ ∪ j₂ '' {φ₂ 0}ᶜ = univ

/-- The complement of the image of the open unit ball. -/
def ballCompl {S : Type*} (φ : Euc n → S) : Set S := (φ '' ball 0 1)ᶜ

theorem mem_ballCompl_of_le {S : Type*} {φ : Euc n → S} (hφ : Function.Injective φ) {v : Euc n}
    (hv : 1 ≤ ‖v‖) : φ v ∈ ballCompl φ := by
  rintro ⟨u, hu, h⟩
  rw [hφ h, mem_ball_zero_iff] at hu
  exact absurd hu (not_lt.2 hv)

theorem ne_of_mem_ballCompl {S : Type*} {φ : Euc n → S} {x : S} (hx : x ∈ ballCompl φ) :
    x ≠ φ 0 := by
  rintro rfl
  exact hx ⟨0, mem_ball_self one_pos, rfl⟩

theorem isClosed_ballCompl {φ : Euc n → S} (hφ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ φ) :
    IsClosed (ballCompl φ) :=
  (hφ.isOpenMap _ isOpen_ball).isClosed_compl

namespace IsSumGluing

variable {φ₁ : Euc n → S₁} {φ₂ : Euc n → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}

/-- The roles of the two summands can be exchanged. -/
theorem symm (h : IsSumGluing φ₁ φ₂ j₁ j₂) : IsSumGluing φ₂ φ₁ j₂ j₁ where
  isLocalDiffeomorph₁ := h.isLocalDiffeomorph₂
  isLocalDiffeomorph₂ := h.isLocalDiffeomorph₁
  injective₁ := h.injective₂
  injective₂ := h.injective₁
  isLocalDiffeomorphAt₁ := h.isLocalDiffeomorphAt₂
  isLocalDiffeomorphAt₂ := h.isLocalDiffeomorphAt₁
  injOn₁ := h.injOn₂
  injOn₂ := h.injOn₁
  glue v hv := by rw [h.glue _ (inversion_ne_zero hv), inversion_inversion]
  exists_of_eq y x hy hx hyx := by
    obtain ⟨v, hv, h₁, h₂⟩ := h.exists_of_eq x y hx hy hyx.symm
    exact ⟨inversion n v, inversion_ne_zero hv, h₂, by rw [inversion_inversion, h₁]⟩
  union_eq_univ := by rw [union_comm, h.union_eq_univ]

variable (h : IsSumGluing φ₁ φ₂ j₁ j₂)

include h

theorem isOpenEmbedding₁ : IsOpenEmbedding φ₁ :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph₁.contMDiff.continuous h.injective₁
    h.isLocalDiffeomorph₁.isOpenMap

theorem continuousOn₁ : ContinuousOn j₁ (ballCompl φ₁) := fun _ hx =>
  (h.isLocalDiffeomorphAt₁ _ (ne_of_mem_ballCompl hx)).contMDiffAt.continuousAt.continuousWithinAt

theorem mem_image₂_of_notMem {x : S₁} (hx : x ≠ φ₁ 0) (hx' : x ∉ ballCompl φ₁) :
    j₁ x ∈ j₂ '' ballCompl φ₂ := by
  obtain ⟨v, hv, rfl⟩ := not_not.1 hx'
  have hv0 : v ≠ 0 := fun h0 => hx (h0 ▸ rfl)
  refine ⟨_, mem_ballCompl_of_le h.injective₂ ?_, (h.glue v hv0).symm⟩
  rw [norm_inversion]
  exact (one_le_inv₀ (norm_pos_iff.2 hv0)).2 (mem_ball_zero_iff.1 hv).le

/-- The two pieces cover `S`. -/
theorem image_union_image : j₁ '' ballCompl φ₁ ∪ j₂ '' ballCompl φ₂ = univ := by
  refine eq_univ_of_forall fun s => ?_
  rcases h.union_eq_univ.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · by_cases hx' : x ∈ ballCompl φ₁
    · exact Or.inl ⟨x, hx', rfl⟩
    · exact Or.inr (h.mem_image₂_of_notMem hx hx')
  · by_cases hy' : y ∈ ballCompl φ₂
    · exact Or.inr ⟨y, hy', rfl⟩
    · exact Or.inl (h.symm.mem_image₂_of_notMem hy hy')

/-- The two pieces meet in the unit sphere. -/
theorem exists_of_eq_of_mem {x : S₁} {y : S₂} (hx : x ∈ ballCompl φ₁) (hy : y ∈ ballCompl φ₂)
    (hxy : j₁ x = j₂ y) : ∃ v, ‖v‖ = 1 ∧ φ₁ v = x ∧ φ₂ (inversion n v) = y := by
  obtain ⟨v, hv, rfl, rfl⟩ :=
    h.exists_of_eq x y (ne_of_mem_ballCompl hx) (ne_of_mem_ballCompl hy) hxy
  refine ⟨v, le_antisymm ?_ ?_, rfl, rfl⟩
  · by_contra h1
    refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_inversion]
    exact inv_lt_one_of_one_lt₀ (not_le.1 h1)
  · by_contra h1
    exact hx ⟨_, mem_ball_zero_iff.2 (not_le.1 h1), rfl⟩

variable [CompactSpace S₁] [T2Space S]

theorem isClosed_image₁ : IsClosed (j₁ '' ballCompl φ₁) :=
  ((isClosed_ballCompl h.isLocalDiffeomorph₁).isCompact.image_of_continuousOn
    h.continuousOn₁).isClosed

/-- **Maps on a connected sum** are given by maps on the two pieces that agree on the unit
sphere. -/
theorem exists_glue [CompactSpace S₂] {Y : Type*} [TopologicalSpace Y] {f₁ : S₁ → Y} {f₂ : S₂ → Y}
    (h₁ : ContinuousOn f₁ (ballCompl φ₁)) (h₂ : ContinuousOn f₂ (ballCompl φ₂))
    (hf : ∀ v, ‖v‖ = 1 → f₁ (φ₁ v) = f₂ (φ₂ (inversion n v))) :
    ∃ f : C(S, Y), (∀ x ∈ ballCompl φ₁, f (j₁ x) = f₁ x) ∧
      ∀ y ∈ ballCompl φ₂, f (j₂ y) = f₂ y := by
  have : CompactSpace (ballCompl φ₁) :=
    isCompact_iff_compactSpace.1 (isClosed_ballCompl h.isLocalDiffeomorph₁).isCompact
  have : CompactSpace (ballCompl φ₂) :=
    isCompact_iff_compactSpace.1 (isClosed_ballCompl h.isLocalDiffeomorph₂).isCompact
  let π : ballCompl φ₁ ⊕ ballCompl φ₂ → S := Sum.elim (fun x => j₁ x) fun y => j₂ y
  have hπ : Continuous π := (h.continuousOn₁.domRestrict).sumElim h.symm.continuousOn₁.domRestrict
  have hs : Function.Surjective π := fun s => by
    rcases h.image_union_image.ge (mem_univ s) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
  have hq : IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hs
  let g : C(ballCompl φ₁ ⊕ ballCompl φ₂, Y) :=
    ⟨Sum.elim (fun x => f₁ x) fun y => f₂ y, h₁.domRestrict.sumElim h₂.domRestrict⟩
  have hm : ∀ (x : ballCompl φ₁) (y : ballCompl φ₂), j₁ x = j₂ y → f₁ x = f₂ y := fun x y hxy => by
    obtain ⟨v, hv, hx, hy⟩ := h.exists_of_eq_of_mem x.2 y.2 hxy
    rw [← hx, ← hy, hf v hv]
  have hg : ∀ a b, π a = π b → g a = g b := by
    rintro (x | y) (x' | y') hab
    · exact congrArg f₁ (h.injOn₁ (ne_of_mem_ballCompl x.2) (ne_of_mem_ballCompl x'.2) hab)
    · exact hm x y' hab
    · exact (hm x' y hab.symm).symm
    · exact congrArg f₂ (h.injOn₂ (ne_of_mem_ballCompl y.2) (ne_of_mem_ballCompl y'.2) hab)
  refine ⟨hq.lift (f := ⟨π, hπ⟩) g hg, fun x hx => ?_, fun y hy => ?_⟩
  · exact DFunLike.congr_fun (hq.lift_comp (f := ⟨π, hπ⟩) g hg) (Sum.inl ⟨x, hx⟩)
  · exact DFunLike.congr_fun (hq.lift_comp (f := ⟨π, hπ⟩) g hg) (Sum.inr ⟨y, hy⟩)

end IsSumGluing

end Gluing

/-! ### Adapted charts -/

section Adapted

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc n) S] {γ : S → ℂ}
  {ℓ : Euc n →L[ℝ] ℂ} {φ : Euc n → S}

theorem IsAdaptedChart.isOpenEmbedding (h : IsAdaptedChart γ ℓ φ) : IsOpenEmbedding φ :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

/-- The inversion and a linear function that does not depend on the first coordinate. -/
theorem map_inversion (hℓ : ∀ v, ℓ (reflectFirst n v) = ℓ v) (v : Euc n) :
    ℓ (inversion n v) = (‖v‖ ^ 2)⁻¹ • ℓ v := by
  rw [inversion_eq, map_smul, hℓ]

/-- **Filling an adapted chart**: a map `w` of `S` to `ℝⁿ` that is the inversion on the unit sphere
of the chart `φ`, such that `ℓ(w(y))` is a positive multiple of `γ(y)` for all `y`. -/
theorem IsAdaptedChart.exists_fill [T2Space S] [CompactSpace S] (hγ : Continuous γ)
    (h : IsAdaptedChart γ ℓ φ) (hℓ : Function.Surjective ℓ)
    (hℓ' : ∀ v, ℓ (reflectFirst n v) = ℓ v) :
    ∃ w : C(S, Euc n), (∀ v, ‖v‖ = 1 → w (φ v) = inversion n v) ∧
      ∀ y, ∃ c : ℝ, 0 < c ∧ ℓ (w y) = c * γ y := by
  obtain ⟨r, hr, hr0, hφ⟩ := h.exists_factor
  have : TietzeExtension (Euc n) := TietzeExtension.of_tvs ℝ
  let i : sphere (0 : Euc n) 1 → S := fun v => φ v
  have hi : IsClosedEmbedding i :=
    (h.isOpenEmbedding.continuous.comp continuous_subtype_val).isClosedEmbedding
      (h.injective.comp Subtype.val_injective)
  have hinv : Continuous fun v : sphere (0 : Euc n) 1 => inversion n v :=
    continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (f := Subtype.val)
      (contDiffAt_inversion (ne_zero_of_mem_unit_sphere v)).continuousAt
      continuous_subtype_val.continuousAt
  obtain ⟨e, he⟩ := ContinuousMap.exists_extension' hi ⟨_, hinv⟩
  obtain ⟨d, hd⟩ := ContinuousMap.exists_extension' hi
    ⟨fun v : sphere (0 : Euc n) 1 => -Real.log (r v),
      ((hr.continuous.comp continuous_subtype_val).log fun v => (hr0 _).ne').neg⟩
  obtain ⟨R, hR⟩ := (ℓ : Euc n →ₗ[ℝ] ℂ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hℓ)
  have hR' : ∀ z, ℓ (R z) = z := fun z => LinearMap.congr_fun hR z
  have hRc : Continuous R := R.continuous_of_finiteDimensional
  refine ⟨⟨fun y => e y + R (Real.exp (d y) * γ y - ℓ (e y)), by fun_prop⟩, fun v hv => ?_,
    fun y => ⟨Real.exp (d y), Real.exp_pos _, ?_⟩⟩
  · let v' : sphere (0 : Euc n) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    have h1 : e (φ v) = inversion n v := congrFun he v'
    have h2 : d (φ v) = -Real.log (r v) := congrFun hd v'
    change e (φ v) + R (Real.exp (d (φ v)) * γ (φ v) - ℓ (e (φ v))) = _
    rw [h1, h2, Real.exp_neg, Real.exp_log (hr0 v), hφ, map_inversion hℓ', hv, one_pow, inv_one,
      one_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hr0 v).ne', Complex.ofReal_one,
      one_mul, sub_self, map_zero, add_zero]
  · change ℓ (e y + R _) = _
    rw [map_add, hR', add_sub_cancel]

end Adapted

end TopComb
