module

public import TopComb.InvolutionInvariant.InducedOrientations
public import TopComb.NormalFieldCuts.IndexDecomposition

@[expose] public section

/-!
# Normal coordinates from a tube

Let `f` be an adapted function of a transverse normal field `η` on the fixed set of `S`, with a tube
of the zeros `Y` of `η` in which `4f = |w|² - |u|²` and `S` exchanges `u` and `w`. Near a point
`y ∈ Y` the maps `u + w` and `w - u` are normal coordinates, up to an automorphism of `ℝ^q` with a
positive determinant (`TopComb.InvolutionInvariant.exists_normalCoordinates`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes
open scoped InnerProductSpace

namespace TopComb.InvolutionInvariant

section LinearAlgebra

/-- An endomorphism `A` with `Q(Ax, x) > 0` for a positive definite form `Q` has a positive
determinant. -/
theorem det_pos_of_form {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (hQ : ∀ x, x ≠ 0 → 0 < Q x x) {A : G →L[ℝ] G}
    [FiniteDimensional ℝ G] (hA : ∀ x, x ≠ 0 → 0 < Q (A x) x) : 0 < A.det := by
  let B (t : ℝ) : G →L[ℝ] G := t • A + (1 - t) • .id ℝ G
  have hB : Continuous fun t ↦ (B t).det := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h₀ : (B 0).det = 1 := by simp [B, ContinuousLinearMap.det]
  have h₁ : B 1 = A := by simp [B]
  by_contra h
  rw [not_lt, ← h₁] at h
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc' zero_le_one hB.continuousOn
    ⟨h, h₀.symm ▸ zero_le_one⟩
  obtain ⟨x, hx₀, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero (f := (B t : G →ₗ[ℝ] G)) ht₀).ne'
  have h₂ : t • A x + (1 - t) • x = 0 := hx₀
  have h₃ := congrArg (fun z ↦ Q z x) h₂
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply] at h₃
  nlinarith [hQ x hx, hA x hx, ht.1, ht.2, mul_nonneg ht.1 (hA x hx).le,
    mul_nonneg (sub_nonneg.2 ht.2) (hQ x hx).le]

variable {E V V₁ F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The two families of normal vectors in a tube.** Let `D` map the fixed vectors of `L` onto the
`(-1)`-eigenvectors, and let `⟨w v, w b⟩ = ⟨k(D v), k b⟩` for fixed `v` and `(-1)`-eigenvectors `b`,
with `k` injective on the latter. Then `w v` and `w(D v)` differ, in coordinates `j`, by an
automorphism with a positive determinant. -/
theorem exists_det_pos_of_inner {L D : E →L[ℝ] E} {w : E →L[ℝ] V} {k : E →L[ℝ] V₁} {j : V →L[ℝ] F}
    {R : Submodule ℝ V} (hD : ∀ v, L v = v → L (D v) = -D v)
    (hDs : ∀ b, L b = -b → ∃ v, L v = v ∧ D v = b)
    (hk : ∀ b, L b = -b → k b = 0 → b = 0)
    (h : ∀ v b, L v = v → L b = -b → ⟪w v, w b⟫_ℝ = ⟪k (D v), k b⟫_ℝ) (hR : ∀ v, w v ∈ R)
    (hj : ∀ a ∈ R, j a = 0 → a = 0)
    (hN : finrank ℝ (LinearMap.eqLocus (L : E →ₗ[ℝ] E) (-LinearMap.id)) = finrank ℝ F) :
    BijOn (j ∘L w) {v | L v = -v} univ ∧ ∃ A : F →L[ℝ] F, 0 < A.det ∧
      ∀ v, L v = v → j (w v) = A (j (w (D v))) := by
  let N : Submodule ℝ E := LinearMap.eqLocus (L : E →ₗ[ℝ] E) (-LinearMap.id)
  let P : Submodule ℝ E := LinearMap.eqLocus (L : E →ₗ[ℝ] E) LinearMap.id
  have hw (b : E) (hb : L b = -b) (h₀ : w b = 0) : b = 0 := by
    obtain ⟨v, hv, rfl⟩ := hDs b hb
    have h₁ := h v (D v) hv hb
    rw [h₀, inner_zero_right] at h₁
    exact hk _ hb (inner_self_eq_zero.1 h₁.symm)
  let φ : N →ₗ[ℝ] F := ((j ∘L w : E →L[ℝ] F) : E →ₗ[ℝ] F).domRestrict N
  have hφ : Injective φ := (injective_iff_map_eq_zero φ).2 fun b hb ↦
    Subtype.ext (hw b b.2 (hj _ (hR _) hb))
  have hφs : Surjective φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hN).1 hφ
  have hφ₀ (b : N) (hb : φ b ≠ 0) : (b : E) ≠ 0 := fun h ↦
    hb ((congrArg φ (Subtype.ext h : b = 0)).trans (map_zero φ))
  let e : N ≃ₗ[ℝ] F := LinearEquiv.ofBijective φ ⟨hφ, hφs⟩
  have he (b : N) : e b = j (w b) := rfl
  refine ⟨⟨fun _ _ ↦ mem_univ _, fun a ha b hb hab ↦
    congrArg Subtype.val (@hφ ⟨a, ha⟩ ⟨b, hb⟩ hab), fun x _ ↦ ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := hφs x
    exact ⟨b, b.2, hb⟩
  -- a linear section of `D`
  let D' : P →ₗ[ℝ] N := ((D : E →ₗ[ℝ] E).domRestrict P).codRestrict N fun v ↦ hD v v.2
  obtain ⟨s, hs⟩ := D'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun b ↦ by
    obtain ⟨v, hv, h⟩ := hDs b b.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩)
  have hs' (b : N) : D (s b) = b := congrArg Subtype.val (LinearMap.congr_fun hs b)
  -- the values `w v` depend only on `D v`
  have hjw (a : E) : ∃ b : N, w b = w a := by
    obtain ⟨b, hb⟩ := hφs (j (w a))
    refine ⟨b, sub_eq_zero.1 (hj _ (R.sub_mem (hR _) (hR _)) ?_)⟩
    rw [map_sub, sub_eq_zero]
    exact hb
  have h₀ (v : E) (hv : L v = v) (hDv : D v = 0) : w v = 0 := by
    obtain ⟨b, hb⟩ := hjw v
    have h₁ := h v b hv b.2
    rw [hDv, map_zero, inner_zero_left, hb] at h₁
    exact inner_self_eq_zero.1 h₁
  let A : F →ₗ[ℝ] F := ((j ∘L w : E →L[ℝ] F) : E →ₗ[ℝ] F) ∘ₗ P.subtype ∘ₗ s ∘ₗ e.symm.toLinearMap
  have hA (b : N) : A (j (w b)) = j (w (s b)) := by
    change j (w (s (e.symm (e b)))) = _
    rw [e.symm_apply_apply]
  refine ⟨LinearMap.toContinuousLinearMap A, ?_, fun v hv ↦ ?_⟩
  · let W : F →ₗ[ℝ] V := (w : E →ₗ[ℝ] V) ∘ₗ N.subtype ∘ₗ e.symm.toLinearMap
    have hW (b : N) : W (j (w b)) = w b := by
      change w (e.symm (e b)) = _
      rw [e.symm_apply_apply]
    refine det_pos_of_form ((innerₗ V).compl₁₂ W W) (fun x hx ↦ ?_) fun x hx ↦ ?_
    all_goals obtain ⟨b, rfl⟩ := hφs x
    all_goals have hb : (b : E) ≠ 0 := hφ₀ b hx
    · change 0 < ⟪W (j (w b)), W (j (w b))⟫_ℝ
      rw [hW]
      exact real_inner_self_pos.2 fun h ↦ hb (hw b b.2 h)
    · change 0 < ⟪W (A (j (w b))), W (j (w b))⟫_ℝ
      obtain ⟨b₁, hb₁⟩ := hjw (s b)
      rw [hA, ← hb₁, hW, hW, hb₁, h _ _ (s b).2 b.2, hs']
      exact real_inner_self_pos.2 fun h ↦ hb (hk b b.2 h)
  · have h₁ := h₀ (v - s ⟨D v, hD v hv⟩) (by rw [map_sub, hv]; exact congrArg _ (s _).2)
      (by rw [map_sub, hs', sub_self])
    rw [map_sub, sub_eq_zero] at h₁
    exact (congrArg j h₁).trans (hA ⟨D v, hD v hv⟩).symm

end LinearAlgebra

section Curves

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- **Curves in a manifold** with a given direction `v` at an interior point `y`. -/
theorem exists_curve {y : X} (hy : I.IsInteriorPoint y) (v : E) :
    ∃ γ : ℝ → X, Tendsto γ (𝓝 0) (𝓝 y) ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {g : X → V}, ContMDiffAt I 𝓘(ℝ, V) 1 g y → g y = 0 →
        Tendsto (fun t : ℝ ↦ t⁻¹ • g (γ t)) (𝓝[≠] 0) (𝓝 (mvfderiv I g y v)) := by
  let a (t : ℝ) : E := extChartAt I y y + t • v
  have ha : HasDerivAt a v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (extChartAt I y y)
    rwa [one_smul] at h
  have ha₀ : a 0 = extChartAt I y y := by simp [a]
  refine ⟨(extChartAt I y).symm ∘ a, ?_, fun {V} _ _ {g} hg hg₀ ↦ ?_⟩
  · have h := (continuousAt_extChartAt_symm (I := I) y).tendsto.comp
      (ha₀ ▸ ha.continuousAt.tendsto : Tendsto a (𝓝 0) (𝓝 (extChartAt I y y)))
    rwa [extChartAt_to_inv] at h
  · have h₁ := (hasStrictFDerivAt_extChartAt hy hg).hasFDerivAt
    rw [← ha₀] at h₁
    have h₂ := (hasDerivAt_iff_tendsto_slope_zero.1 (h₁.comp_hasDerivAt 0 ha))
    refine h₂.congr fun t ↦ ?_
    simp only [comp_apply, zero_add, ha₀, extChartAt_to_inv, hg₀, sub_zero]

/-- **The derivative of a section** of the images of idempotent maps at a zero. -/
theorem apply_mvfderiv_of_forall {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {y : X}
    (hy : I.IsInteriorPoint y) {g : X → V} (hg : ContMDiffAt I 𝓘(ℝ, V) 1 g y) (hg₀ : g y = 0)
    {P : X → V →L[ℝ] V} (hP : ContinuousAt P y) (h : ∀ᶠ x in 𝓝 y, P x (g x) = g x) (v : E) :
    P y (mvfderiv I g y v) = mvfderiv I g y v := by
  obtain ⟨γ, hγ, H⟩ := exists_curve hy v
  have h₁ := H hg hg₀
  have hγ' := hγ.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h₂ : Tendsto (fun t ↦ P (γ t)) (𝓝[≠] 0) (𝓝 (P y)) := hP.tendsto.comp hγ'
  have h₃ := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.tendsto
    (P y, mvfderiv I g y v)).comp (h₂.prodMk_nhds h₁)
  refine tendsto_nhds_unique (h₃.congr' ?_) h₁
  filter_upwards [hγ'.eventually h] with t ht
  rw [comp_apply, map_smul, ht]

/-- **Two normal forms of one function**: if `4⟨h, k⟩ = |w|² - |u|²` near a common zero `y` of the
four maps, then the same equation holds for the derivatives. -/
theorem inner_mvfderiv_eq {V V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] {y : X} (hy : I.IsInteriorPoint y)
    {u w : X → V} {h k : X → V₁} (hu : ContMDiffAt I 𝓘(ℝ, V) 1 u y) (hu₀ : u y = 0)
    (hw : ContMDiffAt I 𝓘(ℝ, V) 1 w y) (hw₀ : w y = 0) (hh : ContMDiffAt I 𝓘(ℝ, V₁) 1 h y)
    (hh₀ : h y = 0) (hk : ContMDiffAt I 𝓘(ℝ, V₁) 1 k y) (hk₀ : k y = 0)
    (H : ∀ᶠ x in 𝓝 y, 4 * ⟪h x, k x⟫_ℝ = ⟪w x, w x⟫_ℝ - ⟪u x, u x⟫_ℝ) (v : E) :
    4 * ⟪mvfderiv I h y v, mvfderiv I k y v⟫_ℝ =
      ⟪mvfderiv I w y v, mvfderiv I w y v⟫_ℝ - ⟪mvfderiv I u y v, mvfderiv I u y v⟫_ℝ := by
  obtain ⟨γ, hγ, Hγ⟩ := exists_curve hy v
  have h₁ := Hγ hu hu₀
  have h₂ := Hγ hw hw₀
  refine tendsto_nhds_unique (((Hγ hh hh₀).inner (𝕜 := ℝ) (Hγ hk hk₀)).const_mul 4)
    (((h₂.inner (𝕜 := ℝ) h₂).sub (h₁.inner (𝕜 := ℝ) h₁)).congr' ?_)
  filter_upwards [(hγ.mono_left nhdsWithin_le_nhds).eventually H] with t ht
  simp only [real_inner_smul_left, real_inner_smul_right]
  linear_combination (-(t⁻¹ * t⁻¹)) * ht

end Curves

section Tubes

/-- **Coordinates of the images** of a family `P` of idempotent maps near a point `z`. -/
theorem exists_fibre_coordinates {Z V : Type} [TopologicalSpace Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : C(Z, V →L[ℝ] V)) (z : Z)
    (hP : ∀ v, P z (P z v) = P z v) {q : ℕ} (hq : finrank ℝ (P z : V →ₗ[ℝ] V).range = q) :
    ∃ (j : V →L[ℝ] EuclideanSpace ℝ (Fin q)) (κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V) (U : Set Z),
      (∀ v, κ (j v) = P z v) ∧ Injective κ ∧ (∀ x, P z (κ x) = κ x) ∧ IsOpen U ∧ z ∈ U ∧
        ∀ z' ∈ U, ‖P z' - P z‖ < 1 / 2 ∧ ∀ v, P z' v = v → j v = 0 → v = 0 := by
  obtain ⟨e⟩ : Nonempty ((P z : V →ₗ[ℝ] V).range ≃L[ℝ] EuclideanSpace ℝ (Fin q)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hq, finrank_euclideanSpace_fin])⟩
  let j : V →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (e : _ →L[ℝ] _) ∘L (P z).codRestrict _ fun v ↦ LinearMap.mem_range_self _ v
  let κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V := (P z : V →ₗ[ℝ] V).range.subtypeL ∘L
    (e.symm : _ →L[ℝ] (P z : V →ₗ[ℝ] V).range)
  have hκ (v) : κ (j v) = P z v := by
    change ((e.symm (e _) : (P z : V →ₗ[ℝ] V).range) : V) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨j, κ, {z' | ‖P z' - P z‖ < 1 / 2}, hκ, Subtype.val_injective.comp e.symm.injective,
    fun x ↦ ?_, isOpen_lt (by fun_prop) continuous_const, by simp,
    fun z' hz' ↦ ⟨hz', fun v hv h ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := (e.symm x).2
    change P z (e.symm x : V) = (e.symm x : V)
    rw [← hw]
    exact hP w
  · have h₁ : P z v = 0 := by rw [← hκ, h, map_zero]
    have h₂ : (P z' - P z) v = v := by rw [sub_apply, hv, h₁, sub_zero]
    have h₃ := (P z' - P z).le_opNorm v
    rw [h₂] at h₃
    have h₄ : ‖P z' - P z‖ < 1 / 2 := hz'
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))

/-- The automorphism `(a, b) ↦ (A⁻¹(a + b), b - a)`. -/
theorem exists_sumDiff {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {A : F →L[ℝ] F} (hA : 0 < A.det) :
    ∃ (B : F →L[ℝ] F) (L : F × F →L[ℝ] F × F), (∀ x, B (A x) = x) ∧ (∀ x, B x = 0 → x = 0) ∧
      0 < L.det ∧ ∀ a b, L (a, b) = (B (a + b), b - a) := by
  let e := A.toContinuousLinearEquivOfDetNeZero hA.ne'
  let B : F →L[ℝ] F := e.symm
  have hBA (x) : B (A x) = x := e.symm_apply_apply x
  have hAB (x) : A (B x) = x := e.apply_symm_apply x
  have hB : 0 < B.det := by
    have h : B.det * A.det = 1 := by
      change LinearMap.det (B : F →ₗ[ℝ] F) * LinearMap.det (A : F →ₗ[ℝ] F) = 1
      rw [← LinearMap.det_comp, show (B : F →ₗ[ℝ] F) ∘ₗ (A : F →ₗ[ℝ] F) = .id from
        LinearMap.ext hBA, LinearMap.det_id]
    exact pos_of_mul_pos_left (h.symm ▸ one_pos) hA.le
  let D : F × F →L[ℝ] F × F := 
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).prod
      (ContinuousLinearMap.snd ℝ F F - ContinuousLinearMap.fst ℝ F F)
  have hx (x : F × F) (hx : x ≠ 0) : 0 < ⟪x.1, x.1⟫_ℝ + ⟪x.2, x.2⟫_ℝ := by
    have h₁ := real_inner_self_nonneg (x := x.1)
    have h₂ := real_inner_self_nonneg (x := x.2)
    refine (add_nonneg h₁ h₂).lt_of_ne fun h ↦ hx (Prod.ext ?_ ?_)
    · exact inner_self_eq_zero.1 (by linarith : ⟪x.1, x.1⟫_ℝ = 0)
    · exact inner_self_eq_zero.1 (by linarith : ⟪x.2, x.2⟫_ℝ = 0)
  have hD : 0 < D.det := by
    refine det_pos_of_form ((innerₗ F).compl₁₂ (LinearMap.fst ℝ F F) (LinearMap.fst ℝ F F) +
      (innerₗ F).compl₁₂ (LinearMap.snd ℝ F F) (LinearMap.snd ℝ F F)) hx fun x h ↦
        (hx x h).trans_eq ?_
    change _ = ⟪x.1 + x.2, x.1⟫_ℝ + ⟪x.2 - x.1, x.2⟫_ℝ
    rw [inner_add_left, inner_sub_left, real_inner_comm x.1 x.2]
    ring
  refine ⟨B, (B.prodMap (ContinuousLinearMap.id ℝ F)) ∘L D, hBA,
    fun x h ↦ by rw [← hAB x, h, map_zero], ?_, fun a b ↦ rfl⟩
  change 0 < LinearMap.det ((B : F →ₗ[ℝ] F).prodMap (LinearMap.id : F →ₗ[ℝ] F) ∘ₗ
    (D : F × F →ₗ[ℝ] F × F))
  rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact mul_pos hB hD

variable {E X V V₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  {S : X → X} {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {h k : X → V₁} {q : ℕ} {Y : Set X} {Z : Set V}
  {P : C(Z, V →L[ℝ] V)} {ρ : ℝ} {ι : C(InvolutionSignature.doubleTube P ρ, X)} {G : X → V × V × V}

/-- **Normal coordinates from a tube.** The open embedding `ι` of the tube of `ν ⊕ ν` over `Z ≃ Y`
has the smooth inverse `G`, it carries the exchange of `u` and `w` to `S`, and
`4⟨h, k⟩ = |w|² - |u|²` near `Y` for maps `h`, `k` with `h ∘ S = h`, `k ∘ S = -k` and
`dh(v) = dk(D_y η(v))` for `v` fixed. Then there are normal coordinates at `y` whose domain is the
tube over a neighbourhood of `y` and whose retraction is the projection of the tube. The coordinates
are `(j u, j w)`, up to an automorphism with a positive determinant, for a map `j` that is injective
on the fibres of `ν` near `y`. -/
theorem exists_normalCoordinates (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι)
    (hG : ∀ z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V × V × V) 1 G (ι z))
    (hGι : ∀ z, G (ι z) = (z.1.1.1, z.1.2.1, z.1.2.2)) (hρ : 0 < ρ)
    (hι₀ : ∀ (z : Z) (hz : (z, 0, 0) ∈ InvolutionSignature.doubleTube P ρ), ι ⟨_, hz⟩ = e₀ z)
    (hS : ∀ z, ι (InvolutionSignature.tubeSwap P ρ z) = S (ι z))
    (hSm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ S) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V₁) ∞ h)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V₁) ∞ k) (hhS : ∀ x, h (S x) = h x) (hkS : ∀ x, k (S x) = -k x)
    (hh₀ : ∀ y ∈ Y, h y = 0) (H : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y,
      4 * ⟪h x, k x⟫_ℝ = ⟪(G x).2.2, (G x).2.2⟫_ℝ - ⟪(G x).2.1, (G x).2.1⟫_ℝ)
    (hhk : ∀ y ∈ Y, ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S y v : E) = v →
      mvfderiv 𝓘(ℝ, E) h y v = mvfderiv 𝓘(ℝ, E) k y (fieldDeriv 𝓘(ℝ, E) η y v))
    (hki : ∀ y ∈ Y, ∀ b : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S y b : E) = -b →
      mvfderiv 𝓘(ℝ, E) k y b = 0 → b = 0)
    (hY : IsRegularZeroSet 𝓘(ℝ, E) S η Y) (hYq : Y ⊆ stratum 𝓘(ℝ, E) S q)
    (hP : ∀ z v, P z (P z v) = P z v)
    (hPq : ∀ z, finrank ℝ (P z : V →ₗ[ℝ] V).range = q) (y : Y) :
    ∃ (D : NormalCoordinates 𝓘(ℝ, E) S η q y) (U : Set Z)
      (L : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →L[ℝ]
        EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))
      (j : V →L[ℝ] EuclideanSpace ℝ (Fin q)) (κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V),
      (∀ v, κ (j v) = P (e₀.symm y) v) ∧ Injective κ ∧ (∀ x, P (e₀.symm y) (κ x) = κ x) ∧
      0 < L.det ∧ IsOpen U ∧ e₀.symm y ∈ U ∧
      (∀ z' ∈ U, ‖P z' - P (e₀.symm y)‖ < 1 / 2 ∧ ∀ v, P z' v = v → j v = 0 → v = 0) ∧
      D.dom = ι '' {z | z.1.1 ∈ U} ∧ (∀ z (h : ι z ∈ D.dom), D.retr ⟨ι z, h⟩ = e₀ z.1.1) ∧
      ∀ z, D.coord (ι z) = L (j z.1.2.1, j z.1.2.2) := by
  let z₀ : Z := e₀.symm y
  have hz₀ (z : Z) : (z, 0, 0) ∈ InvolutionSignature.doubleTube P ρ :=
    ⟨map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩
  have hy : ι ⟨_, hz₀ z₀⟩ = y := by rw [hι₀, e₀.apply_symm_apply]
  have hSy : S y = y := (hY.subset y.2).1
  obtain ⟨j, κ, U, hκj, hκ, hPκ, hU, hzU, hUj⟩ := exists_fibre_coordinates P z₀ (hP z₀) (hPq z₀)
  -- the maps `u` and `w`
  let u : X → V := fun x ↦ (G x).2.1
  let w : X → V := fun x ↦ (G x).2.2
  have hGy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V × V × V) 1 G y := hy ▸ hG _
  have hGy₀ : G y = (z₀.1, 0, 0) := by rw [← hy, hGι]
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 u y :=
    ((ContinuousLinearMap.fst ℝ V V) ∘L
      (ContinuousLinearMap.snd ℝ V (V × V))).contMDiff.contMDiffAt.comp (y : X) hGy
  have hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 w y :=
    ((ContinuousLinearMap.snd ℝ V V) ∘L
      (ContinuousLinearMap.snd ℝ V (V × V))).contMDiff.contMDiffAt.comp (y : X) hGy
  have hu₀ : u y = 0 := by simp only [u, hGy₀]
  have hw₀ : w y = 0 := by simp only [w, hGy₀]
  have hr : range ι ∈ 𝓝 (y : X) := hι.isOpen_range.mem_nhds ⟨_, hy⟩
  let dS : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) S y
  let u' : E →L[ℝ] V := mvfderiv 𝓘(ℝ, E) u y
  let w' : E →L[ℝ] V := mvfderiv 𝓘(ℝ, E) w y
  let k' : E →L[ℝ] V₁ := mvfderiv 𝓘(ℝ, E) k y
  let h' : E →L[ℝ] V₁ := mvfderiv 𝓘(ℝ, E) h y
  let D' : E →L[ℝ] E := fieldDeriv 𝓘(ℝ, E) η y
  -- the derivatives of maps composed with `S`
  have hcomp {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X → V'}
      (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V') 1 g y) (v : E) :
      mvfderiv 𝓘(ℝ, E) (g ∘ S) y v = mvfderiv 𝓘(ℝ, E) g y (dS v) :=
    mvfderiv_comp_apply_of_eq (y : X) (hg.mdifferentiableAt one_ne_zero)
      ((hSm y).mdifferentiableAt (n := ∞) (by simp)) hSy v
  have hu' (v : E) : u' v = w' (dS v) := by
    rw [← show mvfderiv 𝓘(ℝ, E) (w ∘ S) y v = w' (dS v) from hcomp hw v]
    refine congrArg (fun L : E →L[ℝ] V ↦ L v) (Filter.EventuallyEq.mvfderiv_eq ?_)
    filter_upwards [hr] with x hx
    obtain ⟨z, rfl⟩ := hx
    simp only [u, w, comp_apply, ← hS, hGι]
    rfl
  have hk' (v : E) (hv : dS v = v) : k' v = 0 := by
    have h₁ : mvfderiv 𝓘(ℝ, E) (k ∘ S) y v = k' (dS v) := hcomp ((hk y).of_le (by simp)) v
    rw [show k ∘ S = -k from funext hkS, mvfderiv_neg, hv] at h₁
    exact eq_zero_of_eq_neg h₁.symm
  have hh' (b : E) (hb : dS b = -b) : h' b = 0 := by
    have h₁ : mvfderiv 𝓘(ℝ, E) (h ∘ S) y b = h' (dS b) := hcomp ((hh y).of_le (by simp)) b
    rw [show h ∘ S = h from funext hhS, hb, map_neg] at h₁
    exact eq_zero_of_eq_neg h₁
  have hk₀ : k y = 0 := eq_zero_of_eq_neg (by
    have h₁ := hkS y
    rwa [hSy] at h₁)
  have hform (v b : E) (hv : dS v = v) (hb : dS b = -b) : ⟪w' v, w' b⟫_ℝ = ⟪k' (D' v), k' b⟫_ℝ := by
    have h₁ := inner_mvfderiv_eq BoundarylessManifold.isInteriorPoint hu hu₀ hw hw₀
      ((hh y).of_le (by simp)) (hh₀ y y.2) ((hk y).of_le (by simp)) hk₀ (H y y.2) (v + b)
    change 4 * ⟪h' (v + b), k' (v + b)⟫_ℝ = ⟪w' (v + b), w' (v + b)⟫_ℝ -
      ⟪u' (v + b), u' (v + b)⟫_ℝ at h₁
    have h₂ : h' v = k' (D' v) := hhk y y.2 v hv
    rw [hu', map_add h', map_add k', map_add dS, hh' b hb, hk' v hv, hv, hb, add_zero, zero_add, h₂,
      map_add, map_add, map_neg] at h₁
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_comm (w' v) (w' b)] at h₁
    linarith
  -- the inverse of the tube
  have : Nonempty (InvolutionSignature.doubleTube P ρ) := ⟨⟨_, hz₀ z₀⟩⟩
  let g := (hι.toOpenPartialHomeomorph ι).symm
  have hg (z) : g (ι z) = z := (hι.toOpenPartialHomeomorph ι).left_inv (mem_univ z)
  have hgc : ContinuousOn g (range ι) := by
    have h₁ := (hι.toOpenPartialHomeomorph ι).continuousOn_symm
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h₁
  have hgy : (g y).1.1 = z₀ := by
    have h₁ := hg ⟨_, hz₀ z₀⟩
    rw [hy] at h₁
    rw [h₁]
  have hPw (v : E) : P z₀ (w' v) = w' v := by
    have h₁ := apply_mvfderiv_of_forall (I := 𝓘(ℝ, E)) (y := (y : X))
      BoundarylessManifold.isInteriorPoint hw hw₀ (P := fun x ↦ P (g x).1.1)
      (P.continuous.continuousAt.comp (f := fun x ↦ (g x).1.1)
        ((by fun_prop : Continuous fun z : InvolutionSignature.doubleTube P ρ ↦
          z.1.1).continuousAt.comp (hgc.continuousAt hr))) (by
        filter_upwards [hr] with x hx
        obtain ⟨z, rfl⟩ := hx
        simp only [w, hg, hGι]
        exact z.2.2.1) v
    rwa [hgy] at h₁
  -- the coordinates
  obtain ⟨hbij, A, hA, hAw⟩ := exists_det_pos_of_inner (L := dS) (D := D') (w := w') (k := k')
    (j := j) (R := LinearMap.eqLocus (P z₀ : V →ₗ[ℝ] V) LinearMap.id) (hY.mfderiv_fieldDeriv y y.2)
    (fun b hb ↦ hY.isTransverse y (hY.subset y.2) b hb) (fun b hb ↦ hki y y.2 b hb) hform hPw
    (fun a ha ↦ (hUj z₀ hzU).2 a ha) (by
      rw [finrank_euclideanSpace_fin, ← (hYq y.2).2]
      rfl)
  obtain ⟨B, L, hBA, hB, hL, hLB⟩ := exists_sumDiff hA
  let R := EuclideanSpace ℝ (Fin q)
  let Λ : V × V × V →L[ℝ] R × R := L ∘L (j.prodMap j) ∘L (ContinuousLinearMap.snd ℝ V (V × V))
  have hΛ (v : E) : mvfderiv 𝓘(ℝ, E) (Λ ∘ G) y v = L (j (u' v), j (w' v)) := by
    have h₁ := hGy.mdifferentiableAt one_ne_zero
    have h₂ : u' v = (mvfderiv 𝓘(ℝ, E) G y v).2.1 :=
      ((ContinuousLinearMap.fst ℝ V V) ∘L (ContinuousLinearMap.snd ℝ V (V × V))).mvfderiv_comp_apply
        h₁ v
    have h₃ : w' v = (mvfderiv 𝓘(ℝ, E) G y v).2.2 :=
      ((ContinuousLinearMap.snd ℝ V V) ∘L (ContinuousLinearMap.snd ℝ V (V × V))).mvfderiv_comp_apply
        h₁ v
    rw [h₂, h₃]
    exact Λ.mvfderiv_comp_apply h₁ v
  have hΛι (z) : Λ (G (ι z)) = L (j z.1.2.1, j z.1.2.2) := by rw [hGι]; rfl
  have hYι (x : Y) : ι ⟨_, hz₀ (e₀.symm x)⟩ = x := by rw [hι₀, e₀.apply_symm_apply]
  have hdom : ι '' {z | z.1.1 ∈ U} ⊆ range ι := image_subset_range _ _
  refine ⟨{
    dom := ι '' {z | z.1.1 ∈ U}
    isOpen_dom := hι.isOpenMap _ (hU.preimage (by fun_prop))
    mem_dom := ⟨_, hzU, hy⟩
    retr := ⟨fun x ↦ e₀ (g x).1.1, e₀.continuous.comp ((by fun_prop :
      Continuous fun z : InvolutionSignature.doubleTube P ρ ↦ z.1.1).comp
        ((hgc.mono hdom).domRestrict))⟩
    retr_apply := ?_
    coord := Λ ∘ G
    continuousOn := ?_
    contMDiffAt := Λ.contMDiff.contMDiffAt.comp (y : X) hGy
    coord_eq_zero := ?_
    frame := (2 : ℝ) • (j ∘L w')
    frame_bijOn := ?_
    deriv_fixed := ?_
    deriv_normal := ?_ }, U, L, j, κ, hκj, hκ, hPκ, hL, hU, hzU, hUj, rfl, ?_, hΛι⟩
  · intro x hx
    refine Subtype.ext ?_
    change (e₀ (g x).1.1 : X) = x
    rw [← hYι ⟨x, hx⟩, hg, e₀.apply_symm_apply, hYι]
  · rintro _ ⟨z, -, rfl⟩
    exact (Λ.continuous.continuousAt.comp (hG z).continuousAt).continuousWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    rw [comp_apply, hΛι]
    constructor
    · intro h₁
      rw [hLB, Prod.mk_eq_zero, sub_eq_zero] at h₁
      have h₂ := hB _ h₁.1
      rw [h₁.2, ← two_smul ℝ] at h₂
      have h₃ := (smul_eq_zero.1 h₂).resolve_left two_ne_zero
      have hu₁ := (hUj _ hz).2 _ z.2.1 h₃
      have hw₁ := (hUj _ hz).2 _ z.2.2.1 (h₁.2.trans h₃)
      have hz₁ : z = ⟨_, hz₀ z.1.1⟩ := Subtype.ext (Prod.ext rfl (Prod.ext hu₁ hw₁))
      rw [hz₁, hι₀]
      exact (e₀ _).2
    · intro h₁
      have h₂ : z = ⟨_, hz₀ (e₀.symm ⟨_, h₁⟩)⟩ := hι.injective (hYι ⟨_, h₁⟩).symm
      rw [h₂]
      change L (j 0, j 0) = 0
      rw [map_zero]
      exact map_zero L
  · refine ⟨fun _ _ ↦ mem_univ _, fun a ha b hb hab ↦ hbij.injOn ha hb
      (smul_right_injective _ (two_ne_zero (α := ℝ)) hab), fun x _ ↦ ?_⟩
    obtain ⟨b, hb, hbx⟩ := hbij.surjOn (mem_univ ((2 : ℝ)⁻¹ • x))
    exact ⟨b, hb, (congrArg ((2 : ℝ) • ·) hbx).trans (smul_inv_smul₀ two_ne_zero x)⟩
  · intro v hv
    refine (hΛ v).trans ?_
    rw [hu', show dS v = v from hv, hLB, sub_self, ← two_smul ℝ, map_smul, hAw v hv, hBA]
    rfl
  · intro b hb
    refine (hΛ b).trans ?_
    rw [hu', show dS b = -b from hb, hLB, map_neg, map_neg, neg_add_cancel, map_zero,
      sub_neg_eq_add, ← two_smul ℝ]
    rfl
  · intro z _
    change e₀ (g (ι z)).1.1 = _
    rw [hg]

end Tubes

end TopComb.InvolutionInvariant
