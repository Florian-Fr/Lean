module

public import TopComb.BaseBordism.RelativeProducts
public import TopComb.InvolutionSignature.LocalFunctional
public import TauCeti.Analysis.Normed.Operator.PositiveDeterminant
public import Mathlib.Analysis.Calculus.Implicit

@[expose] public section

/-!
# Maps with a prescribed zero set and derivative

Let `Y` be the zero set near the point `y` of a map `κ` to a vector space `E`, regular at `y`, and
let `ρ` be a retraction to `Y` near `y`. The product `ρ^*α ⌣ κ^*Λ` of `α ∈ Hᵈ(Y, Y ∖ y)` and
`Λ ∈ Hᵗ(E, E ∖ 0)` is a class of the pair `(O, O ∖ y)` for a neighbourhood `O` of `y`. Its germ at
`y` depends only on `α`, `Λ` and the derivative of `κ`, and on this derivative only up to
automorphisms of `E` with a positive determinant
(`TopComb.InvolutionInvariant.exists_relCup_eq`).
-/

noncomputable section

open Set Topology Filter Function Module unitInterval
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

namespace TopComb.InvolutionInvariant

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Regular maps with the same derivative**: if `κ` and `κ'` have the same surjective strict
derivative at `y` and `κ'` vanishes on the zero set of `κ`, then near `y` no map of the segment from
`κ` to `κ'` has further zeros. -/
theorem eventually_segment_eq_zero {κ κ' : E → F} {L : E →L[ℝ] F} {y : E}
    (h : HasStrictFDerivAt κ L y) (h' : HasStrictFDerivAt κ' L y) (hL : L.range = ⊤)
    (h₀ : κ y = 0) (hz : ∀ᶠ x in 𝓝 y, κ x = 0 → κ' x = 0) :
    ∀ᶠ x in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • κ x + t • κ' x = 0 → κ x = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨P, hP⟩ : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ E F L.ker :=
    { leftFun := κ
      leftDeriv := L
      rightFun := fun x ↦ P (x - y)
      rightDeriv := P
      pt := y
      hasStrictFDerivAt_leftFun := h
      hasStrictFDerivAt_rightFun := P.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id y).sub_const y)
      range_leftDeriv := hL
      range_rightDeriv := LinearMap.range_eq_of_proj hP
      isCompl_ker := LinearMap.isCompl_of_proj hP }
  -- the point of the zero set with the same projection to the kernel
  let ψ : E → E := fun x ↦ φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun x)
  have hψ : Tendsto ψ (𝓝 y) (𝓝 y) := by
    have h₁ : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
      φ.implicitFunction_apply_image.self_of_nhds
    have h₂ : ContinuousAt (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt) :=
      φ.hasStrictFDerivAt_implicitFunction_fderiv.hasFDerivAt.continuousAt
    have h₃ : ContinuousAt φ.rightFun φ.pt := φ.hasStrictFDerivAt_rightFun.hasFDerivAt.continuousAt
    have h₄ : ContinuousAt ψ y := h₂.comp h₃
    rwa [ContinuousAt, show ψ y = y from h₁] at h₄
  -- the derivative is bounded below on the kernel of the projection
  have hinj : (L.prod P).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    have h₁ : L v = 0 := congrArg Prod.fst hv
    have h₂ : P v = 0 := congrArg Prod.snd hv
    have h₃ := hP ⟨v, h₁⟩
    exact (congrArg Subtype.val (h₃.symm.trans h₂) : v = 0)
  obtain ⟨C, hC, hCL⟩ := (L.prod P : E →ₗ[ℝ] F × L.ker).exists_antilipschitzWith hinj
  have hbound (v : E) (hv : P v = 0) : ‖v‖ ≤ C * ‖L v‖ := by
    have h₁ := hCL.le_mul_dist v 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h₁
    have h₂ : ‖(L.prod P : E →ₗ[ℝ] F × L.ker) v‖ = ‖L v‖ := by
      change ‖(L v, P v)‖ = _
      rw [hv, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rwa [h₂] at h₁
  have hC' : (0 : ℝ) < C := hC
  have hc : (0 : ℝ) < (2 * (C : ℝ))⁻¹ := by positivity
  have hψ' : Tendsto (fun x ↦ (x, ψ x)) (𝓝 y) (𝓝 (y, y)) := tendsto_id.prodMk_nhds hψ
  filter_upwards [hψ'.eventually (h.isLittleO.def hc), hψ'.eventually (h'.isLittleO.def hc),
    φ.leftFun_implicitFunction_eq_leftFun, φ.rightFun_implicitFunction_eq_rightFun,
    hψ.eventually hz] with x h₁ h₂ h₃ h₄ h₅ t ht h₆
  have h₃ : κ (ψ x) = 0 := h₃.trans h₀
  have h₅ := h₅ h₃
  have h₄ : P (ψ x - y) = P (x - y) := h₄
  have h₇ : P (x - ψ x) = 0 := by
    rw [← sub_sub_sub_cancel_right x (ψ x) y, map_sub, h₄, sub_self]
  simp only [h₃, h₅, sub_zero] at h₁ h₂
  have h₈ : L (x - ψ x) = -((1 - t) • (κ x - L (x - ψ x)) + t • (κ' x - L (x - ψ x))) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, h₆, ← add_smul, sub_add_cancel, one_smul, zero_sub,
      neg_neg]
  have h₉ : ‖L (x - ψ x)‖ ≤ (2 * (C : ℝ))⁻¹ * ‖x - ψ x‖ := by
    conv_lhs => rw [h₈, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2)
    have := mul_le_mul_of_nonneg_left h₂ ht.1
    linarith
  have h₁₀ : ‖x - ψ x‖ ≤ 2⁻¹ * ‖x - ψ x‖ := by
    refine (hbound _ h₇).trans ((mul_le_mul_of_nonneg_left h₉ hC'.le).trans (le_of_eq ?_))
    field_simp
  have h₁₁ : x - ψ x = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (x - ψ x)])
  rw [sub_eq_zero.1 h₁₁, h₃]

end Calculus

/-- Each point of a manifold is the image of `0` under an open embedding of the model space. -/
theorem exists_isOpenEmbedding_model {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace Y] [ChartedSpace G Y] (y : Y) :
    ∃ e : C(G, Y), IsOpenEmbedding e ∧ e 0 = y := by
  let φ := chartAt G y
  obtain ⟨r, hr, hφ⟩ := Metric.isOpen_iff.1 φ.open_target _ (mem_chart_target G y)
  let ψ := (OpenPartialHomeomorph.univBall (φ y) r).trans φ.symm
  have hψ : ψ.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter,
      eq_univ_iff_forall]
    intro v
    exact hφ (OpenPartialHomeomorph.univBall_target (φ y) hr ▸
      (OpenPartialHomeomorph.univBall (φ y) r).map_source (by simp))
  have hψ' := ψ.isOpenEmbedding hψ
  refine ⟨⟨ψ, hψ'.continuous⟩, hψ', ?_⟩
  change φ.symm (OpenPartialHomeomorph.univBall (φ y) r 0) = y
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact φ.left_inv (mem_chart_source G y)

section Germs

variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E] {Y O O' V : Set X}
  {y : Y} {d t n : ℕ}

omit [T1Space X] in
theorem mem_or_of_retraction {ρ : C(O, Y)} {κ : C(O, E)}
    (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩)
    (hκ : ∀ x, κ x = 0 → x.1 ∈ Y) (x : O) (hx : x ∈ trace O {y.1}ᶜ) :
    ρ x ∈ ({y}ᶜ : Set Y) ∨ κ x ∈ ({0}ᶜ : Set E) := by
  by_contra! h
  have h₁ := hκ x (not_not.1 h.2)
  exact hx ((congrArg Subtype.val (hρ x h₁)).symm.trans (congrArg Subtype.val (not_not.1 h.1)))

/-- **The product germ** `ρ^*α ⌣ κ^*Λ ∈ Hⁿ(O, O ∖ y; ℝ)` of a retraction `ρ` of `O` to `Y` and a map
`κ` with the zero set `Y ∩ O`. -/
def germClass {ρ : C(O, Y)} {κ : C(O, E)} (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩)
    (hκ : ∀ x, κ x = 0 → x.1 ∈ Y) (h : d + t = n) (α : PairH ℝ Y ({y}ᶜ : Set Y) d)
    (Λ : PairH ℝ E {0}ᶜ t) : PairH ℝ O (trace O {y.1}ᶜ) n :=
  relCup ρ κ isOpen_compl_singleton isOpen_compl_singleton (mem_or_of_retraction hρ hκ) h α Λ

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The product germ depends only on the derivative.** Let `ρ`, `ρ'` be retractions to `Y` and
`κ`, `κ'` maps with the zero set `Y` on neighbourhoods `O`, `O'` of `y`. If no map of the segment
from `A ∘ κ` to `κ'` has further zeros near `y`, for a linear map `A` with a positive determinant,
then the products `ρ^*α ⌣ κ^*Λ` and `ρ'^*α ⌣ κ'^*Λ` agree near `y`. -/
theorem exists_germClass_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [ChartedSpace G Y] (hO : IsOpen O) (hO' : IsOpen O') (hy : y.1 ∈ O) (hy' : y.1 ∈ O')
    {ρ : C(O, Y)} {ρ' : C(O', Y)} {κ : C(O, E)} {κ' : C(O', E)}
    (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩) (hκ : ∀ x, κ x = 0 → x.1 ∈ Y)
    (hρ' : ∀ (x : O') (h : x.1 ∈ Y), ρ' x = ⟨x, h⟩) (hκ' : ∀ x, κ' x = 0 → x.1 ∈ Y)
    {A : E →L[ℝ] E} (hA : 0 < A.det) {W : Set X} (hW : IsOpen W) (hyW : y.1 ∈ W)
    (hs : ∀ x (hx : x ∈ O) (hx' : x ∈ O'), x ∈ W → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • A (κ ⟨x, hx⟩) + s • κ' ⟨x, hx'⟩ = 0 → x ∈ Y) :
    ∃ (V : Set X) (hV : V ⊆ O) (hV' : V ⊆ O'), IsOpen V ∧ y.1 ∈ V ∧ ∀ {d t n : ℕ} (h : d + t = n)
      (α : PairH ℝ Y ({y}ᶜ : Set Y) d) (Λ : PairH ℝ E {0}ᶜ t),
      shrink hV {y.1}ᶜ n (germClass hρ hκ h α Λ) =
        shrink hV' {y.1}ᶜ n (germClass hρ' hκ' h α Λ) := by
  obtain ⟨e, he, he₀⟩ := exists_isOpenEmbedding_model (G := G) y
  have hR : IsOpen (range e) := he.isOpen_range
  let V : Set X := (Subtype.val '' (ρ ⁻¹' range e) ∩ Subtype.val '' (ρ' ⁻¹' range e)) ∩ W
  have hV : V ⊆ O := fun x hx ↦ by
    obtain ⟨z, -, rfl⟩ := hx.1.1
    exact z.2
  have hV' : V ⊆ O' := fun x hx ↦ by
    obtain ⟨z, -, rfl⟩ := hx.1.2
    exact z.2
  have hVW : V ⊆ W := fun x hx ↦ hx.2
  have hr (x : V) : ρ (inclusion hV x) ∈ range e := by
    obtain ⟨z, hz, hzx⟩ := x.2.1.1
    rwa [show z = inclusion hV x from Subtype.ext hzx] at hz
  have hr' (x : V) : ρ' (inclusion hV' x) ∈ range e := by
    obtain ⟨z, hz, hzx⟩ := x.2.1.2
    rwa [show z = inclusion hV' x from Subtype.ext hzx] at hz
  refine ⟨V, hV, hV', ((hO.isOpenMap_subtype_val _ (hR.preimage ρ.continuous)).inter
    (hO'.isOpenMap_subtype_val _ (hR.preimage ρ'.continuous))).inter hW,
    ⟨⟨⟨⟨y, hy⟩, ⟨0, he₀.trans (hρ ⟨y, hy⟩ y.2).symm⟩, rfl⟩,
      ⟨⟨y, hy'⟩, ⟨0, he₀.trans (hρ' ⟨y, hy'⟩ y.2).symm⟩, rfl⟩⟩, hyW⟩, fun {d t n} h α Λ ↦ ?_⟩
  -- the two retractions in the coordinates of `Y`
  let φ : G ≃ₜ range e := he.isEmbedding.toHomeomorph
  have hφ (z : range e) : e (φ.symm z) = z := congrArg Subtype.val (φ.apply_symm_apply z)
  let a : C(V, G) := ⟨fun x ↦ φ.symm ⟨ρ (inclusion hV x), hr x⟩, by fun_prop⟩
  let a' : C(V, G) := ⟨fun x ↦ φ.symm ⟨ρ' (inclusion hV' x), hr' x⟩, by fun_prop⟩
  let H₁ : (ρ.comp (inclOf hV)).Homotopy (ρ'.comp (inclOf hV')) :=
    { toFun := fun p ↦ e ((1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by
        change e ((1 - (0 : ℝ)) • a x + (0 : ℝ) • a' x) = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
        exact hφ _
      map_one_left := fun x ↦ by
        change e ((1 - (1 : ℝ)) • a x + (1 : ℝ) • a' x) = _
        rw [sub_self, one_smul, zero_smul, zero_add]
        exact hφ _ }
  have hH₁ (s : I) (x : V) (hx : x.1 ∈ Y) : H₁ (s, x) = ⟨x, hx⟩ := by
    have h₁ : a x = a' x := congrArg φ.symm
      (Subtype.ext ((hρ (inclusion hV x) hx).trans (hρ' (inclusion hV' x) hx).symm))
    change e ((1 - (s : ℝ)) • a x + (s : ℝ) • a' x) = _
    rw [h₁, ← add_smul, sub_add_cancel, one_smul]
    exact (hφ _).trans (hρ' (inclusion hV' x) hx)
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγ₂⟩ := A.exists_contDiff_det_pos hA
  have hγc : Continuous γ := hγ.continuous
  have hγi (s : ℝ) (v : E) (hv : γ s v = 0) : v = 0 :=
    ((γ s).toContinuousLinearEquivOfDetNeZero (hγ₂ s).ne').map_eq_zero_iff.1 hv
  let κ₁ : C(V, E) := ⟨fun x ↦ A (κ (inclusion hV x)), by fun_prop⟩
  let H₂ : (κ.comp (inclOf hV)).Homotopy κ₁ :=
    { toFun := fun p ↦ γ p.1 (κ (inclusion hV p.2))
      continuous_toFun := (hγc.comp (by fun_prop)).clm_apply (by fun_prop)
      map_zero_left := fun x ↦ by simp [hγ₀]
      map_one_left := fun x ↦ by simp [hγ₁, κ₁] }
  let H₃ : κ₁.Homotopy (κ'.comp (inclOf hV')) :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) • κ₁ p.2 + (p.1 : ℝ) • κ' (inclusion hV' p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  have hz₂ (s : I) (x : V) (hx : x ∈ trace V {y.1}ᶜ) :
      ρ (inclusion hV x) ∈ ({y}ᶜ : Set Y) ∨ H₂ (s, x) ∈ ({0}ᶜ : Set E) :=
    (mem_or_of_retraction hρ hκ (inclusion hV x) hx).imp_right fun h h' ↦ h (hγi _ _ h')
  have hz₃ (s : I) (x : V) (hx : x ∈ trace V {y.1}ᶜ) :
      H₁ (s, x) ∈ ({y}ᶜ : Set Y) ∨ H₃ (s, x) ∈ ({0}ᶜ : Set E) := by
    by_contra! h
    have h₁ : x.1 ∈ Y := hs x (hV x.2) (hV' x.2) (hVW x.2) s s.2 (not_not.1 h.2)
    exact hx (congrArg Subtype.val ((hH₁ s x h₁).symm.trans (not_not.1 h.1)))
  have hz₄ (x : V) (hx : x ∈ trace V {y.1}ᶜ) :
      ρ (inclusion hV x) ∈ ({y}ᶜ : Set Y) ∨ κ₁ x ∈ ({0}ᶜ : Set E) := by
    have h₁ := hz₂ 1 x hx
    rwa [H₂.apply_one] at h₁
  refine (pairPull_relCup _ _ _ h α (inclOf hV) _ Λ).trans (Eq.trans ?_
    (pairPull_relCup _ _ _ h α (inclOf hV') _ Λ).symm)
  refine (relCup_eq_of_homotopy (f₁ := ρ.comp (inclOf hV)) (g₁ := ρ.comp (inclOf hV)) _ _ _ h α
    (.refl _) H₂ hz₂ hz₄ Λ).trans (relCup_eq_of_homotopy _ _ _ h α H₁ H₃ hz₃ _ Λ)

/-- **Equal local values.** In the situation of `TopComb.InvolutionInvariant.exists_germClass_eq` a
functional on `Hⁿ(X, A; ℝ)`, `y ∉ A`, has the same value on the two product germs. -/
theorem localValue_germClass_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [ChartedSpace G Y] (hO : IsOpen O) (hO' : IsOpen O') (hy : y.1 ∈ O) (hy' : y.1 ∈ O')
    {ρ : C(O, Y)} {ρ' : C(O', Y)} {κ : C(O, E)} {κ' : C(O', E)}
    (hρ : ∀ (x : O) (h : x.1 ∈ Y), ρ x = ⟨x, h⟩) (hκ : ∀ x, κ x = 0 → x.1 ∈ Y)
    (hρ' : ∀ (x : O') (h : x.1 ∈ Y), ρ' x = ⟨x, h⟩) (hκ' : ∀ x, κ' x = 0 → x.1 ∈ Y)
    {A : E →L[ℝ] E} (hA : 0 < A.det) {W : Set X} (hW : IsOpen W) (hyW : y.1 ∈ W)
    (hs : ∀ x (hx : x ∈ O) (hx' : x ∈ O'), x ∈ W → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • A (κ ⟨x, hx⟩) + s • κ' ⟨x, hx'⟩ = 0 → x ∈ Y)
    {B : Set X} (μ : PairH ℝ X B n →ₗ[ℝ] ℝ) (hB : B ⊆ {y.1}ᶜ) (h : d + t = n)
    (h₁ : ({y.1}ᶜ : Set X)ᶜ ⊆ O) (h₂ : ({y.1}ᶜ : Set X)ᶜ ⊆ O')
    (α : PairH ℝ Y ({y}ᶜ : Set Y) d) (Λ : PairH ℝ E {0}ᶜ t) :
    localValue μ hB isOpen_compl_singleton hO h₁ (germClass hρ hκ h α Λ) =
      localValue μ hB isOpen_compl_singleton hO' h₂ (germClass hρ' hκ' h α Λ) := by
  obtain ⟨V, hV, hV', hVo, hyV, key⟩ :=
    exists_germClass_eq (G := G) hO hO' hy hy' hρ hκ hρ' hκ' hA hW hyW hs
  have h₃ : ({y.1}ᶜ : Set X)ᶜ ⊆ V := by rwa [compl_compl, singleton_subset_iff]
  rw [← localValue_shrink μ hB isOpen_compl_singleton hVo h₃ hO hV, key h α Λ,
    localValue_shrink μ hB isOpen_compl_singleton hVo h₃ hO' hV']

end Germs

end TopComb.InvolutionInvariant
