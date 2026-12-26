module

public import TopComb.NormalFieldCuts.NormalFields
public import TopComb.NormalFieldCuts.ParametricTransversality
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Generic normal fields are transverse

Let `S` be a smooth involution of a manifold without boundary with the fixed set `F`, and
`ξ₀ + B(a)`, `a ∈ A`, a family of normal fields, affine in the parameter `a`, such that the vectors
`B(x) a` fill the normal space of `F` at each point `x ∈ F` of an open set `O`. By
`TopComb.NormalFieldCuts.exists_null_set_field` the field `ξ₀ + B(a)` is transverse at its zeros in
`O ∩ F` for almost all `a`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle TauCeti MeasureTheory

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

variable [I.Boundaryless] [IsManifold I ∞ X] [FiniteDimensional ℝ E] {S : X → X}
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

/-- **Generic fields are transverse, near a fixed point.** -/
theorem exists_null_set_field_nhds (ν : Measure A) [ν.IsAddHaarMeasure]
    (hS : Function.Involutive S) (hsm : ContMDiff I I ∞ S) {O : Set X} (hO : IsOpen O)
    {ξ : A → ∀ x, TangentSpace I x} {ξ₀ : ∀ x, TangentSpace I x} {B : ∀ x, A → TangentSpace I x}
    (hξ : ∀ a, IsNormalField I S (ξ a))
    (h₀ : ContMDiff I I.tangent ∞ fun x => (⟨x, ξ₀ x⟩ : TangentBundle I X))
    (hB : ∀ a, ContMDiff I I.tangent ∞ fun x => (⟨x, B x a⟩ : TangentBundle I X))
    (hBl : ∀ x, IsLinearMap ℝ (B x)) (hadd : ∀ a x, ξ a x = ξ₀ x + B x a)
    (hBs : ∀ x ∈ O, S x = x → ∀ w : TangentSpace I x, (mfderiv I I S x w : E) = -(w : E) →
      ∃ a, B x a = w) {x₀ : X} (hx₀ : S x₀ = x₀) :
    ∃ U ∈ 𝓝 x₀, ν {a | ∃ y ∈ O ∩ U, y ∈ zeroSet I S (ξ a) ∧ ¬ ∀ w : TangentSpace I y,
      (mfderiv I I S y w : E) = -(w : E) → ∃ v : TangentSpace I y,
        (mfderiv I I S y v : E) = v ∧ fieldDeriv I (ξ a) y v = w} = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ψ, hxψ, -, h1, h2, h3, -⟩ := exists_linearizing_chart hS hsm hx₀
  let L : E →L[ℝ] E := mfderiv I I S x₀
  -- points and derivatives in the chart
  have hψ : ∀ y ∈ ψ.source, ContMDiffAt I 𝓘(ℝ, E) ∞ ψ y := fun y hy =>
    h1.contMDiffAt (ψ.open_source.mem_nhds hy)
  have hψ' : ∀ z ∈ ψ.target, ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm z := fun z hz =>
    h2.contMDiffAt (ψ.open_target.mem_nhds hz)
  have hfix : ∀ y ∈ ψ.source, S y = y ↔ L (ψ y) = ψ y := fun y hy =>
    ⟨fun h => ((h3 y hy).2.symm.trans (congrArg ψ h)), fun h =>
      ψ.injOn (h3 y hy).1 hy ((h3 y hy).2.trans h)⟩
  let P : ∀ y : X, E → E := fun y => mfderiv 𝓘(ℝ, E) I ψ.symm (ψ y)
  have hP1 : ∀ y ∈ ψ.source, ∀ v : E, mvfderiv I ψ y (P y v) = v := fun y hy v => by
    have h4 : (ψ ∘ ψ.symm) =ᶠ[𝓝 (ψ y)] id := by
      filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hy)] with z hz using ψ.right_inv hz
    have h5 := mvfderiv_comp_apply_of_eq (g := ψ) (f := ψ.symm) (y := y) (ψ y)
      ((hψ y hy).mdifferentiableAt (by simp))
      ((hψ' _ (ψ.map_source hy)).mdifferentiableAt (by simp)) (ψ.left_inv hy) v
    rw [h4.mvfderiv_eq] at h5
    refine h5.symm.trans ((mvfderiv_apply_eq_mfderiv_apply _ _ _).trans ?_)
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, E)) (x := ψ y)) v
  have hP2 : ∀ y ∈ ψ.source, ∀ w : E, P y (mvfderiv I ψ y w) = w := fun y hy w => by
    have h4 : (ψ.symm ∘ ψ) =ᶠ[𝓝 y] id := by
      filter_upwards [ψ.open_source.mem_nhds hy] with z hz using ψ.left_inv hz
    have h5 := mfderiv_comp_apply y ((hψ' _ (ψ.map_source hy)).mdifferentiableAt (by simp))
      ((hψ y hy).mdifferentiableAt (by simp)) w
    have h6 : (mfderiv I I (ψ.symm ∘ ψ) y w : E) = w := by
      have h7 := h4.mfderiv_eq (I := I) (I' := I)
      have h8 := DFunLike.congr_fun h7 w
      refine Eq.trans ?_ (h8.trans ?_)
      · rfl
      · rw [mfderiv_id]
        rfl
    exact h5.symm.trans h6
  have hinj : ∀ y ∈ ψ.source, ∀ w w' : E, mvfderiv I ψ y w = mvfderiv I ψ y w' → w = w' :=
    fun y hy w w' h => by rw [← hP2 y hy w, h, hP2 y hy]
  have hL : ∀ y ∈ ψ.source, S y = y → ∀ w : E,
      mvfderiv I ψ y (mfderiv I I S y w : E) = L (mvfderiv I ψ y w) := fun y hy hSy w => by
    have h4 : ψ ∘ S =ᶠ[𝓝 y] L ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds hy] with z hz using (h3 z hz).2
    have h5 := mvfderiv_comp_apply_of_eq y ((hψ y hy).mdifferentiableAt (by simp))
      ((hsm y).mdifferentiableAt (by simp)) hSy w
    rw [h4.mvfderiv_eq] at h5
    exact h5.symm.trans (L.mvfderiv_comp_apply ((hψ y hy).mdifferentiableAt (by simp)) w)
  -- the eigenspaces
  let E₁ : Submodule ℝ E := (L - .id ℝ E).ker
  let E₂ : Submodule ℝ E := (L + .id ℝ E).ker
  have hE₁ : ∀ v : E, v ∈ E₁ ↔ L v = v := fun v => sub_eq_zero (a := L v) (b := v)
  have hE₂ : ∀ v : E, v ∈ E₂ ↔ L v = -v := fun v => add_eq_zero_iff_eq_neg (a := L v) (b := v)
  obtain ⟨N, hN⟩ := Submodule.ClosedComplemented.of_finiteDimensional E₂
  let u : (∀ x, TangentSpace I x) → X → E := fun η x => mvfderiv I ψ x (η x)
  have hu : ∀ {η : ∀ x, TangentSpace I x},
      ContMDiff I I.tangent ∞ (fun x => (⟨x, η x⟩ : TangentBundle I X)) → ∀ y ∈ ψ.source,
        ContMDiffAt I 𝓘(ℝ, E) ∞ (u η) y := fun hη y hy => (hψ y hy).mvfderiv (hη y) (by simp)
  have huE : ∀ {η : ∀ x, TangentSpace I x}, ∀ y ∈ ψ.source, S y = y →
      (mfderiv I I S y (η y) : E) = -(η y : E) → u η y ∈ E₂ := fun {η} y hy hSy h => by
    refine (hE₂ _).2 ((hL y hy hSy (η y)).symm.trans ?_)
    exact (congrArg (mvfderiv I ψ y) h).trans (map_neg (mvfderiv I ψ y) (η y))
  -- the family on the fixed subspace
  let Q : Set E₁ := (↑) ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' O)
  have hQ : IsOpen Q := (ψ.symm.continuousOn.isOpen_inter_preimage ψ.open_target hO).preimage
    continuous_subtype_val
  have hQs : ∀ z ∈ Q, ψ.symm (z : E) ∈ ψ.source ∧ ψ.symm (z : E) ∈ O ∧
      ψ (ψ.symm (z : E)) = z ∧ S (ψ.symm (z : E)) = ψ.symm (z : E) := fun z hz => by
    have h4 := ψ.map_target hz.1
    refine ⟨h4, hz.2, ψ.right_inv hz.1, (hfix _ h4).2 ?_⟩
    rw [ψ.right_inv hz.1]
    exact (hE₁ _).1 z.2
  let F : (∀ x, TangentSpace I x) → E₁ → E₂ := fun η z => N (u η (ψ.symm (z : E)))
  have hF : ∀ {η : ∀ x, TangentSpace I x},
      ContMDiff I I.tangent ∞ (fun x => (⟨x, η x⟩ : TangentBundle I X)) → ∀ z ∈ Q,
        ContDiffAt ℝ ∞ (F η) z := fun {η} hη z hz => by
    have h4 : ContDiffAt ℝ ∞ (u η ∘ ψ.symm) (z : E) := contMDiffAt_iff_contDiffAt.1
      ((hu hη _ (hQs z hz).1).comp (z : E) (hψ' _ hz.1))
    exact N.contDiff.contDiffAt.comp z (h4.comp z E₁.subtypeL.contDiff.contDiffAt)
  let D : X → E →L[ℝ] E := fun y => mvfderiv I ψ y
  let B₁ : ∀ x : X, A →ₗ[ℝ] E := fun x => (hBl x).mk'
  let B' : E₁ → A →L[ℝ] E₂ := fun z => LinearMap.toContinuousLinearMap
    ((N : E →ₗ[ℝ] E₂) ∘ₗ (D (ψ.symm (z : E)) : E →ₗ[ℝ] E) ∘ₗ B₁ (ψ.symm (z : E)))
  have hB' : ∀ z a, B' z a = F (fun x => B x a) z := fun _ _ => rfl
  have hBQ : ContDiffOn ℝ ∞ B' Q :=
    contDiffOn_clm_apply.2 fun a z hz => (hF (hB a) z hz).contDiffWithinAt
  have key := exists_null_set_param ν hQ (hF h₀)
    (fun z hz => hBQ.contDiffAt (hQ.mem_nhds hz)) fun z hz w => by
      obtain ⟨h4, h5, h6, h7⟩ := hQs z hz
      let y := ψ.symm (z : E)
      obtain ⟨a, ha⟩ := hBs y h5 h7 (P y w) (by
        refine hinj y h4 _ _ ?_
        rw [hL y h4 h7, hP1 y h4]
        refine ((hE₂ _).1 w.2).trans ?_
        exact (congrArg Neg.neg (hP1 y h4 w)).symm.trans (map_neg (mvfderiv I ψ y) (P y w)).symm)
      refine ⟨a, ?_⟩
      change N (mvfderiv I ψ y (B y a)) = w
      rw [ha]
      exact (congrArg N (hP1 y h4 w)).trans (hN w)
  refine ⟨ψ.source, ψ.open_source.mem_nhds hxψ, measure_mono_null ?_ key⟩
  rintro a ⟨y, ⟨hyO, hy⟩, hya, hnt⟩
  have hSy := hya.1
  let z : E₁ := ⟨ψ y, (hE₁ _).2 ((hfix y hy).1 hSy)⟩
  have hzy : ψ.symm (z : E) = y := ψ.left_inv hy
  have hz : z ∈ Q := ⟨ψ.map_source hy, by rw [mem_preimage, hzy]; exact hyO⟩
  have hsum : (fun z => F ξ₀ z + B' z a) = F (ξ a) := funext fun z => by
    change N _ + N _ = N _
    rw [← map_add]
    refine congrArg N ?_
    change _ = mvfderiv I ψ _ (ξ a _)
    rw [hadd, map_add]
    rfl
  refine ⟨z, hz, ?_, fun hs => hnt fun w hw => ?_⟩
  · refine (congrFun hsum z).trans ?_
    change N (mvfderiv I ψ (ψ.symm (z : E)) (ξ a (ψ.symm (z : E)))) = 0
    rw [hzy, hya.2, map_zero, map_zero]
  · rw [hsum] at hs
    have hwE : mvfderiv I ψ y w ∈ E₂ := by
      refine (hE₂ _).2 ((hL y hy hSy w).symm.trans ?_)
      exact (congrArg (mvfderiv I ψ y) hw).trans (map_neg (mvfderiv I ψ y) w)
    obtain ⟨v, hv⟩ := hs ⟨_, hwE⟩
    have hvT : (mfderiv I I S y (P y v) : E) = P y v := by
      refine hinj y hy _ _ ?_
      rw [hL y hy hSy, hP1 y hy]
      exact (hE₁ _).1 v.2
    refine ⟨P y v, hvT, ?_⟩
    have h4 := mfderiv_fieldDeriv hS hsm (hξ a) hya hvT
    have h5 : mvfderiv I ψ y (fieldDeriv I (ξ a) y (P y v)) ∈ E₂ := by
      refine (hE₂ _).2 ((hL y hy hSy _).symm.trans ?_)
      exact (congrArg (mvfderiv I ψ y) h4).trans (map_neg (mvfderiv I ψ y) _)
    -- the derivative of `F` at `z`
    have h6 : fderiv ℝ (F (ξ a)) z v = N (mvfderiv I ψ y (fieldDeriv I (ξ a) y (P y v))) := by
      have h7 : MDifferentiableAt I 𝓘(ℝ, E) (u (ξ a)) y :=
        (hu (hξ a).contMDiff y hy).mdifferentiableAt (by simp)
      have h8 := mvfderiv_comp_apply_of_eq (g := u (ξ a)) (f := ψ.symm) (y := y) (ψ y) h7
        ((hψ' _ (ψ.map_source hy)).mdifferentiableAt (by simp)) (ψ.left_inv hy) (v : E)
      have h9 : ContDiffAt ℝ ∞ (u (ξ a) ∘ ψ.symm) (z : E) := contMDiffAt_iff_contDiffAt.1
        ((hu (hξ a).contMDiff _ (hQs z hz).1).comp (z : E) (hψ' _ hz.1))
      have h10 := N.hasFDerivAt.comp z (((h9.differentiableAt (by simp)).hasFDerivAt).comp z
        E₁.subtypeL.hasFDerivAt)
      have h11 : fderiv ℝ (F (ξ a)) z v = N (fderiv ℝ (u (ξ a) ∘ ψ.symm) (z : E) v) :=
        DFunLike.congr_fun h10.fderiv v
      rw [h11]
      refine congrArg N ?_
      refine Eq.trans ?_ (h8.trans (mvfderiv_directional (hψ y hy) ((hξ a).contMDiff y) hya.2 _))
      rw [mvfderiv_eq_fderiv]
      rfl
    rw [h6] at hv
    have h7 : N (mvfderiv I ψ y (fieldDeriv I (ξ a) y (P y v))) =
      ⟨mvfderiv I ψ y (fieldDeriv I (ξ a) y (P y v)), h5⟩ := hN ⟨_, h5⟩
    rw [h7] at hv
    exact hinj y hy _ _ (congrArg Subtype.val hv)

/-- **Generic normal fields are transverse.** Let the fields `ξ(a) = ξ₀ + B(a)` be normal fields on
the fixed set of a smooth involution `S`, linear in the parameter `a`, and let the vectors `B(x) a`
fill the normal space at the fixed points `x` in the open set `O`. For almost all `a` the field
`ξ(a)` is transverse at its zeros on the fixed set in `O`. -/
theorem exists_null_set_field [T2Space X] [SecondCountableTopology X] (ν : Measure A)
    [ν.IsAddHaarMeasure]
    (hS : Function.Involutive S) (hsm : ContMDiff I I ∞ S) {O : Set X} (hO : IsOpen O)
    {ξ : A → ∀ x, TangentSpace I x} {ξ₀ : ∀ x, TangentSpace I x} {B : ∀ x, A → TangentSpace I x}
    (hξ : ∀ a, IsNormalField I S (ξ a))
    (h₀ : ContMDiff I I.tangent ∞ fun x => (⟨x, ξ₀ x⟩ : TangentBundle I X))
    (hB : ∀ a, ContMDiff I I.tangent ∞ fun x => (⟨x, B x a⟩ : TangentBundle I X))
    (hBl : ∀ x, IsLinearMap ℝ (B x)) (hadd : ∀ a x, ξ a x = ξ₀ x + B x a)
    (hBs : ∀ x ∈ O, S x = x → ∀ w : TangentSpace I x, (mfderiv I I S x w : E) = -(w : E) →
      ∃ a, B x a = w) :
    ν {a | ∃ y ∈ O, y ∈ zeroSet I S (ξ a) ∧ ¬ ∀ w : TangentSpace I y,
      (mfderiv I I S y w : E) = -(w : E) → ∃ v : TangentSpace I y,
        (mfderiv I I S y v : E) = v ∧ fieldDeriv I (ξ a) y v = w} = 0 := by
  have key : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ν {a | ∃ y ∈ O ∩ U, y ∈ zeroSet I S (ξ a) ∧
      ¬ ∀ w : TangentSpace I y, (mfderiv I I S y w : E) = -(w : E) → ∃ v : TangentSpace I y,
        (mfderiv I I S y v : E) = v ∧ fieldDeriv I (ξ a) y v = w} = 0 := fun x₀ => by
    by_cases hx₀ : S x₀ = x₀
    · exact exists_null_set_field_nhds ν hS hsm hO hξ h₀ hB hBl hadd hBs hx₀
    · refine ⟨{x | S x ≠ x}, (isOpen_ne_fun hsm.continuous continuous_id).mem_nhds hx₀, ?_⟩
      convert measure_empty (μ := ν) using 2
      refine eq_empty_iff_forall_notMem.2 fun a ha => ?_
      obtain ⟨y, hy, hya, -⟩ := ha
      exact hy.2 hya.1
  choose U hU hUν using key
  obtain ⟨C, hC, hCU⟩ := TopologicalSpace.countable_cover_nhds hU
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hC).2 fun x _ => hUν x)
  rintro a ⟨y, hyO, hy⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hCU ▸ mem_univ y)
  exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hyO, hyx⟩, hy⟩

end TopComb.NormalFieldCuts
