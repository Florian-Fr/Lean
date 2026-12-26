module

public import TauCeti.Analysis.Calculus.Sard.LowDimension
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Parametric transversality to zero

* `TopComb.NormalFieldCuts.exists_null_set_param`: let `s : E → F` and `B : E → Hom(A, F)` be smooth
  on an open set `O`, with `B(x)` onto for `x ∈ O`. For almost all `a ∈ A` the derivative of
  `x ↦ s(x) + B(x) a` is onto at each zero in `O`;
* `TopComb.NormalFieldCuts.exists_null_set_param_manifold`: the same on a manifold.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module MeasureTheory

open scoped ContDiff Manifold

namespace TopComb.NormalFieldCuts

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- **Smooth right inverses** of a smooth family of surjective linear maps. -/
theorem exists_smooth_rightInverse {B : E → A →L[ℝ] F} {O : Set E}
    (hB : ∀ x ∈ O, ContDiffAt ℝ ∞ B x) (hs : ∀ x ∈ O, Function.Surjective (B x)) :
    ∃ C : E → F →L[ℝ] A, (∀ x ∈ O, ContDiffAt ℝ ∞ C x) ∧ ∀ x ∈ O, ∀ w, B x (C x w) = w := by
  let Q : E → F →L[ℝ] F := fun x => (B x).comp (ContinuousLinearMap.adjoint (B x))
  have hadj : ∀ x ∈ O, ContDiffAt ℝ ∞ (fun x => ContinuousLinearMap.adjoint (B x)) x :=
    fun x hx => ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := A)
      (F := F)).toContinuousLinearEquiv.contDiff.contDiffAt).comp x (hB x hx)
  have hQ : ∀ x ∈ O, ContDiffAt ℝ ∞ Q x := fun x hx => (hB x hx).clm_comp (hadj x hx)
  have hinv : ∀ x ∈ O, (Q x).IsInvertible := fun x hx => by
    have h1 : Function.Injective (Q x) := (injective_iff_map_eq_zero _).2 fun w hw => by
      have h2 : ContinuousLinearMap.adjoint (B x) w = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left]
        change inner ℝ w (Q x w) = 0
        rw [hw, inner_zero_right]
      obtain ⟨a, rfl⟩ := hs x hx w
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_right, h2,
        inner_zero_right]
    exact ⟨(LinearEquiv.ofInjectiveEndo (Q x : F →ₗ[ℝ] F) h1).toContinuousLinearEquiv, by
      ext w; rfl⟩
  refine ⟨fun x => (ContinuousLinearMap.adjoint (B x)).comp (Q x).inverse, fun x hx =>
    (hadj x hx).clm_comp (ContDiffAt.comp x (hinv x hx).contDiffAt_map_inverse (hQ x hx)),
    fun x hx w => ?_⟩
  exact DFunLike.congr_fun (hinv x hx).self_comp_inverse w

/-- **Parametric transversality to zero.** Let `s : E → F` and `B : E → Hom(A, F)` be smooth on the
open set `O`, with `B(x)` onto for `x ∈ O`. For almost all `a ∈ A` the derivative of
`x ↦ s(x) + B(x) a` is onto at each zero in `O`. -/
theorem exists_null_set_param [MeasurableSpace A] [BorelSpace A] (ν : Measure A)
    [ν.IsAddHaarMeasure] {s : E → F} {B : E → A →L[ℝ] F} {O : Set E} (hO : IsOpen O)
    (hs : ∀ x ∈ O, ContDiffAt ℝ ∞ s x) (hB : ∀ x ∈ O, ContDiffAt ℝ ∞ B x)
    (hBs : ∀ x ∈ O, Function.Surjective (B x)) :
    ν {a | ∃ x ∈ O, s x + B x a = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun z => s z + B z a) x)} = 0 := by
  obtain ⟨C, hC, hBC⟩ := exists_smooth_rightInverse hB hBs
  let Ψ : E × A → A := fun p => p.2 - C p.1 (s p.1 + B p.1 p.2)
  let U : Set (E × A) := Prod.fst ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_fst
  have hΨ : ∀ p ∈ U, ContDiffAt ℝ ∞ Ψ p := fun p hp => by
    have h1 := (hs _ hp).comp p contDiffAt_fst
    have h2 := (hB _ hp).comp p contDiffAt_fst
    have h3 := (hC _ hp).comp p contDiffAt_fst
    exact contDiffAt_snd.sub (h3.clm_apply (h1.add (h2.clm_apply contDiffAt_snd)))
  have hzero : ∀ p ∈ U, s p.1 + B p.1 (Ψ p) = 0 := fun p hp => by
    change s p.1 + B p.1 (p.2 - C p.1 (s p.1 + B p.1 p.2)) = 0
    rw [map_sub, hBC _ hp]
    abel
  refine measure_mono_null ?_ (TauCeti.addHaar_image_criticalPoints_eq_zero (U := U) ν hΨ
    (n := ∞) (WithTop.coe_le_coe.2 (le_top (a := ((_ : ℕ) : ℕ∞)))))
  rintro a ⟨x, hx, h0, h1⟩
  have hval : Ψ (x, a) = a := by
    change a - C x (s x + B x a) = a
    rw [h0, map_zero, sub_zero]
  refine ⟨(x, a), ⟨hx, fun hsurj => h1 fun w => ?_⟩, hval⟩
  have hsd := ((hs x hx).differentiableAt (by simp)).hasFDerivAt
  have hBd := ((hB x hx).differentiableAt (by simp)).hasFDerivAt
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := A) (p := (x, a))
  have hΨd := ((hΨ (x, a) hx).differentiableAt (by simp)).hasFDerivAt
  have hd1 := (HasFDerivAt.comp (x, a) (g := s) hsd hfst).add
    ((HasFDerivAt.comp (x, a) (g := B) hBd hfst).clm_apply hΨd)
  have hd2 := hd1.unique ((hasFDerivAt_const (0 : F) (x, a)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) fun p hp => hzero p hp))
  obtain ⟨c, hc⟩ := hBs x hx (-w)
  obtain ⟨v, hv⟩ := hsurj c
  refine ⟨v.1, ?_⟩
  have h2 := DFunLike.congr_fun hd2 v
  have h3 := (hsd.add (hBd.clm_apply (hasFDerivAt_const a x))).fderiv
  change fderiv ℝ (fun z => s z + B z a) x = _ at h3
  rw [h3]
  have h4 : fderiv ℝ s x v.1 + (B x (fderiv ℝ Ψ (x, a) v) + fderiv ℝ B x v.1 (Ψ (x, a))) = 0 := h2
  rw [hv, hval, hc] at h4
  change fderiv ℝ s x v.1 + (B x 0 + fderiv ℝ B x v.1 a) = w
  rw [map_zero, zero_add]
  rw [← sub_eq_zero, ← h4]
  abel

variable {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace H] {I : ModelWithCorners ℝ EM H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M]

/-- **Parametric transversality to zero on a manifold.** Let `s : M → F` and `B : M → Hom(A, F)` be
smooth on the open set `O` of a manifold without boundary, with `B(x)` onto for `x ∈ O`. For almost
all `a ∈ A` the derivative of `x ↦ s(x) + B(x) a` is onto at each zero in `O`. -/
theorem exists_null_set_param_manifold [MeasurableSpace A] [BorelSpace A] (ν : Measure A)
    [ν.IsAddHaarMeasure] {s : M → F} {B : M → A →L[ℝ] F} {O : Set M} (hO : IsOpen O)
    (hs : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, F) ∞ s x)
    (hB : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, A →L[ℝ] F) ∞ B x)
    (hBs : ∀ x ∈ O, Function.Surjective (B x)) :
    ν {a | ∃ x ∈ O, s x + B x a = 0 ∧
      ¬ Function.Surjective (mvfderiv I (fun z => s z + B z a) x)} = 0 := by
  let N : M → Set A := fun x₀ => {a | ∃ x ∈ O ∩ (chartAt H x₀).source, s x + B x a = 0 ∧
    ¬ Function.Surjective (mvfderiv I (fun z => s z + B z a) x)}
  have hN : ∀ x₀, ν (N x₀) = 0 := fun x₀ => by
    let φ := extChartAt I x₀
    have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' O) :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hO
    have hφ : ∀ z ∈ φ.target ∩ φ.symm ⁻¹' O, ContMDiffAt 𝓘(ℝ, EM) I ∞ φ.symm z := fun z hz =>
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz.1)
    refine measure_mono_null ?_ (exists_null_set_param ν hopen (s := s ∘ φ.symm) (B := B ∘ φ.symm)
      (fun z hz => contMDiffAt_iff_contDiffAt.1 ((hs _ hz.2).comp z (hφ z hz)))
      (fun z hz => contMDiffAt_iff_contDiffAt.1 ((hB _ hz.2).comp z (hφ z hz)))
      fun z hz => hBs _ hz.2)
    rintro a ⟨x, ⟨hx, hx'⟩, h0, h1⟩
    have hxs : x ∈ φ.source := by rwa [extChartAt_source]
    have h2 : φ.symm (φ x) = x := φ.left_inv hxs
    refine ⟨φ x, ⟨φ.map_source hxs, by rwa [mem_preimage, h2]⟩, ?_, fun h3 => h1 ?_⟩
    · change s (φ.symm (φ x)) + B (φ.symm (φ x)) a = 0
      rw [h2, h0]
    · have hd : MDifferentiableAt I 𝓘(ℝ, F) (fun z => s z + B z a) x :=
        ((hs x hx).add ((hB x hx).clm_apply contMDiffAt_const)).mdifferentiableAt (by simp)
      rw [← TauCeti.isRegularPoint_iff_surjective_mvfderiv,
        TauCeti.isRegularPoint_iff_surjective_fderiv_extChartAt hd hx' (mem_chart_source F _)]
      exact h3
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.countable_cover_nhds (α := M)
    (f := fun x₀ => (chartAt H x₀).source) fun x₀ => chart_source_mem_nhds H x₀
  refine measure_mono_null ?_ ((measure_biUnion_null_iff ht).2 fun x₀ _ => hN x₀)
  rintro a ⟨x, hx, h0, h1⟩
  obtain ⟨x₀, hx₀, h2⟩ := mem_iUnion₂.1 (htu.ge (mem_univ x))
  exact mem_iUnion₂.2 ⟨x₀, hx₀, x, ⟨hx, h2⟩, h0, h1⟩

end TopComb.NormalFieldCuts
