module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.VectorBundle.Contractible

/-!
# Frames along paths

* `TopComb.GenusLocalization.exists_path_coordinates`: linear coordinates of the fibres of a real
  vector bundle over the points of a path;
* `TopComb.GenusLocalization.exists_complement_frame`: let `ξ → N` be a bundle with a fibrewise
  linear map into a bundle `E → M`, let `h_s : V → E` be frames of `E` over a path, and let the
  composite `ξ → E → V → W` with a linear map `V → W` be bijective on the fibres. Then the inverse
  maps are a continuous path of frames of `ξ`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology unitInterval

namespace TopComb.GenusLocalization

section Coordinates

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **Coordinates along a path.** The fibres of a real vector bundle over the points of a path `γ`
have linear coordinates, such that a family of vectors over `γ` is continuous if and only if its
coordinates are continuous. -/
theorem exists_path_coordinates {γ : I → B} (hγ : Continuous γ) :
    ∃ θ : ∀ s, E (γ s) ≃ₗ[ℝ] F, ∀ {Z : Type} [TopologicalSpace Z] {ρ : Z → I}, Continuous ρ →
      ∀ a : ∀ z, E (γ (ρ z)), (Continuous fun z ↦ (⟨γ (ρ z), a z⟩ : TotalSpace F E)) ↔
        Continuous fun z ↦ θ (ρ z) (a z) := by
  let g : C(I, B) := ⟨γ, hγ⟩
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ContractibleSpace I := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  have h₁ (b : B) : IsTopologicalAddGroup (E b) :=
    (VectorBundle.continuousLinearEquivAt ℝ F E b).toHomeomorph.isInducing.isTopologicalAddGroup
      (VectorBundle.continuousLinearEquivAt ℝ F E b)
  have h₂ (b : B) : ContinuousSMul ℝ (E b) :=
    (VectorBundle.continuousLinearEquivAt ℝ F E b).toHomeomorph.isInducing.continuousSMul
      continuous_id fun {c x} ↦
        map_smul (VectorBundle.continuousLinearEquivAt ℝ F E b) c x
  have (s : I) : IsTopologicalAddGroup ((g *ᵖ E) s) := h₁ (γ s)
  have (s : I) : ContinuousSMul ℝ ((g *ᵖ E) s) := h₂ (γ s)
  obtain ⟨e, _, he⟩ := TauCeti.exists_trivialization_baseSet_eq_univ_of_contractibleSpace ℝ F
    (g *ᵖ E)
  have hs (s : I) : s ∈ e.baseSet := he ▸ mem_univ s
  refine ⟨fun s ↦ e.linearEquivAt ℝ s (hs s), fun {Z _ ρ} hρ a ↦ ?_⟩
  let a' (z : Z) : TotalSpace F (g *ᵖ E) := ⟨ρ z, a z⟩
  have h : (Continuous fun z ↦ (⟨γ (ρ z), a z⟩ : TotalSpace F E)) ↔ Continuous a' := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E g).continuous_iff]
    exact ⟨fun h ↦ hρ.prodMk h, fun h ↦ h.snd⟩
  rw [h]
  constructor
  · intro ha
    have h₃ : Continuous fun z ↦ e (a' z) :=
      e.continuousOn.comp_continuous ha fun z ↦ e.mem_source.2 (hs _)
    exact h₃.snd
  · intro ha
    have h₃ : Continuous fun z ↦ e.toOpenPartialHomeomorph.symm (ρ z, (e (a' z)).2) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (hρ.prodMk ha) fun z ↦
        e.mem_target.2 (hs _)
    refine h₃.congr fun z ↦ ?_
    have h₄ : ((ρ z, (e (a' z)).2) : I × F) = e (a' z) :=
      Prod.ext (e.coe_fst (x := a' z) (e.mem_source.2 (hs _))).symm rfl
    rw [h₄]
    exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 (hs _))

end Coordinates

/-- The inverses of a continuous family of linear isomorphisms are a continuous family. -/
theorem continuous_symm_of_continuous {Z V W : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : Z → V ≃ₗ[ℝ] W) (h : ∀ v, Continuous fun z ↦ Φ z v) {w : Z → W} (hw : Continuous w) :
    Continuous fun z ↦ (Φ z).symm (w z) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let Ψ (z : Z) : V ≃L[ℝ] W := (Φ z).toContinuousLinearEquiv
  have h₁ : Continuous fun z ↦ (Ψ z : V →L[ℝ] W) := continuous_clm_apply.2 h
  have h₂ : Continuous fun z ↦ ContinuousLinearMap.inverse (Ψ z : V →L[ℝ] W) :=
    continuous_iff_continuousAt.2 fun z ↦
      (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (Ψ z)).continuousAt.comp
        (f := fun z ↦ (Ψ z : V →L[ℝ] W)) h₁.continuousAt
  refine (h₂.clm_apply hw).congr fun z ↦ ?_
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

section Complement

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {Fξ : Type*} [NormedAddCommGroup Fξ] [NormedSpace ℝ Fξ] [FiniteDimensional ℝ Fξ]
  {ξ : N → Type*} [∀ b, AddCommGroup (ξ b)] [∀ b, Module ℝ (ξ b)]
  [∀ b, TopologicalSpace (ξ b)] [TopologicalSpace (TotalSpace Fξ ξ)] [FiberBundle Fξ ξ]
  [VectorBundle ℝ Fξ ξ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] {f : N → M} (T : ∀ x, ξ x →ₗ[ℝ] E (f x))
  (hT : Continuous fun p : TotalSpace Fξ ξ ↦ (⟨f p.proj, T p.proj p.2⟩ : TotalSpace F E))
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : I → N} (hγ : Continuous γ)
  (h : ∀ s, V ≃ₗ[ℝ] E (f (γ s)))
  (hh : ∀ v, Continuous fun s ↦ (⟨f (γ s), h s v⟩ : TotalSpace F E)) (q : V →ₗ[ℝ] W)
  (hq : ∀ s, Function.Bijective fun v ↦ q ((h s).symm (T (γ s) v)))

include hT hγ hh hq

/-- **Frames of a complement along a path.** Let `T : ξ → E` be a continuous and fibrewise linear
map of real vector bundles over `f`, let `h_s : V → E_{f(γ(s))}` be a continuous path of frames of
`E`, and let `q : V → W` be a linear map such that `q ∘ h_s⁻¹ ∘ T` is bijective on the fibre of `ξ`
over `γ(s)`. The inverse maps `A_s : W → ξ_{γ(s)}` depend continuously on `s`. -/
theorem exists_complement_frame : ∃ A : ∀ s, W ≃ₗ[ℝ] ξ (γ s),
    (∀ s w, q ((h s).symm (T (γ s) (A s w))) = w) ∧
      Continuous fun p : I × W ↦ (⟨γ p.1, A p.1 p.2⟩ : TotalSpace Fξ ξ) := by
  have hfγ : Continuous (f ∘ γ) :=
    (FiberBundle.continuous_proj F E).comp (hh 0)
  obtain ⟨θ, hθ⟩ := exists_path_coordinates (F := Fξ) (E := ξ) hγ
  obtain ⟨η, hη⟩ := exists_path_coordinates (F := F) (E := E) hfγ
  let q' : V →L[ℝ] W := LinearMap.toContinuousLinearMap q
  let C (s : I) : ξ (γ s) ≃ₗ[ℝ] W :=
    LinearEquiv.ofBijective (q ∘ₗ (h s).symm.toLinearMap ∘ₗ T (γ s)) (hq s)
  let D (s : I) : Fξ ≃ₗ[ℝ] W := (θ s).symm.trans (C s)
  have hD (w : Fξ) : Continuous fun s ↦ D s w := by
    have h₁ : Continuous fun s ↦ (⟨γ s, (θ s).symm w⟩ : TotalSpace Fξ ξ) :=
      (hθ continuous_id _).2 (by simpa using continuous_const)
    have h₂ := (hη continuous_id (fun s ↦ T (γ s) ((θ s).symm w))).1 (hT.comp h₁)
    have h₃ := continuous_symm_of_continuous (fun s ↦ (h s).trans (η s))
      (fun v ↦ (hη continuous_id (fun s ↦ h s v)).1 (hh v)) h₂
    refine (q'.continuous.comp h₃).congr fun s ↦ ?_
    exact congrArg (fun a ↦ q ((h s).symm a)) ((η s).symm_apply_apply _)
  refine ⟨fun s ↦ (C s).symm, fun s w ↦ (C s).apply_symm_apply w, ?_⟩
  refine (hθ continuous_fst fun p : I × W ↦ (C p.1).symm p.2).2 ?_
  exact continuous_symm_of_continuous (fun p : I × W ↦ D p.1) (fun w ↦ (hD w).comp continuous_fst)
    continuous_snd

end Complement

end TopComb.GenusLocalization
