module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.VectorBundle.Orientation.Cover

/-!
# Orientability by means of loops

Let `E → B` be a real vector bundle over a connected and locally path connected space, and let `b`
be a point of `B`. If over every loop `γ` at `b` there is a continuous path of frames
`A_s : W → E_{γ(s)}` such that `A_0⁻¹ A_1` has a positive determinant, then `E` is orientable
(`TopComb.GenusLocalization.nonempty_orientation_of_loops`).
-/

@[expose] public section

noncomputable section

open Bundle Set Topology unitInterval Module TauCeti

namespace TopComb.GenusLocalization

/-- The total space of a local homeomorphism over a locally path connected space is locally path
connected. -/
theorem locallyPathConnectedSpace_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace X := by
  choose e he _ using hf
  let _ : ChartedSpace Y X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }
  exact ChartedSpace.locallyPathConnectedSpace Y X

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module ℝ W]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Two frames of a fibre that differ by an automorphism with a positive determinant give the same
point of the orientation cover. -/
theorem mk_orientation_eq_of_det_pos (c : Basis ι ℝ W) {x y : B} (A : W ≃ₗ[ℝ] E x)
    (A' : W ≃ₗ[ℝ] E y) (K : W →ₗ[ℝ] W) (hK : 0 < LinearMap.det K)
    (h : ∀ w, (⟨x, A w⟩ : TotalSpace F E) = ⟨y, A' (K w)⟩) :
    (⟨x, (c.map A).orientation⟩ : VectorBundleOrientationCover F E ι) =
      ⟨y, (c.map A').orientation⟩ := by
  obtain rfl : x = y := congrArg TotalSpace.proj (h 0)
  have h₁ (w) : A w = A' (K w) := eq_of_heq (TotalSpace.mk.inj (h w)).2
  refine VectorBundleOrientationCover.mk_eq_mk_iff.2 (Eq.symm ?_)
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_map]
  have h₂ : A'.symm ∘ (c.map A) = K ∘ c := funext fun i ↦ by
    rw [Function.comp_apply, Basis.map_apply, h₁, A'.symm_apply_apply, Function.comp_apply]
  rw [h₂, Basis.det_comp, Basis.det_self, mul_one]
  exact hK

variable [FiniteDimensional ℝ F] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Orientability by means of loops.** A real vector bundle over a connected and locally path
connected space is orientable, if there is a point `b` such that over every loop `γ` at `b` there is
a continuous path of frames `A_s : W → E_{γ(s)}` with `A_1 = A_0 ∘ K` and `det K > 0`. -/
theorem nonempty_orientation_of_loops [ConnectedSpace B] [LocallyPathConnectedSpace B]
    (hι : Fintype.card ι = finrank ℝ F) (c : Basis ι ℝ W) (b : B)
    (h : ∀ γ : I → B, Continuous γ → γ 0 = b → γ 1 = b → ∃ (A : ∀ s, W ≃ₗ[ℝ] E (γ s))
      (K : W →ₗ[ℝ] W), (∀ w, Continuous fun s ↦ (⟨γ s, A s w⟩ : TotalSpace F E)) ∧
        0 < LinearMap.det K ∧ ∀ w, (⟨γ 1, A 1 w⟩ : TotalSpace F E) = ⟨γ 0, A 0 (K w)⟩) :
    Nonempty (VectorBundleOrientation F E ι) := by
  rw [VectorBundleOrientation.nonempty_iff_not_connectedSpace hι]
  intro hconn
  have hcov := VectorBundleOrientationCover.isCoveringMap_proj (F := F) (E := E) hι
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hcov.isLocalHomeomorph
  have : PathConnectedSpace (VectorBundleOrientationCover F E ι) :=
    pathConnectedSpace_iff_connectedSpace.2 hconn
  obtain ⟨p, hp⟩ := VectorBundleOrientationCover.surjective_proj (F := F) (E := E) hι b
  let P := PathConnectedSpace.somePath p (VectorBundleOrientationCover.deck p)
  have hP0 : P 0 = p := P.source
  have hP1 : P 1 = VectorBundleOrientationCover.deck p := P.target
  obtain ⟨A, K, hA, hK, hAK⟩ := h (fun s ↦ (P s).proj)
    (VectorBundleOrientationCover.continuous_proj.comp P.continuous)
    (by rw [hP0, hp]) (by rw [hP1, VectorBundleOrientationCover.proj_deck, hp])
  let g (s : I) : VectorBundleOrientationCover F E ι := ⟨(P s).proj, (c.map (A s)).orientation⟩
  have hg : Continuous g := VectorBundleOrientationCover.continuous_mk_basis_orientation
    (VectorBundleOrientationCover.continuous_proj.comp P.continuous) (fun s ↦ c.map (A s))
      fun i ↦ (hA (c i)).congr fun s ↦
        congrArg (TotalSpace.mk (F := F) (P s).proj) (Basis.map_apply c (A s) i).symm
  have hg01 : g 1 = g 0 := mk_orientation_eq_of_det_pos c (A 1) (A 0) K hK hAK
  have hne : P 1 ≠ P 0 := by
    rw [hP0, hP1]
    exact VectorBundleOrientationCover.deck_ne_self p
  rcases VectorBundleOrientationCover.eq_or_eq_deck hι (p := g 0) (q := P 0) rfl with h₀ | h₀
  · have h₁ := hcov.eq_of_comp_eq P.continuous hg rfl 0 h₀
    exact hne (by rw [h₁]; exact hg01)
  · have h₁ := hcov.eq_of_comp_eq P.continuous
      (VectorBundleOrientationCover.deck.continuous.comp hg)
      (funext fun s ↦ (VectorBundleOrientationCover.proj_deck (g s)).symm) 0 h₀
    exact hne (by rw [h₁]; exact congrArg VectorBundleOrientationCover.deck hg01)

end TopComb.GenusLocalization
