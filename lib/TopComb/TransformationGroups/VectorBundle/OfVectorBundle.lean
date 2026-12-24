module

public import Mathlib.Topology.VectorBundle.Basic
public import TopComb.TransformationGroups.VectorBundle.Equivariant

/-!
# Comparison with vector bundles with a fixed model fibre

Mathlib's `VectorBundle 𝕜 F A` is a family `A` of vector spaces with a topology on the total space
`Bundle.TotalSpace F A` and trivializations with the fixed model fibre `F`. For finite-dimensional
`F` it is a vector bundle in the sense of `TopVectorBundle`, of constant rank `dim F`
(`TopVectorBundle.ofVectorBundle`), and a continuous action of `G` on the total space which is
linear on the fibres makes it an equivariant vector bundle
(`EquivariantVectorBundle.ofVectorBundle`).

For a finite group `G`, `TopComb.BurnsideRing.BundleRetractVector` starts from the same data and
constructs a `BundleAtlas`, the form in which vector bundles are used there.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology

namespace TopComb

universe u v w t

open LinearBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (A : X → Type v) [∀ x, AddCommGroup (A x)] [∀ x, Module 𝕜 (A x)]
  [TopologicalSpace (TotalSpace F A)] [∀ x, TopologicalSpace (A x)] [FiberBundle F A]
  [VectorBundle 𝕜 F A]

/-- The total space of `A`, with the model fibre replaced. -/
def retotal : LinearBundle.Total A ≃ TotalSpace F A where
  toFun e := ⟨e.proj, e.2⟩
  invFun e := ⟨e.proj, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace TopVectorBundle

include 𝕜 in
theorem exists_trivialization_ofVectorBundle (x : X) :
    letI : TopologicalSpace (LinearBundle.Total A) := .induced (retotal F A) inferInstance
    ∃ (n : ℕ) (e : Trivialization (Fin n → 𝕜) (π Unit A)), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, IsLinearMap 𝕜 fun v : A y => (e ⟨y, v⟩).2 := by
  let _ : TopologicalSpace (LinearBundle.Total A) := .induced (retotal F A) inferInstance
  have hc : Continuous (retotal F A) := continuous_induced_dom
  let e := trivializationAt F A x
  let φ : LocalFrame 𝕜 A F := .ofMaps e.open_baseSet (fun d => (e (retotal F A d)).2)
    (fun p => (retotal F A).symm (e.toOpenPartialHomeomorph.symm p))
    (continuous_snd.comp_continuousOn (e.continuousOn.comp hc.continuousOn fun d hd =>
      e.mem_source.2 hd))
    (by
      rw [(⟨rfl⟩ : IsInducing (retotal F A)).continuousOn_iff]
      exact e.toOpenPartialHomeomorph.symm.continuousOn.mono e.target_eq.ge)
    fun y hy => ⟨e.linearEquivAt 𝕜 y hy, fun v => rfl, fun v => by
      rw [Equiv.symm_apply_eq, ← e.mk_symm hy]
      rfl⟩
  exact φ.exists_trivialization ((FiberBundle.continuous_proj F A).comp hc)
    (mem_baseSet_trivializationAt F A x)

variable (𝕜) in
/-- A Mathlib vector bundle with finite-dimensional model fibre, as a `TopVectorBundle`. -/
def ofVectorBundle : TopVectorBundle.{u, v, w} 𝕜 X where
  Fiber := A
  topologicalSpace := .induced (retotal F A) inferInstance
  exists_trivialization := exists_trivialization_ofVectorBundle F A

variable (𝕜) in
/-- The total space is unchanged. -/
def ofVectorBundleHomeomorph : (ofVectorBundle 𝕜 F A).Total ≃ₜ TotalSpace F A where
  toEquiv := retotal F A
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem ofVectorBundleHomeomorph_mk (x : X) (v : A x) :
    ofVectorBundleHomeomorph 𝕜 F A ⟨x, v⟩ = ⟨x, v⟩ :=
  rfl

end TopVectorBundle

namespace EquivariantVectorBundle

variable {G : Type t} [Group G] [TopologicalSpace G] [MulAction G X] [MulAction G (TotalSpace F A)]
  [ContinuousSMul G (TotalSpace F A)]
  (h : ∀ (g : G) (x : X), ∃ L : A x →ₗ[𝕜] A (g • x), ∀ v, g • (⟨x, v⟩ : TotalSpace F A) =
    ⟨g • x, L v⟩)

/-- **A vector bundle with a continuous, fibrewise linear action** of `G` on its total space over
the action on `X`, as an equivariant vector bundle. -/
def ofVectorBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  let Φ := TopVectorBundle.ofVectorBundleHomeomorph 𝕜 F A
  letI : MulAction G (TopVectorBundle.ofVectorBundle 𝕜 F A).Total := Φ.toEquiv.mulAction G
  { TopVectorBundle.ofVectorBundle 𝕜 F A with
    mulAction := Φ.toEquiv.mulAction G
    continuousSMul := ⟨Φ.symm.continuous.comp
      (continuous_fst.smul (Φ.continuous.comp continuous_snd))⟩
    linearAt_smul := fun g x => by
      obtain ⟨L, hL⟩ := h g x
      exact ⟨L, fun v => congrArg Φ.symm (hL v)⟩ }

/-- The total space, with its action, is unchanged. -/
theorem ofVectorBundleHomeomorph_smul (g : G) (e : (ofVectorBundle F A h).Total) :
    TopVectorBundle.ofVectorBundleHomeomorph 𝕜 F A (g • e) =
      g • TopVectorBundle.ofVectorBundleHomeomorph 𝕜 F A e :=
  rfl

end EquivariantVectorBundle

end TopComb
