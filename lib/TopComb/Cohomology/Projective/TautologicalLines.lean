module

public import TauCeti.Topology.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.EulerClass
public import Mathlib.Topology.Algebra.Projectivization

public section

/-!
# Tautological lines on projective spaces

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/TautologicalLines.lean`.
-/

noncomputable section
namespace TopComb.Geometry.ProjectiveLines

open Bundle Set Module TauCeti
open scoped LinearAlgebra.Projectivization

variable {B D W : Type} [TopologicalSpace B] [DivisionRing D] [Algebra ℝ D]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Module D W] [IsScalarTower ℝ D W]
  (lines : B ≃ₜ ℙ D W)

/-- The real subspace underlying the line represented by a projective point. -/
abbrev fiber (b : B) : Submodule ℝ (Trivial B W b) :=
  (lines b).submodule.restrictScalars ℝ

/-- A continuous local choice of a nonzero representative on a neighborhood of every point. -/
@[expose] def HasLocalRepresentatives : Prop := ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
  ∃ v : B → W, ContinuousOn v U ∧ ∀ y ∈ U, ∃ hv : v y ≠ 0, Projectivization.mk D (v y) hv = lines y

/-- Multiplying a local representative by a real basis of the division algebra gives a
continuous local frame of the tautological real subbundle. -/
theorem local_frames [ContinuousConstSMul D W] {ι : Type} (basis : Basis ι ℝ D)
    (hl : HasLocalRepresentatives lines) : HasLocalSubbundleFrames W ι (fiber lines) := by
  rw [hasLocalSubbundleFrames_iff]
  intro b
  obtain ⟨U,ho,hb,v,hv,hline⟩ := hl b
  refine ⟨U,ho,hb,fun i y => basis i • v y, ?_⟩
  constructor
  · intro i
    exact (Trivial.homeomorphProd B W).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk (hv.const_smul (basis i)))
  · intro y hy
    obtain ⟨hn,_⟩ := hline y hy
    let f := (LinearMap.toSpanSingleton D W (v y)).restrictScalars ℝ
    exact basis.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr
      (fun a c h => (LinearEquiv.toSpanNonzeroSingleton D W (v y) hn).injective (Subtype.ext h)))
  · intro y hy
    obtain ⟨hn,hy⟩ := hline y hy
    let f := (LinearMap.toSpanSingleton D W (v y)).restrictScalars ℝ
    change Submodule.span ℝ (range (f ∘ basis)) = _
    rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top]
    rw [fiber, ← hy, Projectivization.submodule_mk]
    exact congrArg (Submodule.restrictScalars ℝ) (LinearMap.range_toSpanSingleton (R := D) (v y))

private theorem mk_eq_of_mem {v : W} (hv : v ≠ 0) {b : B} (hm : v ∈ fiber lines b) :
    Projectivization.mk D v hv = lines b := by
  conv_rhs => rw [← (lines b).mk_rep]
  apply (Projectivization.mk_eq_mk_iff' D _ _ _ _).2
  apply Submodule.mem_span_singleton.mp
  exact (lines b).submodule_eq ▸ (show v ∈ (lines b).submodule from hm)

/-- A nonzero tautological vector determines its own base point. Forgetting this base
point identifies the punctured total space homeomorphically with the punctured ambient space. -/
def puncturedHomeomorph (F : Type) :
    letI := subbundleTopology W (F' := F) (fiber lines)
    zeroSectionCompl F (fun b => fiber lines b) ≃ₜ {v : W // v ≠ 0} := by
  letI := subbundleTopology W (F' := F) (fiber lines)
  let I := isEmbedding_totalSpace_subbundle W F (fiber lines)
  let e := Trivial.homeomorphProd B W
  let point := fun v : {v : W // v ≠ 0} => lines.symm (Projectivization.mk' D v)
  have hm (v : {v : W // v ≠ 0}) : v.1 ∈ fiber lines (point v) := by
    change v.1 ∈ (lines (lines.symm _)).submodule
    rw [lines.apply_symm_apply]
    exact Submodule.mem_span_singleton_self _
  refine {
    toFun := fun z => ⟨z.1.2.1, fun h => (mem_zeroSectionCompl.mp z.2) (Subtype.ext h)⟩
    invFun := fun v => ⟨⟨point v, ⟨v.1, hm v⟩⟩, mem_zeroSectionCompl.mpr (fun h => v.2 (congrArg Subtype.val h))⟩
    left_inv := ?_
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_snd.comp ((e.continuous.comp I.continuous).comp
      continuous_subtype_val)).subtype_mk _
    continuous_invFun := ?_ }
  · rintro ⟨⟨b,⟨v,hv⟩⟩,hn⟩
    apply Subtype.ext
    apply I.injective
    apply e.injective
    have hv₀ : (v : W) ≠ 0 := fun h => (mem_zeroSectionCompl.mp hn) (Subtype.ext h)
    change (point ⟨v,hv₀⟩, (v : W)) = (b,v)
    exact Prod.ext (lines.symm_apply_eq.mpr (mk_eq_of_mem lines hv₀ hv)) rfl
  · apply Continuous.subtype_mk
    apply I.isInducing.continuous_iff.mpr
    apply e.isInducing.continuous_iff.mpr
    exact (lines.symm.continuous.comp Projectivization.continuous_mk').prodMk continuous_subtype_val

end TopComb.Geometry.ProjectiveLines
