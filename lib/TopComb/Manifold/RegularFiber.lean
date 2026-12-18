module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

/-! # Local homeomorphisms on regular fibers -/

noncomputable section

open Function Set Topology

namespace TopComb

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- If the derivative of the pair `(q, f)` is bijective at a point of a scalar fiber, then the
restriction of `f` to that fiber is a local homeomorphism there. -/
theorem isLocalHomeomorphOn_restrict_of_surjective_fderiv
    {q : X → ℝ} {f : X → Y} {a : ℝ} {s : Set {x : X // q x = a}}
    (hdim : Module.finrank ℝ X = Module.finrank ℝ (ℝ × Y))
    (hdiff : ∀ x ∈ s, ContDiffAt ℝ 1 (fun y => (q y, f y)) x.1)
    (hreg : ∀ x ∈ s, Surjective (fderiv ℝ (fun y => (q y, f y)) x.1)) :
    IsLocalHomeomorphOn (fun x : {x : X // q x = a} => f x.1) s := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  let F : X → ℝ × Y := fun y => (q y, f y)
  let L := fderiv ℝ F x.1
  have hL : Bijective L :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hreg x hx),
      hreg x hx⟩
  let eL : X ≃L[ℝ] ℝ × Y := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  have hF : ContDiffAt ℝ 1 F x.1 := hdiff x hx
  have hderiv : HasFDerivAt F (eL : X →L[ℝ] ℝ × Y) x.1 :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  let e := hF.toOpenPartialHomeomorph F hderiv one_ne_zero
  have he : (e : X → ℝ × Y) = F := hF.toOpenPartialHomeomorph_coe hderiv one_ne_zero
  let U : Set {x : X // q x = a} := Subtype.val ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_subtype_val
  refine ⟨U, hU.mem_nhds (hF.mem_toOpenPartialHomeomorph_source hderiv one_ne_zero), ?_⟩
  let lift : U → e.source := fun z => ⟨z.1.1, z.2⟩
  have hsub : IsEmbedding (fun z : U => z.1.1) :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : {x : X // q x = a} → X)).comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : U → {x : X // q x = a}))
  have hlift : IsEmbedding lift :=
    (IsEmbedding.of_comp_iff (f := lift) IsEmbedding.subtypeVal).mp hsub
  let image : U → Y := fun z => f z.1.1
  have hvalue (z : U) : e z.1.1 = (a, image z) := by
    rw [he]
    exact Prod.ext z.1.2 rfl
  have hcomp : Prod.mk a ∘ image = (e.source.domRestrict e) ∘ lift := by
    funext z
    exact (hvalue z).symm
  have hemb : IsEmbedding image := by
    apply (IsEmbedding.of_comp_iff (f := image) (isEmbedding_prodMkRight a)).mp
    rw [hcomp]
    exact e.isOpenEmbedding_restrict.isEmbedding.comp hlift
  have hRange : range image = Prod.mk a ⁻¹' e.target := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_preimage, ← hvalue z]
      exact e.map_source z.2
    · intro hy
      obtain ⟨hyq, hyf⟩ := Prod.mk.inj (show (q (e.symm (a, y)), f (e.symm (a, y))) = (a, y) by
        rw [← show e (e.symm (a, y)) = (q (e.symm (a, y)), f (e.symm (a, y))) from
          congrFun he _]
        exact e.right_inv hy)
      exact ⟨⟨⟨e.symm (a, y), hyq⟩, e.map_target hy⟩, hyf⟩
  exact ⟨hemb, hRange ▸ e.open_target.preimage (continuous_const.prodMk continuous_id)⟩

end TopComb
