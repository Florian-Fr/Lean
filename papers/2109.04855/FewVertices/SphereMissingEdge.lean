module

public import FewVertices.Fary
public import FewVertices.MissingEdgeGeometry
public import FewVertices.Stereographic

@[expose] public section

/-! # A sphere with a missing edge on `d + 5` vertices -/

noncomputable section
namespace FewVertices

open TopComb MissingEdge

/-- Corollary 12. A triangulated `d`-sphere on `d+5` vertices with a missing edge
admits a linear embedding into Euclidean `(d+1)`-space. -/
theorem cor12 {d : ℕ} (K : Cx (d+4))
    (hsphere : Nonempty (K.space ≃ₜ Metric.sphere (0 : Point (d+1)) 1))
    (v w : Fin (d+5)) (hvw : v ≠ w) (hv : {v} ∈ K.faces) (_hw : {w} ∈ K.faces)
    (hedge : {v, w} ∉ K.faces) : EmbedsLinearly K (d+1) := by
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hvw.symm
  obtain ⟨h⟩ := hsphere
  let L := deletion K v b
  let inclusion : L.space → K.space := fun x => ⟨pad v b x.val, pad_mem x.property⟩
  have hc : Continuous inclusion := ((continuous_pad v b).comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective inclusion := by
    intro x y heq
    exact Subtype.ext (pad_injective v b (congrArg Subtype.val heq))
  let apex : K.space := ⟨vertex v, (vertex_mem_Simplex v).1, (vertex_mem_Simplex v).2,
    by simpa only [supp_vertex] using hv⟩
  have ha : ∀ x, h (inclusion x) ≠ h apex := by
    intro x heq
    have hcoord := congrArg (fun z : K.space => z.val v) (h.injective heq)
    simp [inclusion, apex, vertex] at hcoord
  have hL : EmbedsIn L d := embedsIn_of_puncturedSphere (h apex) (fun x => h (inclusion x))
    (h.continuous.comp hc) (h.injective.comp hi) ha
  exact extend hedge ((thm4_euclid L).mp hL)

end FewVertices
