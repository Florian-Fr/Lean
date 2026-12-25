module

public import TopComb.HW.FKTScaffold
public import TopComb.MW.GenPos.PushOneSetup
public import TopComb.MW.LinearFrame.Approx
public import TopComb.PLTop.ProjCollar

@[expose] public section

/-!
# Images of unions of simplices under a map affine on the simplices

For Step B of Weber's theorem ([We67, §6]).

* `isCompactPolyhedron_image_of_isSubOf`: the image of a union of closed simplices of a finite
  complex under a map affine on the simplices is a compact polyhedron.
-/

noncomputable section

open Set Finset Metric Filter Topology Geometry

namespace TopComb.HW

variable {d : ℕ}

/-! ### Gauges -/

namespace IsGaugeAt

variable {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}

theorem lineMap_eq (p q : Fin d → ℝ) (r : ℝ) : AffineMap.lineMap p q r = p + r • (q - p) := by
  rw [AffineMap.lineMap_apply_module', add_comm]

end IsGaugeAt

/-! ### Images of unions of simplices -/

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of a union of closed simplices of a finite complex under a map affine on its
simplices is a compact polyhedron. -/
theorem isCompactPolyhedron_image_of_isSubOf {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {X : Set E} (hX : PLGen.IsSubOf L X)
    (hXL : X ⊆ L.space) : IsCompactPolyhedron (f '' X) := by
  classical
  set S := {s | s ∈ L.faces ∧ convexHull ℝ (s : Set E) ⊆ X}
  have heq : f '' X = ⋃ s ∈ S, f '' convexHull ℝ (s : Set E) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hXL hx)
      exact mem_iUnion₂.2 ⟨s, ⟨hs, hX s hs ⟨x, hxs, hx⟩⟩, x, intrinsicInterior_subset hxs, rfl⟩
    · intro hz
      obtain ⟨s, hs, x, hx, rfl⟩ := mem_iUnion₂.1 hz
      exact ⟨x, hs.2 hx, rfl⟩
  have hfin : S.Finite := hL.subset fun s hs => hs.1
  have := hfin.to_subtype
  rw [heq, biUnion_eq_iUnion]
  refine IsCompactPolyhedron.iUnion fun s => ?_
  obtain ⟨A, hA⟩ := hf s.1 s.2.1
  rw [hA.image_eq, AffineMap.image_convexHull, ← Finset.coe_image]
  exact isCompactPolyhedron_convexHull_finset _

end Image

end TopComb.HW
