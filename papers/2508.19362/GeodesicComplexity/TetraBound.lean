module

public import GeodesicComplexity.TetraConfiguration
public import GeodesicComplexity.TetraPlanner
public import GeodesicComplexity.Theorem21

@[expose] public section

/-! # The tetrahedron lower bound

Section 3.2 of arXiv:2508.19362 gives a fourfold cut-locus configuration on the regular
tetrahedron. The local squared-cost coordinates and the midpoint of a chosen geodesic give
the four choices to which the local planning obstruction applies.
-/

noncomputable section

namespace GeodesicComplexity

open Set

/-- Every geodesic motion planner on the regular tetrahedron needs at least four sets
(Section 3.2 of arXiv:2508.19362). -/
theorem tetrahedron_planner_card {m : ℕ} (E : Fin m → Set (Tetrahedron × Tetrahedron))
    (hE : IsPartition E) (σ : ∀ j, GMPR Tetrahedron (E j)) : 4 ≤ m := by
  obtain ⟨U, ends, branch, hU, h0, he, hb, hd, hγ⟩ := Tetrahedron.exists_midpoint_chart
  let parts := fun j => ends ⁻¹' E j
  let input (j : Fin m) (x : parts j) : E j := ⟨ends x.1, x.2⟩
  let choice (j : Fin m) (x : parts j) : Tetrahedron := (σ j (input j x)).1 Tetrahedron.halfTime
  have hc (j : Fin m) : Continuous (choice j) := by
    have hin : Continuous (input j) := (he.comp continuous_subtype_val).subtype_mk _
    exact (continuous_eval_const Tetrahedron.halfTime).comp
      (continuous_subtype_val.comp ((σ j).continuous.comp hin))
  exact card_le_of_local_minimum_choices U hU h0 parts
    (fun x => Theorem21.exists_part hE (ends x)) choice hc branch hb hd
    (fun x hx j hj => hγ x hx (σ j (input j ⟨x, hj⟩)) ((σ j).π_apply _))

/-- The regular tetrahedron has geodesic complexity at least three
(Section 3.2 of arXiv:2508.19362). -/
theorem tetrahedron_GC : (3 : ℕ∞) ≤ GC Tetrahedron := by
  refine le_iInf₂ fun n ⟨E, hE, _, hσ⟩ => ?_
  have h := tetrahedron_planner_card E hE fun j => (hσ j).some
  exact_mod_cast (show 3 ≤ n by omega)

end GeodesicComplexity
