module

public import GeodesicComplexity.OctaContacts
public import GeodesicComplexity.OctaPlanner
import GeodesicComplexity.Theorem21

@[expose] public section

/-! # From a geodesic motion planner to a local choice of minimizing orders

In Section 3.3 of arXiv:2508.19362 a minimizing path must meet three coordinate planes.
Separated contact times make its order of contact locally constant among the paths chosen
on one domain of a continuous rule. This gives a locally constant minimizer on the
preimage of that domain in the chart of balanced costs.
-/

namespace GeodesicComplexity.Octahedron

open Set Filter Topology

/-- A chart realizing the six balanced costs with separated contact times forces at least
five domains in every geodesic motion planner, as in Section 3.3 of arXiv:2508.19362. -/
theorem five_le_of_timed_contacts {X : Type*} [MetricSpace X] {m : ℕ}
    (U : Set (Fin 6 → ℝ)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (ends : (Fin 6 → ℝ) → X × X) (he : ContinuousOn ends U)
    (f : X → Fin 3 → ℝ) (hf : Continuous f) (orders : Fin 6 ≃ Equiv.Perm (Fin 3))
    (hgeo : ∀ x ∈ U, ∀ γ : GX X, π γ = ends x →
      Timed f γ.1 ∧ (∃ p, Contact f γ.1 p) ∧
        (x 0 + x 1 + x 2 = x 3 + x 4 + x 5 →
          ∀ i, Contact f γ.1 (orders i) → ∀ k, x i ≤ x k))
    (E : Fin m → Set (X × X)) (hE : IsPartition E) (σ : ∀ j, GMPR X (E j)) :
    5 ≤ m := by
  let parts := fun j => U ∩ ends ⁻¹' E j
  refine five_le_of_balanced_choices U hU h0 parts ?_ ?_
  · intro x hx _
    obtain ⟨j, hj⟩ := Theorem21.exists_part hE (ends x)
    exact ⟨j, hx, hj⟩
  intro x hx _ j hj
  let input (y : parts j) : E j := ⟨ends y.1, y.2.2⟩
  let path (y : parts j) : PX X := (σ j (input y)).1
  have hin : Continuous input :=
    (he.comp_continuous continuous_subtype_val (fun z : parts j => z.2.1)).subtype_mk _
  have hc : Continuous path := continuous_subtype_val.comp ((σ j).continuous.comp hin)
  let x' : parts j := ⟨x, hj⟩
  obtain ⟨ht, ⟨p, hp⟩, _⟩ := hgeo x hx (σ j (input x')) ((σ j).π_apply _)
  obtain ⟨i, rfl⟩ := orders.surjective p
  have hlocal : ∀ᶠ y in 𝓝 x', ∀ q, Contact f (path y) q → q = orders i :=
    (hc.tendsto x').eventually (Contact.eventually_eq hf ht hp)
  obtain ⟨V, hsub, hV, hxV⟩ := mem_nhds_iff.mp hlocal
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  refine ⟨i, W, hW, show x' ∈ Subtype.val ⁻¹' W from hWV ▸ hxV, ?_⟩
  intro y hyW hy hbal hyj
  let y' : parts j := ⟨y, hyj⟩
  obtain ⟨_, ⟨q, hq⟩, hmin⟩ := hgeo y hy (σ j (input y')) ((σ j).π_apply _)
  have hyV : y' ∈ V := by rw [← hWV]; exact hyW
  have hq' : q = orders i := hsub hyV q hq
  exact hmin hbal i (hq' ▸ hq)

end GeodesicComplexity.Octahedron
