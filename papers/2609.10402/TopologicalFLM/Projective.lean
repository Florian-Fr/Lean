module

public import TopologicalFLM.LocalSections
public import TopComb.Simplicial.Stars
public import TopologicalFLM.Sphere
public import TopComb.Index.DoubleCover

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Examples
variable {E B Z V : Type*} [MetricSpace E] [TopologicalSpace B] [TopologicalSpace Z]
variable {p : C(E,B)} {τ : C(E,E)}

theorem IsDoubleCover.index_of_triangulation [Fintype V] [Nonempty V] (hp : IsDoubleCover p τ)
    (K : AbstractSimplicialComplex V) (e : K.Realization ≃ₜ B) :
    index τ ≤ ↑(4 * Real.log (2*(Fintype.card V : ℝ))^2 : ℝ) :=
  IsDoubleCover.index_of_contractible_cover (hp.changeBase e.symm) (Stars.star K) (Stars.open_star K)
    (Stars.covered K) (Stars.single K) (Stars.overlap K)

/-- Corollary 4. The vertex type is that of the abstract simplicial complex. -/
theorem projective_triangulation [Finite V] (d : ℕ)
    (K : AbstractSimplicialComplex V) (e : K.Realization ≃ₜ TauCeti.RealProjectiveSpace d) :
    Real.exp (Real.sqrt (d : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i,_⟩ := Stars.covered K (e.symm (projection d x))
  have : Nonempty V := ⟨i⟩
  have h := IsDoubleCover.index_of_triangulation (projectiveDoubleCover d) K e
  rw [index_sphere, WithTop.coe_le_coe, ← Nat.card_eq_fintype_card] at h
  have hn : (1 : ℝ) ≤ Nat.card V := by exact_mod_cast (Nat.card_pos (α := V))
  simpa using exponential_bound (r := 1) hn zero_lt_one (x := d) (by simpa using h)

/-- The lower bound of Remark 6. Only contractible members and preconnected overlaps are needed. -/
theorem projective_cover [Fintype V] (d : ℕ) (U : V → Set (RP d)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hcont : ∀ i, ContractibleSpace (U i))
    (hconn : ∀ i j, IsPreconnected (U i ∩ U j)) :
    Real.exp (Real.sqrt (d : ℝ) / 2) / 2 ≤ (Fintype.card V : ℝ) := by
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i,_⟩ := hc (projection d x)
  have : Nonempty V := ⟨i⟩
  have h := IsDoubleCover.index_of_contractible_cover (projectiveDoubleCover d) U ho hc hcont hconn
  rw [index_sphere, WithTop.coe_le_coe] at h
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  simpa using exponential_bound (r := 1) hn zero_lt_one (x := d) (by simpa using h)

end TopologicalFLM
