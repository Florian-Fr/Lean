module

public import TopologicalFLM.LocalSections
public import TopologicalFLM.Stars
public import TopologicalFLM.Sphere

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

open Examples
variable {E B Z V : Type*} [MetricSpace E] [TopologicalSpace B] [TopologicalSpace Z]
variable {p : C(E,B)} {τ : C(E,E)}

theorem IsDoubleCover.changeBase (hp : IsDoubleCover p τ) (e : B ≃ₜ Z) :
    IsDoubleCover (⟨e ∘ p,e.continuous.comp p.continuous⟩ : C(E,Z)) τ where
  covering := hp.covering.homeomorph_comp e
  onto := e.surjective.comp hp.onto
  deck x := congrArg e (hp.deck x)
  involutive := hp.involutive
  free := hp.free
  fiber _ _ h := hp.fiber _ _ (e.injective h)

theorem IsDoubleCover.index_of_triangulation [Fintype V] [Nonempty V] (hp : IsDoubleCover p τ)
    (K : AbstractSimplicialComplex V) (e : K.Realization ≃ₜ B) :
    index τ ≤ ↑(4 * Real.log (2*(Fintype.card V : ℝ))^2 : ℝ) :=
  (hp.changeBase e.symm).index_of_contractible_cover (Stars.star K) (Stars.open_star K)
    (Stars.covered K) (Stars.single K) (Stars.overlap K)

theorem sphere_nonempty (d : ℕ) : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩

/-- Corollary 4. The vertex type is that of the abstract simplicial complex. -/
theorem projective_triangulation [Finite V] (d : ℕ)
    (K : AbstractSimplicialComplex V) (e : K.Realization ≃ₜ TauCeti.RealProjectiveSpace d) :
    Real.exp (Real.sqrt (d : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i,_⟩ := Stars.covered K (e.symm (projection d x))
  have : Nonempty V := ⟨i⟩
  have h := (projectiveDoubleCover d).index_of_triangulation K e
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
  have h := (projectiveDoubleCover d).index_of_contractible_cover U ho hc hcont hconn
  rw [index_sphere, WithTop.coe_le_coe] at h
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  simpa using exponential_bound (r := 1) hn zero_lt_one (x := d) (by simpa using h)

end TopologicalFLM
