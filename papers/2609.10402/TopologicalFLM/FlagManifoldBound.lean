module

public import TopComb.Cohomology.Flags.OrthogonalFlags
public import TopologicalFLM.FlagPresentation
public import TopComb.Cohomology.Integral.Polarization
public import TopComb.Cohomology.Flags.FullFlags

/-! Unconditional full-dimensional vertex bounds for full complex flags
and flags given by a sequence of mutually orthogonal lines. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov LineConfigurations IntegralCup

private theorem word_bound {X V : Type} [TopologicalSpace X] [Fintype V] (K : AbstractSimplicialComplex V)
    {ι : Type} (e : HomotopyEquiv K.Realization X) (a : ι → IH X 2) (w : List ι) (h : word a w ≠ 0) :
    Estimates 2 (2*w.length) (Fintype.card V) := by
  by_cases hz : 2*w.length = 0
  · have : Nonempty X := by
      by_contra! hn
      have : IsEmpty X := hn
      exact h ((ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_isEmpty integers ℤ integers (_root_.TopCat.of X) _)).elim _ _)
    rw [hz]; exact estimate_zero K 2 e
  exact homotopy_generated_bound K (nodes K (Nat.pos_of_ne_zero hz) (pull_ne e h)) e (word_generated a w) h

/-- The full-dimensional degree-two estimate for the manifold of `m`
ordered orthogonal lines in complex `(D+1)`-space. -/
theorem orthogonal_partial_flag_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (D m : ℕ) (hm : m ≤ D+1) (e : HomotopyEquiv K.Realization (OrthogonalLines (D+1) m)) :
    Estimates 2 (m*(2*(D+1)-m-1)) (Fintype.card V) := by
  obtain ⟨x,h⟩ := staircase_nonzero D m hm
  rw [← staircase_degree D m hm]
  exact word_bound K e _ _ h

/-- The full flag vertex bound of the paper, in every rank and with no
cohomology-presentation hypothesis. -/
theorem flags_vertices_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (Flags n)) :
    Estimates 2 (2*(n*(n-1)/2)) (Fintype.card V) := by
  obtain ⟨a,w,hw,h⟩ := full_flag_top_product n
  rw [←hw]
  exact word_bound K e a w h

end TopologicalFLM.Geometry
