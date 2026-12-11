module

public import TopComb.Cohomology.Dimension.Brown
public import TauCeti.Algebra.Homology.LinearYoneda

@[expose] public section

/-!
# Resolutions and domination

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ResolutionDomination.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory Limits HomologicalComplex TauCeti.ChainComplex

/-- A projective resolution whose identity lifts through a complex concentrated in degrees
at most `d` gives the same upper bound for group cohomological dimension. -/
theorem resolution_domination_vanishing (k : Type) [CommRing k] {G : Type} [Group G] (P : ProjectiveResolution (Rep.trivial k G k))
    {Q : ChainComplex (Rep k G) ℕ} (i : P.complex ⟶ Q) (j : Q ⟶ P.complex)
    (h : (i ≫ j) ≫ P.π = P.π) {d : ℕ} (hQ : ∀ n, d < n → IsZero (Q.X n)) :
    ∀ (A : Rep k G) n, d < n → Subsingleton (groupCohomology A n) := by
  intro A n hn
  let Y := linearYonedaFunctor (α := ℕ) k A
  let H := homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n
  have hhom := ProjectiveResolution.liftHomotopy (P := P) (Q := P) (𝟙 _) (i ≫ j) (𝟙 _) (by simpa using h) (by simp)
  have eh := (hhom.linearYonedaFunctorMap k A).homologyMap_eq n
  have z : IsZero ((Q.linearYonedaObj k A).homology n) := by
    apply ShortComplex.isZero_homology_of_isZero_X₂
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (Q.X n ⟶ A)
    exact ⟨fun f g => (hQ n hn).eq_of_src f g⟩
  change H.map (Y.map (i ≫ j).op) = H.map (Y.map (𝟙 P.complex).op) at eh
  rw [op_comp, op_id, Y.map_id, H.map_id, Y.map_comp, H.map_comp] at eh
  change IsZero (H.obj (Y.obj (Opposite.op Q))) at z
  have hz : IsZero (H.obj (Y.obj (Opposite.op P.complex))) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← eh, z.eq_of_src (H.map (Y.map i.op)) 0, comp_zero]
  exact ModuleCat.subsingleton_of_isZero (hz.of_iso (groupCohomologyIso A n P))

end TopComb.Geometry
