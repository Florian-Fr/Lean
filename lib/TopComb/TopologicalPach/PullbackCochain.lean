module

public import TopComb.TopologicalPach.CochainPattern
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Exactness of a singular cohomology class gives a facet primitive

Evaluate a cocycle on a family of ordered singular simplices whose facets agree when their
colorful vertices agree. If the class of the cocycle is zero then its evaluations are the
alternating coboundary of a facet cochain. The lemma is valid with coefficients in any
commutative ring; no choice of a geometric path primitive is required.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti
open scoped Simplicial

variable {R : Type} [CommRing R]
variable (S : SSet.{0})

/-- The simplicial cochain complex with coefficients in `R`. -/
abbrev CochainComplex := (S.chainComplex (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R R)

/-- Evaluation of a cocycle on a simplex. -/
def cycleVal (d : ℕ) (z : (CochainComplex (R := R) S).cycles d) :
    S _⦋d⦌ → R :=
  cochainValuesEquiv R (ModuleCat.of R R) S d ((CochainComplex (R := R) S).iCycles d z)

/-- Exactness at the cohomology group produces an actual cochain primitive, in simplex
coordinates. -/
theorem exists_simplex_primitive {d : ℕ} (z : (CochainComplex (R := R) S).cycles (d+1))
    (hz : (CochainComplex (R := R) S).homologyπ (d+1) z = 0) :
    ∃ b : S _⦋d⦌ → R, ∀ σ : S _⦋d+1⦌,
      cycleVal S (d+1) z σ = ∑ i : Fin (d+2), (-1 : ℤ) ^ i.val • b (S.δ i σ) := by
  obtain ⟨v, hv⟩ := ((CochainComplex (R := R) S).moduleCat_homologyπ_eq_zero_iff
    (m := d) (by simp) _).1 hz
  refine ⟨cochainValuesEquiv R (ModuleCat.of R R) S d v, ?_⟩
  intro σ
  unfold cycleVal
  rw [← hv, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i,
    TauCeti.ChainComplex.linearYonedaObj_d_apply]
  exact cochainValuesEquiv_d R (ModuleCat.of R R) S d v σ

/-- Restriction of an exact cocycle to any colorful simplices with their compatible facets
is the alternating coboundary of a facet cochain. -/
theorem exists_facetPrimitive {d n : ℕ}
    (top : (Fin (d+2) → Fin n) → S _⦋d+1⦌)
    (facet : Fin (d+2) → (Fin (d+1) → Fin n) → S _⦋d⦌)
    (hface : ∀ a i, S.δ i (top a) = facet i (Fin.removeNth i a))
    (z : (CochainComplex (R := R) S).cycles (d+1))
    (hz : (CochainComplex (R := R) S).homologyπ (d+1) z = 0) :
    ∃ β : Fin (d+2) → (Fin (d+1) → Fin n) → R,
      ∀ a, cycleVal S (d+1) z (top a) = signedFacetCoboundary β a := by
  obtain ⟨b, hb⟩ := exists_simplex_primitive S z hz
  refine ⟨fun i w => b (facet i w), fun a => ?_⟩
  rw [hb, signedFacetCoboundary]
  apply Finset.sum_congr rfl
  intro i _
  rw [hface]
  simp [zsmul_eq_mul, Int.cast_pow]

end TopComb.TopologicalPach
