module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# The Kronecker pairing and connecting maps

Evaluation after a cohomological connecting map equals evaluation on the
homological boundary. Both connecting maps are computed by lifting a cycle
in the relevant short exact sequence. With the differential on cochains given
by precomposition, there is no extra sign.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.Fundamental

/-- Integral singular chains have coefficient module ℤ. -/
abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

variable {k : Type} [CommRing k] (R M : ModuleCat.{0} k)

/-- The connecting maps of a short exact sequence and its dual are adjoint
for the Kronecker pairing. -/
theorem kronecker_δ
    (S : ShortComplex (ChainComplex (ModuleCat.{0} k) ℕ))
    (h : S.ShortExact)
    (h' : (S.op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)).ShortExact)
    (n : ℕ) (u : (S.X₁.linearYonedaObj k M).homology n) :
    TauCeti.ChainComplex.kronecker k S.X₃ M (n + 1) (h'.δ n (n + 1) rfl u) =
      h.δ (n + 1) n rfl ≫ TauCeti.ChainComplex.kronecker k S.X₁ M n u := by
  let T := S.op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)
  apply ConcreteCategory.hom_ext
  intro x
  rw [ConcreteCategory.comp_apply]
  obtain ⟨v, hv⟩ := T.X₁.moduleCat_homologyπ_surjective (n + 1) (h'.δ n (n + 1) rfl u)
  obtain ⟨b, a, hdb, hb, ha⟩ :=
    h'.moduleCat_exists_d_eq_of_δ_eq n (n + 1) rfl u v hv.symm
  obtain ⟨z, hz⟩ := S.X₁.moduleCat_homologyπ_surjective n (h.δ (n + 1) n rfl x)
  obtain ⟨y, w, hdy, hy, hw⟩ :=
    h.moduleCat_exists_d_eq_of_δ_eq (n + 1) n rfl x z hz.symm
  erw [← hv, ← hz, ← hw, ← ha]
  refine (TauCeti.ChainComplex.kronecker_homologyπ_homologyπ
    (X := S.X₃) (Y := M) (n + 1) v w).trans ?_
  refine Eq.trans ?_ (TauCeti.ChainComplex.kronecker_homologyπ_homologyπ
    (X := S.X₁) (Y := M) n a z).symm
  change S.X₂.X n ⟶ M at b
  let c : S.X₃.X (n + 1) ⟶ M := T.X₁.iCycles (n + 1) v
  let d : S.X₁.X n ⟶ M := T.X₃.iCycles n a
  change S.X₂.d (n + 1) n ≫ b = S.g.f (n + 1) ≫ c at hdb
  change S.f.f n ≫ b = d at hb
  change c (S.X₃.iCycles (n + 1) w) =
    d (S.X₁.iCycles n z)
  erw [← hy, ← hb, ← ModuleCat.comp_apply, ← hdb, ModuleCat.comp_apply, hdy,
    ModuleCat.comp_apply]

/-- Boundary and coboundary are adjoint for the singular cohomology of a pair. -/
theorem pair_δ (P : TopPair.{0}) (n : ℕ) (u : P.snd.singularCohomology R k M n) :
    P.singularKronecker k (n + 1) (P.singularCohomologyδ R k M n (n + 1) rfl u) =
      P.singularHomologyδ R (n + 1) n rfl ≫ P.snd.singularKronecker k n u := by
  rw [TopPair.singularKronecker_def, TopCat.singularKronecker_def]
  exact kronecker_δ M (P.singularChainComplexShortComplex R)
    (P.shortExact_singularChainComplexShortComplex R)
    (P.shortExact_singularCochainComplexShortComplex R k M) n u

/-- Boundary and coboundary are adjoint for the singular cohomology of a triple. -/
theorem triple_δ (T : TopTriple.{0}) (n : ℕ)
    (u : (TopTriple.innerPair.obj T).singularCohomology R k M n) :
    (TopTriple.outerPair.obj T).singularKronecker k (n + 1)
        (T.singularCohomologyδ R k M n (n + 1) rfl u) =
      T.singularHomologyδ R (n + 1) n rfl ≫ (TopTriple.innerPair.obj T).singularKronecker k n u := by
  rw [TopPair.singularKronecker_def, TopPair.singularKronecker_def,
    TopTriple.singularHomologyδ_def T R (n + 1) n]
  exact kronecker_δ M (T.singularChainComplexShortComplex R)
    (T.shortExact_singularChainComplexShortComplex R)
    (T.shortExact_singularCochainComplexShortComplex R k M) n u

end TopComb.Fundamental
