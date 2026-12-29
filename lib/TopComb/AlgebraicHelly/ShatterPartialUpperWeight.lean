module

public import TopComb.AlgebraicHelly.ShatterKoszulE1
public import TopComb.AlgebraicHelly.ShatterIteratedKoszul
public import TopComb.SpectralSequence.FilteredRanks

/-! # Bounding the upper cohomological degree of Koszul totals -/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul

universe u v

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι J : Type u} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {F : Type v} [Field F] [CharP F 2] (C : ShatterRestrictionCochains.{u,v,u} ι F)

/-- An upper vertical-cohomology bound on the support complexes
also bounds the cohomological degree of every homogeneous Koszul total.
This uses the exact first-page product and finite convergence. -/
theorem partialKoszul_upper_cohomology (b : J → ι → F) (N : ℕ) (Q n : ℤ)
    (hb : ∀ S q, Q<q → Subsingleton ((C.supportComplex S).homology q)) (hn : Q<n) :
    Subsingleton ((C.linearKoszulBicomplex b N).total.homology n) := by
  have hfin := C.linearKoszulBicomplex_filtration_finite b N
  apply hfin.subsingleton_homology 1 (by decide) n
  intro p q hpq
  by_cases hp : p < -(N:ℤ) ∨ 0<p
  · exact hfin.subsingleton_page 1 (by decide) hp q
  · let e := (-p).toNat
    have he : p=-(e:ℤ) := by dsimp [e]; omega
    let k := N-e
    have hN : e+k=N := by dsimp [k,e]; omega
    have hq : Q<q := by omega
    rw [he]
    let : ∀ s : KoszulCoefficientIndex J ι e k,
        Subsingleton ((C.supportComplex s.2.1.support).homology q) := fun s => hb _ q hq
    exact (C.firstPageSupportEquiv b N e k hN q).injective.subsingleton

/-- A uniform internal-degree bound and a bound on support cohomology
supply the maximum-weight hypothesis of the complementary
Koszul survivor theorem. -/
theorem partialKoszul_upper_weight (b : J → ι → F) (K : ℕ) (Q : ℤ)
    (hK : ∀ N n, K<N → Subsingleton ((C.linearKoszulBicomplex b N).total.homology n))
    (hQ : ∀ S q, Q<q → Subsingleton ((C.supportComplex S).homology q)) :
    ∀ (N : ℕ) (n : ℤ), Nontrivial ((C.linearKoszulBicomplex b N).total.homology n) → (N:ℤ)+n≤(K:ℤ)+Q := by
  intro N n h
  have hN : N≤K := by
    by_contra! hh
    exact (not_subsingleton_iff_nontrivial.mpr h) (hK N n hh)
  have hn : n≤Q := by
    by_contra! hh
    exact (not_subsingleton_iff_nontrivial.mpr h) (C.partialKoszul_upper_cohomology b N Q n hQ hh)
  omega

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
