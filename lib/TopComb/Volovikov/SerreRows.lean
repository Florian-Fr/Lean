module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

@[expose] public section

/-!
# Two-row homological Serre spectral sequences

TauCeti's page `r` is the classical page `r - 1`. At a position `(a,b)`
the base degree is `b + 1` and the fiber degree is `-a - 2b - 1`.
For fibers supported in degrees `0` and `n`, only the transgression from
the bottom to the top row can be nonzero after the cellular differential.
This works over an arbitrary base with no monodromy restriction.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

namespace TopComb.Volovikov

/-- Fiber degree in the homological Serre sequence in TauCeti's coordinates. -/
def fiberDegree (u : ℤ × ℤ) : ℤ := -u.1 - 2 * u.2 - 1

variable {E B : TopCat.{0}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
  (R : Type) [Ring R]

private theorem isZero_of_negative_base (u : ℤ × ℤ) (hu : u.2 + 1 < 0) :
    IsZero (((p.arbitraryBaseSerreSpectralSequence R).page 2).X u) := by
  let f := TopCat.pullbackFst (sigmaCWApproximationMap B) p
  let C := Set.univ (α := sigmaCWApproximation B)
  have hm := monotone_preimageSkeleton (C := C) f
  by_cases h : 0 < u.1 + u.2
  · exact isZero_filteredSpaceSpectralSequence_page_two_X (ModuleCat.of R R) hm u h
  obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(u.1 + u.2))
  refine IsZero.of_iso ?_ (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
    hm u _ _ rfl rfl _ rfl m (by omega))
  exact (TopPair.isZero_singularHomology_ofInclusion_congr _ _
    (Set.Subset.refl ∅) (preimageSkeleton_eq_empty f hu)
    (preimageSkeleton_eq_empty f (by omega)) m).mpr
      (TopPair.isZero_singularHomology_ofInclusion_self _ _ m)

include hp in
/-- If the fiber homology is supported in two degrees, so is every page.
In particular no trivialization of the local coefficient system is needed. -/
theorem isZero_serrePage_off_rows {n : ℕ}
    (h : ∀ b : B, ∀ j : ℕ, 0 < j → j ≠ n →
      IsZero (((singularChains R).obj (p.fiber b)).homology j))
    (u : ℤ × ℤ) (h₀ : fiberDegree u ≠ 0) (hn : fiberDegree u ≠ n)
    (r : ℤ) (hr : 2 ≤ r) :
    IsZero (((p.arbitraryBaseSerreSpectralSequence R).page r hr).X u) := by
  refine (p.arbitraryBaseSerreSpectralSequence R).isZero_page_X_of_le le_rfl ?_ r hr
  by_cases hb : u.2 + 1 < 0
  · exact isZero_of_negative_base R u hb
  by_cases hq : 0 ≤ u.1 + 2 * u.2
  · exact TopCat.isZero_arbitraryBaseSerreSpectralSequence_page_two_X hp R u hq
  have hk := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u.2 + 1)
  obtain ⟨k, hk⟩ := hk
  unfold fiberDegree at h₀ hn
  obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -u.1 - 2 * u.2 - 1)
  refine IsZero.of_iso ?_ (TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma
    hp R k q u (by omega) (by omega))
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro j
  exact (h _ q (by omega) (by omega)).eq_of_src _ _

include hp in
/-- On the classical pages from E² onwards a nonzero differential can
only be the transgression `d_{n+1}` from fiber degree zero to degree `n`. -/
theorem serre_d_ne_zero_imp_transgression {n : ℕ}
    (h : ∀ b : B, ∀ j : ℕ, 0 < j → j ≠ n →
      IsZero (((singularChains R).obj (p.fiber b)).homology j))
    (r : ℤ) (hr : 3 ≤ r) (u v : ℤ × ℤ)
    (hd : ((p.arbitraryBaseSerreSpectralSequence R).page r (by omega)).d u v ≠ 0) :
    r = n + 2 ∧ fiberDegree u = 0 ∧ fiberDegree v = n := by
  have hrel : (ComplexShape.up' (r, 1 - r)).Rel u v := by
    by_contra h'
    exact hd (((p.arbitraryBaseSerreSpectralSequence R).page r (by omega)).shape u v h')
  have hu : fiberDegree u = 0 ∨ fiberDegree u = n := by
    by_contra! hu
    exact hd ((isZero_serrePage_off_rows hp R h u hu.1 hu.2 r (by omega)).eq_of_src _ _)
  have hv : fiberDegree v = 0 ∨ fiberDegree v = n := by
    by_contra! hv
    exact hd ((isZero_serrePage_off_rows hp R h v hv.1 hv.2 r (by omega)).eq_of_tgt _ _)
  change u + (r, 1 - r) = v at hrel
  subst v
  simp only [fiberDegree, Prod.fst_add, Prod.snd_add] at hu hv ⊢
  omega

/-- In a range of pages with zero differentials the objects do not change.
The range may end just before a nonzero transgression. -/
def pageXIsoOfZeroDifferentials {A I : Type*} [Category* A] [Abelian A]
    {c : ℤ → ComplexShape I} {r₀ : ℤ} (S : SpectralSequence A c r₀)
    {s t : ℤ} (hs : r₀ ≤ s) (hst : s ≤ t)
    (hd : ∀ (r : ℤ) (hr : s ≤ r), r < t → ∀ i j, (S.page r (hs.trans hr)).d i j = 0)
    (u : I) : (S.page s hs).X u ≅ (S.page t (hs.trans hst)).X u := by
  refine Int.leInduction (motive := fun r hr ↦ r ≤ t →
    ((S.page s hs).X u ≅ (S.page r (hs.trans hr)).X u))
    (fun _ ↦ Iso.refl _) ?_ t hst le_rfl
  intro r hr e hrt
  have hz := hd r hr (by omega)
  exact e (by omega) ≪≫ ((S.page r (hs.trans hr)).iCyclesIso u _ rfl (hz _ _)).symm ≪≫
    (S.page r (hs.trans hr)).isoHomologyπ _ u rfl (hz _ _) ≪≫
    S.iso r (r + 1) u rfl (hs.trans hr)

variable {n : ℕ} (h : ∀ b : B, ∀ j : ℕ, 0 < j → j ≠ n →
  IsZero (((singularChains R).obj (p.fiber b)).homology j))

include hp h

/-- For positive top fiber degree, classical E² survives to the page of the
transgression. -/
def serreSecondPageIsoTransgression (hn : 0 < n) (u : ℤ × ℤ) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X u ≅
    ((p.arbitraryBaseSerreSpectralSequence R).page (n + 2) (by omega)).X u := by
  refine pageXIsoOfZeroDifferentials _ (by decide) (by omega) ?_ u
  intro r hr hrt i j
  by_contra hd
  have he := (serre_d_ne_zero_imp_transgression hp R h r hr i j hd).1
  omega

/-- The page immediately after transgression already computes the graded
pieces of the homology of the total space, uniformly in the base degree. -/
def serreAfterTransgressionIsoGraded (u : ℤ × ℤ) :
    ((p.arbitraryBaseSerreSpectralSequence R).page (n + 3) (by omega)).X u ≅
      cokernel ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap u.2
        (u.1 + u.2)) := by
  let t := max (n + 3 : ℤ) (max (u.2 + 3) (2 - u.1 - 2 * u.2))
  refine pageXIsoOfZeroDifferentials _ (by omega) (show (n : ℤ) + 3 ≤ t from le_max_left _ _)
    ?_ u ≪≫ TopCat.arbitraryBaseSerreSpectralSequencePageXIsoGraded hp R t
      (by unfold t; omega) u (by unfold t; omega) (by unfold t; omega)
  intro r hr _ i j
  by_contra hd
  have he := (serre_d_ne_zero_imp_transgression hp R h r (by omega) i j hd).1
  omega

/-- When the sole possible higher differential is zero, the classical
second page is the associated graded of total homology. -/
def serreSecondPageIsoGradedOfTransgressionZero (hn : 0 < n)
    (hz : ∀ i j, fiberDegree i = 0 → fiberDegree j = n →
      ((p.arbitraryBaseSerreSpectralSequence R).page (n + 2) (by omega)).d i j = 0)
    (u : ℤ × ℤ) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 3).X u ≅
      cokernel ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap u.2
        (u.1 + u.2)) := by
  refine serreSecondPageIsoTransgression hp R h hn u ≪≫
    pageXIsoOfZeroDifferentials _ (by omega) (by omega) ?_ u ≪≫
    serreAfterTransgressionIsoGraded hp R h u
  intro r hr hrt i j
  obtain rfl : r = (n : ℤ) + 2 := by omega
  by_contra hd
  obtain ⟨_, hi, hj⟩ := serre_d_ne_zero_imp_transgression hp R h _ (by omega) i j hd
  exact hd (hz i j hi hj)

end TopComb.Volovikov
