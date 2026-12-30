module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralLowHomology
public import TopComb.Rips.Plateau.Basic

/-!
# Low-degree homology of the space of inscribed regular simplices

Let `F_m` be the space of the regular `(m+1)`-simplices inscribed in `S^m`.

* `homology_simplexSpace`: for `m ≥ 2` the group `H₁(F_m; ℤ)` is `ℤ/3` for `m = 2` and zero for
  `m ≥ 3`, and the group `H₂(F_m; ℤ)` is `ℤ/3` for `m = 4, 5` and zero for `m = 2, 3` and `m ≥ 6`.
* `isZero_homology_simplexSpace_modTwo`: `H₁(F_m; 𝔽₂) = H₂(F_m; 𝔽₂) = 0` for all `m ≥ 2`.

This is Lemma 4.2 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of
Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace TopComb.Rips.Plateau

/-- The homology of the space `F_m` is the homology of `SO(m+1)/A_{m+2}`. -/
def simplexSpaceHomologyIso (R : Type) [CommRing R] (m j : ℕ) :
    ((singularChains R).obj (TopCat.of (SimplexSpace m))).homology j ≅
      ((singularChains R).obj
        (TopCat.of (CriticalSphere.RegularFrame.SimplexRotationQuotient m))).homology j :=
  (HomologicalComplex.homologyFunctor _ _ j).mapIso
    ((singularChains R).mapIso
      (TopCat.isoOfHomeo (CriticalSphere.RegularFrame.simplexModuliHomeomorph m).symm))

/-- **Lemma 4.2 of arXiv:2612.10355, integral homology**: for `m ≥ 2`,
`H₁(F_m; ℤ)` is `ℤ/3` for `m = 2` and zero for `m ≥ 3`, and `H₂(F_m; ℤ)` is `ℤ/3` for `m = 4, 5` and
zero for `m = 2, 3` and `m ≥ 6`. The cases contain the condition `m ≥ 2`. -/
theorem homology_simplexSpace (m : ℕ) :
    ((m = 2 → Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexSpace m))).homology 1 ≃+
          ZMod 3)) ∧
        (3 ≤ m → IsZero (((singularChains ℤ).obj (TopCat.of (SimplexSpace m))).homology 1))) ∧
      ((m = 4 ∨ m = 5 → Nonempty (((singularChains ℤ).obj
          (TopCat.of (SimplexSpace m))).homology 2 ≃+ ZMod 3)) ∧
        (m = 2 ∨ m = 3 ∨ 6 ≤ m →
          IsZero (((singularChains ℤ).obj (TopCat.of (SimplexSpace m))).homology 2))) := by
  have e := fun j => (simplexSpaceHomologyIso ℤ m j).toLinearEquiv.toAddEquiv
  refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨(e 1).trans CriticalSphere.tetrahedralRotationQuotientFirstHomologyAddEquiv⟩
  · exact (CriticalSphere.isZero_rotationQuotientFirstHomology m h).of_iso
      (simplexSpaceHomologyIso ℤ m 1)
  · exact (CriticalSphere.nonempty_rotationQuotientSecondHomology_addEquiv m h).map (e 2).trans
  · exact (CriticalSphere.isZero_rotationQuotientSecondHomology m h).of_iso
      (simplexSpaceHomologyIso ℤ m 2)

/-- **Lemma 4.2 of arXiv:2612.10355, modulo two**: `H₁(F_m; 𝔽₂) = H₂(F_m; 𝔽₂) = 0` for `m ≥ 2`. -/
theorem isZero_homology_simplexSpace_modTwo {m : ℕ} (hm : 2 ≤ m) :
    IsZero (((singularChains (ZMod 2)).obj (TopCat.of (SimplexSpace m))).homology 1) ∧
      IsZero (((singularChains (ZMod 2)).obj (TopCat.of (SimplexSpace m))).homology 2) :=
  ⟨(CriticalSphere.isZero_rotationQuotientFirstHomology_modTwo m hm).of_iso
      (simplexSpaceHomologyIso (ZMod 2) m 1),
    (CriticalSphere.isZero_rotationQuotientSecondHomology_zmod m 2 hm (by decide)).of_iso
      (simplexSpaceHomologyIso (ZMod 2) m 2)⟩

end TopComb.Rips.Plateau
