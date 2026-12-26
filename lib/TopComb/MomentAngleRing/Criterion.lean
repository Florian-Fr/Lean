module

public import TopComb.MomentAngleRing.Polygon

/-!
# When all products of positive degree vanish

For coefficients in a field, all products of classes of positive degree in the cohomology ring of
the moment-angle complex of `K` vanish if and only if, for all nonempty disjoint sets `I` and `J` of
vertices, the inclusion of the full subcomplex `K_{I ∪ J}` into the join of `K_I` and `K_J` induces
the zero map in reduced cohomology.

## Main statements

* `TopComb.MomentAngleRing.forall_mul_eq_zero_iff`: the criterion.
* `TopComb.MomentAngleRing.exists_augmentedMap_ne_zero_polygon`: an application to polygons.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- **The criterion for the vanishing of all products.** Over a field, the products of classes of
positive degree in the cohomology ring of the moment-angle complex of `K` vanish if and only if for
all nonempty disjoint sets `I`, `J` of vertices the restriction from the join of `K_I` and `K_J` to
`K_{I ∪ J}` is zero in reduced cohomology. -/
theorem forall_mul_eq_zero_iff (F : Type) [Field F] (K : PreAbstractSimplicialComplex ι) :
    (∀ p q, 0 < p → 0 < q → ∀ (y : CohomologyGroup F (TopCat.of (momentAngleComplex K)) p)
      (z : CohomologyGroup F (TopCat.of (momentAngleComplex K)) q),
        cohomologyOf p y * cohomologyOf q z = 0) ↔
      ∀ I J : Finset ι, I.Nonempty → J.Nonempty → Disjoint I J → ∀ j,
        augmentedMap F (fullSubcomplexOn_mono (le_partialJoin K I J) (I ∪ J)) j = 0 := by
  constructor
  · intro h I J hI hJ hIJ
    rw [← cohomologyPart_mul_eq_bot_iff F K hIJ]
    by_contra h'
    obtain ⟨p, q, y, hy, z, hz, hyz⟩ := exists_homogeneous_mul_ne_zero h'
    rcases p.eq_zero_or_pos with rfl | hp
    · rw [degreePart_momentAngleComplex_eq_bot K F I (Finset.card_pos.mpr hI),
        Submodule.mem_bot] at hy
      exact hyz (by rw [hy, map_zero, zero_mul])
    rcases q.eq_zero_or_pos with rfl | hq
    · rw [degreePart_momentAngleComplex_eq_bot K F J (Finset.card_pos.mpr hJ),
        Submodule.mem_bot] at hz
      exact hyz (by rw [hz, map_zero, mul_zero])
    exact hyz (h p q hp hq y z)
  · intro h p q hp hq y z
    have htop (n : ℕ) (w : CohomologyGroup F (TopCat.of (momentAngleComplex K)) n) :
        w ∈ ⨆ J, degreePart F (resetClosed_momentAngleComplex K) J n := by
      rw [(isInternal_degreePart F (resetClosed_momentAngleComplex K) n).submodule_iSup_eq_top]
      trivial
    refine Submodule.iSup_induction _ (motive := fun y => cohomologyOf p y * cohomologyOf q z = 0)
      (htop p y) (fun I y hy => ?_) (by rw [map_zero, zero_mul])
        fun _ _ h₁ h₂ => by rw [map_add, add_mul, h₁, h₂, add_zero]
    refine Submodule.iSup_induction _ (motive := fun z => cohomologyOf p y * cohomologyOf q z = 0)
      (htop q z) (fun J z hz => ?_) (by rw [map_zero, mul_zero])
        fun _ _ h₁ h₂ => by rw [map_add, mul_add, h₁, h₂, add_zero]
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [degreePart_empty_eq_bot K hp, Submodule.mem_bot] at hy
      rw [hy, map_zero, zero_mul]
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · rw [degreePart_empty_eq_bot K hq, Submodule.mem_bot] at hz
      rw [hz, map_zero, mul_zero]
    have hy' := cohomologyOf_mem_cohomologyPart.mpr hy
    have hz' := cohomologyOf_mem_cohomologyPart.mpr hz
    by_cases hIJ : Disjoint I J
    · exact mul_eq_zero_of_augmentedMap_eq_zero (h I J hI hJ hIJ) hy' hz'
    · exact mul_eq_zero_of_not_disjoint hIJ hy' hz'

/-- For the boundary of a polygon with at least four vertices some restriction from a join of two
full subcomplexes is nonzero in reduced cohomology, for every field of coefficients. -/
theorem exists_augmentedMap_ne_zero_polygon (F : Type) [Field F] {m : ℕ} (hm : 0 < m) :
    ∃ I J : Finset (Fin (m + 3)), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ ∃ j,
      augmentedMap F (fullSubcomplexOn_mono (le_partialJoin (polygon m) I J) (I ∪ J)) j ≠ 0 := by
  by_contra! h
  obtain ⟨y, z, hyz⟩ := exists_mul_ne_zero_polygon F hm
  exact hyz ((forall_mul_eq_zero_iff F (polygon m)).mpr h 3 (m + 2) (by omega) (by omega) y z)

end TopComb.MomentAngleRing
