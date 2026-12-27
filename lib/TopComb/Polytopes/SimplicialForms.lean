module

public import TopComb.Polytopes.SimplexFaces

/-!
# Simplicial polytopes

A polytope is simplicial (`TopComb.Polytope.IsSimplicial`) if the vertices of each proper face are
affinely independent. This file collects equivalent forms of the definition.

* `TopComb.Polytopes.isSimplicial_tfae`: for a polytope `P` of dimension `d` the following are
  equivalent: `P` is simplicial; every facet is a simplex; every proper face is a simplex; every
  facet has `d` vertices; every face of dimension `k < d` has `k + 1` vertices; every interval
  `[∅, F]` of the face lattice with `F ≠ P` is boolean.
* `isSimplicial_iff_of_orderIso`: to be simplicial is a property of the face lattice.
* `IsSimplex.isSimplicial`, `isSimplicial_of_affineDim_le_two`: simplices and polytopes of dimension
  at most two are simplicial.
* `IsSimplicial.ncard_faces`: the numbers of the faces of a proper face are binomial coefficients.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Proposition 2.16.
-/

public section

open Set Convex OrderDual TopComb.Polytope

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P F : Set E} {Q : Set E'}

omit [FiniteDimensional ℝ E] in
/-- A polytope is simplicial if and only if its proper faces are simplices. -/
theorem isSimplicial_iff_isSimplex (hP : IsPolytope P) :
    IsSimplicial P ↔ ∀ F, IsFace P F → F ≠ P → IsSimplex F := by
  refine forall_congr' fun F => forall_congr' fun hF => forall_congr' fun _ => ?_
  rw [IsSimplex, IsFace.extremePoints_eq hF]
  exact ⟨fun h => ⟨hP.of_isFace hF, h⟩, fun h => h.2⟩

/-- A polytope is simplicial if and only if the lower intervals of its face lattice, except the
whole lattice, are boolean. -/
theorem isSimplicial_iff_isBooleanPoset (hP : IsPolytope P) :
    IsSimplicial P ↔ ∀ F : FaceLattice P, F ≠ ⊤ → IsBooleanPoset (Set.Iic F) := by
  rw [isSimplicial_iff_isSimplex hP, Subtype.forall]
  refine forall_congr' fun F => forall_congr' fun hF => ?_
  rw [isSimplex_iff_isBooleanPoset (hP.of_isFace hF),
    ← isBooleanPoset_congr (iicFaceOrderIso hP ⟨F, hF⟩)]
  exact imp_congr (not_congr (Subtype.ext_iff (a1 := (⟨F, hF⟩ : FaceLattice P)) (a2 := ⊤)).symm)
    Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- A face of a simplicial polytope is simplicial. -/
theorem IsSimplicial.of_isFace (hP : IsPolytope P) (h : IsSimplicial P) (hF : IsFace P F) :
    IsSimplicial F := by
  rw [isSimplicial_iff_isSimplex (hP.of_isFace hF)]
  intro G hG hGF
  by_cases hFP : F = P
  · subst hFP
    exact (isSimplicial_iff_isSimplex hP).1 h G hG hGF
  · exact ((isSimplicial_iff_isSimplex hP).1 h F hF hFP).of_isFace hG

/-- **Equivalent forms of "simplicial"** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 2.16):
for a polytope `P` of dimension `d` the following are equivalent. The vertices of each proper face
are affinely independent; every facet is a simplex; every proper face is a simplex; every facet has
`d` vertices; every face of dimension `k < d` has `k + 1` vertices; every interval `[∅, F]` of the
face lattice with `F ≠ P` is boolean. -/
theorem isSimplicial_tfae (hP : IsPolytope P) :
    [IsSimplicial P, ∀ F, IsFacet P F → IsSimplex F, ∀ F, IsFace P F → F ≠ P → IsSimplex F,
      ∀ F, IsFacet P F → (F.extremePoints ℝ).ncard = affineDim P,
      ∀ k < affineDim P, ∀ F, IsKFace P k F → (F.extremePoints ℝ).ncard = k + 1,
      ∀ F : FaceLattice P, F ≠ ⊤ → IsBooleanPoset (Set.Iic F)].TFAE := by
  tfae_have 1 ↔ 3 := isSimplicial_iff_isSimplex hP
  tfae_have 1 ↔ 6 := isSimplicial_iff_isBooleanPoset hP
  tfae_have 3 → 2 := fun h F hF => h F hF.1 hF.2.2.1
  tfae_have 2 → 3 := fun h F hF hFP => by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨isPolytope_empty, by
        rw [extremePoints_empty]
        exact affineIndependent_of_subsingleton ℝ _⟩
    · obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hne hFP
      exact (h H hH).of_isFace (isFace_of_subset hF hH.1 hFH)
  tfae_have 2 ↔ 4 := forall₂_congr fun F hF => by
    rw [isSimplex_iff_ncard_extremePoints (hP.of_isFace hF.1), faceRank_of_nonempty hF.2.1,
      hF.2.2.2]
  tfae_have 3 → 5 := fun h k hk F ⟨hF, hne, hd⟩ => by
    have h1 := (isSimplex_iff_ncard_extremePoints (hP.of_isFace hF)).1
      (h F hF (by rintro rfl; omega))
    rw [h1, faceRank_of_nonempty hne, hd]
  tfae_have 5 → 4 := fun h F ⟨hF, hne, _, hd⟩ => by
    rw [h (affineDim F) (by omega) F ⟨hF, hne, rfl⟩, hd]
  tfae_finish

/-- **To be simplicial is a property of the face lattice.** -/
theorem isSimplicial_iff_of_orderIso (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) : IsSimplicial P ↔ IsSimplicial Q := by
  rw [isSimplicial_iff_isBooleanPoset hP, isSimplicial_iff_isBooleanPoset hQ,
    ← e.toEquiv.forall_congr_right]
  refine forall_congr' fun F => imp_congr (not_congr ?_) (isBooleanPoset_congr (orderIsoIic e F))
  exact (map_eq_top_iff e).symm

omit [FiniteDimensional ℝ E] in
/-- A simplex is simplicial. -/
theorem IsSimplex.isSimplicial (h : IsSimplex P) : IsSimplicial P :=
  (isSimplicial_iff_isSimplex h.1).2 fun _ hF _ => h.of_isFace hF

/-- Polytopes of dimension at most two are simplicial. -/
theorem isSimplicial_of_affineDim_le_two (hP : IsPolytope P) (hd : affineDim P ≤ 2) :
    IsSimplicial P := by
  refine ((isSimplicial_tfae hP).out 1 2).2 fun F hF => ?_
  have := hF.2.2.2
  exact isSimplex_of_affineDim_le_one (hP.of_isFace hF.1) (by omega)

/-- **The number of the faces of a face of a simplicial polytope**: a proper face of rank `r`
contains `r.choose j` faces of rank `j`. -/
theorem IsSimplicial.ncard_faces (hP : IsPolytope P) (h : IsSimplicial P) (hF : IsFace P F)
    (hFP : F ≠ P) (j : ℕ) :
    {G | IsFace P G ∧ G ⊆ F ∧ faceRank G = j}.ncard = (faceRank F).choose j := by
  have hFs := (isSimplicial_iff_isSimplex hP).1 h F hF hFP
  have : Finite (F.extremePoints ℝ) := hFs.1.extremePoints_finite
  have h1 := ncard_faces_of_orderIso_Ici hFs.1
    ((iciBotOrderIso F).trans (simplexFaceOrderIso hFs)) j
  rw [← faceRank_eq_card_of_orderIso hFs.1 (simplexFaceOrderIso hFs)] at h1
  rw [← h1]
  congr 1
  ext G
  simp only [mem_ofPred_eq, FaceLattice.coe_bot, faceRank_empty, zero_add, empty_subset, true_and]
  exact ⟨fun ⟨a, b, c⟩ => ⟨isFace_of_subset a hF b, c⟩,
    fun ⟨a, c⟩ => ⟨hF.trans hP a, a.subset, c⟩⟩

end TopComb.Polytopes
