module

public import TopComb.AlgebraicHelly.ShatterBaseChange
public import TopComb.AlgebraicHelly.ShatterCechEuclidean
public import TopComb.AlgebraicHelly.ShatterPartialUpperWeight

/-! # Open-support high-cohomology vanishing -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Module TopologicalSpace
open TopComb.Leray

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype ι] [LinearOrder ι]
variable (K : Type) [Field K] [CharP K 2]

omit [Fintype ι] [CharP K 2] in
/-- Every support cohomology of an open family is zero in degree
at least d, for positive ambient dimension d. -/
theorem openSource_support_high_zero (U : ι → Set E) (hu : ∀ i, IsOpen (U i)) (d : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d)
    (S : Finset ι) (q : ℤ) (hq : (d:ℤ) ≤ q) :
    Subsingleton (((OpenSource K U).supportComplex S).homology q) := by
  let D := singularIntersectionDiagram (TopCat.of E) K U
  let hdd := singularBoundary_comp (TopCat.of E) K
  change Subsingleton ((D.supportDualComplex hdd S).homology q)
  by_cases hs : S = ∅
  · subst S
    exact D.subsingleton_supportDualHomology_empty hdd q
  · have hq' : (q.toNat:ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hq']
    let W : Opens E := ⟨familyIntersection (TopCat.of E) U S,
      isOpen_biInter_finset (fun i _ => hu i)⟩
    have hZ := isZero_open_euclidean_homology K W hd (n := q.toNat)
      (by omega) (by omega)
    have h : Subsingleton (intersectionHomology (TopCat.of E) K U S q.toNat) :=
      ModuleCat.subsingleton_of_isZero hZ
    have hH : Subsingleton (D.homologySpace S q.toNat) :=
      (intersectionHomologyEquiv (TopCat.of E) K U S q.toNat).injective.subsingleton
    have hDual : Subsingleton (Module.Dual K (D.homologySpace S q.toNat)) := by
      refine ⟨fun f g => LinearMap.ext ?_⟩
      intro x
      rw [hH.elim x 0,map_zero,map_zero]
    exact (D.supportDualHomologyEquiv hdd S hs q.toNat).injective.subsingleton

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CharP K 2] in
/-- No singular simplex has image in the empty set. -/
theorem shatterSupportedSingularChains_empty (q : ℕ) :
    supportedSingularChains (TopCat.of E) K (∅ : Set E) q = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  rw [Submodule.mem_bot]
  apply Finsupp.ext
  intro σ
  by_contra hσ
  have hs : σ ∈ z.support := Finsupp.mem_support_iff.mpr hσ
  have hx := (Finsupp.mem_supported K _).mp hz hs
  obtain ⟨x⟩ : Nonempty (Convexity.StdSimplex ℝ (Fin (q+1))) := inferInstance
  exact hx ⟨x,rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CharP K 2] in
/-- Any support of size greater than the maximum depth has the zero
coefficient complex, in every integer degree. -/
theorem openSource_support_zero_above_depth (U : ι → Set E) (S : Finset ι)
    (hS : shatterDepth U < S.card) (q : ℤ) :
    Subsingleton (((OpenSource K U).D q).V S) := by
  let D := singularIntersectionDiagram (TopCat.of E) K U
  have hempty : familyIntersection (TopCat.of E) U S = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact (not_le.mpr hS) (card_le_shatterDepth U S h)
  have hz (k : ℕ) : D.effectiveSpace S k = ⊥ := by
    by_cases hs : S = ∅
    · simp [hs,SubchainDiagram.effectiveSpace]
    · simp only [SubchainDiagram.effectiveSpace, ite_eq_right hs]
      change supportedSingularChains (TopCat.of E) K (familyIntersection (TopCat.of E) U S) k = ⊥
      rw [hempty,shatterSupportedSingularChains_empty]
  have hh (k : ℕ) : Subsingleton (Module.Dual K (D.effectiveSpace S k)) := by
    have h : Subsingleton (D.effectiveSpace S k) := by rw [hz]; infer_instance
    exact ⟨fun f g => LinearMap.ext fun x => by rw [h.elim x 0,map_zero,map_zero]⟩
  refine ⟨fun x y => Subtype.ext (funext fun k => (hh k).elim (x.val k) (y.val k))⟩

end TopComb.AlgebraicHelly
