module

public import TopComb.AlgebraicHelly.ShatterOpenFiniteHomology
public import TopComb.AlgebraicHelly.ShatterGeometricTransfer

/-! # Fractional Helly from Koszul page vanishing

This stage assembles the geometric and algebraic rank proofs for arbitrary
sets. Its one remaining spectral input is the specified zero page for a
finite-ball thickening with the same nerve. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Module
open TopComb.Leray

namespace TopComb.AlgebraicHelly

open ShatterRestrictionCochains
universe u

variable {E ι J : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable (K : Type u) [Field K] [CharP K 2]
variable (A : ι → Set E) (d B : ℕ) (b : J → ι → K)

/-- The diagram of singular cochains of the intersections of the family `U`. -/
abbrev OpenSource (U : ι → Set E) :=
  (singularRestrictionCochains (TopCat.of E) K U).toInteger

/-- The sets of `d + 1` indices whose members have a common point. -/
def intersectingFaces (A : ι → Set E) (d : ℕ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S => S.card=d+1 ∧ (familyIntersection (TopCat.of E) A S).Nonempty

/-- The cohomology support page, for the chosen forms, is zero.
This proposition records the separate degree-vanishing input. -/
def OpenSourcePageZero (U : ι → Set E) : Prop :=
  Subsingleton ((((OpenSource K U).koszulSpectralOne b (d+1)).page (shatterPageNumber 1 d)
    (shatterPageNumber_ge _ _)).X (0,0))

/-- The arbitrary-set geometric rank bound, conditional only on the
indicated vanishing for a finite-ball open approximation. -/
theorem shatter_arbitrary_faces_bound
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.Finite K (intersectionHomology (TopCat.of E) K A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card+q ≤ d →
      Module.finrank K (intersectionHomology (TopCat.of E) K A S q) ≤ B)
    (hzero : ∀ U : ι → Set E,
      (∀ i, ∃ c : Set E, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε) →
      nerveFaces U = nerveFaces A → OpenSourcePageZero K d b U) :
    (intersectingFaces A d).card ≤
      ∑ j ∈ Finset.range d, (Fintype.card J).choose (j+1) * B * (Fintype.card ι)^(d-j) := by
  classical
  obtain ⟨T,U,h0,hballs,hopen,hnerve,hA,hFG,hmono,hhigh,hfill,hU⟩ :=
    exists_geometric_rank_stages K A d
  let C := stageCochains K T
  let f := stageMap K T hmono
  let source := OpenSource K U
  let pre := preStageMap K T U d hU
  apply shatter_actual_faces_bound C f source b d pre (intersectingFaces A d)
  · intro S hS
    exact (Finset.mem_filter.mp (show S ∈ Finset.univ.filter (fun S => S.card=d+1 ∧ (familyIntersection (TopCat.of E) A S).Nonempty) from hS)).2.1
  · intro S hS
    have h := (Finset.mem_filter.mp (show S ∈ Finset.univ.filter (fun S => S.card=d+1 ∧ (familyIntersection (TopCat.of E) A S).Nonempty) from hS)).2
    have hs : S ≠ ∅ := by
      intro he
      rw [he,Finset.card_empty] at h
      omega
    rw [stage_supportComposite_eq_direct K T hmono U d hU S]
    let hInc : ∀ S q, (T 0).V S q ≤ (singularIntersectionDiagram (TopCat.of E) K U).V S q :=
      fun S q => (shatter_stage_le K T hmono d S q).trans (hU S q)
    change 1 ≤ Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap
      (SubchainDiagram.supportDualMap (singularBoundary_comp (TopCat.of E) K) S hInc)
      ((0:ℕ):ℤ)).hom)
    rw [SubchainDiagram.finrank_supportDualMap _ S hInc hs (0:ℕ)]
    obtain ⟨x,_,hx,_⟩ := exists_witness_chain (TopCat.of E) K A S h.2
    have hx' : Finsupp.single (ContinuousMap.const _ x) (1:K) ∈ (T 0).V S 0 := by
      rw [h0]
      exact hx
    exact shatter_witness_dual_rank_pos (TopCat.of E) K
      (fun S q => (shatter_stage_le K T hmono d S q).trans (hU S q))
      S (hFG 0 S 0) (ContinuousMap.const _ x) hx'
  · exact finite_stageCohomology K T hFG
  · exact finite_open_supportCohomology K U hballs
  · exact hzero U hballs hnerve
  · intro j hj S hS
    by_cases hs : S = ∅
    · subst S
      have := (T (j+1)).subsingleton_supportDualHomology_empty
        (singularBoundary_comp (TopCat.of E) K) (j:ℤ)
      have hsub : Subsingleton (LinearMap.range (homologyMap ((f j).supportMap ∅) (j:ℤ)).hom) :=
        ⟨fun x y => by
          obtain ⟨x',hx'⟩ := x.property
          obtain ⟨y',hy'⟩ := y.property
          exact Subtype.ext (hx'.symm.trans ((congrArg _ (Subsingleton.elim x' y')).trans hy'))⟩
      let _ := hsub
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    · let _ := hBfinite S hs j hS
      exact (finrank_supportMap_le_betti (TopCat.of E) K A (hmono j) (hA j)
        S hs j (hFG j S j) (hFG (j+1) S j) (hfill j S j hj)).trans (hB S hs j hS)

end TopComb.AlgebraicHelly
