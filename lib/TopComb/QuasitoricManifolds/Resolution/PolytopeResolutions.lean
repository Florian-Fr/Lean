module

public import TopComb.QuasitoricManifolds.Resolution.TruncationCorrespondence

/-!
# Resolutions of labellings of simple polytopes

Let the facets of a simple polytope `P` of dimension `d` be labelled by arbitrary vectors of a
vector space `U` of dimension `d`. A **resolution** is a sequence of admissible truncations of faces
that are contained in the intersection of a set `C` of facets of `P` with dependent labels (a
circuit face), after which the labels at every vertex form a basis.

## Main results

* `TopComb.QuasitoricManifolds.exists_isResolution`: every labelling has a resolution, where the
  additional labels are in a given spanning set.
* `TopComb.QuasitoricManifolds.IsResolution.nonempty_inter_iff`: facets of `P` with a common point
  have a common point after a resolution if and only if their labels are linearly independent.
* `TopComb.QuasitoricManifolds.exists_isCircuitFace_of_admissibleSteps`: admissible truncations
  create no circuit faces.
* `TopComb.QuasitoricManifolds.IsResolution.truncationSteps`: if every circuit face has at least `m`
  facets, then only faces of codimension at least `m` are truncated.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 3;
  `exists_isResolution` is Theorem 5, `IsResolution.nonempty_inter_iff` is Proposition 6 and
  `exists_isCircuitFace_of_admissibleSteps` is Lemma 3 there.
* S. Choi, H. Jang, *The toric lifting problem*, 2026, Lemma 2.5.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope Relation

namespace TopComb.QuasitoricManifolds

open LabelledFamily

universe u

variable (k : Type*) {E : Type*} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Resolutions.** The labelled polytope `q` is obtained from `p` by a sequence of admissible
truncations with labels in `X`, where every truncated face is contained in the intersection of the
facets of a circuit face of `p`, and the labels of `q` are nonsingular. -/
structure IsResolution (X : Set U) (p q : Set E × (Set E → U)) : Prop where
  /-- The sequence of truncations. -/
  steps : ReflTransGen (ResolutionStep k {C | IsCircuitFace k p.1 p.2 C} X) p q
  /-- The labels at every vertex form a basis. -/
  isNonsingularLabelling : IsNonsingularLabelling k q.1 q.2

variable {k} [FiniteDimensional ℝ E] {P : Set E} {ν : Set E → U} {X : Set U}
  {q : Set E × (Set E → U)}

/-- **The resolution of a labelling.** Every labelling of the facets of a simple polytope by vectors
in a vector space of the same dimension has a resolution with labels in any given spanning set. -/
theorem exists_isResolution [FiniteDimensional k U] (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = Module.finrank k U) (ν : Set E → U) (hX : Submodule.span k X = ⊤) :
    ∃ q, IsResolution k X (P, ν) q := by
  classical
  obtain ⟨s, e, h, -⟩ := exists_isNumberedPair hP hs hd ν
  obtain ⟨t, hst, ht⟩ := exists_resolution h.isUniform hX
  obtain ⟨q, e', hq, h', -⟩ := h.exists_resolutionSteps
    (𝒟 := {C | IsCircuitFace k P ν C}) (fun C hC => subset_ground_of_mem_circuits h.isUniform hC)
    (fun C hC => ⟨C.image e, h.isCircuitFace_iff.2 ⟨C, hC, rfl⟩, Finset.coe_image⟩) hst
  exact ⟨q, hq, (h'.isNonsingularLabelling_iff rfl).2 ht⟩

/-- A sequence of steps of a resolution in terms of the incidence family. -/
theorem IsNumberedPair.exists_steps_circuits {d : ℕ} {s : LabelledFamily U} {e : ℕ → Set E}
    (h : IsNumberedPair d P ν s e)
    (hq : ReflTransGen (ResolutionStep k {C | IsCircuitFace k P ν C} X) (P, ν) q) :
    ∃ t e', ReflTransGen (Step k (circuits k s) X) s t ∧ IsNumberedPair d q.1 q.2 t e' ∧ q.1 ⊆ P ∧
      ∀ i ∈ s.ground, e' i = e i ∩ q.1 := by
  classical
  refine h.exists_steps (fun C hC => subset_ground_of_mem_circuits h.isUniform hC)
    (fun D hD => ?_) hq
  obtain ⟨C, hC, rfl⟩ := h.isCircuitFace_iff.1 hD
  exact ⟨C, hC, Finset.coe_image⟩

namespace IsResolution

/-- The result of a resolution is a simple polytope of the same dimension, contained in `P`. -/
theorem isPolytope_isSimple (h : IsResolution k X (P, ν) q) (hP : IsPolytope P) (hs : IsSimple P) :
    IsPolytope q.1 ∧ IsSimple q.1 ∧ affineDim q.1 = affineDim P ∧ q.1 ⊆ P := by
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs rfl ν
  obtain ⟨t, e', -, ht, hsub, -⟩ := hn.exists_steps_circuits h.steps
  exact ⟨ht.isPolytope, ht.isSimple, ht.affineDim_eq, hsub⟩

/-- **Intersections of facets after a resolution.** Facets of `P` with a common point have a common
point after the resolution if and only if their labels are linearly independent. -/
theorem nonempty_inter_iff [FiniteDimensional k U] (h : IsResolution k X (P, ν) q)
    (hP : IsPolytope P) (hs : IsSimple P) (hd : affineDim P = Module.finrank k U) {S : Set (Set E)}
    (hS : ∀ F ∈ S, IsFacet P F) (hne : (P ∩ ⋂₀ S).Nonempty) :
    (q.1 ∩ ⋂₀ S).Nonempty ↔ LinearIndepOn k ν S := by
  classical
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs hd ν
  obtain ⟨t, e', hst, ht, hsub, he⟩ := hn.exists_steps_circuits h.steps
  obtain ⟨x, hxP, hx⟩ := hne
  obtain ⟨T, hT, rfl⟩ : ∃ T ⊆ s.ground, e '' (T : Set ℕ) = S := by
    refine ⟨{i ∈ s.ground | e i ∈ S}, Finset.filter_subset _ _, ?_⟩
    ext F
    simp only [Finset.coe_filter, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
    · intro hF
      obtain ⟨i, hi, rfl⟩ := hn.isFacetNumbering.exists_eq F (hS F hF)
      exact ⟨i, ⟨hi, hF⟩, rfl⟩
  have hxT : ∀ i ∈ T, x ∈ e i := fun i hi => hx _ (mem_image_of_mem e hi)
  have hgr := steps_ground_subset hst
  rw [hn.linearIndepOn_image_iff hT hxT]
  have key : (q.1 ∩ ⋂₀ (e '' (T : Set ℕ))).Nonempty ↔ ∃ y ∈ q.1, ∀ i ∈ T, y ∈ e' i := by
    constructor
    · rintro ⟨y, hy, hyT⟩
      exact ⟨y, hy, fun i hi => he i (hT hi) ▸ ⟨hyT _ (mem_image_of_mem e hi), hy⟩⟩
    · rintro ⟨y, hy, hyT⟩
      refine ⟨y, hy, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (he i (hT hi) ▸ hyT i hi).1
  rw [key, ht.isFacetNumbering.exists_mem_iff T (hT.trans hgr)]
  constructor
  · rintro ⟨I, hI, hTI⟩
    have h1 := circuits_eq_empty_iff.1 ((ht.isNonsingularLabelling_iff rfl).1
      h.isNonsingularLabelling) I hI
    exact (h1.mono (by exact_mod_cast hTI)).congr fun i hi => steps_label_eq hst (hT hi)
  · intro hli
    exact steps_exists_subset_cell subset_rfl hst hli
      ((hn.isFacetNumbering.exists_mem_iff T hT).1 ⟨x, hxP, hxT⟩)

/-- If every circuit face has at least `m` facets, then a resolution truncates only faces of
codimension at least `m`. -/
theorem truncationSteps (h : IsResolution k X (P, ν) q) (hP : IsPolytope P) (hs : IsSimple P)
    {m : ℕ} (hm : ∀ C, IsCircuitFace k P ν C → m ≤ C.card) :
    ReflTransGen (TruncationStep m) P q.1 := by
  classical
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs rfl ν
  refine hn.truncationSteps (𝒞 := circuits k s)
    (fun C hC => subset_ground_of_mem_circuits hn.isUniform hC) (fun D hD => ?_) (fun C hC => ?_)
    h.steps
  · obtain ⟨C, hC, rfl⟩ := hn.isCircuitFace_iff.1 hD
    exact ⟨C, hC, Finset.coe_image⟩
  · exact (hm _ (hn.isCircuitFace_iff.2 ⟨C, hC, rfl⟩)).trans Finset.card_image_le

/-- A facet `F` of `P` whose label is not zero becomes the facet `F ∩ q.1`, and keeps its label. -/
theorem label_eq [FiniteDimensional k U] (h : IsResolution k X (P, ν) q)
    (hP : IsPolytope P) (hs : IsSimple P) (hd : affineDim P = Module.finrank k U) {F : Set E}
    (hF : IsFacet P F) (h0 : ν F ≠ 0) : IsFacet q.1 (F ∩ q.1) ∧ q.2 (F ∩ q.1) = ν F := by
  have h1 : (q.1 ∩ ⋂₀ {F}).Nonempty := (h.nonempty_inter_iff hP hs hd (by simpa using hF)
    (by simpa [inter_eq_right.2 hF.1.subset] using hF.2.1)).2 (by simpa using h0)
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs hd ν
  obtain ⟨t, e', hst, ht, hsub, he⟩ := hn.exists_steps_circuits h.steps
  obtain ⟨i, hi, rfl⟩ := hn.isFacetNumbering.exists_eq F hF
  rw [sInter_singleton, inter_comm] at h1
  have hi' := steps_ground_subset hst hi
  rw [← he i hi] at h1 ⊢
  exact ⟨ht.isFacetNumbering.isFacet i hi' h1,
    by rw [ht.label_eq i hi' h1, steps_label_eq hst hi, hn.label_eq i hi hF.2.1]⟩

/-- If the labels of `P` are in `X`, then the labels of the resolution are in `X`. -/
theorem label_mem (h : IsResolution k X (P, ν) q) (hP : IsPolytope P) (hs : IsSimple P)
    (hν : ∀ F, IsFacet P F → ν F ∈ X) {F : Set E} (hF : IsFacet q.1 F) : q.2 F ∈ X := by
  obtain ⟨s, e, hn, hfac⟩ := exists_isNumberedPair hP hs rfl ν
  obtain ⟨t, e', hst, ht, hsub, he⟩ := hn.exists_steps_circuits h.steps
  obtain ⟨i, hi, rfl⟩ := ht.isFacetNumbering.exists_eq F hF
  rw [ht.label_eq i hi hF.2.1]
  refine steps_label_mem hst (fun i hi => ?_) i hi
  rw [← hn.label_eq i hi (hfac i hi).2.1]
  exact hν _ (hfac i hi)

end IsResolution

/-- A sequence of admissible truncations in terms of the incidence family. -/
theorem IsNumberedPair.exists_steps_of_admissibleSteps {d : ℕ} {s : LabelledFamily U}
    {e : ℕ → Set E} (h : IsNumberedPair d P ν s e) (hq : ReflTransGen (AdmissibleStep k) (P, ν) q) :
    ∃ t e', ReflTransGen (Step k {∅} univ) s t ∧ IsNumberedPair d q.1 q.2 t e' ∧ q.1 ⊆ P ∧
      ∀ i ∈ s.ground, e' i = e i ∩ q.1 :=
  h.exists_steps (𝒟 := {∅}) (by rintro _ rfl; exact Finset.empty_subset _)
    (by rintro _ rfl; exact ⟨∅, rfl, by simp⟩)
    (hq.lift id fun p q ⟨L, μ, h⟩ => ⟨L, μ, mem_univ _, ⟨∅, rfl, by simp⟩, h⟩)

/-- Different facets that are not removed by admissible truncations stay different. -/
theorem admissibleSteps_eq_of_inter_eq (hP : IsPolytope P) (hs : IsSimple P)
    (hq : ReflTransGen (AdmissibleStep k) (P, ν) q) {F G : Set E} (hF : IsFacet P F)
    (hG : IsFacet P G) (hne : (F ∩ q.1).Nonempty) (hFG : F ∩ q.1 = G ∩ q.1) : F = G := by
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs rfl ν
  obtain ⟨t, e', hst, ht, -, he⟩ := hn.exists_steps_of_admissibleSteps hq
  obtain ⟨i, hi, rfl⟩ := hn.isFacetNumbering.exists_eq F hF
  obtain ⟨j, hj, rfl⟩ := hn.isFacetNumbering.exists_eq G hG
  have hgr := steps_ground_subset hst
  rw [← he i hi] at hne hFG
  rw [← he j hj] at hFG
  rw [ht.isFacetNumbering.eq_of_eq i (hgr hi) j (hgr hj) hne hFG]

/-- **Admissible truncations create no circuit faces.** After a sequence of admissible truncations,
every circuit face consists of parts of facets of `P`, and these facets are a circuit face of
`P`. -/
theorem exists_isCircuitFace_of_admissibleSteps [DecidableEq (Set E)] (hP : IsPolytope P)
    (hs : IsSimple P) (hq : ReflTransGen (AdmissibleStep k) (P, ν) q) {D' : Finset (Set E)}
    (hD' : IsCircuitFace k q.1 q.2 D') :
    ∃ D, IsCircuitFace k P ν D ∧ D' = D.image (· ∩ q.1) := by
  obtain ⟨s, e, hn, -⟩ := exists_isNumberedPair hP hs rfl ν
  obtain ⟨t, e', hst, ht, -, he⟩ := hn.exists_steps_of_admissibleSteps hq
  obtain ⟨C, hC, rfl⟩ := ht.isCircuitFace_iff.1 hD'
  have hC' := steps_circuits_subset hst hn.isUniform hC
  refine ⟨C.image e, hn.isCircuitFace_iff.2 ⟨C, hC', rfl⟩, ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr fun i hi => he i (subset_ground_of_mem_circuits hn.isUniform hC' hi)

end TopComb.QuasitoricManifolds
