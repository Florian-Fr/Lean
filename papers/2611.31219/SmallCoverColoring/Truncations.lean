module

public import TopComb.QuasitoricManifolds.Resolution.PolytopeResolutions
public import TopComb.QuasitoricManifolds.Resolution.TruncationSequences

/-!
# Truncations of labelled simple polytopes

This file contains Lemmas 2, 3 and 4 of arXiv:2611.31219. All polytopes lie in a real vector space
`E`. The truncation of the face `L` of `P` by the hyperplane `f = c` is the polytope
`upperPart P f c`, the part of `P` where `f ≥ c`; the old facet `F` becomes `F ∩ upperPart P f c`.

## Main results

* `SmallCoverColoring.lemma_2`, `SmallCoverColoring.lemma_2_codim_three`: Lemma 2.
* `SmallCoverColoring.lemma_3`, `SmallCoverColoring.lemma_3_persistence`: Lemma 3.
* `SmallCoverColoring.IsQuotientLabelling`: the quotient labelling of a circuit face.
* `SmallCoverColoring.lemma_4_i`, `SmallCoverColoring.lemma_4_ii`, `SmallCoverColoring.lemma_4_iii`:
  Lemma 4.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 2 of arXiv:2611.31219.** Let `L` be a face of codimension at least `2` of a simple
polytope `P`, and let `F_a`, `F_b` be distinct intersecting facets. Their intersection is destroyed
by truncating `L` if and only if `L = F_a ∩ F_b`. -/
theorem lemma_2 {P L : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (hP : IsPolytope P) (hs : IsSimple P)
    (hcut : IsFaceCut P L f c) (hL : affineDim L + 2 ≤ affineDim P) {F_a F_b : Set E}
    (ha : IsFacet P F_a) (hb : IsFacet P F_b) (hab : F_a ≠ F_b) (hne : (F_a ∩ F_b).Nonempty) :
    F_a ∩ F_b ∩ upperPart P f c = ∅ ↔ L = F_a ∩ F_b :=
  hcut.inter_eq_empty_iff hP hs hL ha hb hab hne

/-- **Lemma 2 of arXiv:2611.31219, second part.** Truncations of codimension at least `3` preserve
every intersection of two original facets. -/
theorem lemma_2_codim_three {P Q : Set E} (hP : IsPolytope P) (hs : IsSimple P)
    (h : ReflTransGen (TruncationStep 3) P Q) {F_a F_b : Set E} (ha : IsFacet P F_a)
    (hb : IsFacet P F_b) (hne : (F_a ∩ F_b).Nonempty) : (F_a ∩ F_b ∩ Q).Nonempty :=
  truncationSteps_nonempty_inter le_rfl h hP hs ha hb hne

variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U]

/-- **Lemma 3 of arXiv:2611.31219.** Let `P'` be obtained from `P` by an admissible truncation. Then
every circuit face of `P'` consists of old facets, and it is a circuit face of `P`. -/
theorem lemma_3 [DecidableEq (Set E)] {P P' L : Set E} {ν ν' : Set E → U} {μ : U}
    (hP : IsPolytope P) (hs : IsSimple P) (h : IsAdmissibleTruncation k P ν L μ P' ν')
    {C' : Finset (Set E)} (hC' : IsCircuitFace k P' ν' C') :
    ∃ C, IsCircuitFace k P ν C ∧ C' = C.image (· ∩ P') :=
  exists_isCircuitFace_of_admissibleSteps (q := (P', ν')) hP hs (.single ⟨L, μ, h⟩) hC'

/-- **Lemma 3 of arXiv:2611.31219, second part.** A facet created by an admissible truncation is not
contained in any circuit face, also after any further admissible truncations. Here the truncation of
`L` by the hyperplane `f = c` creates the facet `{x ∈ P | f x = c}`, and the further truncations
lead from `upperPart P f c` to `q.1`. -/
theorem lemma_3_persistence {P L : Set E} {ν ν' : Set E → U} {f : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hP : IsPolytope P) (hs : IsSimple P) (hcut : IsFaceCut P L f c)
    (hν : ∀ F, IsFacet P F → F ≠ L → ν' (F ∩ upperPart P f c) = ν F)
    (hμ : IsAdmissibleLabel k P ν L (ν' {x ∈ P | f x = c})) {q : Set E × (Set E → U)}
    (hq : ReflTransGen (AdmissibleStep k) (upperPart P f c, ν') q) {C : Finset (Set E)}
    (hC : IsCircuitFace k q.1 q.2 C) : {x ∈ P | f x = c} ∩ q.1 ∉ C := by
  classical
  intro hmem
  have hP' := isPolytope_upperPart hP f c
  have hs' := hcut.isSimple hP hs
  have h1 : IsAdmissibleTruncation k P ν L (ν' {x ∈ P | f x = c}) (upperPart P f c) ν' :=
    ⟨f, c, hcut, rfl, hν, rfl, hμ⟩
  obtain ⟨D, hD, rfl⟩ := exists_isCircuitFace_of_admissibleSteps hP' hs' hq hC
  obtain ⟨G, hG, hGq⟩ := Finset.mem_image.1 hmem
  obtain ⟨x, -, hx⟩ := hC.nonempty
  have hN : {x ∈ P | f x = c} = G := admissibleSteps_eq_of_inter_eq hP' hs' hq
    (hcut.isFacet_level hP) (hD.isFacet G hG) ⟨x, hx _ hmem⟩ hGq.symm
  obtain ⟨C₀, hC₀, rfl⟩ := lemma_3 hP hs h1 hD
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hG
  obtain ⟨y, hyF, hyP, hyc⟩ := (hD.isFacet _ hG).2.1
  have hFL : F ≠ L := by
    rintro rfl
    exact (hcut.lt_of_mem hP hyF).not_ge hyc
  refine hcut.inter_ne_level hP (hC₀.isFacet F hF) hFL ?_
  rw [hN, upperPart, ← inter_assoc, inter_eq_left.2 (hC₀.isFacet F hF).1.subset]

/-! ### The quotient labelling -/

/-- The face `H = ⋂ C` defined by a set `C` of facets of `P`. -/
def circuitFace (P : Set E) (C : Finset (Set E)) : Set E := P ∩ ⋂₀ (C : Set (Set E))

/-- **The quotient labelling.** Let `C` be a set of facets of `P`, let `H` be the intersection of
these facets, and let `A` be the span of their labels. The labelling `ν_H` of the facets of `H` with
values in `U_H = U / (A + ⟨u⟩)` is the quotient labelling if `ν_H (H ∩ F)` is the class of `ν F` for
every facet `F ∉ C` of `P` that meets `H`. -/
def IsQuotientLabelling (k : Type*) {U : Type*} [Field k] [AddCommGroup U] [Module k U]
    (P : Set E) (ν : Set E → U) (C : Finset (Set E)) (u : U)
    (ν_H : Set E → U ⧸ (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u})) :
    Prop :=
  ∀ F, IsFacet P F → F ∉ C → (circuitFace P C ∩ F).Nonempty →
    ν_H (circuitFace P C ∩ F) = Submodule.Quotient.mk (ν F)

variable {P : Set E} {ν : Set E → U} {C : Finset (Set E)} {u : U}

/-- The quotient labelling exists: the facets of `H` are the sets `H ∩ F` for the facets `F ∉ C`
that meet `H`, and different facets `F` give different facets of `H`. -/
theorem exists_isQuotientLabelling (hP : IsPolytope P) (hs : IsSimple P)
    (hC : IsCircuitFace k P ν C) (u : U) : ∃ ν_H, IsQuotientLabelling k P ν C u ν_H := by
  classical
  refine ⟨fun G => if h : ∃ F, IsFacet P F ∧ F ∉ C ∧ circuitFace P C ∩ F = G then
    Submodule.Quotient.mk (ν h.choose) else 0, fun F hF hFC hne => ?_⟩
  have h : ∃ G, IsFacet P G ∧ G ∉ C ∧ circuitFace P C ∩ G = circuitFace P C ∩ F :=
    ⟨F, hF, hFC, rfl⟩
  refine (dite_eq_left h).trans (congrArg (fun G => Submodule.Quotient.mk (ν G)) ?_)
  exact (hs.eq_of_sInter_inter_eq hP hC.isFacet hF h.choose_spec.1 hFC hne
    h.choose_spec.2.2.symm).symm

omit [FiniteDimensional ℝ E] in
/-- The face `H` of a circuit face is a face of `P`. -/
theorem isFace_circuitFace (hP : IsPolytope P) (hC : IsCircuitFace k P ν C) :
    IsFace P (circuitFace P C) :=
  isFace_sInter hP fun F hF => (hC.isFacet F hF).1

/-- The span of the labels of the facets through a vertex of `H`, modulo `A + ⟨u⟩`, is the span of
the quotient labels of the facets of `H` through this vertex. -/
theorem map_span_eq (hP : IsPolytope P) (hs : IsSimple P) (hC : IsCircuitFace k P ν C)
    {ν_H : Set E → U ⧸ (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u})}
    (hν : IsQuotientLabelling k P ν C u ν_H) {v : E} (hv : v ∈ circuitFace P C) :
    (Submodule.span k (ν '' {F | IsFacet P F ∧ v ∈ F})).map
        (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u}).mkQ =
      Submodule.span k (ν_H '' {G | IsFacet (circuitFace P C) G ∧ v ∈ G}) := by
  have hface := isFace_circuitFace hP hC
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨F, ⟨hF, hvF⟩, rfl⟩, rfl⟩
    by_cases hFC : F ∈ C
    · have h0 : (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u}).mkQ (ν F) =
          0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨F, hFC, rfl⟩)
      rw [h0]
      exact Submodule.zero_mem _
    · have hne : (circuitFace P C ∩ F).Nonempty := ⟨v, hv, hvF⟩
      refine Submodule.subset_span ⟨circuitFace P C ∩ F,
        ⟨hs.isFacet_sInter_inter hP hC.isFacet hF hFC hne, hv, hvF⟩, hν F hF hFC hne⟩
  · rintro _ ⟨G, ⟨hG, hvG⟩, rfl⟩
    -- a facet of `H` is the intersection with a facet of `P`
    have hGP : IsFace P G := hface.trans hP hG.1
    obtain ⟨F, hF, hGF, hHF⟩ : ∃ F, IsFacet P F ∧ G ⊆ F ∧ ¬ circuitFace P C ⊆ F := by
      by_contra! hcon
      refine hG.2.2.1 (hG.1.subset.antisymm ?_)
      rw [eq_inter_facets_of_nonempty hP hGP hG.2.1]
      exact subset_inter hface.subset (subset_sInter fun F hF => hcon F hF.1 hF.2)
    have hFC : F ∉ C := fun h => hHF (inter_subset_right.trans (sInter_subset_of_mem h))
    have hne : (circuitFace P C ∩ F).Nonempty := ⟨v, hv, hGF hvG⟩
    have hfac := hs.isFacet_sInter_inter hP hC.isFacet hF hFC hne
    have hGeq : G = circuitFace P C ∩ F := hG.eq_of_subset (hP.of_isFace hface) hfac.1 hfac.2.2.1
      (subset_inter hG.1.subset hGF)
    rw [hGeq, hν F hF hFC hne]
    exact Submodule.subset_span ⟨ν F, ⟨F, ⟨hF, hGF hvG⟩, rfl⟩, rfl⟩

/-- **Lemma 4 (i) of arXiv:2611.31219.** The vertices of `P` contained in `H` are the vertices of
`H`. If `L` is a nonempty proper face of `H`, then the truncation of `L` in `P` induces the
truncation of `L` in `H`, and the set `C` remains a circuit face. -/
theorem lemma_4_i [DecidableEq (Set E)] (hP : IsPolytope P) (hC : IsCircuitFace k P ν C) :
    (circuitFace P C).extremePoints ℝ = P.extremePoints ℝ ∩ circuitFace P C ∧
      ∀ (L : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) (ν' : Set E → U), IsFace (circuitFace P C) L →
        L ≠ circuitFace P C → IsFaceCut P L f c →
        (∀ F, IsFacet P F → F ≠ L → ν' (F ∩ upperPart P f c) = ν F) →
          IsFaceCut (circuitFace P C) L f c ∧
            circuitFace P C ∩ upperPart P f c = upperPart (circuitFace P C) f c ∧
            IsCircuitFace k (upperPart P f c) ν' (C.image (· ∩ upperPart P f c)) := by
  have hface := isFace_circuitFace hP hC
  have hext := hface.extremePoints_eq
  refine ⟨hext, fun L f c ν' hL hne hcut hν' => ?_⟩
  have hcut' : IsFaceCut (circuitFace P C) L f c :=
    ⟨hL, hcut.nonempty, hne, fun v hv => hcut.lt v (hext.le hv).1, fun v hv =>
      hcut.gt v (hext.le hv).1⟩
  refine ⟨hcut', ?_, ?_⟩
  · rw [upperPart, upperPart, ← inter_assoc, inter_eq_left.2 hface.subset]
  have hCL {F : Set E} (hF : F ∈ C) : F ≠ L := by
    rintro rfl
    exact hne (hL.subset.antisymm (inter_subset_right.trans (sInter_subset_of_mem hF)))
  obtain ⟨y, hy, hyc⟩ := hcut'.exists_gt (hP.of_isFace hface)
  have hyP : y ∈ upperPart P f c := ⟨hy.1, hyc.le⟩
  have hinj : InjOn (· ∩ upperPart P f c) (C : Set (Set E)) := fun F hF G hG hFG => by
    have key (H : Set E) (hH : IsFacet P H) : H ∩ upperPart P f c = H ∩ {x | c ≤ f x} := by
      rw [upperPart, ← inter_assoc, inter_eq_left.2 hH.1.subset]
    refine hcut.injOn_inter hP ⟨hC.isFacet F hF, hCL hF⟩ ⟨hC.isFacet G hG, hCL hG⟩ ?_
    exact (key F (hC.isFacet F hF)).symm.trans (hFG.trans (key G (hC.isFacet G hG)))
  refine ⟨?_, ⟨y, hyP, ?_⟩, ?_⟩
  · intro G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hG
    rw [upperPart, ← inter_assoc, inter_eq_left.2 (hC.isFacet F hF).1.subset]
    exact hcut.isFacet_inter hP (hC.isFacet F hF) (hCL hF)
  · intro G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hG)
    exact ⟨hy.2 F hF, hyP⟩
  · exact hC.isCircuit.image hinj fun F hF => hν' F (hC.isFacet F hF) (hCL hF)

/-- **Lemma 4 (ii) of arXiv:2611.31219.** If the truncation of a nonempty proper face `L ⊂ H` with
the label `μ'` is admissible for the quotient labelling, then the truncation of `L` in `P` with any
lift `μ` of `μ'` is admissible. -/
theorem lemma_4_ii (hP : IsPolytope P) (hs : IsSimple P) (hC : IsCircuitFace k P ν C)
    {ν_H : Set E → U ⧸ (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u})}
    (hν : IsQuotientLabelling k P ν C u ν_H) {L : Set E} (hL : IsFace (circuitFace P C) L)
    {μ' : U ⧸ (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u})}
    (hμ' : IsAdmissibleLabel k (circuitFace P C) ν_H L μ') {μ : U}
    (hμ : Submodule.Quotient.mk μ = μ') : IsAdmissibleLabel k P ν L μ := by
  intro v hv hvL hmem
  have hvH : v ∈ circuitFace P C := hL.subset hvL
  refine hμ' v ((isFace_circuitFace hP hC).extremePoints_eq.ge ⟨hv, hvH⟩) hvL ?_
  rw [← map_span_eq hP hs hC hν hvH, ← hμ]
  exact ⟨μ, hmem, rfl⟩

/-- **Lemma 4 (iii) of arXiv:2611.31219.** If the quotient labelling is a characteristic map of `H`,
then the truncation of `H` itself with the label `u` is admissible. -/
theorem lemma_4_iii [FiniteDimensional k U] (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = Module.finrank k U) (hC : IsCircuitFace k P ν C)
    {ν_H : Set E → U ⧸ (Submodule.span k (ν '' (C : Set (Set E))) ⊔ Submodule.span k {u})}
    (hν : IsQuotientLabelling k P ν C u ν_H)
    (hns : IsNonsingularLabelling k (circuitFace P C) ν_H) :
    IsAdmissibleLabel k P ν (circuitFace P C) u := by
  intro v hv hvH hmem
  have h1 := (hns v ((isFace_circuitFace hP hC).extremePoints_eq.ge ⟨hv, hvH⟩)).2
  rw [← map_span_eq hP hs hC hν hvH] at h1
  have hCv : (C : Set (Set E)) ⊆ {F | IsFacet P F ∧ v ∈ F} := fun F hF =>
    ⟨hC.isFacet F hF, hvH.2 F hF⟩
  -- the labels at `v` span `U`
  have h2 : Submodule.span k (ν '' {F | IsFacet P F ∧ v ∈ F}) = ⊤ := by
    rw [Submodule.map_mkQ_eq_top, sup_eq_right.2] at h1
    · exact h1
    · exact sup_le (Submodule.span_mono (image_mono hCv)) (by simpa using hmem)
  -- so they are linearly independent
  have hfin : {F | IsFacet P F ∧ v ∈ F}.Finite := (finite_facets hP).subset fun F hF => hF.1
  have := hfin.fintype
  have hcard := (isSimpleVertex_iff_ncard_facets hP hv).1 (hs.isSimpleVertex hv)
  rw [image_eq_range] at h2
  have h3 : LinearIndepOn k ν {F | IsFacet P F ∧ v ∈ F} :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h2.ge
      (by rw [← hd, ← hcard, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  exact hC.isCircuit.1 (h3.mono hCv)

end SmallCoverColoring
