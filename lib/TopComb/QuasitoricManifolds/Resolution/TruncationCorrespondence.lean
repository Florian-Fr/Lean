module

public import TopComb.QuasitoricManifolds.Resolution.AdmissibleTruncations

/-!
# Sequences of truncations of polytopes and of incidence families

Sequences of admissible truncations of a labelled simple polytope correspond to sequences of
admissible truncations of the labelled incidence family of a numbering of its facets.

## Main results

* `TopComb.QuasitoricManifolds.IsNumberedPair.isCircuitFace_iff`,
  `TopComb.QuasitoricManifolds.IsNumberedPair.isNonsingularLabelling_iff`: circuit faces and
  nonsingular labellings in terms of the incidence family.
* `TopComb.QuasitoricManifolds.IsNumberedPair.exists_steps`,
  `TopComb.QuasitoricManifolds.IsNumberedPair.exists_resolutionSteps`: the correspondence of
  sequences of admissible truncations.
* `TopComb.QuasitoricManifolds.IsNumberedPair.truncationSteps`: the codimension of the truncated
  faces is bounded from below by the numbers of elements of the circuits.
* `TopComb.QuasitoricManifolds.exists_isNumberedPair`: every labelled simple polytope has a
  numbering.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope Relation

namespace TopComb.QuasitoricManifolds

open LabelledFamily

universe u

variable {k : Type*} {E : Type*} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {P : Set E} {ν : Set E → U}
  {s : LabelledFamily U} {e : ℕ → Set E} {X : Set U}

/-- The elements of the circuits are numbers in use. -/
theorem LabelledFamily.subset_ground_of_mem_circuits (hs : s.IsUniform d) {C : Finset ℕ}
    (hC : C ∈ circuits k s) : C ⊆ s.ground := by
  obtain ⟨⟨I, hI, hCI⟩, -⟩ := hC
  exact hCI.trans (hs I hI).1

namespace IsNumberedPair

omit [AddCommGroup U] in
/-- Different numbers of facets with a common point belong to different facets. -/
theorem injOn_of_common_point (h : IsNumberedPair d P ν s e) {T : Finset ℕ} (hT : T ⊆ s.ground)
    {x : E} (hx : ∀ i ∈ T, x ∈ e i) : InjOn e (T : Set ℕ) := fun i hi j hj hij =>
  h.isFacetNumbering.eq_of_eq i (hT hi) j (hT hj) ⟨x, hx i hi⟩ hij

/-- The labels of facets with a common point are the labels of their numbers. -/
theorem linearIndepOn_image_iff (h : IsNumberedPair d P ν s e) {T : Finset ℕ} (hT : T ⊆ s.ground)
    {x : E} (hx : ∀ i ∈ T, x ∈ e i) :
    LinearIndepOn k ν (e '' (T : Set ℕ)) ↔ LinearIndepOn k s.label (T : Set ℕ) := by
  have h1 : EqOn (ν ∘ e) s.label (T : Set ℕ) := fun i hi => h.label_eq i (hT hi) ⟨x, hx i hi⟩
  rw [← linearIndepOn_congr h1]
  exact ⟨fun h2 => h2.comp_of_image (h.injOn_of_common_point hT hx), fun h2 => h2.image_of_comp⟩

/-- Circuits of sets of facets are circuits of sets of numbers. -/
theorem isCircuit_image_iff [DecidableEq (Set E)] (h : IsNumberedPair d P ν s e) {C : Finset ℕ}
    (hC : C ⊆ s.ground) {x : E} (hx : ∀ i ∈ C, x ∈ e i) :
    IsCircuit k ν (C.image e) ↔ IsCircuit k s.label C := by
  have hinj := h.injOn_of_common_point hC hx
  have key {T : Finset ℕ} (hT : T ⊆ C) :
      LinearIndepOn k ν (T.image e : Finset (Set E)) ↔ LinearIndepOn k s.label (T : Set ℕ) := by
    rw [Finset.coe_image]
    exact h.linearIndepOn_image_iff (hT.trans hC) fun i hi => hx i (hT hi)
  unfold IsCircuit
  rw [key subset_rfl]
  refine and_congr_right fun _ => ⟨fun h T hT => ?_, fun h T hT => ?_⟩
  · refine (key hT.1).1 (h _ (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.image_subset_image hT.1, fun heq => hT.2 fun i hi => ?_⟩))
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_image_of_mem e hi)
    exact hinj (hT.1 hj) hi hij ▸ hj
  · obtain ⟨T, hTC, rfl⟩ := Finset.subset_image_iff.1 hT.1
    have hTC' : T ⊆ C := by exact_mod_cast hTC
    exact (key hTC').2 (h T ⟨hTC', fun hCT => hT.2 (Finset.image_subset_image hCT)⟩)

/-- The circuit faces of a labelled polytope are given by the circuits of the family. -/
theorem isCircuitFace_iff [DecidableEq (Set E)] (h : IsNumberedPair d P ν s e)
    {D : Finset (Set E)} : IsCircuitFace k P ν D ↔ ∃ C ∈ circuits k s, D = C.image e := by
  constructor
  · intro hD
    obtain ⟨x, hxP, hx⟩ := hD.nonempty
    obtain ⟨C, hC, rfl⟩ : ∃ C ⊆ s.ground, C.image e = D := by
      refine Finset.subset_image_iff.1 fun F hF => ?_
      obtain ⟨i, hi, rfl⟩ := h.isFacetNumbering.exists_eq F (hD.isFacet F hF)
      exact Finset.mem_image_of_mem e hi
    have hx' : ∀ i ∈ C, x ∈ e i := fun i hi => hx _ (Finset.mem_image_of_mem e hi)
    exact ⟨C, ⟨(h.isFacetNumbering.exists_mem_iff C hC).1 ⟨x, hxP, hx'⟩,
      (h.isCircuit_image_iff hC hx').1 hD.isCircuit⟩, rfl⟩
  · rintro ⟨C, ⟨⟨I, hI, hCI⟩, hc⟩, rfl⟩
    have hC := hCI.trans (h.isUniform I hI).1
    obtain ⟨x, hxP, hx⟩ := (h.isFacetNumbering.exists_mem_iff C hC).2 ⟨I, hI, hCI⟩
    refine ⟨fun F hF => ?_, ⟨x, hxP, fun F hF => ?_⟩, (h.isCircuit_image_iff hC hx).2 hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hF
      exact h.isFacetNumbering.isFacet i (hC hi) ⟨x, hx i hi⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hF)
      exact hx i hi

variable [FiniteDimensional ℝ E]

/-- **A labelling is nonsingular if and only if there are no circuit faces.** -/
theorem isNonsingularLabelling_iff [FiniteDimensional k U] (h : IsNumberedPair d P ν s e)
    (hd : Module.finrank k U = d) : IsNonsingularLabelling k P ν ↔ circuits k s = ∅ := by
  rw [circuits_eq_empty_iff]
  have key (v : E) : LinearIndepOn k ν {F | IsFacet P F ∧ v ∈ F} ↔
      LinearIndepOn k s.label (numbers s.ground e v : Set ℕ) := by
    rw [← h.isFacetNumbering.image_numbers v]
    exact h.linearIndepOn_image_iff numbers_subset fun i hi => (mem_numbers.1 hi).2
  constructor
  · intro hn I hI
    obtain ⟨v, hv, rfl⟩ := h.mem_cells_iff.1 hI
    exact (key v).1 (hn v hv).1
  · intro hn v hv
    have hI := h.mem_cells_iff.2 ⟨v, hv, rfl⟩
    have h1 := hn _ hI
    refine ⟨(key v).2 h1, ?_⟩
    rw [← h.image_label v, image_eq_range]
    refine LinearIndependent.span_eq_top_of_card_eq_finrank' h1 ?_
    rw [hd, ← (h.isUniform _ hI).2]
    simp

/-- **Sequences of admissible truncations of polytopes give sequences for incidence families.** The
collection `𝒟` consists of the sets of facets with numbers in the elements of `𝒞`. -/
theorem exists_steps (h : IsNumberedPair d P ν s e) {𝒞 : Set (Finset ℕ)}
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ s.ground) {𝒟 : Set (Finset (Set E))}
    (h𝒟 : ∀ D ∈ 𝒟, ∃ C ∈ 𝒞, (D : Set (Set E)) = e '' (C : Set ℕ)) {q : Set E × (Set E → U)}
    (hq : ReflTransGen (ResolutionStep k 𝒟 X) (P, ν) q) :
    ∃ t e', ReflTransGen (Step k 𝒞 X) s t ∧ IsNumberedPair d q.1 q.2 t e' ∧ q.1 ⊆ P ∧
      ∀ i ∈ s.ground, e' i = e i ∩ q.1 := by
  induction hq with
  | refl =>
    refine ⟨s, e, .refl, h, subset_rfl, fun i hi => ?_⟩
    rcases (e i).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact (inter_eq_left.2 (h.isFacetNumbering.isFacet i hi h0).1.subset).symm
  | @tail p₁ p₂ _ hstep ih =>
    obtain ⟨t, e₁, hst, ht, hP, he⟩ := ih
    obtain ⟨L, μ, hμ, ⟨D, hD, hLD⟩, hadm⟩ := hstep
    obtain ⟨C, hC, hDC⟩ := h𝒟 D hD
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset t.ground
    obtain ⟨S, e₂, hS, hSI, ha, hSL, -, ht₂, he₂⟩ := ht.exists_step hadm hw
    obtain ⟨f, c, hcut, hP', -⟩ := id hadm
    have hst' := steps_ground_subset hst
    have hsub : p₂.1 ⊆ p₁.1 := hP'.subset.trans inter_subset_left
    refine ⟨_, e₂, hst.tail ⟨S, w, μ, hS, hSI, ⟨C, hC, fun i hi => ?_⟩, hw, hμ, ha, rfl⟩, ht₂,
      hsub.trans hP, fun i hi => ?_⟩
    · have hi' := h𝒞 C hC hi
      refine (hSL i).2 ⟨hst' hi', ?_⟩
      rw [he i hi']
      exact subset_inter (fun x hx => hLD hx _ (hDC ▸ mem_image_of_mem e hi)) hcut.isFace.subset
    · rw [he₂ i (hst' hi), he i hi, inter_assoc, inter_eq_right.2 hsub]

/-- **Sequences of admissible truncations of incidence families are realized by polytopes.** -/
theorem exists_resolutionSteps (h : IsNumberedPair d P ν s e) {𝒞 : Set (Finset ℕ)}
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ s.ground) {𝒟 : Set (Finset (Set E))}
    (h𝒟 : ∀ C ∈ 𝒞, ∃ D ∈ 𝒟, (D : Set (Set E)) = e '' (C : Set ℕ)) {t : LabelledFamily U}
    (ht : ReflTransGen (Step k 𝒞 X) s t) :
    ∃ q e', ReflTransGen (ResolutionStep k 𝒟 X) (P, ν) q ∧ IsNumberedPair d q.1 q.2 t e' ∧
      ∀ i ∈ s.ground, e' i = e i ∩ q.1 := by
  induction ht with
  | refl =>
    refine ⟨(P, ν), e, .refl, h, fun i hi => ?_⟩
    rcases (e i).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact (inter_eq_left.2 (h.isFacetNumbering.isFacet i hi h0).1.subset).symm
  | tail hst hstep ih =>
    obtain ⟨q, e₁, hq, ht, he⟩ := ih
    obtain ⟨S, w, μ, hS, hSI, ⟨C, hC, hCS⟩, hw, hμ, ha, rfl⟩ := hstep
    obtain ⟨D, hD, hDC⟩ := h𝒟 C hC
    obtain ⟨P', ν', e₂, hadm, ht₂, he₂⟩ := ht.exists_truncation hS hSI hw ha
    obtain ⟨f, c, -, hP', -⟩ := id hadm
    have hsub : P' ⊆ q.1 := hP' ▸ inter_subset_left
    refine ⟨(P', ν'), e₂, hq.tail ⟨_, μ, hμ, ⟨D, hD, ?_⟩, hadm⟩, ht₂, fun i hi => ?_⟩
    · rintro x ⟨-, hx⟩ F hF
      obtain ⟨i, hi, rfl⟩ := hDC ▸ hF
      have h1 := hx _ (mem_image_of_mem e₁ (Finset.mem_coe.2 (hCS hi)))
      rw [he i (h𝒞 C hC hi)] at h1
      exact h1.1
    · rw [he₂ i (steps_ground_subset hst hi), he i hi, inter_assoc, inter_eq_right.2 hsub]

/-- If all elements of `𝒞` have at least `m` elements, then only faces of codimension at least `m`
are truncated. -/
theorem truncationSteps (h : IsNumberedPair d P ν s e) {𝒞 : Set (Finset ℕ)}
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ s.ground) {𝒟 : Set (Finset (Set E))}
    (h𝒟 : ∀ D ∈ 𝒟, ∃ C ∈ 𝒞, (D : Set (Set E)) = e '' (C : Set ℕ)) {m : ℕ}
    (hm : ∀ C ∈ 𝒞, m ≤ C.card) {q : Set E × (Set E → U)}
    (hq : ReflTransGen (ResolutionStep k 𝒟 X) (P, ν) q) :
    ReflTransGen (TruncationStep m) P q.1 := by
  induction hq with
  | refl => exact .refl
  | tail hpq hstep ih =>
    obtain ⟨t, e₁, hst, ht, hP, he⟩ := h.exists_steps h𝒞 h𝒟 hpq
    obtain ⟨L, μ, hμ, ⟨D, hD, hLD⟩, hadm⟩ := hstep
    obtain ⟨C, hC, hDC⟩ := h𝒟 D hD
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset t.ground
    obtain ⟨S, e₂, -, -, -, hSL, hcard, -⟩ := ht.exists_step hadm hw
    obtain ⟨f, c, hcut, hP', -⟩ := hadm
    have hCS : C ⊆ S := fun i hi => by
      have hi' := h𝒞 C hC hi
      refine (hSL i).2 ⟨steps_ground_subset hst hi', ?_⟩
      rw [he i hi']
      exact subset_inter (fun x hx => hLD hx _ (hDC ▸ mem_image_of_mem e hi)) hcut.isFace.subset
    have h1 := (hm C hC).trans (Finset.card_le_card hCS)
    refine ih.tail ⟨L, f, c, hcut, ?_, hP'⟩
    rw [ht.affineDim_eq]
    omega

end IsNumberedPair

omit [AddCommGroup U] in
/-- Every labelled simple polytope has a numbering of its facets. -/
theorem exists_isNumberedPair [FiniteDimensional ℝ E] (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = d) (ν : Set E → U) :
    ∃ s e, IsNumberedPair d P ν s e ∧ ∀ i ∈ s.ground, IsFacet P (e i) := by
  obtain ⟨A, 𝓕, e, he, hA, hfac⟩ := exists_isFacetNumbering hP hs
  exact ⟨⟨A, 𝓕, ν ∘ e⟩, e, ⟨hP, hs, hd, hd ▸ hA, he, fun _ _ _ => rfl⟩, hfac⟩

end TopComb.QuasitoricManifolds
