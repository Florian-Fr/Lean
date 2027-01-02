module

public import TopComb.QuasitoricManifolds.Resolution.NumberedTruncations

/-!
# Admissible truncations of labelled simple polytopes

Let the facets of a simple polytope `P` be labelled by vectors in a vector space `U`. The labelling
is a function `ν` on sets; only its values at the facets of `P` are relevant. A truncation of a face
`L` with the label `μ` for the additional facet is **admissible** if `μ` is not in the span of the
labels of the facets through any vertex of `L`.

All polytopes lie in the same space. If `P'` is obtained from `P` by truncations, then the facet `F`
of `P` becomes the facet `F ∩ P'` of `P'`. In particular, a face of `P'` is contained in an
intersection `⋂₀ C` of facets of `P` as a set.

## Main definitions

* `TopComb.QuasitoricManifolds.IsNonsingularLabelling`: the labels at every vertex form a basis.
* `TopComb.QuasitoricManifolds.IsCircuitFace`: sets of facets with a common point whose labels are a
  circuit.
* `TopComb.QuasitoricManifolds.IsAdmissibleTruncation`: admissible truncations.
* `TopComb.QuasitoricManifolds.TruncationStep`: truncations of faces of codimension at least `m`.
* `TopComb.QuasitoricManifolds.ResolutionStep`: admissible truncations of faces that are contained
  in `⋂₀ C` for an element `C` of a given collection, with labels in a given set.
* `TopComb.QuasitoricManifolds.IsNumberedPair`: a polytope with a labelling and a numbering of its
  facets that corresponds to a labelled incidence family.

## Main results

* `TopComb.QuasitoricManifolds.IsNumberedPair.exists_step`: admissible truncations of polytopes give
  admissible truncations of incidence families.
* `TopComb.QuasitoricManifolds.IsNumberedPair.exists_truncation`: admissible truncations of
  incidence families are realized by polytopes.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Section 3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.QuasitoricManifolds

/-- The labelling `ν` of the facets of `P` is **nonsingular**, or a characteristic map, if for every
vertex the labels of the facets through this vertex form a basis of the module `U`. -/
def IsNonsingularLabelling (R : Type*) {E U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) (ν : Set E → U) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, LinearIndepOn R ν {F | IsFacet P F ∧ v ∈ F} ∧
    Submodule.span R (ν '' {F | IsFacet P F ∧ v ∈ F}) = ⊤

variable (k : Type*) {E U : Type*} [Field k] [AddCommGroup U] [Module k U] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A **circuit face** of a labelled polytope: a set of facets with a common point whose labels are
a circuit. The corresponding face is the intersection of these facets. -/
structure IsCircuitFace (P : Set E) (ν : Set E → U) (C : Finset (Set E)) : Prop where
  /-- The elements are facets. -/
  isFacet : ∀ F ∈ C, IsFacet P F
  /-- The facets have a common point. -/
  nonempty : (P ∩ ⋂₀ (C : Set (Set E))).Nonempty
  /-- The labels are a circuit. -/
  isCircuit : IsCircuit k ν C

/-- The label `μ` is **admissible** for the truncation of the face `L` if it is not in the span of
the labels of the facets through any vertex of `L`. -/
def IsAdmissibleLabel (P : Set E) (ν : Set E → U) (L : Set E) (μ : U) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, v ∈ L → μ ∉ Submodule.span k (ν '' {F | IsFacet P F ∧ v ∈ F})

/-- **Admissible truncations.** The polytope `P'` is obtained from `P` by cutting off the face `L`
with a hyperplane. The labels `ν'` are the labels `ν` of the old facets, and the label `μ` of the
section by the hyperplane. The label `μ` is admissible for `L`. -/
def IsAdmissibleTruncation (P : Set E) (ν : Set E → U) (L : Set E) (μ : U) (P' : Set E)
    (ν' : Set E → U) : Prop :=
  ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), IsFaceCut P L f c ∧ P' = upperPart P f c ∧
    (∀ F, IsFacet P F → F ≠ L → ν' (F ∩ P') = ν F) ∧ ν' {x ∈ P | f x = c} = μ ∧
    IsAdmissibleLabel k P ν L μ

/-- The labelled polytope `q` is obtained from `p` by an admissible truncation. -/
def AdmissibleStep (p q : Set E × (Set E → U)) : Prop :=
  ∃ (L : Set E) (μ : U), IsAdmissibleTruncation k p.1 p.2 L μ q.1 q.2

/-- The polytope `P'` is obtained from `P` by **the truncation of a face of codimension at least
`m`**: a hyperplane separates the vertices of the face from the other vertices of `P`, and `P'` is
the part of `P` on the side of the other vertices. -/
def TruncationStep (m : ℕ) (P P' : Set E) : Prop :=
  ∃ (L : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ), IsFaceCut P L f c ∧ affineDim L + m ≤ affineDim P ∧
    P' = upperPart P f c

/-- An admissible truncation of a face that is contained in the intersection of the elements of some
`C ∈ 𝒞`, with a label in `X`. The elements of `C` are facets of the polytope at the beginning of a
sequence of truncations. -/
def ResolutionStep (𝒞 : Set (Finset (Set E))) (X : Set U) (p q : Set E × (Set E → U)) : Prop :=
  ∃ (L : Set E) (μ : U), μ ∈ X ∧ (∃ C ∈ 𝒞, L ⊆ ⋂₀ (C : Set (Set E))) ∧
    IsAdmissibleTruncation k p.1 p.2 L μ q.1 q.2

variable {k}

/-- The simple polytope `P` of dimension `d` with the labelling `ν` corresponds to the labelled
incidence family `s`, where the number `i` belongs to the facet `e i`. -/
structure IsNumberedPair (d : ℕ) (P : Set E) (ν : Set E → U) (s : LabelledFamily U)
    (e : ℕ → Set E) : Prop where
  /-- `P` is a polytope. -/
  isPolytope : IsPolytope P
  /-- `P` is simple. -/
  isSimple : IsSimple P
  /-- The dimension of `P`. -/
  affineDim_eq : affineDim P = d
  /-- The cells have `d` elements. -/
  isUniform : s.IsUniform d
  /-- The numbering. -/
  isFacetNumbering : IsFacetNumbering P s.ground s.cells e
  /-- The labels. -/
  label_eq : ∀ i ∈ s.ground, (e i).Nonempty → ν (e i) = s.label i

namespace IsNumberedPair

variable {d : ℕ} {P : Set E} {ν : Set E → U} {s : LabelledFamily U} {e : ℕ → Set E}

omit [AddCommGroup U] in
/-- The labels of the facets through a point. -/
theorem image_label (h : IsNumberedPair d P ν s e) (v : E) :
    s.label '' (numbers s.ground e v : Set ℕ) = ν '' {F | IsFacet P F ∧ v ∈ F} := by
  rw [← h.isFacetNumbering.image_numbers v, ← image_comp]
  refine image_congr fun i hi => ?_
  rw [Finset.mem_coe, mem_numbers] at hi
  exact (h.label_eq i hi.1 ⟨v, hi.2⟩).symm

variable [FiniteDimensional ℝ E]

omit [AddCommGroup U] in
/-- The cells are the sets of the numbers of the facets through the vertices. -/
theorem mem_cells_iff (h : IsNumberedPair d P ν s e) {I : Finset ℕ} :
    I ∈ s.cells ↔ ∃ v ∈ P.extremePoints ℝ, numbers s.ground e v = I := by
  refine ⟨fun hI => h.isFacetNumbering.exists_numbers_eq h.isPolytope h.isUniform hI, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact h.isFacetNumbering.numbers_mem h.isPolytope (fun I hI => (h.isUniform I hI).1) hv

/-- The label `μ` is admissible for the face given by `S` if and only if it is not in the span of
the labels at the vertices of this face. -/
theorem isAdmissible_iff (h : IsNumberedPair d P ν s e) {S : Finset ℕ} (hS : S ⊆ s.ground) {μ : U} :
    s.IsAdmissible k S μ ↔ ∀ v ∈ P.extremePoints ℝ, v ∈ P ∩ ⋂₀ (e '' (S : Set ℕ)) →
      μ ∉ Submodule.span k (ν '' {F | IsFacet P F ∧ v ∈ F}) := by
  have key (v : E) (hv : v ∈ P) : v ∈ P ∩ ⋂₀ (e '' (S : Set ℕ)) ↔ S ⊆ numbers s.ground e v := by
    simp only [mem_inter_iff, hv, true_and, sInter_image, mem_iInter₂, Finset.mem_coe]
    exact ⟨fun h i hi => mem_numbers.2 ⟨hS hi, h i hi⟩, fun h i hi => (mem_numbers.1 (h hi)).2⟩
  constructor
  · intro ha v hv hvS
    rw [← h.image_label v]
    exact ha _ (h.mem_cells_iff.2 ⟨v, hv, rfl⟩) ((key v hv.1).1 hvS)
  · intro ha I hI hSI
    obtain ⟨v, hv, rfl⟩ := h.mem_cells_iff.1 hI
    rw [h.image_label v]
    exact ha v hv ((key v hv.1).2 hSI)

omit [AddCommGroup U] in
/-- The truncated polytope with its labels corresponds to the truncated family. -/
theorem truncate (h : IsNumberedPair d P ν s e) {S : Finset ℕ} {w : ℕ} {μ : U}
    (hw : w ∉ s.ground) (hSI : ∃ I ∈ s.cells, S ⊆ I) {f : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hcut : IsFaceCut P (P ∩ ⋂₀ (e '' (S : Set ℕ))) f c) {ν' : Set E → U}
    (hν : ∀ F, IsFacet P F → F ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) → ν' (F ∩ upperPart P f c) = ν F)
    (hμ : ν' {x ∈ P | f x = c} = μ) :
    IsNumberedPair d (upperPart P f c) ν' (s.truncate S w μ) (cutNumbering P f c e w) := by
  have hP' := isPolytope_upperPart h.isPolytope f c
  have hd : affineDim (upperPart P f c) = d :=
    (hcut.affineDim_upperPart h.isPolytope).trans h.affineDim_eq
  have hnum := h.isFacetNumbering.truncate (μ := μ) h.isPolytope h.isSimple h.isUniform hw hSI hcut
  have hunif := h.isUniform.truncate (S := S) (μ := μ) hw
  refine ⟨hP', hnum.isSimple hP' (hd ▸ hunif), hd, hunif, hnum, fun i hi hi' => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · rw [cutNumbering_self, hμ, LabelledFamily.label_truncate_self]
  · have hne : i ≠ w := fun h => hw (h ▸ hi)
    rw [cutNumbering_of_ne hne] at hi' ⊢
    have hF := h.isFacetNumbering.isFacet i hi (hi'.mono inter_subset_left)
    have h1 : e i ∩ {x | c ≤ f x} = e i ∩ upperPart P f c := by
      rw [upperPart, ← inter_assoc, inter_eq_left.2 hF.1.subset]
    rw [LabelledFamily.label_truncate_of_ne hne, ← h.label_eq i hi hF.2.1, h1]
    refine hν _ hF fun heq => ?_
    obtain ⟨x, hx, hxc⟩ := hi'
    exact (hcut.lt_of_mem h.isPolytope (heq ▸ hx)).not_ge hxc

omit [AddCommGroup U] [FiniteDimensional ℝ E] in
/-- The sets of the numbering of the truncated polytope are the old sets intersected with it. -/
theorem cutNumbering_eq_inter (h : IsNumberedPair d P ν s e) {w : ℕ} (hw : w ∉ s.ground)
    {f : E →ₗ[ℝ] ℝ} {c : ℝ} {i : ℕ} (hi : i ∈ s.ground) :
    cutNumbering P f c e w i = e i ∩ upperPart P f c := by
  have hne : i ≠ w := fun h => hw (h ▸ hi)
  rw [cutNumbering_of_ne hne, upperPart, ← inter_assoc]
  rcases (e i).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  · rw [inter_eq_left.2 (h.isFacetNumbering.isFacet i hi h0).1.subset]

/-- **Admissible truncations of polytopes give admissible truncations of incidence families.** The
set `S` consists of the numbers of the facets that contain the face `L`. -/
theorem exists_step (h : IsNumberedPair d P ν s e) {L : Set E} {μ : U} {P' : Set E}
    {ν' : Set E → U} (ht : IsAdmissibleTruncation k P ν L μ P' ν') {w : ℕ} (hw : w ∉ s.ground) :
    ∃ (S : Finset ℕ) (e' : ℕ → Set E), S.Nonempty ∧ (∃ I ∈ s.cells, S ⊆ I) ∧
      s.IsAdmissible k S μ ∧ (∀ i, i ∈ S ↔ i ∈ s.ground ∧ L ⊆ e i) ∧ affineDim L + S.card = d ∧
      IsNumberedPair d P' ν' (s.truncate S w μ) e' ∧ ∀ i ∈ s.ground, e' i = e i ∩ P' := by
  classical
  obtain ⟨f, c, hcut, rfl, hν, hμ, ha⟩ := ht
  let S : Finset ℕ := {i ∈ s.ground | L ⊆ e i}
  have hS : ∀ i, i ∈ S ↔ i ∈ s.ground ∧ L ⊆ e i := fun i => Finset.mem_filter
  have hSA : S ⊆ s.ground := Finset.filter_subset _ _
  have hnum := h.isFacetNumbering
  have himage : e '' (S : Set ℕ) = {F | IsFacet P F ∧ L ⊆ F} := by
    ext F
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi, hL⟩ := (hS i).1 hi
      exact ⟨hnum.isFacet i hi (hcut.nonempty.mono hL), hL⟩
    · rintro ⟨hF, hL⟩
      obtain ⟨i, hi, rfl⟩ := hnum.exists_eq F hF
      exact ⟨i, (hS i).2 ⟨hi, hL⟩, rfl⟩
  have hL : L = P ∩ ⋂₀ (e '' (S : Set ℕ)) := by
    rw [himage]
    exact eq_inter_facets_of_nonempty h.isPolytope hcut.isFace hcut.nonempty
  obtain ⟨x, hx⟩ := hcut.nonempty
  have hxS : ∀ i ∈ S, x ∈ e i := fun i hi => ((hS i).1 hi).2 hx
  have hSI : ∃ I ∈ s.cells, S ⊆ I :=
    (hnum.exists_mem_iff S hSA).1 ⟨x, hcut.isFace.subset hx, hxS⟩
  have hdim := hnum.affineDim_add_card h.isPolytope h.isSimple hSA (hcut.isFace.subset hx) hxS
  rw [← hL, h.affineDim_eq] at hdim
  have hne : S.Nonempty := by
    obtain ⟨H, hH, hLH⟩ := exists_isFacet_superset h.isPolytope hcut.isFace hcut.nonempty hcut.ne
    obtain ⟨i, hi, rfl⟩ := hnum.exists_eq H hH
    exact ⟨i, (hS i).2 ⟨hi, hLH⟩⟩
  refine ⟨S, _, hne, hSI, (h.isAdmissible_iff hSA).2 fun v hv hvS => ha v hv (hL ▸ hvS), hS, hdim,
    h.truncate hw hSI (hL ▸ hcut) (fun F hF hFL => hν F hF (hL ▸ hFL)) hμ,
    fun i hi => h.cutNumbering_eq_inter hw hi⟩

open Classical in
omit [AddCommGroup U] in
/-- **Truncations of incidence families are realized by polytopes.** -/
theorem exists_cut [Inhabited U] (h : IsNumberedPair d P ν s e) {S : Finset ℕ} (hS : S.Nonempty)
    (hSI : ∃ I ∈ s.cells, S ⊆ I) {w : ℕ} (hw : w ∉ s.ground) (μ : U) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ) (ν' : Set E → U), IsFaceCut P (P ∩ ⋂₀ (e '' (S : Set ℕ))) f c ∧
      (∀ F, IsFacet P F → F ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) → ν' (F ∩ upperPart P f c) = ν F) ∧
      ν' {x ∈ P | f x = c} = μ ∧
      IsNumberedPair d (upperPart P f c) ν' (s.truncate S w μ) (cutNumbering P f c e w) ∧
      ∀ i ∈ s.ground, cutNumbering P f c e w i = e i ∩ upperPart P f c := by
  obtain ⟨f, c, hcut⟩ := h.isFacetNumbering.exists_isFaceCut h.isPolytope h.isUniform hS hSI
  -- the labels of the facets of the truncated polytope
  let ν' : Set E → U := fun G => if G = {x ∈ P | f x = c} then μ else
    if hG : ∃ F, IsFacet P F ∧ F ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) ∧ F ∩ {x | c ≤ f x} = G
      then ν hG.choose else default
  have hinter {F : Set E} (hF : IsFacet P F) : F ∩ upperPart P f c = F ∩ {x | c ≤ f x} := by
    rw [upperPart, ← inter_assoc, inter_eq_left.2 hF.1.subset]
  have hν : ∀ F, IsFacet P F → F ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) →
      ν' (F ∩ upperPart P f c) = ν F := by
    intro F hF hFL
    have hex : ∃ G, IsFacet P G ∧ G ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) ∧
        G ∩ {x | c ≤ f x} = F ∩ {x | c ≤ f x} := ⟨F, hF, hFL, rfl⟩
    rw [hinter hF]
    change (if _ then _ else _) = _
    rw [ite_eq_right (hcut.inter_ne_level h.isPolytope hF hFL), dite_eq_left hex]
    exact congrArg ν (hcut.injOn_inter h.isPolytope
      ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩ ⟨hF, hFL⟩ hex.choose_spec.2.2)
  have hμ : ν' {x ∈ P | f x = c} = μ := ite_eq_left rfl
  exact ⟨f, c, ν', hcut, hν, hμ, h.truncate hw hSI hcut hν hμ,
    fun i hi => h.cutNumbering_eq_inter hw hi⟩

/-- **Admissible truncations of incidence families are realized by polytopes.** -/
theorem exists_truncation (h : IsNumberedPair d P ν s e) {S : Finset ℕ} (hS : S.Nonempty)
    (hSI : ∃ I ∈ s.cells, S ⊆ I) {w : ℕ} (hw : w ∉ s.ground) {μ : U}
    (ha : s.IsAdmissible k S μ) :
    ∃ (P' : Set E) (ν' : Set E → U) (e' : ℕ → Set E),
      IsAdmissibleTruncation k P ν (P ∩ ⋂₀ (e '' (S : Set ℕ))) μ P' ν' ∧
        IsNumberedPair d P' ν' (s.truncate S w μ) e' ∧ ∀ i ∈ s.ground, e' i = e i ∩ P' := by
  have : Inhabited U := ⟨0⟩
  have hSA : S ⊆ s.ground := hSI.elim fun I hI => hI.2.trans (h.isUniform I hI.1).1
  obtain ⟨f, c, ν', hcut, hν, hμ, h', he⟩ := h.exists_cut hS hSI hw μ
  exact ⟨_, ν', _, ⟨f, c, hcut, rfl, hν, hμ, (h.isAdmissible_iff hSA).1 ha⟩, h', he⟩

end IsNumberedPair

end TopComb.QuasitoricManifolds
