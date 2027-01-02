module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Projectivization.Independence
public import TopComb.QuasitoricManifolds.Resolution.PolytopeResolutions
public import TopComb.QuasitoricManifolds.Resolution.TruncationSequences
public import TopComb.QuasitoricManifolds.SimplePolytopes

/-!
# Nonsingular labellings and colourings of the facets

A nonsingular labelling of the facets of a simple polytope by vectors of a vector space `U` gives a
proper colouring of the facets by the points of the projective space of `U`. Conversely, a proper
colouring with few colours gives a labelling whose resolution only truncates faces of codimension at
least three, and has the same chromatic number.

## Main results

* `TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_projectivization`: the
  chromatic number of the intersection graph is at most the number of points of the projective
  space.
* `TopComb.QuasitoricManifolds.IsNonsingularLabelling.chromaticNumber_le_ncard`: it is at most the
  number of the labels.
* `TopComb.QuasitoricManifolds.affineDim_le_chromaticNumber`: it is at least the dimension.
* `TopComb.QuasitoricManifolds.exists_truncationSteps_of_labelling`: labellings by a finite spanning
  set without proportional labels at intersecting facets.
* `TopComb.QuasitoricManifolds.isCharacteristic_iff_isNonsingularLabelling`: the relation with
  characteristic functions of the complex of the facets.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope Relation
open scoped LinearAlgebra.Projectivization

namespace TopComb.QuasitoricManifolds

universe u

variable {k : Type*} {E : Type*} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ν : Set E → U}
  {X : Set U}

/-- A circuit face has at least three facets if no label is zero and the labels of any two
intersecting facets are linearly independent. -/
theorem IsCircuitFace.three_le_card {C : Finset (Set E)} (hC : IsCircuitFace k P ν C)
    (h0 : ∀ F, IsFacet P F → ν F ≠ 0) (h2 : ∀ F G, IsFacet P F → IsFacet P G → F ≠ G →
      (F ∩ G).Nonempty → LinearIndepOn k ν {F, G}) : 3 ≤ C.card := by
  classical
  by_contra! hlt
  have hne := hC.isCircuit.nonempty.card_pos
  obtain h | h : C.card = 1 ∨ C.card = 2 := by omega
  · obtain ⟨F, rfl⟩ := Finset.card_eq_one.1 h
    refine hC.isCircuit.1 ?_
    simpa using h0 F (hC.isFacet F (by simp))
  · obtain ⟨F, G, hFG, rfl⟩ := Finset.card_eq_two.1 h
    refine hC.isCircuit.1 ?_
    obtain ⟨x, -, hx⟩ := hC.nonempty
    rw [Finset.coe_pair]
    exact h2 F G (hC.isFacet F (by simp)) (hC.isFacet G (by simp)) hFG
      ⟨x, hx F (by simp), hx G (by simp)⟩

namespace IsNonsingularLabelling

/-- The labels of two intersecting facets are linearly independent. -/
theorem linearIndepOn_pair (h : IsNonsingularLabelling k P ν) (hP : IsPolytope P) {F G : Set E}
    (hF : IsFacet P F) (hG : IsFacet P G) (hne : (F ∩ G).Nonempty) :
    LinearIndepOn k ν {F, G} := by
  obtain ⟨v, hv, hvF, hvG⟩ := exists_extremePoint_mem hP (hF.1.inter hG.1) hne
  refine (h v hv).1.mono ?_
  rintro H (rfl | rfl)
  exacts [⟨hF, hvF⟩, ⟨hG, hvG⟩]

/-- The labels are not zero. -/
theorem ne_zero (h : IsNonsingularLabelling k P ν) (hP : IsPolytope P) {F : Set E}
    (hF : IsFacet P F) : ν F ≠ 0 :=
  (h.linearIndepOn_pair hP hF hF (by rw [inter_self]; exact hF.2.1)).ne_zero (mem_insert F _)

/-- **The colouring by labels.** If all labels are in the finite set `X`, then the facets can be
coloured by the elements of `X`. -/
theorem chromaticNumber_le_ncard (h : IsNonsingularLabelling k P ν) (hP : IsPolytope P)
    (hX : X.Finite) (hν : ∀ F, IsFacet P F → ν F ∈ X) :
    (facetIntersectionGraph P).chromaticNumber ≤ X.ncard := by
  have := hX.fintype
  have hc : (facetIntersectionGraph P).Coloring X :=
      .mk (fun F => ⟨ν F.1, hν F.1 F.2⟩) fun {F G} hFG heq => by
    obtain ⟨hne, hFG⟩ := hFG
    exact hne (Subtype.ext ((h.linearIndepOn_pair hP F.2 G.2 hFG).injOn (mem_insert _ _)
      (mem_insert_of_mem _ rfl) (congrArg Subtype.val heq)))
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hc.colorable.chromaticNumber_le

/-- **The colouring by points of the projective space.** The chromatic number of the
intersection graph of the facets of a polytope with a nonsingular labelling is at most the number of
points of the projective space. -/
theorem chromaticNumber_le_projectivization [Finite (ℙ k U)] (h : IsNonsingularLabelling k P ν)
    (hP : IsPolytope P) : (facetIntersectionGraph P).chromaticNumber ≤ Nat.card (ℙ k U) := by
  have := Fintype.ofFinite (ℙ k U)
  have hc : (facetIntersectionGraph P).Coloring (ℙ k U) :=
    .mk (fun F => .mk k (ν F.1) (h.ne_zero hP F.2)) fun {F G} hFG heq => by
      obtain ⟨hne, hFG⟩ := hFG
      have h1 := h.linearIndepOn_pair hP F.2 G.2 hFG
      rw [linearIndepOn_pair_iff _ (fun h => hne (Subtype.ext h)) (h.ne_zero hP F.2)] at h1
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 heq.symm
      exact h1 a ha
  rw [Nat.card_eq_fintype_card]
  exact hc.colorable.chromaticNumber_le

end IsNonsingularLabelling

variable [FiniteDimensional ℝ E]

/-- **The chromatic number is at least the dimension**, since the facets through a vertex are
pairwise adjacent. -/
theorem affineDim_le_chromaticNumber (hP : IsPolytope P) (hs : IsSimple P) :
    (affineDim P : ℕ∞) ≤ (facetIntersectionGraph P).chromaticNumber := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [affineDim, vectorSpan_empty, finrank_bot]
    exact bot_le
  obtain ⟨v, hv, -⟩ := exists_extremePoint_mem hP (isFace_self P) hne
  have h1 := (isSimpleVertex_iff_ncard_facets hP hv).1 (hs.isSimpleVertex hv)
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj
    (ι := {F | IsFacet P F ∧ v ∈ F}) ?_ (fun F => ⟨F.1, F.2.1⟩) fun F G hFG => ?_
  · rw [Nat.card_coe_set_eq, h1]
  · exact ⟨fun h => hFG (Subtype.ext (Subtype.mk.inj h)),
      v, F.2.2, G.2.2⟩

/-- **Labellings without proportional labels at intersecting facets.** Let the facets of a simple
polytope `Q` be labelled by elements of a spanning set `X`, such that no label is zero and the
labels of intersecting facets are linearly independent. Then there is a polytope `P` with a
nonsingular labelling by elements of `X` that is obtained from `Q` by truncations of faces of
codimension at least three, and the original facets keep their labels. -/
theorem exists_truncationSteps_of_labelling [FiniteDimensional k U] {Q : Set E} (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = Module.finrank k U) (hX : Submodule.span k X = ⊤)
    {ν : Set E → U} (hνX : ∀ F, IsFacet Q F → ν F ∈ X) (h0 : ∀ F, IsFacet Q F → ν F ≠ 0)
    (h2 : ∀ F G, IsFacet Q F → IsFacet Q G → F ≠ G → (F ∩ G).Nonempty →
      LinearIndepOn k ν {F, G}) {m : ℕ} (hm : ∀ C, IsCircuitFace k Q ν C → 3 ≤ C.card →
        m ≤ C.card) :
    ∃ (P : Set E) (ν' : Set E → U), ReflTransGen (TruncationStep m) Q P ∧
      IsNonsingularLabelling k P ν' ∧ (∀ F, IsFacet P F → ν' F ∈ X) ∧
        ∀ F, IsFacet Q F → ν' (F ∩ P) = ν F := by
  obtain ⟨⟨P, ν'⟩, h⟩ := exists_isResolution hQ hs hd ν hX
  exact ⟨P, ν', h.truncationSteps hQ hs fun C hC => hm C hC (hC.three_le_card h0 h2),
    h.isNonsingularLabelling, fun F hF => h.label_mem hQ hs hνX hF,
    fun F hF => (h.label_eq hQ hs hd hF (h0 F hF)).2⟩

/-- **Characteristic functions and nonsingular labellings.** A matrix whose columns are the labels
of the facets is a characteristic function of the complex of the facets if and only if the labelling
is nonsingular. -/
theorem isCharacteristic_iff_isNonsingularLabelling {R : Type*} [CommRing R] {d : ℕ}
    (hP : IsPolytope P) (hs : IsSimple P) (hd : affineDim P = d) (h₁ : 1 ≤ d)
    {Λ : Matrix (Fin d) {F // IsFacet P F} R} {ν : Set E → Fin d → R}
    (hΛ : ∀ F, Λ.col F = ν F.1) :
    IsCharacteristic (facetComplex P) Λ ↔ IsNonsingularLabelling R P ν := by
  rw [isCharacteristic_facetComplex_iff hP hs hd h₁]
  refine forall₂_congr fun v _ => ?_
  let g : {F : {F // IsFacet P F} // v ∈ F.1} ≃ {F | IsFacet P F ∧ v ∈ F} :=
    ⟨fun F => ⟨F.1.1, F.1.2, F.2⟩, fun F => ⟨⟨F.1, F.2.1⟩, F.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 : (fun F : {F : {F // IsFacet P F} // v ∈ F.1} => Λ.col F) =
      (fun F : {F | IsFacet P F ∧ v ∈ F} => ν F) ∘ g := funext fun F => hΛ F.1
  rw [h1, linearIndependent_equiv, g.surjective.range_comp, LinearIndepOn, image_eq_range]

end TopComb.QuasitoricManifolds
