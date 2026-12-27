module

public import LecturesOnPolytopes.Lecture2.FaceLattice
public import TopComb.Polytopes.CombinatorialPolarity
public import TopComb.Polytopes.FacetRepresentation
public import TopComb.Polytopes.SimplexProjections

/-!
# Lecture 2: polar polytopes and the representation theorem

G. M. Ziegler, *Lectures on Polytopes*, Sections 2.3 and 2.4, pp. 61–65.

For a polytope `P` with `0` in its interior the polar `StrongDual.oneSidedPolar P` is a polytope in
the dual space. The dual face `StrongDual.dualFace P F` of a face `F` is the set of the functionals
`c` with `c x ≤ 1` on `P` and `c x = 1` on `F`. The vectors `a` with
`P = {x | a x ≤ 1 for all a ∈ A}` are the rows of the matrix in the book.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Polytopes with the origin inside** (p. 61). The origin is an interior point of a polytope `P`
if and only if `P` is given by finitely many inequalities of the form `a x ≤ 1`. -/
theorem page_61_inequalities (hP : IsPolytope P) :
    0 ∈ interior P ↔ ∃ A : Finset (StrongDual ℝ E), P = {x | ∀ a ∈ A, a x ≤ 1} := by
  refine ⟨fun h => ?_, fun ⟨A, hA⟩ => ?_⟩
  · obtain ⟨A, -, hA⟩ := (StrongDual.zero_mem_interior_iff hP).1 h
    exact ⟨A, hA⟩
  · classical
    refine (StrongDual.zero_mem_interior_iff hP).2 ⟨insert 0 A, Finset.insert_nonempty 0 A, ?_⟩
    simpa using hA

/-- **The polar polytope** (Section 2.3, pp. 62–63). The polar of a polytope with the origin in its
interior is a polytope with the origin in its interior. -/
theorem page_62_polar_polytope (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsPolytope (StrongDual.oneSidedPolar P) ∧ 0 ∈ interior (StrongDual.oneSidedPolar P) :=
  ⟨StrongDual.isPolytope_oneSidedPolar hP h0,
    StrongDual.zero_mem_interior_oneSidedPolar hP.isCompact.isBounded⟩

/-- **Theorem 2.11(vii)** (p. 62). If a polytope is given by the inequalities `a x ≤ 1` for `a` in a
finite nonempty set `A`, then its polar is the convex hull of `A`. (Without inequalities the
polytope is the zero space, and its polar is `{0}`.) -/
theorem theorem_2_11_vii {A : Finset (StrongDual ℝ E)} (hne : A.Nonempty) (hP : IsPolytope P)
    (h : P = {x | ∀ a ∈ A, a x ≤ 1}) :
    StrongDual.oneSidedPolar P = convexHull ℝ (A : Set (StrongDual ℝ E)) := by
  subst h
  exact StrongDual.oneSidedPolar_setOf_forall_le_one A.finite_toSet hne hP.isCompact.isBounded

/-- **Theorem 2.12** (p. 63). Let `P` be a polytope that is the convex hull of `V = V' ∪ V''` and is
given by the inequalities `a x ≤ 1` for `a ∈ A = A' ∪ A''`. Let `F` be the convex hull of `V'` and
the set of the solutions of `a x = 1` for `a ∈ A'` and `a x ≤ 1` for `a ∈ A''`, where `A'` contains
all `a ∈ A` that are equal to `1` on `F`. Then the dual face of `F` is the convex hull of `A'`, and
it is the set of the functionals that are at most `1` on `V''` and equal to `1` on `V'`. The case
`F = ∅` is included. -/
theorem theorem_2_12 [DecidableEq E] [DecidableEq (StrongDual ℝ E)] {F : Set E} {V' V'' : Finset E}
    {A' A'' : Finset (StrongDual ℝ E)} (hne : (A' ∪ A'').Nonempty)
    (hPV : P = convexHull ℝ ((V' ∪ V'' : Finset E) : Set E))
    (hPA : P = {x | ∀ a ∈ A' ∪ A'', a x ≤ 1}) (hFV : F = convexHull ℝ (V' : Set E))
    (hFA : F = {x | (∀ a ∈ A'', a x ≤ 1) ∧ ∀ a ∈ A', a x = 1})
    (hA' : ∀ a ∈ A' ∪ A'', (∀ x ∈ F, a x = 1) → a ∈ A') :
    StrongDual.dualFace P F = convexHull ℝ (A' : Set (StrongDual ℝ E)) ∧
      StrongDual.dualFace P F = {a | (∀ v ∈ V'', a v ≤ 1) ∧ ∀ v ∈ V', a v = 1} := by
  have hP : IsPolytope P := ⟨V' ∪ V'', hPV.symm⟩
  constructor
  · have hF : F ⊆ {x | ∀ a ∈ (↑(A' ∪ A'') : Set (StrongDual ℝ E)), a x ≤ 1} := by
      intro x hx a ha
      have hx' : (∀ a ∈ A'', a x ≤ 1) ∧ ∀ a ∈ A', a x = 1 := by
        rw [hFA] at hx
        exact hx
      rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with h | h
      · exact (hx'.2 a h).le
      · exact hx'.1 a h
    have hPA' : P = {x | ∀ a ∈ (↑(A' ∪ A'') : Set (StrongDual ℝ E)), a x ≤ 1} := hPA
    have h1 := StrongDual.dualFace_eq_convexHull (Finset.finite_toSet _) (Finset.coe_nonempty.2 hne)
      (hPA' ▸ hP.isCompact.isBounded) hF
    rw [← hPA'] at h1
    rw [h1]
    congr 1
    ext a
    refine ⟨fun ha => hA' a ha.1 ha.2, fun ha => ⟨?_, fun x hx => ?_⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ha)
    · rw [hFA] at hx
      exact hx.2 a ha
  · rw [hPV, hFV, StrongDual.dualFace_convexHull]
    ext a
    refine ⟨fun h => ⟨fun v hv => h.1 v (Finset.mem_coe.2 (Finset.mem_union_right _ hv)), h.2⟩,
      fun h => ⟨fun v hv => ?_, h.2⟩⟩
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hv) with hv | hv
    · exact (h.2 v hv).le
    · exact h.1 v hv

/-- **Corollary 2.13(i)** (p. 64). The dual face of a face is a face of the polar. -/
theorem corollary_2_13_i (hP : IsPolytope P) (h0 : 0 ∈ interior P) {F : Set E} (hF : IsFace P F) :
    IsFace (StrongDual.oneSidedPolar P) (StrongDual.dualFace P F) :=
  StrongDual.isFace_dualFace hP h0 hF.subset

/-- **Corollary 2.13(ii)** (p. 64). The dual face of the dual face is the face, where the dual face
of a face `K` of the polar is the set of all `x ∈ P` with `c x = 1` for `c ∈ K`; here `P` is
identified with its double polar. -/
theorem corollary_2_13_ii (hP : IsPolytope P) (h0 : 0 ∈ interior P) {F : Set E} (hF : IsFace P F) :
    {x | (∀ c ∈ StrongDual.oneSidedPolar P, c x ≤ 1) ∧
      ∀ c ∈ StrongDual.dualFace P F, c x = 1} = F := by
  have h : ∀ x, (∀ c ∈ StrongDual.oneSidedPolar P, c x ≤ 1) ↔ x ∈ P :=
    Set.ext_iff.1 (StrongDual.setOf_forall_oneSidedPolar_le_one hP (interior_subset h0))
  simp only [h]
  exact StrongDual.setOf_dualFace_eq_one hP h0 hF

/-- **Corollary 2.13(iii)** (p. 64). Polarity reverses the inclusion of faces. -/
theorem corollary_2_13_iii (hP : IsPolytope P) (h0 : 0 ∈ interior P) {F G : Set E} (hF : IsFace P F)
    (hG : IsFace P G) : F ⊆ G ↔ StrongDual.dualFace P G ⊆ StrongDual.dualFace P F :=
  (StrongDual.dualFace_subset_dualFace_iff hP h0 hF hG).symm

/-- **Corollary 2.14** (p. 64). The face lattice of the polar polytope is the opposite of the face
lattice of the polytope; the isomorphism maps a face to its dual face. -/
theorem corollary_2_14 (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    ∃ e : (FaceLattice P)ᵒᵈ ≃o FaceLattice (StrongDual.oneSidedPolar P),
      ∀ F, (e (OrderDual.toDual F)).1 = StrongDual.dualFace P F.1 :=
  ⟨(StrongDual.dualFaceOrderIso hP h0).dual.trans (OrderIso.dualDual _).symm,
    StrongDual.coe_dualFaceOrderIso hP h0⟩

/-- **The translation of faces under polarity** (p. 64), for a polytope of dimension `d ≥ 1`: the
empty face corresponds to the polar polytope and the polytope to the empty face, vertices correspond
to facets and facets to vertices, and a proper nonempty face of dimension `k` corresponds to one of
dimension `d - 1 - k`; so edges correspond to ridges. -/
theorem page_64_translation (hP : IsPolytope P) (h0 : 0 ∈ interior P)
    (hd : 1 ≤ Module.finrank ℝ E) :
    StrongDual.dualFace P ∅ = StrongDual.oneSidedPolar P ∧ StrongDual.dualFace P P = ∅ ∧
      (∀ F, IsFace P F →
        (IsFacet (StrongDual.oneSidedPolar P) (StrongDual.dualFace P F) ↔
          ∃ v ∈ P.extremePoints ℝ, F = {v})) ∧
      (∀ F, IsFace P F →
        ((∃ c ∈ (StrongDual.oneSidedPolar P).extremePoints ℝ, StrongDual.dualFace P F = {c}) ↔
          IsFacet P F)) ∧
      ∀ F, IsFace P F → F.Nonempty → F ≠ P →
        affineDim F + affineDim (StrongDual.dualFace P F) + 1 = Module.finrank ℝ E := by
  refine ⟨StrongDual.dualFace_empty, eq_empty_of_forall_notMem fun c hc => ?_,
    fun F hF => StrongDual.isFacet_dualFace_iff hP h0 hd hF,
    fun F hF => StrongDual.dualFace_eq_singleton_iff hP h0 hd hF,
    fun F hF hne hFP => StrongDual.affineDim_add_affineDim_dualFace hP h0 hF hne hFP⟩
  have h := (StrongDual.mem_dualFace.1 hc).2 0 (interior_subset h0)
  rw [map_zero] at h
  exact zero_ne_one h

/-- **Combinatorially polar polytopes** (p. 64). Every polytope has a combinatorially polar
polytope, that is, a polytope whose face lattice is opposite to that of `P`; the dimension is the
same. If the origin is an interior point, then the polar is an example. -/
theorem page_64_combinatorially_polar (hP : IsPolytope P) :
    (∃ Q : Set (EuclideanSpace ℝ (Fin (affineDim P))), IsPolytope Q ∧
      affineDim Q = affineDim P ∧ IsCombinatoriallyPolar P Q) ∧
      (0 ∈ interior P → IsCombinatoriallyPolar P (StrongDual.oneSidedPolar P)) := by
  refine ⟨?_, isCombinatoriallyPolar_oneSidedPolar hP⟩
  obtain ⟨Q, hQ, hd, ⟨e⟩⟩ := theorem_2_7_iv hP
  exact ⟨Q, hQ, hd, ⟨(OrderIso.dualDual _).trans e.dual⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Theorem 2.15, part (1)** (p. 65). A nonempty set is a polytope if and only if it is the image
of a simplex under an affine map. -/
theorem theorem_2_15_i (hne : P.Nonempty) :
    IsPolytope P ↔ ∃ (N : ℕ) (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E), P = f '' TopComb.Simplex N :=
  isPolytope_iff_image_simplex hne

omit [FiniteDimensional ℝ E] in
/-- **Theorem 2.15, part (4)** (p. 65). A set is a polytope if and only if it is the union of all
simplices with vertices in some finite set. -/
theorem theorem_2_15_iv : IsPolytope P ↔ ∃ V : Finset E,
    P = ⋃ (t : Finset E) (_ : t ⊆ V) (_ : AffineIndependent ℝ ((↑) : t → E)),
      convexHull ℝ (t : Set E) :=
  isPolytope_iff_iUnion_simplices

/-- **Theorem 2.15, part (5)** (p. 65). A nonempty set in a space of dimension `d` is a polytope if
and only if it is the image of the `d`-skeleton of a simplex under an affine map. The `d`-skeleton
is the union of the faces of dimension at most `d`. -/
theorem theorem_2_15_v (hne : P.Nonempty) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    IsPolytope P ↔ ∃ (N : ℕ) (f : (Fin (N + 1) → ℝ) →ᵃ[ℝ] E),
      P = f '' TopComb.Polytope.skeleton (TopComb.Simplex N) d :=
  isPolytope_iff_image_skeleton hne hd

/-- **Theorem 2.15, part (7)** (p. 65). A set is a polytope if and only if it is bounded, has
finitely many facets, and is the intersection of its affine hull with closed half-spaces, one for
each facet, such that the facet is the set of the points of `P` on the boundary of its half-space.
-/
theorem theorem_2_15_vii :
    IsPolytope P ↔ Bornology.IsBounded P ∧ {H | IsFacet P H}.Finite ∧
      ∃ (a : {H // IsFacet P H} → StrongDual ℝ E) (z : {H // IsFacet P H} → ℝ),
        (∀ H, H.1 = {x ∈ P | a H x = z H}) ∧
          P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, a H x ≤ z H} :=
  isPolytope_iff_facet_inequalities

/-- **No facet inequality can be deleted** (Theorem 2.15 and its proof, p. 65). Let one valid
inequality `a_H x ≤ z_H` be given for each facet `H` of a polytope, with equality exactly on `H`.
Then the inequalities describe the polytope inside its affine hull, and for each facet `H₀` there is
a point of the affine hull that violates only the inequality of `H₀`. -/
theorem theorem_2_15_vii_irredundant (hP : IsPolytope P) (hne : P.Nonempty)
    {a : {H // IsFacet P H} → StrongDual ℝ E} {z : {H // IsFacet P H} → ℝ}
    (hle : ∀ H, ∀ x ∈ P, a H x ≤ z H) (heq : ∀ H, H.1 = {x ∈ P | a H x = z H}) :
    P = {x | x ∈ affineSpan ℝ P ∧ ∀ H, a H x ≤ z H} ∧
      ∀ H₀, ∃ x ∈ affineSpan ℝ P, z H₀ < a H₀ x ∧ ∀ H, H ≠ H₀ → a H x < z H := by
  have hP' := (isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hne, hP⟩).isConvexPolyhedron
  have hle' : ∀ H, ∀ x ∈ P, functionalSub (a H) (z H) x ≤ 0 :=
    fun H x hx => sub_nonpos.2 (hle H x hx)
  have heq' : ∀ H, H.1 = {x ∈ P | functionalSub (a H) (z H) x = 0} := fun H => by
    simpa only [functionalSub_apply, sub_eq_zero] using heq H
  refine ⟨by simpa using eq_setOf_facet_inequalities hP' hle' heq', fun H₀ => ?_⟩
  simpa using exists_violated_facet_inequality hP' hle' heq' H₀

/-- **Uniqueness of the facet inequalities** (proof of Theorem 2.15, p. 65). If the origin is an
interior point of a polytope, then for every facet `H` there is exactly one functional `a` such that
`a x ≤ 1` is valid for the polytope, with equality on `H`. It is a vertex of the polar. -/
theorem page_65_unique (hP : IsPolytope P) (h0 : 0 ∈ interior P) {H : Set E} (hH : IsFacet P H) :
    ∃ a ∈ (StrongDual.oneSidedPolar P).extremePoints ℝ, (∀ x ∈ P, a x ≤ 1) ∧ (∀ x ∈ H, a x = 1) ∧
      ∀ b : StrongDual ℝ E, (∀ x ∈ P, b x ≤ 1) → (∀ x ∈ H, b x = 1) → b = a := by
  obtain ⟨a, ha, haH, h⟩ := StrongDual.existsUnique_facet_functional hP h0 hH
  refine ⟨a, ha, StrongDual.mem_oneSidedPolar.1 ha.1, fun x hx => ?_, h⟩
  rw [haH] at hx
  exact hx.2

end LecturesOnPolytopes
