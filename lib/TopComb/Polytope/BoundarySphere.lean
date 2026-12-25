module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Combinatorics.Pseudomanifold.Sphere
public import TopComb.Combinatorics.Pseudomanifold.Subdivision
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeBarycentric
public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived

/-!
# The boundary complex of a simplicial polytope is a combinatorial sphere

Let `P` be a simplicial polytope whose affine span has dimension `d ≥ 1`.

* `map_barycentricSubdivision_boundaryComplex`: sending a face `τ` of the boundary complex to its
  convex hull identifies the barycentric subdivision of `boundaryComplex P` with PaperLib's order
  complex `faceOrderComplex (polytopeProperFaces P)` of the nonempty proper faces of `P`.
* `isCombinatorialSphere_boundaryComplex`: `boundaryComplex P` is a combinatorial
  `(d - 1)`-sphere. The order complex of the proper faces is a combinatorial `(d - 1)`-sphere by
  the theorem of Bruggesser and Mani (PaperLib's
  `isCombinatorialSphere_faceOrderComplex_polytopeProperFaces`), and a finite complex is stellar
  equivalent to its barycentric subdivision (PaperLib's
  `stellarEquivalent_biasedDerivedSubdivision`).
* `isClosedPseudomanifold_boundaryComplex`: `boundaryComplex P` is a closed
  `(d - 1)`-pseudomanifold in the sense of arXiv:1701.04955, §4: every ridge lies in exactly two
  facets, it is strongly connected, and the links of its faces of codimension at least two are
  connected.
* `exists_isFaceCarriedSubdivision_boundaryComplex`: Theorem 4.2 of arXiv:1701.04955. For a facet
  `H` of `P` there is a vertex `w ∉ H` of `P` such that `boundaryComplex P` is a subdivision
  (`IsFaceCarriedSubdivision`) of the boundary of the `d`-simplex on the vertices of `H` and `w`,
  in which the vertices of `H` span one facet of the simplex, not subdivided.
-/

@[expose] public section

noncomputable section

open Set TopComb.Pseudomanifold PreAbstractSimplicialComplex

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- A face of the boundary complex is the set of vertices of `P` in its convex hull. -/
theorem extremePoints_inter_convexHull (hP : Convex.IsPolytope P) {τ : Finset E}
    (hτ : τ ∈ boundaryComplex P) :
    P.extremePoints ℝ ∩ convexHull ℝ (τ : Set E) = τ := by
  refine Subset.antisymm (fun x ⟨hxP, hxh⟩ => ?_) fun x hx => ⟨hτ.2.1 hx, subset_convexHull ℝ _ hx⟩
  have hsub : convexHull ℝ (τ : Set E) ⊆ P :=
    convexHull_min (hτ.2.1.trans (extremePoints_subset)) hP.convex
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hxh, hxP⟩)

omit [FiniteDimensional ℝ E] in
/-- Inclusion of faces of the boundary complex is inclusion of their convex hulls. -/
theorem convexHull_subset_convexHull_iff (hP : Convex.IsPolytope P) {τ τ' : Finset E}
    (hτ : τ ∈ boundaryComplex P) (hτ' : τ' ∈ boundaryComplex P) :
    convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (τ' : Set E) ↔ τ ⊆ τ' := by
  refine ⟨fun h => ?_, fun h => convexHull_mono (Finset.coe_subset.mpr h)⟩
  rw [← Finset.coe_subset, ← extremePoints_inter_convexHull hP hτ,
    ← extremePoints_inter_convexHull hP hτ']
  exact inter_subset_inter_right _ h

omit [FiniteDimensional ℝ E] in
/-- The vertices of a nonempty proper face form a face of the boundary complex. -/
theorem faceVertices_mem_boundaryComplex (hP : Convex.IsPolytope P) {G : Set E}
    (hG : Convex.IsFace P G) (hne : G.Nonempty) (hGP : G ≠ P) :
    faceVertices P G ∈ boundaryComplex P := by
  obtain ⟨v, hvV, hvG⟩ := exists_vertex_of_isFace hP hG hne
  exact ⟨⟨v, (mem_faceVertices hP).mpr ⟨hvV, hvG⟩⟩, fun w hw => ((mem_faceVertices hP).mp hw).1,
    G, hG, hGP, fun w hw => ((mem_faceVertices hP).mp hw).2⟩

omit [FiniteDimensional ℝ E] in
/-- A face of a polytope is the convex hull of its vertices. -/
theorem convexHull_faceVertices (hP : Convex.IsPolytope P) {G : Set E} (hG : Convex.IsFace P G) :
    convexHull ℝ (faceVertices P G : Set E) = G := by
  rw [coe_faceVertices hP, ← Convex.IsFace.eq_convexHull_extremePoints hP hG]

/-- The convex hull of a face of the boundary complex of a simplicial polytope is a nonempty
proper face. -/
theorem convexHull_mem_polytopeProperFaces (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    {τ : Finset E} (hτ : τ ∈ boundaryComplex P) :
    convexHull ℝ (τ : Set E) ∈ PaperLib.polytopeProperFaces P := by
  obtain ⟨hF, hFP, -⟩ := isFace_convexHull hP hsimp hτ
  exact ⟨hF, hτ.1.coe_sort.elim fun v => ⟨v, subset_convexHull ℝ _ v.2⟩, hFP⟩

/-- The barycentric subdivision of the boundary complex of a simplicial polytope, relabeled by
convex hulls, is the order complex of the nonempty proper faces. -/
theorem map_barycentricSubdivision_boundaryComplex [DecidableEq (Set E)]
    (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (boundaryComplex P)).toPreAbstractSimplicialComplex.map
        (fun τ : TauCeti.SetLike.Face (boundaryComplex P) => convexHull ℝ (τ.1 : Set E)) =
      PaperLib.faceOrderComplex (PaperLib.polytopeProperFaces P) := by
  classical
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  change s ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (boundaryComplex P)).toPreAbstractSimplicialComplex.map _ ↔
      s ∈ PaperLib.faceOrderComplex (PaperLib.polytopeProperFaces P)
  rw [mem_map_iff, PaperLib.mem_faceOrderComplex_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρne, hchain⟩ :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ
    refine ⟨hρne.image _, fun G hG => ?_, fun G hG G' hG' _ => ?_⟩
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
      exact convexHull_mem_polytopeProperFaces hP hsimp τ.2
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG')
      rcases hchain τ hτ τ' hτ' with h | h
      · exact Or.inl (convexHull_mono (Finset.coe_subset.mpr h))
      · exact Or.inr (convexHull_mono (Finset.coe_subset.mpr h))
  · rintro ⟨hsne, hsF, hchain⟩
    have hmem : ∀ G ∈ s, faceVertices P G ∈ boundaryComplex P := fun G hG =>
      faceVertices_mem_boundaryComplex hP (hsF hG).1 (hsF hG).2.1 (hsF hG).2.2
    let ρ : Finset (TauCeti.SetLike.Face (boundaryComplex P)) :=
      s.attach.image fun G => ⟨faceVertices P G.1, hmem G.1 G.2⟩
    refine ⟨ρ, ?_, ?_⟩
    · refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
        ⟨hsne.attach.image _, fun σ hσ σ' hσ' => ?_⟩
      obtain ⟨G, -, rfl⟩ := Finset.mem_image.mp hσ
      obtain ⟨G', -, rfl⟩ := Finset.mem_image.mp hσ'
      have hmono : ∀ {A B : Set E}, A ⊆ B → faceVertices P A ⊆ faceVertices P B :=
        fun h v hv => (mem_faceVertices hP).mpr
          ⟨((mem_faceVertices hP).mp hv).1, h ((mem_faceVertices hP).mp hv).2⟩
      by_cases hGG : G.1 = G'.1
      · exact Or.inl (hmono (le_of_eq hGG))
      · rcases hchain (Finset.mem_coe.mpr G.2) (Finset.mem_coe.mpr G'.2) hGG with h | h
        · exact Or.inl (hmono h)
        · exact Or.inr (hmono h)
    · ext G
      simp only [ρ, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨τ, hτ, ⟨G', hG', -, hτeq⟩, rfl⟩
        have := congrArg Subtype.val hτeq
        simp only at this
        rw [← this, convexHull_faceVertices hP (hsF hG').1]
        exact hG'
      · intro hG
        exact ⟨faceVertices P G, hmem G hG, ⟨G, hG, Finset.mem_attach _ _, rfl⟩,
          convexHull_faceVertices hP (hsF hG).1⟩

omit [FiniteDimensional ℝ E] in
/-- The boundary complex of a polytope is finite. -/
theorem finite_boundaryComplex (hP : Convex.IsPolytope P) : (boundaryComplex P).faces.Finite := by
  have hfin : {τ : Finset E | (τ : Set E) ⊆ P.extremePoints ℝ}.Finite :=
    hP.extremePoints_finite.finite_subsets.preimage Finset.coe_injective.injOn
  exact hfin.subset fun τ hτ => hτ.2.1

/-- **The boundary complex of a simplicial polytope is a combinatorial sphere.** If `P` is a
simplicial polytope whose affine span has dimension `d ≥ 1`, then `boundaryComplex P` is a
combinatorial `(d - 1)`-sphere. -/
theorem isCombinatorialSphere_boundaryComplex [DecidableEq E] (hP : Convex.IsPolytope P)
    (hsimp : IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    (boundaryComplex P).IsCombinatorialSphere (d - 1) := by
  classical
  have hPne : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, vectorSpan_empty, finrank_bot] at hd
    omega
  have hdir : Module.finrank ℝ (affineSpan ℝ P).direction = d := by
    rw [direction_affineSpan, hd]
  -- the order complex of the proper faces is a sphere (Bruggesser–Mani)
  have hcp := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩
  have hS := PaperLib.isCombinatorialSphere_faceOrderComplex_polytopeProperFaces
    hcp.isConvexPolyhedron hcp.isCompact hPne (by rw [hdir]; exact hd1)
  rw [hdir, ← map_barycentricSubdivision_boundaryComplex hP hsimp] at hS
  -- the convex hull map is injective on faces
  have hinj : Function.Injective
      (fun τ : TauCeti.SetLike.Face (boundaryComplex P) => convexHull ℝ (τ.1 : Set E)) := by
    intro τ τ' h
    exact Subtype.ext (Finset.coe_injective (by
      rw [← extremePoints_inter_convexHull hP τ.2, ← extremePoints_inter_convexHull hP τ'.2]
      exact congrArg _ h))
  have hsd := IsCombinatorialSphere.of_map hinj hS
  -- a finite complex is stellar equivalent to its barycentric subdivision
  have hfin := finite_boundaryComplex hP
  let g : TauCeti.SetLike.Face (boundaryComplex P) → E ⊕ Finset E := fun σ => Sum.inr σ.1
  have hg : Function.Injective g := fun a b h => Subtype.ext (Sum.inr.inj h)
  have hsd' := hsd.map g hg
  rw [map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot] at hsd'
  have hinl : ((boundaryComplex P).map (Sum.inl : E → E ⊕ Finset E)).IsCombinatorialSphere
      (d - 1) :=
    hsd'.of_stellarEquivalentUpToRelabeling
      (stellarEquivalent_biasedDerivedSubdivision bot_le hfin).stellarEquivalentUpToRelabeling
  exact IsCombinatorialSphere.of_map Sum.inl_injective hinl

/-- **The boundary complex of a simplicial polytope is a pseudomanifold.** If `P` is a simplicial
polytope whose affine span has dimension `d ≥ 1`, then `boundaryComplex P` is a closed
`(d - 1)`-pseudomanifold in the sense of arXiv:1701.04955, §4: it is finite and pure, every ridge
lies in exactly two facets, it is strongly connected, and the links of its faces of codimension
at least two are connected. -/
theorem isClosedPseudomanifold_boundaryComplex [DecidableEq E] (hP : Convex.IsPolytope P)
    (hsimp : IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    IsClosedPseudomanifold (boundaryComplex P) (d - 1) :=
  IsCombinatorialSphere.isClosedPseudomanifold
    (isCombinatorialSphere_boundaryComplex hP hsimp hd1 hd)

/-- The vertices of a facet of a simplicial polytope of dimension `d` form a face of the boundary
complex with `d` elements. -/
theorem card_faceVertices_of_isFacet (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) {H : Set E} (hH : Convex.IsFacet P H) :
    faceVertices P H ∈ boundaryComplex P ∧ (faceVertices P H).card = d := by
  obtain ⟨hHf, hHne, hHP, hHdim⟩ := hH
  rw [Convex.affineDim_def, Convex.affineDim_def, hd] at hHdim
  have hmem := faceVertices_mem_boundaryComplex hP hHf hHne hHP
  refine ⟨hmem, ?_⟩
  obtain ⟨-, -, hind⟩ := isFace_convexHull hP hsimp hmem
  have hpos : 0 < (faceVertices P H).card := hmem.1.card_pos
  have h := finrank_vectorSpan_convexHull hind (m := (faceVertices P H).card - 1) (by omega)
  rw [convexHull_faceVertices hP hHf] at h
  omega

/-- **Theorem 4.2 of arXiv:1701.04955.** Let `P` be a simplicial polytope whose affine span has
dimension `d ≥ 1`, and `H` a facet of `P`. There are a vertex `w ∉ H` of `P` and a face carrier
`κ` exhibiting `boundaryComplex P` as a subdivision of the boundary of the `d`-simplex on the
vertices of `H` and `w`, in which the vertices of `H` span a facet of the simplex: the piece over
that facet is the simplex on the vertices of `H` itself, and the piece over each vertex `b` of
the simplex is the vertex `b`. -/
theorem exists_isFaceCarriedSubdivision_boundaryComplex [DecidableEq E]
    (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) {H : Set E} (hH : Convex.IsFacet P H) :
    ∃ w ∈ P.extremePoints ℝ, w ∉ H ∧ ∃ κ : Finset E → Finset E,
      IsFaceCarriedSubdivision (boundaryComplex P)
        (simplexBoundary (insert w (faceVertices P H))) κ ∧
      (∀ b ∈ insert w (faceVertices P H),
        faceCarriedSub (boundaryComplex P) κ {b} = PreAbstractSimplicialComplex.simplex {b}) ∧
      faceCarriedSub (boundaryComplex P) κ (faceVertices P H) =
        PreAbstractSimplicialComplex.simplex (faceVertices P H) := by
  obtain ⟨hσ, hσc⟩ := card_faceVertices_of_isFacet hP hsimp hd hH
  obtain ⟨w, hwσ, hw, κ, hκ⟩ := exists_isFaceCarriedSubdivision_simplexBoundary
    (isCombinatorialSphere_boundaryComplex hP hsimp hd1 hd) hσ (by omega)
  have hwV : w ∈ P.extremePoints ℝ := hw.2.1 (Finset.mem_coe.mpr (Finset.mem_singleton_self w))
  exact ⟨w, hwV, fun hwH => hwσ ((mem_faceVertices hP).mpr ⟨hwV, hwH⟩), κ, hκ⟩

end TopComb.Polytope
