module

public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytopes.FaceFigures

/-!
# Simplices and boolean face lattices

* `TopComb.Polytopes.IsBooleanPoset X`: `X` is isomorphic to the ordered set of all subsets of a
  finite set. This passes to the opposite order and to lower and upper intervals.
* `TopComb.Polytopes.IsSimplex P`: `P` is a polytope with affinely independent vertices.
* `simplexFaceOrderIso`: the faces of a simplex correspond to the sets of vertices.
* `faceRank_le_ncard_extremePoints`, `faceRank_le_ncard_corank_one`,
  `affineDim_lt_ncard_facets`: a polytope of dimension `d` has at least `d + 1` vertices and, for
  `d ≥ 1`, at least `d + 1` facets.
* `isSimplex_tfae`: **a polytope is a simplex if and only if it has `d + 1` vertices, if and only
  if it has `d + 1` facets, if and only if its face lattice is boolean**.
* `isSimplex_iff_of_orderIso`, `IsCombinatoriallyPolar.isSimplex_iff`: to be a simplex is a
  property of the face lattice, and it is invariant under polarity.
* `ncard_faces_of_orderIso_Ici`: if the interval above `F` is boolean, then the numbers of the
  faces above `F` are binomial coefficients.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Definition 2.5 and Proposition 2.16.
-/

@[expose] public section

open Set Convex OrderDual

namespace TopComb.Polytopes

/-! ### Boolean ordered sets -/

section Boolean

variable {X Y α : Type*} [PartialOrder X] [PartialOrder Y]

/-- An ordered set is **boolean** if it is isomorphic to the set of all subsets of a finite set,
ordered by inclusion. -/
def IsBooleanPoset (X : Type*) [PartialOrder X] : Prop := ∃ k : ℕ, Nonempty (X ≃o Set (Fin k))

theorem IsBooleanPoset.congr (h : IsBooleanPoset X) (e : X ≃o Y) : IsBooleanPoset Y := by
  obtain ⟨k, ⟨f⟩⟩ := h
  exact ⟨k, ⟨e.symm.trans f⟩⟩

theorem isBooleanPoset_congr (e : X ≃o Y) : IsBooleanPoset X ↔ IsBooleanPoset Y :=
  ⟨fun h => h.congr e, fun h => h.congr e.symm⟩

theorem isBooleanPoset_set (α : Type*) [Finite α] : IsBooleanPoset (Set α) :=
  ⟨Nat.card α, ⟨(Finite.equivFin α).toOrderIsoSet⟩⟩

/-- The opposite of a boolean ordered set is boolean. -/
theorem IsBooleanPoset.dual (h : IsBooleanPoset X) : IsBooleanPoset Xᵒᵈ := by
  obtain ⟨k, ⟨f⟩⟩ := h
  exact ⟨k, ⟨f.dual.trans (OrderIso.compl (Set (Fin k))).symm⟩⟩

theorem isBooleanPoset_dual_iff : IsBooleanPoset Xᵒᵈ ↔ IsBooleanPoset X :=
  ⟨fun h => h.dual.congr (OrderIso.dualDual X).symm, IsBooleanPoset.dual⟩

/-- The subsets of `S` as an ordered set. -/
def iicSetOrderIso (S : Set α) : Set.Iic S ≃o Set S where
  toFun T := Subtype.val ⁻¹' T.1
  invFun U := ⟨Subtype.val '' U, Subtype.coe_image_subset S U⟩
  left_inv T := Subtype.ext ((Subtype.image_preimage_coe S T.1).trans (inter_eq_right.2 T.2))
  right_inv U := preimage_image_eq U Subtype.val_injective
  map_rel_iff' {T _} := ⟨fun h x hx => h (a := ⟨x, T.2 hx⟩) hx, fun h => preimage_mono h⟩

/-- Lower intervals of boolean ordered sets are boolean. -/
theorem IsBooleanPoset.Iic (h : IsBooleanPoset X) (x : X) : IsBooleanPoset (Set.Iic x) := by
  obtain ⟨k, ⟨f⟩⟩ := h
  exact (isBooleanPoset_set _).congr ((orderIsoIic f x).trans (iicSetOrderIso (f x))).symm

/-- Upper intervals of boolean ordered sets are boolean. -/
theorem IsBooleanPoset.Ici (h : IsBooleanPoset X) (x : X) : IsBooleanPoset (Set.Ici x) :=
  (h.dual.Iic (toDual x)).dual.congr (orderIsoIciDual (OrderIso.dualDual X) x).symm

end Boolean

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P F G Q : Set E} {R : Set E'} {v w : E}

/-! ### Ranks in boolean intervals -/

/-- The rank of a face in a boolean interval above the face `F`. -/
theorem faceRank_of_orderIso_Ici_set {α : Type*} [Finite α] (hP : IsPolytope P) {F : FaceLattice P}
    (e : Set.Ici F ≃o Set α) (G : Set.Ici F) : faceRank G.1.1 = faceRank F.1 + (e G).ncard := by
  refine faceRank_eq_add_of_covBy hP (fun G => (e G).ncard) ?_ (fun G H h => ?_) G
  · simp only [e.map_bot]
    exact ncard_empty α
  · obtain ⟨a, ha, h1⟩ := Set.covBy_iff_exists_insert.1 ((apply_covBy_apply_iff e).2 h)
    simp only [← h1]
    exact ncard_insert_of_notMem ha

/-- **The numbers of faces in a boolean interval.** -/
theorem ncard_faces_of_orderIso_Ici {α : Type*} [Finite α] (hP : IsPolytope P) {F : FaceLattice P}
    (e : Set.Ici F ≃o Set α) (j : ℕ) :
    {G | IsFace P G ∧ F.1 ⊆ G ∧ faceRank G = faceRank F.1 + j}.ncard = (Nat.card α).choose j := by
  have h1 : (fun S => (e.symm S).1.1) '' {S : Set α | S.ncard = j} =
      {G | IsFace P G ∧ F.1 ⊆ G ∧ faceRank G = faceRank F.1 + j} := by
    ext G
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨(e.symm S).1.2, (e.symm S).2, ?_⟩
      rw [faceRank_of_orderIso_Ici_set hP e, e.apply_symm_apply, hS]
    · rintro ⟨hG, hFG, hr⟩
      refine ⟨e ⟨⟨G, hG⟩, hFG⟩, ?_, by simp only [e.symm_apply_apply]⟩
      have := faceRank_of_orderIso_Ici_set hP e ⟨⟨G, hG⟩, hFG⟩
      simp only at this
      rw [mem_ofPred_eq]
      omega
  have hinj : Function.Injective fun S => (e.symm S).1.1 :=
    (Subtype.val_injective.comp Subtype.val_injective).comp e.symm.injective
  rw [← h1, ncard_image_of_injective _ hinj]
  have := Fintype.ofFinite α
  classical
  have h2 : {S : Set α | S.ncard = j} =
      (fun s : Finset α => (s : Set α)) '' (Finset.univ.powersetCard j : Finset (Finset α)) := by
    ext S
    constructor
    · intro hS
      refine ⟨S.toFinite.toFinset, ?_, S.toFinite.coe_toFinset⟩
      rw [mem_ofPred_eq, ncard_eq_toFinset_card S] at hS
      exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩)
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
  rw [h2, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ### Simplices -/

/-- A set is a **simplex** if it is a polytope with affinely independent vertices. The empty set
is included. -/
def IsSimplex (P : Set E) : Prop :=
  IsPolytope P ∧ AffineIndependent ℝ ((↑) : P.extremePoints ℝ → E)

omit [FiniteDimensional ℝ E] in
theorem IsSimplex.isPolytope (h : IsSimplex P) : IsPolytope P := h.1

omit [FiniteDimensional ℝ E] in
/-- The convex hull of a finite affinely independent set is a simplex, and every simplex is of this
form. -/
theorem isSimplex_iff_exists : IsSimplex P ↔
    ∃ S : Finset E, AffineIndependent ℝ ((↑) : S → E) ∧ convexHull ℝ (S : Set E) = P := by
  constructor
  · rintro ⟨hP, h⟩
    have hf := hP.extremePoints_finite
    refine ⟨hf.toFinset, ?_, by
      rw [hf.coe_toFinset]
      exact hP.convexHull_extremePoints.symm⟩
    exact h.comp_embedding ⟨fun x : hf.toFinset => (⟨x.1, hf.mem_toFinset.1 x.2⟩ :
      P.extremePoints ℝ), fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, rfl⟩, hS.mono extremePoints_convexHull_subset⟩

omit [FiniteDimensional ℝ E] in
private theorem vectorSpan_extremePoints (hP : IsPolytope P) :
    vectorSpan ℝ (range ((↑) : P.extremePoints ℝ → E)) = vectorSpan ℝ P := by
  conv_rhs => rw [hP.convexHull_extremePoints]
  rw [Subtype.range_coe, Polytope.vectorSpan_convexHull]

omit [FiniteDimensional ℝ E] in
/-- **A polytope of dimension `d` has at least `d + 1` vertices.** -/
theorem faceRank_le_ncard_extremePoints (hP : IsPolytope P) :
    faceRank P ≤ (P.extremePoints ℝ).ncard := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · have := hP.extremePoints_finite.fintype
    obtain ⟨v, hv, -⟩ := exists_extremePoint_mem hP (Convex.isFace_self P) hne
    have h1 : 0 < Fintype.card (P.extremePoints ℝ) := Fintype.card_pos_iff.2 ⟨⟨v, hv⟩⟩
    have h2 := finrank_vectorSpan_range_le ℝ ((↑) : P.extremePoints ℝ → E)
      (n := Fintype.card (P.extremePoints ℝ) - 1) (Nat.sub_add_cancel h1).symm
    rw [vectorSpan_extremePoints hP, ← affineDim_def] at h2
    rw [faceRank_of_nonempty hne, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega

omit [FiniteDimensional ℝ E] in
/-- **A polytope of dimension `d` is a simplex if and only if it has `d + 1` vertices.** -/
theorem isSimplex_iff_ncard_extremePoints (hP : IsPolytope P) :
    IsSimplex P ↔ (P.extremePoints ℝ).ncard = faceRank P := by
  refine ⟨fun h => ?_, fun h => ⟨hP, ?_⟩⟩
  all_goals rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · have := hP.extremePoints_finite.fintype
    obtain ⟨v, hv, -⟩ := exists_extremePoint_mem hP (Convex.isFace_self P) hne
    have h1 : 0 < Fintype.card (P.extremePoints ℝ) := Fintype.card_pos_iff.2 ⟨⟨v, hv⟩⟩
    have h2 := h.2.finrank_vectorSpan (n := Fintype.card (P.extremePoints ℝ) - 1)
      (Nat.sub_add_cancel h1).symm
    rw [vectorSpan_extremePoints hP, ← affineDim_def] at h2
    rw [faceRank_of_nonempty hne, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  · rw [extremePoints_empty]
    exact affineIndependent_of_subsingleton ℝ _
  · have := hP.extremePoints_finite.fintype
    rw [faceRank_of_nonempty hne, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ h, vectorSpan_extremePoints hP,
      affineDim_def]

omit [FiniteDimensional ℝ E] in
/-- The faces of a simplex are simplices. -/
theorem IsSimplex.of_isFace (h : IsSimplex P) (hF : IsFace P F) : IsSimplex F :=
  ⟨h.1.of_isFace hF, h.2.mono fun _ hv => ((mem_extremePoints_face hF).1 hv).1⟩

/-- Every set of vertices of a simplex spans a face. -/
theorem IsSimplex.isFace_convexHull (h : IsSimplex P) {S : Set E}
    (hS : S ⊆ P.extremePoints ℝ) : IsFace P (convexHull ℝ S) := by
  have h1 := Polytope.isExposed_convexHull_subset h.2 hS
  rw [isFace_def]
  convert h1 using 1
  exact h.1.convexHull_extremePoints

/-- Two different vertices of a simplex are neighbors. -/
theorem IsSimplex.mem_neighbors (h : IsSimplex P) (hv : v ∈ P.extremePoints ℝ)
    (hw : w ∈ P.extremePoints ℝ) (hwv : w ≠ v) : w ∈ neighbors P v :=
  ⟨hw, hwv, by
    rw [← convexHull_pair]
    exact h.isFace_convexHull (insert_subset hv (singleton_subset_iff.2 hw))⟩

/-- **The faces of a simplex correspond to the sets of vertices.** -/
noncomputable def simplexFaceOrderIso (h : IsSimplex P) :
    FaceLattice P ≃o Set (P.extremePoints ℝ) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun F : FaceLattice P => (Subtype.val ⁻¹' F.1 : Set (P.extremePoints ℝ)))
    fun F G => ⟨fun hFG => (face_subset_iff h.1 F.2 G.2).2 fun v hv hvF =>
      hFG (a := ⟨v, hv⟩) hvF, fun hFG => preimage_mono hFG⟩) fun S => by
    have h1 := h.isFace_convexHull (Subtype.coe_image_subset _ S)
    refine ⟨⟨_, h1⟩, Subset.antisymm (fun v hv => ?_) fun v hv =>
      subset_convexHull ℝ _ (mem_image_of_mem _ hv)⟩
    obtain ⟨w, hw, hwv⟩ := extremePoints_convexHull_subset
      ((mem_extremePoints_face h1).2 ⟨v.2, hv⟩)
    exact Subtype.ext hwv ▸ hw

@[simp] theorem simplexFaceOrderIso_apply (h : IsSimplex P) (F : FaceLattice P) :
    simplexFaceOrderIso h F = Subtype.val ⁻¹' F.1 := rfl

/-- The face lattice of a simplex is boolean. -/
theorem IsSimplex.isBooleanPoset (h : IsSimplex P) : IsBooleanPoset (FaceLattice P) := by
  have : Finite (P.extremePoints ℝ) := h.1.extremePoints_finite
  exact (isBooleanPoset_set _).congr (simplexFaceOrderIso h).symm

/-- The isomorphism between a face lattice and the interval above the empty face. -/
def iciBotOrderIso (P : Set E) : Set.Ici (⊥ : FaceLattice P) ≃o FaceLattice P :=
  (orderIsoOfEq _ _ Ici_bot).trans OrderIso.Set.univ

/-- If the face lattice of a polytope `P` is isomorphic to the set of the subsets of `α`, then the
rank of `P` is the number of the elements of `α`. -/
theorem faceRank_eq_card_of_orderIso {α : Type*} [Finite α] (hP : IsPolytope P)
    (e : FaceLattice P ≃o Set α) : faceRank P = Nat.card α := by
  have h := faceRank_of_orderIso_Ici_set hP ((iciBotOrderIso P).trans e) ⊤
  rw [OrderIso.map_top, top_eq_univ, ncard_univ] at h
  change faceRank P = faceRank (∅ : Set E) + _ at h
  rwa [faceRank_empty, zero_add] at h

/-- A polytope with a boolean face lattice is a simplex. -/
theorem isSimplex_iff_isBooleanPoset (hP : IsPolytope P) :
    IsSimplex P ↔ IsBooleanPoset (FaceLattice P) := by
  refine ⟨IsSimplex.isBooleanPoset, fun ⟨k, ⟨e⟩⟩ => ?_⟩
  rw [isSimplex_iff_ncard_extremePoints hP, faceRank_eq_card_of_orderIso hP e,
    ncard_extremePoints_eq hP, ← Nat.choose_one_right (Nat.card (Fin k)),
    ← ncard_faces_of_orderIso_Ici hP ((iciBotOrderIso P).trans e) 1]
  simp

/-! ### Invariance -/

/-- To be a simplex is a property of the face lattice. -/
theorem isSimplex_iff_of_orderIso (hP : IsPolytope P) (hR : IsPolytope R)
    (e : FaceLattice P ≃o FaceLattice R) : IsSimplex P ↔ IsSimplex R := by
  rw [isSimplex_iff_isBooleanPoset hP, isSimplex_iff_isBooleanPoset hR, isBooleanPoset_congr e]

/-- **A polytope that is combinatorially polar to a simplex is a simplex.** -/
theorem IsCombinatoriallyPolar.isSimplex_iff (hP : IsPolytope P) (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar P R) : IsSimplex P ↔ IsSimplex R := by
  obtain ⟨e⟩ := h
  rw [isSimplex_iff_isBooleanPoset hP, isSimplex_iff_isBooleanPoset hR, isBooleanPoset_congr e,
    isBooleanPoset_dual_iff]

/-- Two simplices of the same dimension are combinatorially equivalent. -/
theorem IsSimplex.nonempty_orderIso {R : Set E'} (h : IsSimplex P) (h' : IsSimplex R)
    (hr : faceRank P = faceRank R) : Nonempty (FaceLattice P ≃o FaceLattice R) := by
  have : Finite (P.extremePoints ℝ) := h.1.extremePoints_finite
  have : Finite (R.extremePoints ℝ) := h'.1.extremePoints_finite
  have h1 : Nat.card (P.extremePoints ℝ) = Nat.card (R.extremePoints ℝ) := by
    rw [← faceRank_eq_card_of_orderIso h.1 (simplexFaceOrderIso h), hr,
      faceRank_eq_card_of_orderIso h'.1 (simplexFaceOrderIso h')]
  exact ⟨((simplexFaceOrderIso h).trans (Finite.card_eq.1 h1).some.toOrderIsoSet).trans
    (simplexFaceOrderIso h').symm⟩

/-! ### Facets -/

/-- The faces of corank one of a polytope correspond to the vertices of a combinatorially polar
polytope. -/
theorem ncard_corank_one_eq (hP : IsPolytope P) (hR : IsPolytope R)
    (h : IsCombinatoriallyPolar P R) :
    {F | IsFace P F ∧ faceRank F + 1 = faceRank P}.ncard = (R.extremePoints ℝ).ncard := by
  obtain ⟨e⟩ := h
  have h0 := faceRank_add_faceRank_of_orderIso_dual hP hR e
  have h1 : faceRank P = faceRank R := by
    have h2 := h0 ⊤
    rw [e.map_top] at h2
    change faceRank P + faceRank (∅ : Set E') = _ at h2
    rwa [faceRank_empty, add_zero] at h2
  rw [ncard_extremePoints_eq hR]
  refine ncard_congr (fun F hF => (ofDual (e ⟨F, hF.1⟩)).1) (fun F hF => ⟨Subtype.prop _, ?_⟩)
    (fun F G hF hG hFG => ?_) fun K hK => ?_
  · have h2 := h0 ⟨F, hF.1⟩
    have h3 := hF.2
    simp only at h2
    omega
  · exact congrArg Subtype.val (e.injective (Subtype.ext hFG))
  · have h2 := h0 (e.symm (toDual ⟨K, hK.1⟩))
    rw [e.apply_symm_apply] at h2
    simp only [ofDual_toDual] at h2
    have h3 := hK.2
    exact ⟨(e.symm (toDual ⟨K, hK.1⟩)).1, ⟨Subtype.prop _, by omega⟩, by simp⟩

/-- **A polytope of dimension `d` has at least `d + 1` faces of corank one.** -/
theorem faceRank_le_ncard_corank_one (hP : IsPolytope P) :
    faceRank P ≤ {F | IsFace P F ∧ faceRank F + 1 = faceRank P}.ncard := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨R, hR, hRne, hd, h⟩ := exists_isCombinatoriallyPolar hP hne
    have h1 : faceRank P = faceRank R := by
      rw [faceRank_of_nonempty hne, faceRank_of_nonempty hRne, hd]
    rw [ncard_corank_one_eq hP hR h, h1]
    exact faceRank_le_ncard_extremePoints hR

/-- A polytope is a simplex if and only if the number of its faces of corank one is its rank. -/
theorem isSimplex_iff_ncard_corank_one (hP : IsPolytope P) :
    IsSimplex P ↔ {F | IsFace P F ∧ faceRank F + 1 = faceRank P}.ncard = faceRank P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [isSimplex_iff_ncard_extremePoints hP]
    simp
  · obtain ⟨R, hR, hRne, hd, h⟩ := exists_isCombinatoriallyPolar hP hne
    have h1 : faceRank P = faceRank R := by
      rw [faceRank_of_nonempty hne, faceRank_of_nonempty hRne, hd]
    rw [ncard_corank_one_eq hP hR h, h.isSimplex_iff hP hR, isSimplex_iff_ncard_extremePoints hR,
      h1]

omit [FiniteDimensional ℝ E] in
/-- For polytopes of dimension at least one the faces of corank one are the facets. -/
theorem setOf_corank_one_eq (hd : 1 ≤ affineDim P) :
    {F | IsFace P F ∧ faceRank F + 1 = faceRank P} = {H | IsFacet P H} := by
  ext F
  rw [mem_ofPred_eq, mem_ofPred_eq, isFacet_iff_faceRank]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have hP : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  rw [faceRank_empty, faceRank_of_nonempty hP] at h2
  omega

/-- **A polytope of dimension `d ≥ 1` has at least `d + 1` facets.** -/
theorem affineDim_lt_ncard_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    affineDim P < {H | IsFacet P H}.ncard := by
  have h := faceRank_le_ncard_corank_one hP
  rw [setOf_corank_one_eq hd] at h
  refine lt_of_lt_of_le ?_ h
  rw [faceRank_of_nonempty]
  · exact Nat.lt_succ_self _
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd

/-- **Characterizations of simplices among the nonempty polytopes** of dimension `d`: a polytope is
a simplex if and only if it has `d + 1` vertices, if and only if its face lattice is boolean, if
and only if its face lattice is isomorphic to the set of the subsets of a set with `d + 1`
elements. -/
theorem isSimplex_tfae (hP : IsPolytope P) (hne : P.Nonempty) :
    [IsSimplex P, (P.extremePoints ℝ).ncard = affineDim P + 1, IsBooleanPoset (FaceLattice P),
      Nonempty (FaceLattice P ≃o Set (Fin (affineDim P + 1)))].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [isSimplex_iff_ncard_extremePoints hP, faceRank_of_nonempty hne]
  tfae_have 1 ↔ 3 := isSimplex_iff_isBooleanPoset hP
  tfae_have 4 → 3 := fun h => ⟨_, h⟩
  tfae_have 3 → 4 := fun ⟨k, ⟨e⟩⟩ => by
    have h := faceRank_eq_card_of_orderIso hP e
    rw [Nat.card_fin, faceRank_of_nonempty hne] at h
    rw [h]
    exact ⟨e⟩
  tfae_finish

/-- **A polytope of dimension `d ≥ 1` is a simplex if and only if it has `d + 1` facets.** -/
theorem isSimplex_iff_ncard_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    IsSimplex P ↔ {H | IsFacet P H}.ncard = affineDim P + 1 := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  rw [isSimplex_iff_ncard_corank_one hP, setOf_corank_one_eq hd, faceRank_of_nonempty hne]

/-- Polytopes of dimension at most one are simplices. -/
theorem isSimplex_of_affineDim_le_one (hP : IsPolytope P) (hd : affineDim P ≤ 1) :
    IsSimplex P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [isSimplex_iff_ncard_extremePoints hP]
    simp
  rw [isSimplex_iff_ncard_extremePoints hP]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h1
  · obtain ⟨x, rfl⟩ := (affineDim_eq_zero_iff_subsingleton.1 h0).eq_empty_or_singleton.resolve_left
      hne.ne_empty
    rw [extremePoints_singleton, ncard_singleton, faceRank_singleton]
  · obtain ⟨F, G, hFG, h2⟩ := exists_pair_of_affineDim_eq_one hP h1
    rw [ncard_extremePoints_eq hP, faceRank_of_nonempty hne, h1, one_add_one_eq_two,
      ← ncard_pair (Subtype.val_injective.ne hFG)]
    congr 1
    have h3 : {F.1, G.1} = Subtype.val '' ({F, G} : Set (FaceLattice P)) := (image_pair _ _ _).symm
    rw [h3, ← h2]
    ext K
    constructor
    · rintro ⟨hK, hr⟩
      have hK' : IsAtom (⟨K, hK⟩ : FaceLattice P) := (isAtom_iff_faceRank hP).2 hr
      refine ⟨⟨K, hK⟩, ⟨hK'.bot_lt, lt_of_le_of_ne hK.subset fun h => ?_⟩, rfl⟩
      have h4 : K = P := congrArg Subtype.val h
      rw [h4, faceRank_of_nonempty hne] at hr
      omega
    · rintro ⟨K, ⟨h4, h5⟩, rfl⟩
      refine ⟨K.2, ?_⟩
      have h6 := faceRank_lt hP h4
      have h7 := faceRank_lt hP h5
      change faceRank (∅ : Set E) < _ at h6
      change _ < faceRank P at h7
      rw [faceRank_of_nonempty hne] at h7
      omega

end TopComb.Polytopes
