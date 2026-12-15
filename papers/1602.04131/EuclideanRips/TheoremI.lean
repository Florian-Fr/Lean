module

public import EuclideanRips.Triad

/-!
# Theorem I

Theorem I of arXiv:1602.04131: for a finite set `X` in a real inner product space of dimension at
most `3` (in particular in `ℝ³`), the projection `p : |R(X)| → S(X)` is `1`-connected
(`isOneConnected_projShadow`); in particular it is surjective on fundamental groups
(`theorem_I`).

The proof is the induction of the paper on the number of points. For `v ∈ X`, the polyhedron of
`R(X)` is the union of the polyhedra of the star `R(X^v)` and of the deletion `R(X − v)`, which
meet in the polyhedron of the link `R(X_v)`; the shadow `S(X)` is the union of `S(X^v)` and
`S(X − v)`, a finite union of convex hulls of faces. The projection of the star is a map between
contractible spaces (Lemma 2.2), the projection of the deletion is `1`-connected by induction,
and `R(X_v) → S(X^v) ∩ S(X − v)` is `0`-connected by induction and Proposition 4.1, so
Proposition 2.3 applies.
-/

@[expose] public section

noncomputable section

open Set TopComb

namespace EuclideanRips

section Subcomplex

variable {ι : Type*}

/-- The points of the polyhedron of `Q` lying in the polyhedron of a subcomplex `P ≤ Q` form a
space homeomorphic to the polyhedron of `P`. -/
def polySubtypeHomeomorph {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    {y : Nerve.Poly Q | y.1 ∈ poly ⊤ P} ≃ₜ Nerve.Poly P where
  toFun y := ⟨y.1.1, y.2⟩
  invFun y := ⟨⟨y.1, poly_mono _ h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Subcomplex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [NormedSpace ℝ E] in
/-- A face of `R(X)` is a face of the star `R(X^v)` or of the deletion `R(X − v)`. -/
theorem mem_Rips_starPts_or_erase {X s : Finset E} (hs : s ∈ Rips X 1) (v : E) :
    s ∈ Rips (starPts X v) 1 ∨ s ∈ Rips (X.erase v) 1 := by
  by_cases hv : v ∈ s
  · refine Or.inl ⟨hs.1, fun x hx => mem_starPts.2 ⟨hs.2.1 hx, ?_⟩, hs.2.2⟩
    exact ((mem_Rips_iff one_pos).1 hs).2.2 x hx v hv
  · refine Or.inr ⟨hs.1, fun x hx => Finset.mem_erase.2 ⟨?_, hs.2.1 hx⟩, hs.2.2⟩
    rintro rfl
    exact hv hx

/-- Section 2 of arXiv:1602.04131: `S(X) = S(X^v) ∪ S(X − v)`. -/
theorem shadow_starPts_union_erase (X : Finset E) (v : E) :
    shadow (starPts X v) 1 ∪ shadow (X.erase v) 1 = shadow X 1 := by
  refine Subset.antisymm (union_subset (shadow_mono (Finset.filter_subset _ _) 1)
    (shadow_mono (Finset.erase_subset _ _) 1)) fun z hz => ?_
  obtain ⟨s, hs, hzs⟩ := mem_shadow.1 hz
  rcases mem_Rips_starPts_or_erase hs v with h | h
  · exact Or.inl (convexHull_subset_shadow h hzs)
  · exact Or.inr (convexHull_subset_shadow h hzs)

omit [DecidableEq E] in
/-- The shadow of the empty set is empty. -/
theorem shadow_empty : shadow (∅ : Finset E) 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨s, hs, -⟩ := mem_shadow.1 hz
  obtain ⟨x, hx⟩ := hs.1
  simpa using hs.2.1 hx

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem I of arXiv:1602.04131, in the form shown by its proof: for a finite set in a real
inner product space of dimension at most `3`, the projection `|R(X)| → S(X)` is `1`-connected. -/
theorem isOneConnected_projShadow (hE : Module.finrank ℝ E ≤ 3) (X : Finset E) :
    IsOneConnected (projShadow X) := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
  rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have hno : ∀ y : shadow (∅ : Finset E) 1, False := fun y => by
      simpa [shadow_empty] using y.2
    exact ⟨fun y => (hno y).elim, fun x _ _ => (hno (projShadow ∅ x)).elim,
      fun x => (hno (projShadow ∅ x)).elim⟩
  -- the triad
  set A : Set (Nerve.Poly (Rips X 1)) := {y | y.1 ∈ poly ⊤ (Rips (starPts X v) 1)}
  set B : Set (Nerve.Poly (Rips X 1)) := {y | y.1 ∈ poly ⊤ (Rips (X.erase v) 1)}
  set C := shadow (starPts X v) 1
  set D := shadow (X.erase v) 1
  have hCD : C ∪ D = shadow X 1 := shadow_starPts_union_erase X v
  have hstar : Rips (starPts X v) 1 ≤ Rips X 1 := Rips_mono (Finset.filter_subset _ _) 1
  have herase : Rips (X.erase v) 1 ≤ Rips X 1 := Rips_mono (Finset.erase_subset _ _) 1
  let f : C(Nerve.Poly (Rips X 1), ↥(C ∪ D)) :=
    ((Homeomorph.setCongr hCD.symm : ↥(shadow X 1) ≃ₜ ↥(C ∪ D)) :
      C(↥(shadow X 1), ↥(C ∪ D))).comp (projShadow X)
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y =>
    mem_Rips_starPts_or_erase (show y.1.1.support ∈ Rips X 1 from y.2) v
  have hfA : ∀ a ∈ A, (f a : E) ∈ C := fun a ha =>
    (range_proj (starPts X v) 1).subset ⟨⟨a.1, ha⟩, rfl⟩
  have hfB : ∀ b ∈ B, (f b : E) ∈ D := fun b hb =>
    (range_proj (X.erase v) 1).subset ⟨⟨b.1, hb⟩, rfl⟩
  -- the star and the deletion
  have hA : IsOneConnected (⟨fun a : A => ⟨f a, hfA a a.2⟩, by fun_prop⟩ : C(A, C)) := by
    obtain ⟨h₁, h₂⟩ := lemma_2_2 X hv
    exact (isOneConnected_homeomorph (polySubtypeHomeomorph hstar)).comp
      (isOneConnected_of_contractibleSpace (projShadow (starPts X v)))
  have hB : IsOneConnected (⟨fun b : B => ⟨f b, hfB b b.2⟩, by fun_prop⟩ : C(B, D)) :=
    (isOneConnected_homeomorph (polySubtypeHomeomorph herase)).comp
      (ih _ (Finset.erase_ssubset hv))
  -- the link
  have hAB0 : IsZeroConnected (⟨fun a : ↥(A ∩ B) => ⟨f a, hfA a a.2.1, hfB a a.2.2⟩,
      by fun_prop⟩ : C(↥(A ∩ B), ↥(C ∩ D))) := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, hzy⟩ := proposition_4_1 hE X v z hz
    have hlinkErase : linkPts X v ⊆ X.erase v := Finset.filter_subset _ _
    have hlinkStar : linkPts X v ⊆ starPts X v :=
      starPts_inter_erase X v ▸ Finset.inter_subset_left
    have hlink : linkPts X v ⊂ X := hlinkErase.trans_ssubset (Finset.erase_ssubset hv)
    obtain ⟨w, hw⟩ := (ih _ hlink).1 ⟨y, hy⟩
    refine ⟨⟨⟨w.1, Rips_mono hlink.subset 1 w.2⟩, Rips_mono hlinkStar 1 w.2,
      Rips_mono hlinkErase 1 w.2⟩, ?_⟩
    exact (hw.map (continuous_inclusion (shadow_linkPts_subset X v))).trans
      hzy.joined_subtype.symm
  -- the convex pieces
  let Ks : Finset (Set E) :=
    (finite_faces_Rips X 1).toFinset.image fun s : Finset E => convexHull ℝ (s : Set E)
  have hKs : ∀ K ∈ Ks, IsClosed K ∧ Convex ℝ K ∧ (K ⊆ C ∨ K ⊆ D) := by
    intro K hK
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hK
    rw [Set.Finite.mem_toFinset] at hs
    exact ⟨s.finite_toSet.isClosed_convexHull ℝ, convex_convexHull ℝ _,
      (mem_Rips_starPts_or_erase hs v).imp convexHull_subset_shadow convexHull_subset_shadow⟩
  have hY : C ∪ D = ⋃ K ∈ Ks, K := by
    rw [hCD]
    ext z
    simp only [Ks, mem_shadow, Finset.set_biUnion_finset_image, mem_iUnion, exists_prop,
      Set.Finite.mem_toFinset]
    rfl
  have hf := proposition_2_3 hAB Ks hKs hY f hfA hfB hA hB hAB0
  exact hf.comp (isOneConnected_homeomorph (Homeomorph.setCongr hCD))

end Inner

/-- Theorem I of arXiv:1602.04131: for finite `X ⊆ ℝ³` the projection `p : |R(X)| → S(X)` is
surjective on fundamental groups. -/
theorem theorem_I (X : Finset (EuclideanSpace ℝ (Fin 3))) (x : Nerve.Poly (Rips X 1)) :
    Function.Surjective (FundamentalGroup.map (projShadow X) x) :=
  (isOneConnected_projShadow (by simp) X).2.2 x

end EuclideanRips
