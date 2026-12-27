module

public import TopComb.Polytopes.NeighborlyPolytopes
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# The largest number of faces and neighborliness

A polytope with `n` vertices has at most `binom n k` faces of dimension `k - 1`, since such a face
has `k` vertices that span its affine hull. This holds for all polytopes, simplicial or not.

* `TopComb.Polytopes.ncard_isKFace_le_choose`: the bound.
* `TopComb.Polytopes.ncard_isKFace_eq_choose_iff`: for `k ≤ n` **equality holds if and only if the
  polytope is `k`-neighborly**, that is, the convex hull of every set of at most `k` vertices is a
  face.
* `TopComb.Polytopes.affineIndependent_of_isNeighborly`: in this case any `k` vertices are affinely
  independent.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 254.
-/

public section

open Set Convex TopComb.PolytopeTverberg TopComb.SimplicialPolytopes TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P G : Set E} {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Each nonempty face `G` of dimension `k` has `k + 1` vertices that are affinely independent and
span the affine hull of `G`. -/
theorem exists_spanning_vertices (hP : IsPolytope P) (hG : IsKFace P k G) :
    ∃ S : Finset E, (S : Set E) ⊆ P.extremePoints ℝ ∩ G ∧ S.card = k + 1 ∧
      AffineIndependent ℝ ((↑) : ((S : Set E)) → E) ∧
        affineSpan ℝ (S : Set E) = affineSpan ℝ G := by
  obtain ⟨hF, hne, hdim⟩ := hG
  have hGV := IsFace.eq_convexHull_extremePoints hP hF
  obtain ⟨T, hT, hspan, hind⟩ := exists_affineIndependent ℝ E (P.extremePoints ℝ ∩ G)
  have hTfin : T.Finite := (hP.extremePoints_finite.subset inter_subset_left).subset hT
  have hspan' : affineSpan ℝ T = affineSpan ℝ G := by
    rw [hspan]
    conv_rhs => rw [hGV]
    rw [affineSpan_convexHull]
  lift T to Finset E using hTfin
  refine ⟨T, hT, ?_, hind, hspan'⟩
  have hTne : (T : Set E).Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan', affineSpan_nonempty]
    exact hne
  have hc : T.card = T.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.2 (Finset.coe_nonempty.1 hTne))).symm
  have h1 := finrank_vectorSpan_convexHull hind hc
  rw [vectorSpan_convexHull, ← direction_affineSpan, hspan', direction_affineSpan,
    ← affineDim_def, hdim] at h1
  omega

omit [FiniteDimensional ℝ E] in
private theorem finite_vertexSets (hP : IsPolytope P) (m : ℕ) :
    {S : Finset E | (S : Set E) ⊆ P.extremePoints ℝ ∧ S.card = m}.Finite ∧
      {S : Finset E | (S : Set E) ⊆ P.extremePoints ℝ ∧ S.card = m}.ncard =
        (P.extremePoints ℝ).ncard.choose m := by
  have h : {S : Finset E | (S : Set E) ⊆ P.extremePoints ℝ ∧ S.card = m} =
      (hP.extremePoints_finite.toFinset.powersetCard m : Set (Finset E)) := by
    ext S
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard]
    refine and_congr_left fun _ => ?_
    rw [← Finset.coe_subset, Finite.coe_toFinset]
  rw [h]
  exact ⟨Finset.finite_toSet _, by
    rw [ncard_coe_finset, Finset.card_powersetCard, ncard_eq_toFinset_card _
      hP.extremePoints_finite]⟩

omit [FiniteDimensional ℝ E] in
/-- A polytope with `n` vertices has at most `binom n (k + 1)` faces of dimension `k` (G. M.
Ziegler, *Lectures on Polytopes*, p. 254). -/
theorem ncard_isKFace_le_choose (hP : IsPolytope P) (k : ℕ) :
    {G | IsKFace P k G}.ncard ≤ (P.extremePoints ℝ).ncard.choose (k + 1) := by
  choose! f hfV hfc hfi hfs using fun G (hG : IsKFace P k G) => exists_spanning_vertices hP hG
  rw [← (finite_vertexSets hP (k + 1)).2]
  refine ncard_le_ncard_of_injOn f
    (fun G hG => ⟨(hfV G hG).trans inter_subset_left, hfc G hG⟩) (fun G hG H hH h => ?_)
    (finite_vertexSets hP (k + 1)).1
  exact eq_of_affineSpan_eq hG.1 hH.1 (by rw [← hfs G hG, ← hfs H hH, h])

/-- If a polytope has `binom n (k + 1)` faces of dimension `k`, then the hull of every set of
`k + 1` vertices is a face, and these vertices are affinely independent. -/
theorem isFace_convexHull_of_ncard_eq_choose (hP : IsPolytope P)
    (h : {G | IsKFace P k G}.ncard = (P.extremePoints ℝ).ncard.choose (k + 1)) {S : Finset E}
    (hS : (S : Set E) ⊆ P.extremePoints ℝ) (hc : S.card = k + 1) :
    IsFace P (convexHull ℝ (S : Set E)) ∧ AffineIndependent ℝ ((↑) : ((S : Set E)) → E) := by
  classical
  choose! f hfV hfc hfi hfs using fun G (hG : IsKFace P k G) => exists_spanning_vertices hP hG
  have hinj : InjOn f {G | IsKFace P k G} := fun G hG H hH h =>
    eq_of_affineSpan_eq hG.1 hH.1 (by rw [← hfs G hG, ← hfs H hH, h])
  have himage : f '' {G | IsKFace P k G} =
      {S : Finset E | (S : Set E) ⊆ P.extremePoints ℝ ∧ S.card = k + 1} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (finite_vertexSets hP (k + 1)).1
    · rintro _ ⟨G, hG, rfl⟩
      exact ⟨(hfV G hG).trans inter_subset_left, hfc G hG⟩
    · rw [(finite_vertexSets hP (k + 1)).2, hinj.ncard_image, h]
  have key : ∀ T : Finset E, (T : Set E) ⊆ P.extremePoints ℝ → T.card = k + 1 →
      ∃ G, IsKFace P k G ∧ f G = T := fun T hT hTc => by
    have h1 : T ∈ f '' {G | IsKFace P k G} := himage ▸ ⟨hT, hTc⟩
    exact h1
  obtain ⟨G, hG, rfl⟩ := key S hS hc
  refine ⟨?_, hfi G hG⟩
  have hGV := IsFace.eq_convexHull_extremePoints hP hG.1
  suffices hsub : P.extremePoints ℝ ∩ G ⊆ f G by
    have h1 : P.extremePoints ℝ ∩ G = f G := hsub.antisymm (hfV G hG)
    rw [← h1, ← hGV]
    exact hG.1
  -- otherwise a vertex of `f G` can be exchanged
  intro v hv
  by_contra hvS
  have hvS' : v ∉ f G := hvS
  obtain ⟨s, hs⟩ : (f G).Nonempty := Finset.card_pos.1 (by omega)
  let T := insert v ((f G).erase s)
  have hTG : (T : Set E) ⊆ P.extremePoints ℝ ∩ G := by
    rw [Finset.coe_insert]
    exact insert_subset hv
      ((Finset.coe_subset.2 (Finset.erase_subset s (f G))).trans (hfV G hG))
  have hTc : T.card = k + 1 := by
    rw [Finset.card_insert_of_notMem fun h => hvS' (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hs, hc, Nat.add_sub_cancel]
  obtain ⟨H, hH, hHT⟩ := key T (hTG.trans inter_subset_left) hTc
  have hTi : AffineIndependent ℝ ((↑) : T → E) := hHT ▸ hfi H hH
  have h1 := hTi.affineSpan_eq_of_le_of_card_eq_finrank_add_one (sp := affineSpan ℝ G)
    (affineSpan_mono ℝ (by
      rw [Subtype.range_coe_subtype]
      exact hTG.trans inter_subset_right))
    (by rw [Fintype.card_coe, hTc, direction_affineSpan, ← affineDim_def, hG.2.2])
  rw [Subtype.range_coe_subtype] at h1
  have h2 : H = G := eq_of_affineSpan_eq hH.1 hG.1 (by
    rw [← hfs H hH, hHT]
    exact h1)
  exact hvS' (h2 ▸ hHT ▸ Finset.mem_insert_self v _)

/-- In a `k`-neighborly polytope any `k` vertices are affinely independent. -/
theorem affineIndependent_of_isNeighborly (hP : IsPolytope P) (h : IsNeighborly P k)
    {S : Finset E} (hS : (S : Set E) ⊆ P.extremePoints ℝ) (hc : S.card ≤ k) :
    AffineIndependent ℝ ((↑) : ((S : Set E)) → E) := by
  have hF := h S hS hc
  have hext : (convexHull ℝ (S : Set E)).extremePoints ℝ = S := by
    refine extremePoints_convexHull_subset.antisymm fun v hv => ?_
    rw [hF.extremePoints_eq]
    exact ⟨hS hv, subset_convexHull ℝ _ hv⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton ((∅ : Finset E) : Set E) := by
      rw [Finset.coe_empty]
      infer_instance
    exact affineIndependent_of_subsingleton ℝ _
  have hdim : affineDim (convexHull ℝ (S : Set E)) < 2 * k := by
    classical
    have hpos := hne.card_pos
    have h1 := finrank_vectorSpan_image_finset_le ℝ (id : E → E) S (n := S.card - 1) (by omega)
    rw [Finset.image_id] at h1
    rw [affineDim_def, vectorSpan_convexHull]
    omega
  have h1 := (isSimplex_of_isFace_of_isNeighborly hP h hF hdim).2
  rwa [hext] at h1

/-- **The largest number of faces of a given dimension** (G. M. Ziegler, *Lectures on Polytopes*, p.
254). A polytope with `n ≥ k + 1` vertices has `binom n (k + 1)` faces of dimension `k` if and only
if it is `(k + 1)`-neighborly. -/
theorem ncard_isKFace_eq_choose_iff (hP : IsPolytope P) (hk : k + 1 ≤ (P.extremePoints ℝ).ncard) :
    {G | IsKFace P k G}.ncard = (P.extremePoints ℝ).ncard.choose (k + 1) ↔
      IsNeighborly P (k + 1) := by
  constructor
  · intro h S hS hc
    have hS' : S ⊆ hP.extremePoints_finite.toFinset := by
      rwa [← Finset.coe_subset, Finite.coe_toFinset]
    obtain ⟨T, hST, hT, hTc⟩ := Finset.exists_subsuperset_card_eq hS' hc
      (by rwa [← ncard_eq_toFinset_card _ hP.extremePoints_finite])
    rw [← Finset.coe_subset, Finite.coe_toFinset] at hT
    obtain ⟨h1, h2⟩ := isFace_convexHull_of_ncard_eq_choose hP h hT hTc
    exact h1.trans hP (isExposed_convexHull_subset h2 (Finset.coe_subset.2 hST))
  · intro h
    refine (ncard_isKFace_le_choose hP k).antisymm ?_
    rw [← (finite_vertexSets hP (k + 1)).2]
    refine ncard_le_ncard_of_injOn (fun S => convexHull ℝ (S : Set E)) ?_ ?_
      (hP.finite_faces.subset fun G hG => hG.1)
    · rintro S ⟨hS, hc⟩
      refine ⟨h S hS hc.le, (Finset.coe_nonempty.2 (Finset.card_pos.1 (by omega))).convexHull, ?_⟩
      rw [affineDim_def]
      exact finrank_vectorSpan_convexHull (affineIndependent_of_isNeighborly hP h hS hc.le) hc
    · have hext : ∀ S : Finset E, (S : Set E) ⊆ P.extremePoints ℝ → S.card = k + 1 →
          P.extremePoints ℝ ∩ convexHull ℝ (S : Set E) = S := by
        intro S hS hc
        rw [← (h S hS hc.le).extremePoints_eq]
        refine extremePoints_convexHull_subset.antisymm fun v hv => ?_
        rw [(h S hS hc.le).extremePoints_eq]
        exact ⟨hS hv, subset_convexHull ℝ _ hv⟩
      rintro S ⟨hS, hc⟩ T ⟨hT, hTc⟩ hST
      refine Finset.coe_injective ?_
      rw [← hext S hS hc, ← hext T hT hTc]
      exact congrArg _ hST

end TopComb.Polytopes
