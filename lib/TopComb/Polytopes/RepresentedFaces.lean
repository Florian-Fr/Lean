module

public import Mathlib.Analysis.Convex.Radon
public import TopComb.Polytopes.PerturbedFaces
public import TopComb.Polytopes.SimplicialForms
public import TopComb.SimplicialPolytopes.UpperBoundTheorem

/-!
# The numbers of faces under small perturbations of the vertices

Let `P` be the convex hull of the points `p i`, `i ∈ {0, …, N}`, in a space of dimension `d`, and
let `P` have interior points. A set `σ` of indices *represents* a face `G` of `P` if the points
`p i`, `i ∈ σ`, are affinely independent points of `G` that span the affine hull of `G`.

* `TopComb.Polytopes.eventually_represents`: for all `q` close to `p` each nonempty proper face of
  `P` is represented by a face of the boundary complex of `q`; if the face is not a simplex, then
  there are at least two of these.
* `TopComb.Polytopes.eventually_ncard_isKFace`: hence the boundary complex of `q` has at least as
  many faces with `j + 1` elements as `P` has faces of dimension `j`. The inequality is strict if
  the boundary complex of `q` has a face with `j + 1` elements that contains a set `A` such that no
  proper face of `P` that is a simplex contains the points `p i`, `i ∈ A`.
* `TopComb.Polytopes.exists_small_nonface`: if `P` is not simplicial, then there is such a set `A`
  with `2 |A| ≤ d + 1` whose points are affinely independent and lie in a proper face.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemma 8.24.
-/

@[expose] public section

open Set Convex Filter Topology TopComb.Polytope TopComb.SimplicialPolytopes

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin (N + 1) → E}

/-- The set `σ` of indices represents the set `G`: the points `p i`, `i ∈ σ`, are affinely
independent points of `G` that span the affine hull of `G`. -/
structure Represents (p : Fin (N + 1) → E) (σ : Finset (Fin (N + 1))) (G : Set E) : Prop where
  mem : ∀ i ∈ σ, p i ∈ G
  affineIndependent : AffineIndependent ℝ fun i : σ => p i
  affineSpan_eq : affineSpan ℝ (p '' (σ : Set (Fin (N + 1)))) = affineSpan ℝ G

theorem Represents.card_eq {σ : Finset (Fin (N + 1))} {G : Set E} (h : Represents p σ G)
    (hne : G.Nonempty) : σ.card = affineDim G + 1 := by
  have hσ : σ.Nonempty := by
    rw [← affineSpan_nonempty ℝ, ← h.affineSpan_eq, affineSpan_nonempty, image_nonempty] at hne
    exact Finset.coe_nonempty.1 hne
  have := hσ.to_subtype
  have h1 := h.affineIndependent.finrank_vectorSpan_add_one
  have h2 : range (fun i : σ => p i) = p '' (σ : Set (Fin (N + 1))) := by
    rw [image_eq_range]
    rfl
  rw [h2, ← direction_affineSpan, h.affineSpan_eq, direction_affineSpan, ← affineDim_def,
    Fintype.card_coe] at h1
  exact h1.symm

variable [FiniteDimensional ℝ E]

/-- For all `q` close to `p` each nonempty proper face of the convex hull of `p` is represented by a
face of the boundary complex of `q`. If the face is not a simplex, then it has at least two such
representations. -/
theorem eventually_represents (hp : Function.Injective p) (hint : (interior (hull p)).Nonempty) :
    ∀ᶠ q in 𝓝 p, ∀ G, IsFace (hull p) G → G.Nonempty → G ≠ hull p →
      (∃ σ ∈ (boundaryCx q).faces, Represents p σ G) ∧
      (¬IsSimplex G → ∀ τ, Represents p τ G →
        ∃ σ ∈ (boundaryCx q).faces, Represents p σ G ∧ σ ≠ τ) := by
  have hP : IsPolytope (hull p) := isPolytope_convexHull_range p
  have h1 : ∀ᶠ q in 𝓝 p, ∀ G ∈ {G | IsFace (hull p) G}, G.Nonempty → G ≠ hull p →
      (∃ σ ∈ (boundaryCx q).faces, Represents p σ G) ∧
      (¬IsSimplex G → ∀ τ, Represents p τ G →
        ∃ σ ∈ (boundaryCx q).faces, Represents p σ G ∧ σ ≠ τ) := by
    refine (eventually_all_finite hP.finite_faces).2 fun G hG => ?_
    by_cases hne : G.Nonempty
    swap
    · exact Eventually.of_forall fun _ h => absurd h hne
    by_cases hGP : G = hull p
    · exact Eventually.of_forall fun _ _ h => absurd hGP h
    have h2 := eventually_exists_spanning_mem_boundaryCx hp hint hG hGP isClosed_empty
      (fun h => hne.ne_empty (subset_empty_iff.1 h))
    have h3 : ∀ᶠ q in 𝓝 p, ∀ τ, ¬IsSimplex G → Represents p τ G →
        ∃ σ ∈ (boundaryCx q).faces, Represents p σ G ∧ σ ≠ τ := by
      refine eventually_all.2 fun τ => ?_
      by_cases h : ¬IsSimplex G ∧ Represents p τ G
      swap
      · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
      obtain ⟨hs, hτ⟩ := h
      have hcl : IsClosed (convexHull ℝ (p '' (τ : Set (Fin (N + 1))))) :=
        ((τ.finite_toSet.image p).isCompact_convexHull ℝ).isClosed
      refine (eventually_exists_spanning_mem_boundaryCx hp hint hG hGP hcl fun hsub => ?_).mono
        fun q ⟨σ, hσ, h1, h2, h3, h4⟩ _ _ => ⟨σ, hσ, ⟨h1, h2, h3⟩, ?_⟩
      · classical
        refine hs (isSimplex_iff_exists.2 ⟨τ.image p, ?_, ?_⟩)
        · have h5 := hτ.affineIndependent.range
          have h6 : range (fun i : τ => p i) = (τ.image p : Finset E) := by
            rw [Finset.coe_image, image_eq_range]
            rfl
          rw [h6] at h5
          exact h5
        · rw [Finset.coe_image]
          refine (convexHull_min ?_ (hG.convex hP.convex)).antisymm hsub
          rintro _ ⟨i, hi, rfl⟩
          exact hτ.mem i hi
      · rintro rfl
        exact h4 Subset.rfl
    filter_upwards [h2, h3] with q ⟨σ, hσ, h4, h5, h6, _⟩ h7 _ _
    exact ⟨⟨σ, hσ, h4, h5, h6⟩, fun hs τ => h7 τ hs⟩
  exact h1

/-- The set of the faces of the boundary complex of `q` with `k` elements. -/
def facesOfCard (q : Fin (N + 1) → E) (k : ℕ) : Set (Finset (Fin (N + 1))) :=
  {σ | σ ∈ (boundaryCx q).faces ∧ σ.card = k}

/-- **Small perturbations do not decrease the numbers of faces**: for all `q` close to `p` and all
`j < d` the boundary complex of `q` has at least as many faces with `j + 1` elements as the convex
hull of `p` has faces of dimension `j`. The number is larger if the boundary complex of `q` has a
face with `j + 1` elements that contains a set `A` for which no proper face of the convex hull of
`p` is a simplex and contains all points `p i`, `i ∈ A`. -/
theorem eventually_ncard_isKFace (hp : Function.Injective p)
    (hint : (interior (hull p)).Nonempty) :
    ∀ᶠ q in 𝓝 p, ∀ j < Module.finrank ℝ E,
      {G | IsKFace (hull p) j G}.ncard ≤ (facesOfCard q (j + 1)).ncard ∧
      ∀ A : Finset (Fin (N + 1)), (∀ G, IsFace (hull p) G → G ≠ hull p → (∀ i ∈ A, p i ∈ G) →
        ¬IsSimplex G) → (∃ σ ∈ facesOfCard q (j + 1), A ⊆ σ) →
        {G | IsKFace (hull p) j G}.ncard < (facesOfCard q (j + 1)).ncard := by
  filter_upwards [eventually_represents hp hint] with q hq j hj
  have hne : ∀ G, IsKFace (hull p) j G → G ≠ hull p := by
    rintro G hG rfl
    have h1 := hG.2.2
    rw [affineDim_eq_finrank hint] at h1
    omega
  choose! f hf hfG using fun G (hG : IsKFace (hull p) j G) => (hq G hG.1 hG.2.1 (hne G hG)).1
  have hmaps : ∀ G ∈ {G | IsKFace (hull p) j G}, f G ∈ facesOfCard q (j + 1) := fun G hG =>
    ⟨hf G hG, by rw [(hfG G hG).card_eq hG.2.1, hG.2.2]⟩
  have hinj : InjOn f {G | IsKFace (hull p) j G} := fun G hG H hH h =>
    eq_of_affineSpan_eq hG.1 hH.1 (by rw [← (hfG G hG).affineSpan_eq,
      ← (hfG H hH).affineSpan_eq, h])
  have hfin : (facesOfCard q (j + 1)).Finite := toFinite _
  refine ⟨ncard_le_ncard_of_injOn f hmaps hinj hfin, fun A hA ⟨σ, hσ, hAσ⟩ => ?_⟩
  -- a face that does not occur among the chosen ones
  obtain ⟨τ, hτ, hτf⟩ : ∃ τ ∈ facesOfCard q (j + 1), τ ∉ f '' {G | IsKFace (hull p) j G} := by
    by_cases hs : ∀ G, IsKFace (hull p) j G → IsSimplex G
    · refine ⟨σ, hσ, ?_⟩
      rintro ⟨G, hG, rfl⟩
      exact hA G hG.1 (hne G hG) (fun i hi => (hfG G hG).mem i (hAσ hi)) (hs G hG)
    · push Not at hs
      obtain ⟨G, hG, hGs⟩ := hs
      obtain ⟨τ, hτ, hτG, hτne⟩ := (hq G hG.1 hG.2.1 (hne G hG)).2 hGs _ (hfG G hG)
      refine ⟨τ, ⟨hτ, by rw [hτG.card_eq hG.2.1, hG.2.2]⟩, ?_⟩
      rintro ⟨H, hH, rfl⟩
      have h1 : H = G := eq_of_affineSpan_eq hH.1 hG.1 (by
        rw [← (hfG H hH).affineSpan_eq, hτG.affineSpan_eq])
      exact hτne (by rw [h1])
  rw [← hinj.ncard_image]
  refine ncard_lt_ncard ⟨image_subset_iff.2 hmaps, fun h => hτf (h hτ)⟩ hfin

/-- If the convex hull of points `p i` in convex position is not simplicial, then there is a set
`A` of at most `(d + 1) / 2` indices such that the points `p i`, `i ∈ A`, are affinely independent
and lie in a proper face, but in no proper face that is a simplex. -/
theorem exists_small_nonface (hp : ConvexIndependent ℝ p) (hint : (interior (hull p)).Nonempty)
    (hs : ¬IsSimplicial (hull p)) :
    ∃ A : Finset (Fin (N + 1)), A.Nonempty ∧ 2 * A.card ≤ Module.finrank ℝ E + 1 ∧
      AffineIndependent ℝ (fun i : A => p i) ∧
      (∃ F, IsFace (hull p) F ∧ F ≠ hull p ∧ ∀ i ∈ A, p i ∈ F) ∧
      ∀ G, IsFace (hull p) G → G ≠ hull p → (∀ i ∈ A, p i ∈ G) → ¬IsSimplex G := by
  classical
  have hP : IsPolytope (hull p) := isPolytope_convexHull_range p
  obtain ⟨hpi, hext⟩ := convexIndependent_iff_extremePoints.1 hp
  rw [isSimplicial_iff_isSimplex hP] at hs
  push Not at hs
  obtain ⟨F, hF, hFP, hFs⟩ := hs
  -- a minimal affinely dependent set of vertices of `F`
  have hex : ∃ C : Finset (Fin (N + 1)), (∀ i ∈ C, p i ∈ F) ∧
      ¬AffineIndependent ℝ fun i : C => p i := by
    refine ⟨Finset.univ.filter fun i => p i ∈ F, fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
    intro hind
    refine hFs ⟨hP.of_isFace hF, ?_⟩
    refine hind.range.mono ?_
    rw [hF.extremePoints_eq]
    rintro x ⟨hx, hxF⟩
    have hx' : x ∈ range p := hext ▸ hx
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hxF⟩⟩, rfl⟩
  obtain ⟨C, ⟨hCF, hCd⟩, hCmin⟩ := WellFounded.has_min (measure Finset.card).wf
    {C : Finset (Fin (N + 1)) | (∀ i ∈ C, p i ∈ F) ∧ ¬AffineIndependent ℝ fun i : C => p i} hex
  have hsub : ∀ D : Finset (Fin (N + 1)), D ⊂ C → AffineIndependent ℝ fun i : D => p i := by
    intro D hD
    by_contra hcon
    exact hCmin D ⟨fun i hi => hCF i (hD.1 hi), hcon⟩ (Finset.card_lt_card hD)
  -- it has at most `d + 1` elements
  have hCne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hCd (affineIndependent_of_subsingleton ℝ _)
  have hCc : C.card ≤ Module.finrank ℝ E + 1 := by
    obtain ⟨i, hi⟩ := hCne
    have h1 : affineDim F < affineDim (hull p) :=
      affineDim_lt_of_isFace_ne hP.convex hF ⟨p i, hCF i hi⟩ hFP
    rw [affineDim_eq_finrank hint, affineDim_def] at h1
    have h2 := (hsub _ (Finset.erase_ssubset hi)).card_le_finrank_succ
    have h3 : Module.finrank ℝ (vectorSpan ℝ (range fun j : C.erase i => p j)) ≤
        Module.finrank ℝ (vectorSpan ℝ F) := Submodule.finrank_mono (vectorSpan_mono ℝ (by
      rintro _ ⟨j, rfl⟩
      exact hCF j (Finset.mem_of_mem_erase j.2)))
    rw [Fintype.card_coe, Finset.card_erase_of_mem hi] at h2
    omega
  -- the smaller part of a Radon partition
  have key : ∀ A B : Finset (Fin (N + 1)), A ∪ B = C → Disjoint A B → A.card ≤ B.card →
      (convexHull ℝ (p '' (A : Set (Fin (N + 1)))) ∩
        convexHull ℝ (p '' (B : Set (Fin (N + 1))))).Nonempty →
      ∃ A : Finset (Fin (N + 1)), A.Nonempty ∧ 2 * A.card ≤ Module.finrank ℝ E + 1 ∧
        AffineIndependent ℝ (fun i : A => p i) ∧
        (∃ F, IsFace (hull p) F ∧ F ≠ hull p ∧ ∀ i ∈ A, p i ∈ F) ∧
        ∀ G, IsFace (hull p) G → G ≠ hull p → (∀ i ∈ A, p i ∈ G) → ¬IsSimplex G := by
    rintro A B hAB hdis hle ⟨x, hxA, hxB⟩
    have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hxA
    have hBne : B.Nonempty := Finset.card_pos.1 (hAne.card_pos.trans_le hle)
    have hAC : A ⊂ C := by
      refine ⟨hAB ▸ Finset.subset_union_left, fun h => ?_⟩
      obtain ⟨b, hb⟩ := hBne
      exact Finset.disjoint_left.1 hdis (h (hAB ▸ Finset.mem_union_right A hb)) hb
    refine ⟨A, hAne, ?_, hsub A hAC, ⟨F, hF, hFP, fun i hi => hCF i (hAC.1 hi)⟩, ?_⟩
    · have h1 := Finset.card_union_of_disjoint hdis
      rw [hAB] at h1
      omega
    · intro G hG _ hAG hGs
      have hAV : p '' (A : Set (Fin (N + 1))) ⊆ G.extremePoints ℝ := by
        rintro _ ⟨i, hi, rfl⟩
        rw [hG.extremePoints_eq]
        exact ⟨hext.ge ⟨i, rfl⟩, hAG i hi⟩
      have hface := hG.trans hP (hGs.isFace_convexHull hAV)
      have h1 := mem_convexHull_image_inter_of_isFace (τ := (B : Set (Fin (N + 1)))) hface hxA hxB
      have h2 : {i ∈ (B : Set (Fin (N + 1))) | p i ∈ convexHull ℝ (p '' (A : Set _))} = ∅ := by
        refine eq_empty_of_forall_notMem fun i ⟨hiB, hi⟩ => ?_
        exact Finset.disjoint_left.1 hdis (Finset.mem_coe.1 (hp _ i hi)) hiB
      rw [h2, image_empty, convexHull_empty] at h1
      exact h1
  obtain ⟨I, hI⟩ := Convex.radon_partition hCd
  set A := C.filter fun i => ∃ h : i ∈ C, (⟨i, h⟩ : C) ∈ I with hAdef
  set B := C.filter fun i => ¬∃ h : i ∈ C, (⟨i, h⟩ : C) ∈ I with hBdef
  have hAI : (fun i : C => p i) '' I ⊆ p '' (A : Set (Fin (N + 1))) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_filter.2 ⟨i.2, i.2, hi⟩, rfl⟩
  have hBI : (fun i : C => p i) '' Iᶜ ⊆ p '' (B : Set (Fin (N + 1))) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_filter.2 ⟨i.2, fun ⟨_, h⟩ => hi h⟩, rfl⟩
  have hI' := hI.mono (inter_subset_inter (convexHull_mono hAI) (convexHull_mono hBI))
  have hun : A ∪ B = C := Finset.filter_union_filter_not_eq _ C
  have hdis : Disjoint A B := Finset.disjoint_filter_filter_not C C _
  rcases le_total A.card B.card with h | h
  · exact key A B hun hdis h hI'
  · exact key B A (by rw [Finset.union_comm, hun]) hdis.symm h (by rwa [inter_comm])

end TopComb.Polytopes
