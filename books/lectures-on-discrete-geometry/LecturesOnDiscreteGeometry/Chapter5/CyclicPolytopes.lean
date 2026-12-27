module

public import TopComb.FaceNumbers.Cyclic
public import TopComb.PolytopeTverberg.Neighborly

/-!
# Chapter 5: Cyclic polytopes

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.4, p. 97.

The parameters `t 0 < t 1 < ⋯ < t N` are real numbers, and `cyclicPts d t i` is the point with the
parameter `t i` on the moment curve in `ℝ^d`.
-/

public section

open Set Convex TopComb.Polytope TopComb.FaceNumbers TopComb.PolytopeTverberg

namespace LecturesOnDiscreteGeometry

variable {N d : ℕ} {t : Fin (N + 1) → ℝ}

/-- **Definition 5.4.1** (p. 97). The moment curve in `ℝ^d` consists of the points
`(s, s^2, …, s^d)`. -/
theorem definition_5_4_1 (d : ℕ) (s : ℝ) (i : Fin d) : momentPt d s i = s ^ ((i : ℕ) + 1) :=
  rfl

/-- **General position on the moment curve** (p. 97). Any `d + 1` or fewer different points of the
moment curve in `ℝ^d` are affinely independent. -/
theorem page_97_general_position (d : ℕ) {S : Finset ℝ} (hS : S.card ≤ d + 1) :
    AffineIndependent ℝ fun s : S => momentPt d s := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨N, hN⟩ : ∃ N, S.card = N + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  let e := S.orderIsoOfFin hN
  have h := affIndepOn_cyclicPts (t := fun i => (e i : ℝ)) (D := d)
    (Subtype.coe_injective.comp e.injective) (σ := Finset.univ) (by simpa [hN] using hS)
  have h1 : AffineIndependent ℝ fun i : Fin (N + 1) => momentPt d (e i) := by
    rw [affineIndependent_iff]
    intro s w hw0 hwp i hi
    have := h (fun v => if v ∈ s then w v else 0) (fun v hv => absurd (Finset.mem_univ v) hv)
      (by simpa using hw0) (by simpa [cyclicPts, ite_smul] using hwp)
    simpa [hi] using congrFun this i
  have h2 := h1.comp_embedding e.symm.toEquiv.toEmbedding
  convert h2 using 2 with s
  simp

/-- **Definition 5.4.3** (p. 97). A cyclic polytope is the convex hull of finitely many points of
the moment curve. For `d ≥ 2` all these points are vertices. -/
theorem definition_5_4_3 (d : ℕ) (t : Fin (N + 1) → ℝ) :
    cyclicPolytope d t = convexHull ℝ (range fun i => momentPt d (t i)) ∧
      (StrictMono t → 2 ≤ d →
        (cyclicPolytope d t).extremePoints ℝ = range fun i => momentPt d (t i)) :=
  ⟨rfl, fun ht hd => extremePoints_cyclicPolytope ht hd⟩

/-- **Proposition 5.4.4** (p. 97), Gale's evenness criterion. Let `F` be a set of `d ≥ 2` vertices
of a `d`-dimensional cyclic polytope. The points of `F` are the vertices of a facet if and only if
between any two vertices outside `F` there is an even number of elements of `F`. -/
theorem proposition_5_4_4 (ht : StrictMono t) (h2 : 2 ≤ d) (hd : d ≤ N) {F : Finset (Fin (N + 1))}
    (hF : F.card = d) :
    IsFacet (cyclicPolytope d t) (convexHull ℝ (cyclicPts d t '' F)) ↔
      ∀ i j, i ∉ F → j ∉ F → i < j → Even (F.filter fun k => i < k ∧ k < j).card := by
  classical
  rw [← gale_evenness ht (by omega) hd hF]
  have hP : IsPolytope (cyclicPolytope d t) := isPolytope_cyclicPolytope d t
  have hne : F.Nonempty := Finset.card_pos.1 (by omega)
  have hext := extremePoints_cyclicPolytope ht h2
  have hiff := image_mem_boundaryComplex_iff (σ := F)
    (interior_hull_cyclicPts_nonempty (D := d) ht.injective hd)
  constructor
  · rintro ⟨hG, -, hGP, -⟩
    refine (hiff.1 ⟨hne.image _, ?_, _, hG, hGP, ?_⟩).1
    · change _ ⊆ (cyclicPolytope d t).extremePoints ℝ
      rw [hext, Finset.coe_image]
      exact image_subset_range _ _
    · rw [Finset.coe_image]
      exact subset_convexHull ℝ _
  · intro h
    obtain ⟨hG, hGP, hind⟩ := isFace_convexHull hP (isSimplicial_hull_cyclicPts ht)
      (hiff.2 ⟨h, fun v _ => hext.ge ⟨v, rfl⟩⟩)
    have hcard : (F.image (cyclicPts d t)).card = (d - 1) + 1 := by
      rw [Finset.card_image_of_injective _ (cyclicPts_injective (by omega) ht), hF]
      omega
    have hdim := finrank_vectorSpan_convexHull hind hcard
    rw [Finset.coe_image] at hG hGP hdim
    refine ⟨hG, ((hne.to_set).image _).convexHull, hGP, ?_⟩
    rw [show affineDim (cyclicPolytope d t) = d from finrank_vectorSpan_hull_cyclicPts ht hd,
      show affineDim (convexHull ℝ (cyclicPts d t '' F)) = d - 1 from hdim]
    omega

end LecturesOnDiscreteGeometry
