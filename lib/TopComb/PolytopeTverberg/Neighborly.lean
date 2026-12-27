module

public import TopComb.Polytope.Cyclic
public import TopComb.PolytopeTverberg.VertexFaces
import PaperLib.Geometry.Convex.Tverberg
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Tverberg's theorem for neighborly polytopes

A polytope is *`k`-neighborly* if every set of at most `k` vertices is the vertex set of a face
(`IsNeighborly`). For such polytopes Tverberg's theorem holds for affine maps with a condition on
the number of vertices instead of the dimension.

* `IsNeighborly.exists_disjoint_faces`: let `P` be a `(d + 1)`-neighborly polytope with at least
  `(r - 1) (d + 1) + 1` vertices. For every affine map `f` to `ℝ^d` there are `r` pairwise disjoint
  faces of `P` whose images under `f` have a common point (Proposition 4.1 of P. Soberón,
  S. Zerbib, *Improved Tverberg theorems for certain families of polytopes*, arXiv:2404.11533).
* `isNeighborly_cyclicPolytope`: cyclic polytopes of dimension at least `2 k` are `k`-neighborly.
* `exists_disjoint_faces_cyclicPolytope`: the theorem for cyclic polytopes of dimension at least
  `2 (d + 1)` (Corollary 4.2 of arXiv:2404.11533).

## The proof

By Tverberg's theorem the images of the vertices can be partitioned into `r` sets whose convex hulls
have a common point `z`. By Carathéodory's theorem `z` is in the convex hull of at most `d + 1`
points of each of these sets. The corresponding vertices span a face of `P`. The number `r ≥ 1` is
arbitrary.
-/

@[expose] public section

open Set TopComb.Polytope

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {k : ℕ}

/-- The polytope `P` is `k`-neighborly: the convex hull of every set of at most `k` vertices of `P`
is a face of `P`. -/
def IsNeighborly (P : Set E) (k : ℕ) : Prop :=
  ∀ S : Finset E, (S : Set E) ⊆ P.extremePoints ℝ → S.card ≤ k →
    Convex.IsFace P (convexHull ℝ (S : Set E))

/-- A point `y` in the convex hull of the image of a set `A` under an affine map to `ℝ^d` is in the
image of the convex hull of at most `d + 1` points of `A`. -/
theorem exists_finset_card_le_of_mem_convexHull_image {d : ℕ} (f : E →ᵃ[ℝ] (Fin d → ℝ)) {A : Set E}
    {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (f '' A)) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ S.card ≤ d + 1 ∧ y ∈ f '' convexHull ℝ (S : Set E) := by
  classical
  rw [convexHull_eq_union] at hy
  simp only [mem_iUnion] at hy
  obtain ⟨T, hT, hind, hyT⟩ := hy
  choose g hgA hgf using fun t : T => hT t.2
  have hfg : f '' (T.attach.image g : Finset E) = (T : Set (Fin d → ℝ)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (hgf t).symm ▸ t.2
    · exact fun hz => ⟨g ⟨z, hz⟩, Finset.mem_coe.mpr
        (Finset.mem_image_of_mem g (Finset.mem_attach T ⟨z, hz⟩)), hgf ⟨z, hz⟩⟩
  refine ⟨T.attach.image g, ?_, Finset.card_image_le.trans ?_, ?_⟩
  · intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hgA t
  · rw [Finset.card_attach]
    have h := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at h
    refine h.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans_eq ?_))
    simp
  · rwa [AffineMap.image_convexHull, hfg]

/-- **Tverberg's theorem for neighborly polytopes** (Proposition 4.1 of arXiv:2404.11533). Let `P`
be a `(d + 1)`-neighborly polytope with at least `(r - 1) (d + 1) + 1` vertices, `r ≥ 1`. For every
affine map `f` to `ℝ^d` there are `r` pairwise disjoint faces of `P` whose images under `f` have a
common point. -/
theorem IsNeighborly.exists_disjoint_faces {d r : ℕ} (hr : 1 ≤ r) (hP : Convex.IsPolytope P)
    (hk : IsNeighborly P (d + 1))
    (hcard : (r - 1) * (d + 1) + 1 ≤ (P.extremePoints ℝ).ncard) (f : E →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  have := hP.extremePoints_finite.fintype
  obtain ⟨A, hA, -, -, y, hy⟩ := Convex.tverberg_partition (E := Fin d → ℝ) hr
    (I := P.extremePoints ℝ) (by
      rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hcard) (fun v => f v)
  have h (i : Fin r) : ∃ S : Finset E, (S : Set E) ⊆ (↑) '' A i ∧ S.card ≤ d + 1 ∧
      y ∈ f '' convexHull ℝ (S : Set E) := by
    refine exists_finset_card_le_of_mem_convexHull_image f ?_
    rw [image_image]
    exact mem_iInter.mp hy i
  choose S hS hcardS hyS using h
  have hV (i : Fin r) : (S i : Set E) ⊆ P.extremePoints ℝ := (hS i).trans (by
    rintro _ ⟨v, -, rfl⟩
    exact v.2)
  have hF (i : Fin r) := hk (S i) (hV i) (hcardS i)
  refine ⟨fun i => convexHull ℝ (S i : Set E), hF, fun i j hij => ?_, y, hyS⟩
  refine disjoint_convexHull_of_isFace hP (hV i) (hV j) (hF i) (hF j) ?_
  exact ((disjoint_image_iff Subtype.val_injective).mpr (hA hij)).mono (hS i) (hS j)

/-! ### Cyclic polytopes -/

/-- The cyclic polytope `C_D(N + 1)`: the convex hull of the points `(s, s², …, s^D)` of the moment
curve with the parameters `s = t₀, …, t_N`. -/
def cyclicPolytope {N : ℕ} (D : ℕ) (t : Fin (N + 1) → ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  convexHull ℝ (range (cyclicPts D t))

theorem isPolytope_cyclicPolytope {N : ℕ} (D : ℕ) (t : Fin (N + 1) → ℝ) :
    Convex.IsPolytope (cyclicPolytope D t) :=
  ⟨(finite_range (cyclicPts D t)).toFinset, by rw [Finite.coe_toFinset, cyclicPolytope]⟩

/-- In dimension at least `2 k` any `k` vertices of a cyclic polytope span a face. -/
theorem isFace_convexHull_cyclicPts {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 2 * k ≤ D) {σ : Finset (Fin (N + 1))} (hσ : σ.card ≤ k) :
    Convex.IsFace (cyclicPolytope D t) (convexHull ℝ (cyclicPts D t '' σ)) := by
  classical
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, image_empty, convexHull_empty]
    exact Convex.isFace_empty _
  by_cases hu : σ = Finset.univ
  · rw [hu, Finset.coe_univ, image_univ]
    exact Convex.isFace_self _
  have hN : 1 ≤ N := by
    by_contra hN
    obtain rfl : N = 0 := by omega
    obtain ⟨a, ha⟩ := hne
    exact hu (Finset.eq_univ_of_forall fun b => (Fin.ext (by omega) : a = b) ▸ ha)
  obtain ⟨ρ, hρσ, -, q, hdeg, hpos, hzero⟩ := exists_stable_poly ht hN σ hu
  have hcard := Finset.card_le_card hρσ
  have hnu : ∃ v, v ∉ σ := by
    by_contra! h
    exact hu (Finset.eq_univ_of_forall h)
  obtain ⟨ℓ, -, c, hc⟩ :=
    isExactFace_cyclicPts_of_poly (D := D) (by omega) hpos hzero hne hnu
  exact isFace_convexHull_image hne ℓ (fun v => (hc v).1) fun v => (hc v).2

theorem cyclicPts_injective {N D : ℕ} (hD : 1 ≤ D) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    Function.Injective (cyclicPts D t) := fun u v h => ht.injective (by
  simpa [cyclicPts] using congrArg (fun x : EuclideanSpace ℝ (Fin D) => x ⟨0, hD⟩) h)

/-- The vertices of a cyclic polytope of dimension at least two are the chosen points of the moment
curve. -/
theorem extremePoints_cyclicPolytope {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 2 ≤ D) : (cyclicPolytope D t).extremePoints ℝ = range (cyclicPts D t) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨v, rfl⟩
  rw [← Polytopes.isFace_singleton_iff (isPolytope_cyclicPolytope D t)]
  have h := isFace_convexHull_cyclicPts ht (k := 1) hD (σ := {v}) (by simp)
  rwa [Finset.coe_singleton, image_singleton, convexHull_singleton] at h

theorem ncard_extremePoints_cyclicPolytope {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 2 ≤ D) : ((cyclicPolytope D t).extremePoints ℝ).ncard = N + 1 := by
  rw [extremePoints_cyclicPolytope ht hD, ← image_univ,
    ncard_image_of_injective _ (cyclicPts_injective (by omega) ht), ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Cyclic polytopes of dimension at least `2 k` are `k`-neighborly** (Gale). -/
theorem isNeighborly_cyclicPolytope {N D : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (hD : 2 * k ≤ D) : IsNeighborly (cyclicPolytope D t) k := by
  classical
  intro S hS hcard
  obtain ⟨σ, hσ⟩ : ∃ σ : Finset (Fin (N + 1)), σ.card ≤ k ∧ cyclicPts D t '' σ = S := by
    obtain ⟨σ, -, hσ⟩ := Finset.subset_set_image_iff.mp
      (hS.trans (extremePoints_convexHull_subset.trans_eq image_univ.symm))
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp⟩
    have hk : 1 ≤ k := le_trans (Finset.card_pos.mpr hne) hcard
    refine ⟨σ, ?_, by rw [← hσ, Finset.coe_image]⟩
    rwa [← Finset.card_image_of_injective σ (cyclicPts_injective (D := D) (by omega) ht), hσ]
  rw [← hσ.2]
  exact isFace_convexHull_cyclicPts ht hD hσ.1

/-- **Tverberg's theorem for cyclic polytopes** (Corollary 4.2 of arXiv:2404.11533). Let `P` be the
cyclic polytope with `N + 1 ≥ (r - 1) (d + 1) + 1` vertices on the moment curve in dimension
`D ≥ 2 (d + 1)`. For every affine map `f` to `ℝ^d` there are `r` pairwise disjoint faces of `P`
whose images under `f` have a common point. -/
theorem exists_disjoint_faces_cyclicPolytope {d r N D : ℕ} (hr : 1 ≤ r) (hD : 2 * (d + 1) ≤ D)
    (hN : (r - 1) * (d + 1) + 1 ≤ N + 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (f : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] (Fin d → ℝ)) :
    ∃ F : Fin r → Set (EuclideanSpace ℝ (Fin D)),
      (∀ i, Convex.IsFace (cyclicPolytope D t) (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  (isNeighborly_cyclicPolytope ht hD).exists_disjoint_faces hr (isPolytope_cyclicPolytope D t)
    (by rwa [ncard_extremePoints_cyclicPolytope ht (by omega)]) f

end TopComb.PolytopeTverberg
