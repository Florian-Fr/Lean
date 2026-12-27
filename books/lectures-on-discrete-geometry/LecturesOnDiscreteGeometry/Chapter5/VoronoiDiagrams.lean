module

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TopComb.PowerDiagrams.Cells
public import TopComb.Subdivisions.Lawson

/-!
# Chapter 5: Voronoi diagrams and Delaunay triangulations

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.7, pp. 115 and 120–121.

A family `p` of points is indexed by a finite type. A `Subdivision p` of the convex hull of the
points is given by its cells, which are sets of indices, and it is a triangulation if the points of
every cell are affinely independent. -/

public section

open Set TopComb TopComb.PowerDiagrams TopComb.Subdivisions TopComb.Subdivisions.Subdivision

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} [Fintype ι]

/-- **The Voronoi diagram** (p. 115). The region of `p_i` consists of the points `x` with
`dist x p_i ≤ dist x p_j` for all `j`. The regions cover the space, and for different points their
interiors are disjoint. -/
theorem page_115_voronoi_diagram [Nonempty ι] {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ i, voronoiRegion p i = {x | ∀ j, dist x (p i) ≤ dist x (p j)}) ∧
      ⋃ i, voronoiRegion p i = univ ∧ (Function.Injective p → ∀ i j, i ≠ j →
        Disjoint (interior (voronoiRegion p i)) (interior (voronoiRegion p j))) := by
  have h : ∀ i, voronoiRegion p i = powerCell p (fun _ => 0) i := fun i => by
    ext x
    rw [mem_powerCell]
    refine forall_congr' fun j => ?_
    simp only [sub_zero]
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).symm
  refine ⟨fun _ => rfl, ?_, fun hp i j hij => ?_⟩
  · simp only [h]
    exact iUnion_powerCell
  · rw [h, h]
    exact disjoint_interior_powerCell hp hij

/-- **The Delaunay triangulation** (p. 120). The cells of the Delaunay subdivision are the sets `C`
of points such that some ball has the points of `C` on its boundary and all other points outside. It
is dual to the Voronoi diagram: `C` is a cell if and only if some point `x` lies exactly in the
regions of the points of `C`. If all sets of at most `d + 1` points are affinely independent and no
`d + 2` points lie on a sphere, then it is a triangulation. -/
theorem page_120_delaunay {d : ℕ} (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ C, C ∈ (delaunaySubdivision p).cells ↔ C.Nonempty ∧
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), (∀ i, r ≤ dist (p i) c) ∧
        ∀ i, i ∈ C ↔ dist (p i) c = r) ∧
    (∀ C, C ∈ (delaunaySubdivision p).cells ↔ C.Nonempty ∧
      ∃ x, ∀ i, i ∈ C ↔ x ∈ voronoiRegion p i) ∧
    ((∀ C : Finset ι, C.card ≤ d + 1 → AffineIndependent ℝ fun i : C => p i) →
      (∀ C : Finset ι, C.card = d + 2 → ¬ EuclideanGeometry.Cospherical (p '' C)) →
      (delaunaySubdivision p).IsTriangulation) := by
  refine ⟨fun C => mem_delaunaySubdivision_iff, fun C => mem_delaunaySubdivision_iff.trans
    (and_congr_right fun hne => ⟨?_, ?_⟩), fun h1 h2 C hC => h1 C ?_⟩
  · rintro ⟨c, r, hr, h⟩
    obtain ⟨k, hk⟩ := hne
    refine ⟨c, fun i => (h i).trans ⟨fun hi j => ?_, fun hi => ?_⟩⟩
    · rw [dist_comm c, dist_comm c, hi]
      exact hr j
    · have := hi k
      rw [dist_comm c, dist_comm c, (h k).1 hk] at this
      exact this.antisymm (hr i)
  · rintro ⟨x, h⟩
    obtain ⟨k, hk⟩ := hne
    refine ⟨x, dist (p k) x, fun i => ?_, fun i => (h i).trans ⟨fun hi => ?_, fun hi j => ?_⟩⟩
    · simpa only [dist_comm x] using (h k).1 hk i
    · have h3 := hi k
      have h4 := (h k).1 hk i
      rw [dist_comm x, dist_comm x] at h3 h4
      exact h3.antisymm h4
    · have h4 := (h k).1 hk j
      rw [dist_comm x, dist_comm x] at h4 ⊢
      rwa [hi]
  · obtain ⟨-, c, r, -, h⟩ := mem_delaunaySubdivision_iff.1 hC
    by_contra hlt
    obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (n := d + 2) (s := C) (by omega)
    refine h2 D hcard ⟨c, r, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (h i).1 (hD hi)

/-- **Local flips** (p. 121). Let `p` be a finite family of different points in the plane that do
not lie on a line and of which no four lie on a circle. For a triangulation `T` let `T.interpolation
h` be the function that interpolates the values `h_i = ‖p_i‖ ^ 2` linearly on the triangles of `T`.
A flip is improving if this function decreases. Every triangulation with all points as vertices
other than the Delaunay triangulation admits an improving flip to such a triangulation, and there is
no infinite sequence of improving flips. So every sequence of improving flips ends with the Delaunay
triangulation. -/
theorem page_121_local_flips {p : ι → EuclideanSpace ℝ (Fin 2)} (hp : Function.Injective p)
    (hspan : affineSpan ℝ (range p) = ⊤)
    (h4 : ∀ C : Finset ι, C.card = 4 → ¬ EuclideanGeometry.Cospherical (p '' C)) :
    (delaunaySubdivision p).IsTriangulation ∧
    (∀ T : Subdivision p, T.IsTriangulation → (∀ i, {i} ∈ T.cells) → T ≠ delaunaySubdivision p →
      ∃ T' : Subdivision p, IsFlip T T' ∧ T'.IsTriangulation ∧ (∀ i, {i} ∈ T'.cells) ∧
        (∀ x ∈ convexHull ℝ (range p), T'.interpolation (fun i => ‖p i‖ ^ 2) x ≤
          T.interpolation (fun i => ‖p i‖ ^ 2) x) ∧
        ∃ x ∈ convexHull ℝ (range p), T'.interpolation (fun i => ‖p i‖ ^ 2) x <
          T.interpolation (fun i => ‖p i‖ ^ 2) x) ∧
    ¬ ∃ T : ℕ → Subdivision p, ∀ n, IsFlip (T n) (T (n + 1)) ∧
      (∀ x ∈ convexHull ℝ (range p), (T (n + 1)).interpolation (fun i => ‖p i‖ ^ 2) x ≤
        (T n).interpolation (fun i => ‖p i‖ ^ 2) x) ∧
      ∃ x ∈ convexHull ℝ (range p), (T (n + 1)).interpolation (fun i => ‖p i‖ ^ 2) x <
        (T n).interpolation (fun i => ‖p i‖ ^ 2) x := by
  classical
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hD : (delaunaySubdivision p).IsTriangulation := by
    intro C hC
    obtain ⟨-, c, r, -, h⟩ := mem_delaunaySubdivision_iff.1 hC
    have hs : EuclideanGeometry.Cospherical (p '' C) :=
      ⟨c, r, by rintro _ ⟨i, hi, rfl⟩; exact (h i).1 hi⟩
    have hC3 : C.card ≤ 3 := by
      by_contra hlt
      obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (n := 4) (s := C) (by omega)
      exact h4 D hcard (hs.subset (image_mono hD))
    rcases hC3.lt_or_eq with hC2 | hC3
    · rcases (show C.card ≤ 1 ∨ C.card = 2 by omega) with h1 | h2
      · have := Fintype.card_le_one_iff_subsingleton.1 ((Fintype.card_coe C).trans_le h1)
        exact affineIndependent_of_subsingleton ℝ _
      · let e := (C.equivFinOfCardEq h2).symm
        rw [← affineIndependent_equiv e]
        have h3 := affineIndependent_of_ne ℝ (hp.ne (Subtype.coe_injective.ne
          (e.injective.ne (by decide : (0 : Fin 2) ≠ 1))))
        convert h3 using 1
        ext i : 1
        fin_cases i <;> rfl
    · let e := (C.equivFinOfCardEq hC3).symm
      rw [← affineIndependent_equiv e]
      refine hs.affineIndependent ?_ (hp.comp (Subtype.coe_injective.comp e.injective))
      rintro _ ⟨i, rfl⟩
      exact ⟨_, (e i).2, rfl⟩
  refine ⟨hD, fun T hT hfull hne => ?_, ?_⟩
  · have hl : ¬ T.IsLocallyRegular fun i => ‖p i‖ ^ 2 := fun hl => hne <|
      hD.eq_of_le (le_regularSubdivision_of_isLocallyRegular hd hspan hT hfull hl)
    obtain ⟨T', h1, h2, h3, h5⟩ := exists_isFlip_of_not_isLocallyRegular hd hT
      (singleton_mem_delaunaySubdivision hp) hl
    refine ⟨T', h1, ?_, fun i => h2 i (hfull i), h3, h5⟩
    obtain ⟨S, z, hS, -, rfl⟩ := h1
    exact hS.neg.isTriangulation_refineBy
  · rintro ⟨T, hT⟩
    have hmono : ∀ m n, m ≤ n → ∀ x ∈ convexHull ℝ (range p),
        (T n).interpolation (fun i => ‖p i‖ ^ 2) x ≤
          (T m).interpolation (fun i => ‖p i‖ ^ 2) x := by
      intro m n hmn x hx
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih => exact ((hT n).2.1 x hx).trans ih
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite T
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
    obtain ⟨x, hx, hx'⟩ := (hT m).2.2
    have := hmono (m + 1) n hlt x hx
    rw [← h] at this
    exact absurd hx' (not_lt.2 this)

end LecturesOnDiscreteGeometry
