module

public import TopComb.Polytopes.CentrallySymmetricCrosspolytopes
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.SimplicialForms
public import TopComb.Polytopes.ZeroOnePolytopes

/-!
# Simplicial 0/1-polytopes

A simplicial 0/1-polytope of dimension `d ≥ 1` in `ℝᵈ` has at most `2 d` vertices. In the case of
equality each of the hyperplanes `x i = 0` and `x i = 1` contains exactly `d` vertices, and they
span a facet. Then the point `(1/2, …, 1/2)` is the barycenter of the vertices and an interior
point, and the polytope is a crosspolytope if and only if `1 - v` is a vertex for every vertex `v`.

* `TopComb.Polytopes.IsZeroOnePolytope.ncard_extremePoints_le`: **the bound**.
* `TopComb.Polytopes.IsZeroOnePolytope.coordinate_faces`: the case of equality.
* `TopComb.Polytopes.IsZeroOnePolytope.barycenter_eq`,
  `TopComb.Polytopes.IsZeroOnePolytope.half_mem_interior`: the barycenter.
* `TopComb.Polytopes.IsZeroOnePolytope.not_adj_antipode`: two opposite vertices are not adjacent.
* `TopComb.Polytopes.IsZeroOnePolytope.affinelyIsomorphic_crosspolytope_iff_antipode`: the
  characterization of the crosspolytopes.
* `TopComb.Polytopes.extremePoints_convexHull_of_zeroOne`: all points of a set of 0/1-vectors are
  vertices of its convex hull.

## References

* V. Kaibel, S. Pokutta, *A Counterexample to Ziegler's Cross-Polytope Conjecture for Simplicial
  0/1-Polytopes*, arXiv:2606.31640, Section 2.
* G. M. Ziegler, *Lectures on 0/1-polytopes*, in: Polytopes — Combinatorics and Computation, DMV
  Seminar 29, Birkhäuser, 2000, 1–41.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

/-- **All points of a set of 0/1-vectors are vertices** of its convex hull. -/
theorem extremePoints_convexHull_of_zeroOne {d : ℕ} {V : Set (Fin d → ℝ)}
    (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) : (convexHull ℝ V).extremePoints ℝ = V := by
  refine extremePoints_convexHull_subset.antisymm fun v hv => ?_
  have h1 : V ⊆ Icc 0 1 := fun w hw =>
    (mem_extremePoints_unitCube_iff.2 (hV w hw)).1
  exact inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_min h1 (convex_Icc 0 1))
    ⟨subset_convexHull ℝ V hv, mem_extremePoints_unitCube_iff.2 (hV v hv)⟩

namespace IsZeroOnePolytope

variable {d : ℕ} {P : Set (Fin d → ℝ)}

/-- The face of a full-dimensional 0/1-polytope in a coordinate hyperplane is a proper face. -/
theorem sep_ne (hd : affineDim P = d) {i : Fin d} {a : ℝ} :
    {x ∈ P | x i = a} ≠ P := by
  intro h
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := i.2
    simp at hd
    omega
  have h1 : affineSpan ℝ P = ⊤ := by
    rw [affineSpan_eq_top_iff hne, Module.finrank_fin_fun, hd]
  have h2 (x : Fin d → ℝ) : LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i x = a :=
    eq_of_mem_affineSpan (F := P) (fun y hy => by
      rw [← h] at hy
      exact hy.2) (h1 ▸ AffineSubspace.mem_top ℝ _ x)
  have h3 := h2 (fun _ => a + 1)
  simp at h3

/-- The vertices with a given `i`-th coordinate are the vertices of a face. -/
theorem extremePoints_sep (hP : IsZeroOnePolytope P) (i : Fin d) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    ({x ∈ P | x i = a}).extremePoints ℝ = {v ∈ P.extremePoints ℝ | v i = a} := by
  rw [(hP.isFace_sep (isFace_self P) i ha).extremePoints_eq]
  ext v
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

/-- The faces of a simplicial 0/1-polytope in the coordinate hyperplanes have at most `d`
vertices. -/
theorem ncard_sep_le (hP : IsZeroOnePolytope P) (hs : IsSimplicial P) (hd : affineDim P = d)
    (i : Fin d) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    faceRank {x ∈ P | x i = a} ≤ d ∧
      {v ∈ P.extremePoints ℝ | v i = a}.ncard = faceRank {x ∈ P | x i = a} := by
  have hF := hP.isFace_sep (isFace_self P) i ha
  have hsF := (isSimplicial_iff_isSimplex hP.isPolytope).1 hs _ hF (sep_ne hd)
  have h1 := faceRank_lt hP.isPolytope (F := ⟨_, hF⟩) (G := ⟨P, isFace_self P⟩)
    (lt_of_le_of_ne hF.subset fun h => sep_ne hd (congrArg Subtype.val h))
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have := i.2
    simp at hd
    omega
  rw [faceRank_of_nonempty hne, hd] at h1
  refine ⟨Nat.lt_succ_iff.1 h1, ?_⟩
  rw [← hP.extremePoints_sep i ha, (isSimplex_iff_ncard_extremePoints hsF.isPolytope).1 hsF]

/-- The vertices with the `i`-th coordinate `0` and those with the `i`-th coordinate `1`. -/
theorem ncard_extremePoints_eq_add (hP : IsZeroOnePolytope P) (i : Fin d) :
    (P.extremePoints ℝ).ncard = {v ∈ P.extremePoints ℝ | v i = 0}.ncard +
      {v ∈ P.extremePoints ℝ | v i = 1}.ncard := by
  have hfin := hP.isPolytope.extremePoints_finite
  rw [← ncard_union_eq _ (hfin.subset (sep_subset _ _)) (hfin.subset (sep_subset _ _))]
  · congr 1
    ext v
    exact ⟨fun hv => (hP.apply_eq hv i).imp (fun h => ⟨hv, h⟩) fun h => ⟨hv, h⟩,
      fun hv => hv.elim And.left And.left⟩
  · rw [Set.disjoint_left]
    rintro v ⟨-, h0⟩ ⟨-, h1⟩
    rw [h0] at h1
    exact zero_ne_one h1

/-- **The number of vertices of a simplicial 0/1-polytope** of dimension `d ≥ 1` in `ℝᵈ` is at most
`2 d` (G. M. Ziegler). Proposition 2.1 of arXiv:2606.31640; there the condition `d ≥ 1` is implicit,
and the polytope is described as a polytope in the cube. -/
theorem ncard_extremePoints_le (hP : IsZeroOnePolytope P) (hs : IsSimplicial P)
    (hd : affineDim P = d) (hd1 : 1 ≤ d) : (P.extremePoints ℝ).ncard ≤ 2 * d := by
  have h0 := hP.ncard_sep_le hs hd ⟨0, hd1⟩ (Or.inl rfl)
  have h1 := hP.ncard_sep_le hs hd ⟨0, hd1⟩ (Or.inr rfl)
  rw [hP.ncard_extremePoints_eq_add ⟨0, hd1⟩]
  omega

/-- **The case of equality**: if a simplicial 0/1-polytope of dimension `d` in `ℝᵈ` has `2 d`
vertices, then every hyperplane `x i = 0` or `x i = 1` contains exactly `d` vertices, and its
intersection with the polytope is a facet and a simplex of dimension `d - 1`. Proposition 2.1 of
arXiv:2606.31640. -/
theorem coordinate_faces (hP : IsZeroOnePolytope P) (hs : IsSimplicial P)
    (hd : affineDim P = d) (hn : (P.extremePoints ℝ).ncard = 2 * d) (i : Fin d) {a : ℝ}
    (ha : a = 0 ∨ a = 1) :
    {v ∈ P.extremePoints ℝ | v i = a}.ncard = d ∧ IsSimplex {x ∈ P | x i = a} ∧
      affineDim {x ∈ P | x i = a} + 1 = d ∧ IsFacet P {x ∈ P | x i = a} := by
  have h0 := hP.ncard_sep_le hs hd i (Or.inl rfl)
  have h1 := hP.ncard_sep_le hs hd i (Or.inr rfl)
  have h2 := hP.ncard_extremePoints_eq_add i
  have h3 : {v ∈ P.extremePoints ℝ | v i = a}.ncard = d := by
    rcases ha with rfl | rfl <;> omega
  have hF := hP.isFace_sep (isFace_self P) i ha
  have h4 := (hP.ncard_sep_le hs hd i ha).2
  have hi := i.2
  have hne : ({x ∈ P | x i = a}).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← faceRank_eq_zero_iff]
    omega
  rw [faceRank_of_nonempty hne] at h4
  have h5 : affineDim {x ∈ P | x i = a} + 1 = d := by omega
  exact ⟨h3, (isSimplicial_iff_isSimplex hP.isPolytope).1 hs _ hF (sep_ne hd), h5,
    hF, hne, sep_ne hd, by rw [hd]; exact h5⟩

/-- **The barycenter of the vertices** of a simplicial 0/1-polytope of dimension `d` with `2 d`
vertices is the point `(1/2, …, 1/2)`. Section 2 of arXiv:2606.31640. -/
theorem barycenter_eq (hP : IsZeroOnePolytope P) (hs : IsSimplicial P) (hd : affineDim P = d)
    (hn : (P.extremePoints ℝ).ncard = 2 * d) [Fintype (P.extremePoints ℝ)] :
    (1 / (2 * d) : ℝ) • ∑ v : P.extremePoints ℝ, (v : Fin d → ℝ) = fun _ => 1 / 2 := by
  classical
  ext i
  have hi : (d : ℝ) ≠ 0 := by
    have := i.2
    exact_mod_cast (by omega : d ≠ 0)
  have h1 := (hP.coordinate_faces hs hd hn i (Or.inr rfl)).1
  have h2 : ∑ v : P.extremePoints ℝ, (v : Fin d → ℝ) i = d := by
    have h3 (v : P.extremePoints ℝ) :
        (v : Fin d → ℝ) i = if (v : Fin d → ℝ) i = 1 then 1 else 0 := by
      rcases hP.apply_eq v.2 i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_boole]
    have h4 : {v ∈ P.extremePoints ℝ | v i = 1} = Subtype.val ''
        ((Finset.univ.filter fun v : P.extremePoints ℝ => (v : Fin d → ℝ) i = 1 :
          Finset (P.extremePoints ℝ)) : Set (P.extremePoints ℝ)) := by
      ext v
      simp [and_comm]
    rw [h4, ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset] at h1
    exact_mod_cast h1
  rw [Pi.smul_apply, Finset.sum_apply, h2, smul_eq_mul]
  field_simp

/-- **The center of the cube is an interior point** of a simplicial 0/1-polytope of dimension
`d ≥ 1` with `2 d` vertices. Section 2 of arXiv:2606.31640. -/
theorem half_mem_interior (hP : IsZeroOnePolytope P) (hs : IsSimplicial P) (hd : affineDim P = d)
    (hd1 : 1 ≤ d) (hn : (P.extremePoints ℝ).ncard = 2 * d) :
    (fun _ => 1 / 2 : Fin d → ℝ) ∈ interior P := by
  have hne : P.Nonempty := nonempty_of_ncard_ne_zero (s := P.extremePoints ℝ) (by omega) |>.mono
    extremePoints_subset
  have := hP.isPolytope.extremePoints_finite.fintype
  have h1 := barycenter_vertices_mem_intrinsicInterior hP.isPolytope hne
  have h2 : (Fintype.card (P.extremePoints ℝ) : ℝ) = 2 * d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hn]
    push_cast
    rfl
  rwa [h2, hP.barycenter_eq hs hd hn, intrinsicInterior_eq_interior
    ((affineSpan_eq_top_iff hne).2 (by rw [Module.finrank_fin_fun, hd]))] at h1

/-- Two opposite vertices of a simplicial 0/1-polytope of dimension `d` with `2 d` vertices lie in
no common proper face. -/
theorem eq_of_antipode_mem (hP : IsZeroOnePolytope P) (hs : IsSimplicial P) (hd : affineDim P = d)
    (hd1 : 1 ≤ d) (hn : (P.extremePoints ℝ).ncard = 2 * d) {F : Set (Fin d → ℝ)}
    (hF : IsFace P F) {v : Fin d → ℝ} (hv : v ∈ F) (hv' : 1 - v ∈ F) : F = P := by
  have h1 := hP.half_mem_interior hs hd hd1 hn
  have h2 : (fun _ => 1 / 2 : Fin d → ℝ) ∈ F := by
    have h3 := hF.convex hP.isPolytope.convex hv hv' (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    convert h3 using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
    ring
  have key : _ ∈ intrinsicInterior ℝ P ↔ ∀ F, IsFace P F → _ ∈ F → F = P :=
    (tfae_mem_intrinsicInterior hP.isPolytope (interior_subset h1) rfl).out 1 2
  exact key.1 (interior_subset_intrinsicInterior h1) F hF h2

/-- **Opposite vertices are not adjacent**: if `v` and `1 - v` are vertices of a simplicial
0/1-polytope of dimension `d ≥ 2` with `2 d` vertices, then the segment between them is not an edge.
Section 2 of arXiv:2606.31640. -/
theorem not_adj_antipode (hP : IsZeroOnePolytope P) (hs : IsSimplicial P) (hd : affineDim P = d)
    (hd2 : 2 ≤ d) (hn : (P.extremePoints ℝ).ncard = 2 * d) {u v : P.extremePoints ℝ}
    (huv : (v : Fin d → ℝ) = 1 - (u : Fin d → ℝ)) : ¬(graph P).Adj u v := by
  intro h
  rw [graph_adj] at h
  have h1 := hP.eq_of_antipode_mem hs hd (by omega) hn h.2 (left_mem_segment ℝ _ _)
    (huv ▸ right_mem_segment ℝ _ _)
  have h2 := affineDim_segment fun h' => h.1 (Subtype.ext h')
  rw [h1, hd] at h2
  omega

/-- A 0/1-polytope with the center `(1/2, …, 1/2)` is one whose vertices come in pairs `v`,
`1 - v`. -/
theorem isCenter_half_iff (hP : IsZeroOnePolytope P) :
    IsCenter P (fun _ => 1 / 2) ↔ ∀ v ∈ P.extremePoints ℝ, 1 - v ∈ P.extremePoints ℝ := by
  have h1 : ((fun _ => 1 / 2) + fun _ => 1 / 2 : Fin d → ℝ) = 1 := by
    ext i
    simp only [Pi.add_apply, Pi.one_apply]
    norm_num
  constructor
  · intro h v hv
    rw [← h1]
    exact h.sub_mem_extremePoints hv
  · intro h
    rw [hP.isPolytope.convexHull_extremePoints]
    refine IsCenter.convexHull (isCenter_iff.2 fun v hv => ?_)
    rw [h1]
    exact h v hv

/-- **Central symmetry in the case of equality**: a simplicial 0/1-polytope of dimension `d` with
`2 d` vertices is centrally symmetric if and only if its set of vertices is closed under the map
`v ↦ 1 - v`. -/
theorem isCentrallySymmetric_iff_antipode (hP : IsZeroOnePolytope P) (hs : IsSimplicial P)
    (hd : affineDim P = d) (hn : (P.extremePoints ℝ).ncard = 2 * d) :
    IsCentrallySymmetric P ↔ ∀ v ∈ P.extremePoints ℝ, 1 - v ∈ P.extremePoints ℝ := by
  rw [← hP.isCenter_half_iff]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, h⟩⟩
  have hfin := hP.isPolytope.extremePoints_finite.fintype
  suffices h : c = fun _ => 1 / 2 from h ▸ hc
  ext i
  have hi : (d : ℝ) ≠ 0 := by
    have := i.2
    exact_mod_cast (by omega : d ≠ 0)
  -- the barycenter is invariant under the reflection
  have h1 : ∑ v : P.extremePoints ℝ, (v : Fin d → ℝ) =
      ∑ v : P.extremePoints ℝ, (c + c - (v : Fin d → ℝ)) := by
    let e : P.extremePoints ℝ ≃ P.extremePoints ℝ :=
      { toFun v := ⟨_, hc.sub_mem_extremePoints v.2⟩
        invFun v := ⟨_, hc.sub_mem_extremePoints v.2⟩
        left_inv v := Subtype.ext (sub_sub_cancel _ _)
        right_inv v := Subtype.ext (sub_sub_cancel _ _) }
    exact (e.sum_comp fun v => (v : Fin d → ℝ)).symm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, hn] at h1
  have h2 := congrFun (hP.barycenter_eq hs hd hn) i
  have h3 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.add_apply,
    Pi.natCast_apply] at h2 h3
  push_cast at h3
  field_simp at h2
  have h4 : (d : ℝ) * (4 * c i - 2) = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_left hi
  linarith

/-- **The two forms of the question of Ziegler are equivalent**: a simplicial 0/1-polytope of
dimension `d ≥ 1` with `2 d` vertices is affinely isomorphic to the crosspolytope if and only if its
set of vertices is closed under the map `v ↦ 1 - v`. Question 1.1 of arXiv:2606.31640. -/
theorem affinelyIsomorphic_crosspolytope_iff_antipode (hP : IsZeroOnePolytope P)
    (hs : IsSimplicial P) (hd : affineDim P = d) (hd1 : 1 ≤ d)
    (hn : (P.extremePoints ℝ).ncard = 2 * d) :
    AffinelyIsomorphic (crosspolytope d) P ↔
      ∀ v ∈ P.extremePoints ℝ, 1 - v ∈ P.extremePoints ℝ := by
  rw [← hP.isCentrallySymmetric_iff_antipode hs hd hn]
  have h := affinelyIsomorphic_crosspolytope_iff hP.isPolytope (by omega)
  rw [hd] at h
  rw [h]
  exact and_iff_left hn

end IsZeroOnePolytope

end TopComb.Polytopes
