module

public import TopComb.Polytopes.CubeShellings
public import TopComb.Polytopes.LineShellingExistence
public import TopComb.Polytopes.SimplexFaces

/-!
# Shellings of the boundaries of cubes and simplices

* `TopComb.Polytopes.cubeFaceOrderIso n`: the face lattice of the cube `[-1, 1]ⁿ` is the poset of
  the sign vectors with an additional least element.
* `TopComb.Polytopes.isShelling_boundary_cube`: **every order of the facets of a cube in which the
  first and the last facet are opposite is a shelling of the boundary.**
* `TopComb.Polytopes.exists_isShelling_boundary_cube_append`: cubes are extendably shellable.
* `TopComb.Polytopes.IsSimplex.isShelling_boundary`: **every order of the facets of a simplex is a
  shelling of the boundary.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 8.2 and Exercise 8.1.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytope

namespace TopComb.Polytopes

variable {n : ℕ}

theorem ofPoint_center (F : CubeFace n) : CubeFace.ofPoint F.center = F := funext fun j => by
  have h : ∀ s : SignType, (if |(s : ℝ)| < 1 then 0 else SignType.sign (s : ℝ)) = s := by
    intro s
    cases s <;> simp
  exact h (F j)

theorem toSet_subset_toSet_iff {F G : CubeFace n} : F.toSet ⊆ G.toSet ↔ F ≤ G := by
  refine ⟨fun h => ?_, CubeFace.toSet_mono⟩
  have h1 := h F.center_mem_toSet
  rw [← CubeFace.ofPoint_le_iff h1.1, ofPoint_center] at h1
  exact h1

/-- The face of the cube that belongs to a sign vector; the empty face for `⊥`. -/
def cubeFaceToFace (n : ℕ) : WithBot (CubeFace n) → FaceLattice (cube n)
  | ⊥ => ⊥
  | (F : CubeFace n) => ⟨F.toSet, F.isFace_toSet⟩

theorem cubeFaceToFace_coe (F : CubeFace n) : (cubeFaceToFace n F).1 = F.toSet := rfl

/-- **The face lattice of the cube.** -/
noncomputable def cubeFaceOrderIso (n : ℕ) : WithBot (CubeFace n) ≃o FaceLattice (cube n) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (cubeFaceToFace n) (by
    intro a b
    induction a with
    | bot => exact iff_of_true (bot_le (α := FaceLattice (cube n))) bot_le
    | coe F =>
      induction b with
      | bot =>
        refine iff_of_false (fun h => ?_) fun h => WithBot.coe_ne_bot (le_bot_iff.1 h)
        obtain ⟨x, hx⟩ := F.toSet_nonempty
        exact (h hx : x ∈ (∅ : Set (Fin n → ℝ)))
      | coe G => exact toSet_subset_toSet_iff.trans WithBot.coe_le_coe.symm)) (by
    intro A
    rcases A.1.eq_empty_or_nonempty with hA | hA
    · exact ⟨⊥, Subtype.ext hA.symm⟩
    · have hP := isPolytope_cube n
      obtain ⟨x, hx⟩ := hA.intrinsicInterior (A.2.convex hP.convex)
      have hxA := intrinsicInterior_subset hx
      refine ⟨(CubeFace.ofPoint x : CubeFace n), Subtype.ext (Subset.antisymm
        (CubeFace.toSet_ofPoint_subset ((hP.isFace_iff_isExtreme (A.2.convex hP.convex)).1 A.2)
          hxA) ?_)⟩
      exact (mem_iff_le_of_mem_intrinsicInterior hP (F := cubeFaceToFace n (CubeFace.ofPoint x))
        hx).1 (CubeFace.mem_toSet_ofPoint (A.2.subset hxA)))

theorem cubeFaceOrderIso_coe (F : CubeFace n) : (cubeFaceOrderIso n F).1 = F.toSet := rfl

theorem cubeFaceOrderIso_top : cubeFaceOrderIso n ((⊤ : CubeFace n) : WithBot (CubeFace n)) = ⊤ :=
  Subtype.ext (by
    rw [cubeFaceOrderIso_coe]
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => (hj rfl).elim⟩⟩)

/-- The facet of the cube given by `x j = s`. -/
theorem cubeFaceOrderIso_cubeFacet {j : Fin n} {s : SignType} (hs : s ≠ 0) :
    (cubeFaceOrderIso n (cubeFacet ⊤ j s)).1 = {x ∈ cube n | x j = s} := by
  rw [cubeFacet, cubeFaceOrderIso_coe]
  ext x
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h k hk => ?_⟩
  · have := h j (by rwa [fixCoord_self])
    rwa [fixCoord_self] at this
  · by_cases hkj : k = j
    · subst hkj
      rw [fixCoord_self]
      exact h
    · rw [fixCoord_of_ne hkj] at hk
      exact (hk rfl).elim

theorem covBy_top_cubeFaceOrderIso_iff {a : WithBot (CubeFace n)} :
    cubeFaceOrderIso n a ⋖ ⊤ ↔ a ⋖ ((⊤ : CubeFace n) : WithBot (CubeFace n)) := by
  rw [← cubeFaceOrderIso_top]
  exact apply_covBy_apply_iff (cubeFaceOrderIso n)

/-- **The facets of a cube** of dimension at least one are the sets `{x ∈ cube n | x j = s}` for the
coordinates `j` and the signs `s = ±1`. -/
theorem covBy_top_cube_iff (hn : 1 ≤ n) {A : FaceLattice (cube n)} :
    A ⋖ ⊤ ↔ ∃ (j : Fin n) (s : SignType), s ≠ 0 ∧ A.1 = {x ∈ cube n | x j = s} := by
  obtain ⟨a, rfl⟩ := (cubeFaceOrderIso n).surjective A
  rw [covBy_top_cubeFaceOrderIso_iff, covBy_cubeFace_iff (by rwa [CubeFace.dim_top])]
  constructor
  · rintro ⟨j, s, -, hs, rfl⟩
    exact ⟨j, s, hs, cubeFaceOrderIso_cubeFacet hs⟩
  · rintro ⟨j, s, hs, h⟩
    refine ⟨j, s, rfl, hs, (cubeFaceOrderIso n).injective (Subtype.ext ?_)⟩
    rw [h, cubeFaceOrderIso_cubeFacet hs]

theorem image_cubeFaceOrderIso_Iio :
    cubeFaceOrderIso n '' Iio ((⊤ : CubeFace n) : WithBot (CubeFace n)) = Iio ⊤ := by
  rw [OrderIso.image_Iio, cubeFaceOrderIso_top]

/-- **Shellings of the boundary of a cube** (G. M. Ziegler, *Lectures on Polytopes*, Example
8.2(iv)). Every order of the facets of the cube `[-1, 1]ⁿ` in which the first facet `F` and the last
facet `F'` are opposite, that is, `F' = -F`, is a shelling of the boundary. -/
theorem isShelling_boundary_cube {F F' : FaceLattice (cube n)} {m : List (FaceLattice (cube n))}
    (hopp : ∀ x, x ∈ F'.1 ↔ -x ∈ F.1) (hnd : (F :: m ++ [F']).Nodup)
    (hmem : ∀ A, A ∈ F :: m ++ [F'] ↔ A ⋖ ⊤) : IsShelling (Iio ⊤) (F :: m ++ [F']) := by
  have hn : 1 ≤ n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    refine (List.nodup_append.1 hnd).2.2 F (by simp) F' (by simp) (Subtype.ext (ext fun x => ?_))
    rw [hopp, Subsingleton.elim (-x) x]
  let e := cubeFaceOrderIso n
  obtain ⟨j, s, hs, hF⟩ := (covBy_top_cube_iff hn).1 ((hmem F).1 (by simp))
  have h1 : F = e (cubeFacet ⊤ j s) := Subtype.ext (hF.trans (cubeFaceOrderIso_cubeFacet hs).symm)
  have h2 : F' = e (cubeFacet ⊤ j (-s)) := by
    refine Subtype.ext (Eq.trans ?_ (cubeFaceOrderIso_cubeFacet (sign_neg_ne_zero hs)).symm)
    ext x
    rw [hopp, hF]
    refine and_congr ⟨fun h => by simpa using neg_mem_cube h, neg_mem_cube⟩ ?_
    rw [Pi.neg_apply, SignType.coe_neg, neg_eq_iff_eq_neg]
  have hlist : F :: m ++ [F'] =
      (cubeFacet ⊤ j s :: m.map e.symm ++ [cubeFacet ⊤ j (-s)]).map e := by
    rw [h1, h2]
    simp [Function.comp_def]
  rw [hlist] at hnd hmem ⊢
  refine (isShelling_cubeFace_of_opposite rfl hs (List.Nodup.of_map _ hnd) fun a => ?_).map_of_image
    e.toOrderEmbedding (IsLowerSet.Iio _) image_cubeFaceOrderIso_Iio (IsLowerSet.Iio _)
  rw [← covBy_top_cubeFaceOrderIso_iff, ← hmem, List.mem_map_of_injective e.injective]

/-- **Cubes are extendably shellable** (G. M. Ziegler, *Lectures on Polytopes*, Exercise 8.1(i)):
every shelling of the complex generated by some facets of the cube can be continued to a shelling of
the boundary. -/
theorem exists_isShelling_boundary_cube_append (hn : 1 ≤ n) {u : List (FaceLattice (cube n))}
    (hu : ∀ A ∈ u, A ⋖ ⊤) (h : IsShelling {C | ∃ A ∈ u, C ≤ A} u) :
    ∃ w, IsShelling (Iio ⊤) (u ++ w) := by
  let e := cubeFaceOrderIso n
  have hlow : ∀ {P : Type} [PartialOrder P] (l : List P), IsLowerSet {c | ∃ a ∈ l, c ≤ a} :=
    fun l _ _ hle ⟨a, ha, h⟩ => ⟨a, ha, hle.trans h⟩
  have h1 : IsShelling {c | ∃ a ∈ u.map e.symm, c ≤ a} (u.map e.symm) := by
    refine h.map_of_image e.symm.toOrderEmbedding (hlow _) ?_ (hlow _)
    ext c
    constructor
    · rintro ⟨C, ⟨A, hA, hCA⟩, rfl⟩
      exact ⟨e.symm A, List.mem_map_of_mem hA, e.symm.le_iff_le.2 hCA⟩
    · rintro ⟨a, ha, hca⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
      exact ⟨e c, ⟨A, hA, by simpa using e.le_iff_le.2 hca⟩, e.symm_apply_apply c⟩
  obtain ⟨w, hw⟩ := exists_isShelling_cubeFace_append (X := ⊤) (by rwa [CubeFace.dim_top])
    (fun a ha => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
      rw [← covBy_top_cubeFaceOrderIso_iff]
      simpa [e] using hu A hA) h1
  refine ⟨w.map e, ?_⟩
  have := hw.map_of_image e.toOrderEmbedding (IsLowerSet.Iio _) image_cubeFaceOrderIso_Iio
    (IsLowerSet.Iio _)
  simpa [Function.comp_def] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- The faces of a simplex have the property `HasCommonFacets`. -/
theorem IsSimplex.hasCommonFacets (h : IsSimplex P) (F : FaceLattice P) : HasCommonFacets F := by
  refine HasCommonFacets.mono ?_ (le_top (a := F))
  exact hasCommonFacets_of_orderIso_Iic
    ((Set.orderIsoOfEq _ _ (Iic_top : Iic (⊤ : FaceLattice P) = univ)).trans
      (OrderIso.Set.univ.trans (simplexFaceOrderIso h)))

/-- **Shellings of the boundary of a simplex** (G. M. Ziegler, *Lectures on Polytopes*, Example
8.2(iii)). Every order of the facets of a simplex is a shelling of the boundary. -/
theorem IsSimplex.isShelling_boundary (h : IsSimplex P) {l : List (FaceLattice P)} (hnd : l.Nodup)
    (hmem : ∀ F, F ∈ l ↔ F ⋖ ⊤) : IsShelling (Iio ⊤) l := by
  have := Fact.mk h.isPolytope
  exact (h.hasCommonFacets ⊤).isShelling (fun _ => toFinite _) hnd hmem

end TopComb.Polytopes
