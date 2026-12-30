module

public import TopComb.GNumbers.AdjacentLinkTypes
public import TopComb.GNumbers.SphereContraction
public import TopComb.GNumbers.SphereDecomposition
public import TopComb.GNumbers.StarFunctionals
public import TopComb.GNumbers.ThreeSpheres
public import TopComb.GNumbers.VertexSums

/-!
# The number `g_2` of four-dimensional spheres without large missing faces

Let `Δ` be a homology sphere of dimension four over a field `k` of characteristic two, for example
the field with two elements, such that all missing faces of `Δ` have at most three vertices.

* `TopComb.GNumbers.IsReduced`: no contraction of an edge gives a sphere of the same class, and
  joins of the boundaries of two triangles in `Δ` are links of vertices.
* `TopComb.GNumbers.le_gNumber_two_of_forall_isReduced`: **reduction**: a lower bound
  `g_2 ≥ l f_0 - (8 l - 2)` with `l ≤ 1` for the reduced spheres holds for all spheres of the class.
* `TopComb.GNumbers.IsReduced.two_le_gNumber_link`: **in a reduced sphere with more than eight
  vertices no two vertices whose links have `g_2 = 1` are adjacent.**
* `TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le`: `5 g_2 ≥ 2 f_0` for these spheres.
* `TopComb.GNumbers.IsSphereInClass.two_mul_faceCount_zero_sub_six_le`,
  `TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le`: **`g_2 ≥ 2/5 f_0 - 6/5`
  for all spheres of the class.**

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.GTheorem TopComb.Pseudomanifold TopComb.TriangulatedSurfaces TopComb.StellarMoves

namespace TopComb.GNumbers

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι]
  {Δ C D E : PreAbstractSimplicialComplex ι} {T T' : Finset ι} {u v : ι}

/-! ### Joins of the boundaries of two triangles -/

/-- The join of the boundaries of two disjoint triangles is the join of a cycle and the boundary of
a triangle. -/
theorem isCycleJoinTriangle_boundaryJoin (hT : T.card = 3) (hT' : T'.card = 3)
    (hd : Disjoint T T') :
    IsCycleJoinTriangle (boundaryJoin T T')
      (PreAbstractSimplicialComplex.simplexBoundary T') T := by
  have hT0 : T.Nonempty := card_pos.mp (by omega)
  have hT0' : T'.Nonempty := card_pos.mp (by omega)
  refine ⟨hT, isCycleComplex_simplexBoundary hT', fun s hs =>
    hd.symm.mono_left (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hs).2.subset,
    fun s => ?_⟩
  have h1 : s \ T ∈ augFaces (PreAbstractSimplicialComplex.simplexBoundary T') ↔ s \ T ⊂ T' := by
    rcases (s \ T).eq_empty_or_nonempty with h2 | h2
    · rw [h2]
      exact iff_of_true (.inl rfl) (empty_ssubset.mpr hT0')
    · rw [mem_augFaces_of_nonempty h2, PreAbstractSimplicialComplex.mem_simplexBoundary,
        and_iff_right h2]
  have h2 : s \ T ⊂ T' ↔ s ⊆ T ∪ T' ∧ ¬ T' ⊆ s := by
    rw [ssubset_iff_subset_not_subset, subset_sdiff]
    have h3 : s \ T ⊆ T' ↔ s ⊆ T ∪ T' := sdiff_le_iff
    rw [h3]
    have := hd.symm
    tauto
  rw [h1, h2]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine iff_of_true (.inl rfl) ⟨?_, empty_subset _, ?_⟩
    · exact fun h => hT0.ne_empty (subset_empty.mp h)
    · exact fun h => hT0'.ne_empty (subset_empty.mp h)
  · rw [mem_augFaces_of_nonempty hs, mem_boundaryJoin, and_iff_right hs]
    tauto

/-! ### Reduced spheres -/

/-- **Reduced spheres** (Section 4.1 of arXiv:2604.16905). Let `Δ` be a homology sphere of dimension
four without missing faces of dimension greater than two. It is reduced if

* no contraction of an edge that is contained in no missing face gives a complex of the same class;
* each induced subcomplex that is the join of the boundaries of two triangles `T` and `T'` is the
  link of a vertex. By the separation theorem such a subcomplex divides `Δ` into two parts; the
  condition says that one of the parts has exactly one vertex. The subcomplex is induced if and only
  if `T` and `T'` are not faces of `Δ`. -/
structure IsReduced (k : Type*) [Field k] (Δ : PreAbstractSimplicialComplex ι) : Prop where
  not_isSphereInClass_map : ∀ a b, a ≠ b → {a, b} ∈ Δ →
    (∀ t, Leray.IsMissingFace (augFaces Δ) t → ¬ {a, b} ⊆ t) →
      ¬ IsSphereInClass k 2 4 (Δ.map (contractTo a b))
  exists_link_eq : ∀ T T' : Finset ι, T.card = 3 → T'.card = 3 → Disjoint T T' → T ∉ Δ → T' ∉ Δ →
    boundaryJoin T T' ≤ Δ → ∃ t ∉ T ∪ T', link Δ {t} = boundaryJoin T T'

variable [Finite ι]

/-- **Reduction** (Proposition 4.1 of arXiv:2604.16905). Let `l ≤ 1` be a real number. If all
reduced homology spheres of dimension four without missing faces of dimension greater than two
satisfy `g_2 ≥ l f_0 - (8 l - 2)`, then all homology spheres of dimension four without missing faces
of dimension greater than two satisfy this inequality. In the paper also `1/4 ≤ l` is assumed. -/
theorem le_gNumber_two_of_forall_isReduced [CharP k 2] {l : ℝ} (hl : l ≤ 1)
    (h : ∀ Δ : PreAbstractSimplicialComplex ι, IsSphereInClass k 2 4 Δ → IsReduced k Δ →
      l * Δ.faceCount 0 - (8 * l - 2) ≤ gNumber Δ 5 2) (hΔ : IsSphereInClass k 2 4 Δ) :
    l * Δ.faceCount 0 - (8 * l - 2) ≤ gNumber Δ 5 2 := by
  induction hn : Δ.faceCount 0 using Nat.strong_induction_on generalizing Δ with
  | _ n ih =>
  subst hn
  by_cases h1 : ∃ a b, a ≠ b ∧ {a, b} ∈ Δ ∧
      (∀ t, Leray.IsMissingFace (augFaces Δ) t → ¬ {a, b} ⊆ t) ∧
      IsSphereInClass k 2 4 (Δ.map (contractTo a b))
  · obtain ⟨a, b, hab, he, hm, h2⟩ := h1
    have h3 := faceCount_zero_map_contractTo hab he
    have h4 := hΔ.gNumber_two_map_contractTo_add_one_le (by omega) (by omega) hab he hm
    have h5 := ih _ (by omega) h2 rfl
    have h6 : (gNumber (Δ.map (contractTo a b)) 5 2 : ℝ) + 1 ≤ gNumber Δ 5 2 := by exact_mod_cast h4
    have h7 : ((Δ.map (contractTo a b)).faceCount 0 : ℝ) + 1 = Δ.faceCount 0 := by exact_mod_cast h3
    rw [← h7]
    linarith
  by_cases h2 : ∀ T T' : Finset ι, T.card = 3 → T'.card = 3 → Disjoint T T' → T ∉ Δ → T' ∉ Δ →
      boundaryJoin T T' ≤ Δ → ∃ t ∉ T ∪ T', link Δ {t} = boundaryJoin T T'
  · exact h Δ hΔ ⟨fun a b hab he hm h3 => h1 ⟨a, b, hab, he, hm, h3⟩, h2⟩
  · push Not at h2
    obtain ⟨T, T', hT, hT', hd, hTΔ, hTΔ', hle, hno⟩ := h2
    rcases exists_isSphereInClass_of_boundaryJoin hΔ hT hT' hd hTΔ hTΔ'
      (fun s hs h3 h4 h5 => hle (mem_boundaryJoin.mpr ⟨hs, h3, h4, h5⟩)) with
      ⟨t, ht, h3⟩ | ⟨Δ₁, Δ₂, hΔ₁, hΔ₂, h3, h4, h5, h6⟩
    · exact absurd h3 (hno t ht)
    · have h7 := ih _ h3 hΔ₁ rfl
      have h8 := ih _ h4 hΔ₂ rfl
      have h9 : (Δ₁.faceCount 0 : ℝ) + Δ₂.faceCount 0 = Δ.faceCount 0 + 8 := by exact_mod_cast h5
      have h10 : (gNumber Δ₁ 5 2 : ℝ) + gNumber Δ₂ 5 2 = gNumber Δ 5 2 + 2 := by exact_mod_cast h6
      have h11 : l * Δ₁.faceCount 0 + l * Δ₂.faceCount 0 = l * Δ.faceCount 0 + 8 * l := by
        rw [← mul_add, h9]
        ring
      linarith

/-! ### Adjacent vertices in reduced spheres -/

section Reduced

variable (hred : IsReduced k Δ) (hΔ : IsSphereInClass k 2 4 Δ) (h8 : 8 < Δ.faceCount 0)
include hred hΔ h8

/-- Let the links of `v` and `u` be the joins of the boundary of the triangle `T` and the cycles `C`
and `D`, where `u` is a vertex of `C`, and let `C` have more than three vertices. Then `C` and `D`
have a common vertex `w` such that `{v, u, w}` is not a face. -/
theorem IsReduced.exists_notMem (hv : IsCycleJoinTriangle (link Δ {v}) C T)
    (hu : IsCycleJoinTriangle (link Δ {u}) D T) (huC : {u} ∈ C) (hC : 3 < C.faceCount 0) :
    ∃ w, w ≠ v ∧ w ≠ u ∧ {w} ∈ C ∧ {w} ∈ D ∧ {v, u, w} ∉ Δ := by
  have huv := hv.ne_of_mem huC
  have he : {v, u} ∈ Δ := (pair_mem_link_iff.mp (hv.le huC)).2
  refine hv.exists_notMem_of_contractTo hΔ h8 hu huC hC fun hm => ?_
  by_contra! hno
  exact hred.not_isSphereInClass_map v u huv.symm he hm
    ⟨isGorensteinStar_map_contractTo hΔ.isGorensteinStar huv.symm he hm, hno⟩

omit [Finite ι] hred hΔ h8 in
/-- In the situation of `IsReduced.exists_notMem` the join of the boundaries of the triangles `T`
and `{v, u, w}` is a subcomplex. -/
theorem boundaryJoin_le (hv : IsCycleJoinTriangle (link Δ {v}) C T)
    (hu : IsCycleJoinTriangle (link Δ {u}) D T) (huC : {u} ∈ C) {w : ι}
    (hwC : {w} ∈ C) (hwD : {w} ∈ D) : boundaryJoin T {v, u, w} ≤ Δ := by
  intro s hs
  obtain ⟨hne, hsub, h1, h2⟩ := mem_boundaryJoin.mp hs
  have huv := hv.ne_of_mem huC
  -- The faces in the closed star of a vertex whose link is a join.
  have key {x y : ι} {A : PreAbstractSimplicialComplex ι}
      (hx : IsCycleJoinTriangle (link Δ {x}) A T)
      (hy : {y} ∈ A) (h3 : ∀ p ∈ s, p ∈ T ∨ p = x ∨ p = y) : s ∈ Δ := by
    refine (Δ.isRelLowerSet_faces (insert_mem_of_mem_augFaces_link hx.center_mem (s := s.erase x)
      ((hx.mem_augFaces_iff _).mpr ⟨fun h4 => h1 (h4.trans (erase_subset _ _)), ?_⟩))).2
        (insert_erase_subset x s) hne
    refine augFaces_down _ (.inr hy) _ fun p hp => ?_
    rw [mem_sdiff, mem_erase] at hp
    exact mem_singleton.mpr (((h3 p hp.1.2).resolve_left hp.2).resolve_left hp.1.1)
  have h3 : ∀ p ∈ s, p ∈ T ∨ p = v ∨ p = u ∨ p = w := fun p hp => by
    have := hsub hp
    simpa only [mem_union, mem_insert, mem_singleton] using this
  by_cases hw : w ∈ s
  · by_cases hu' : u ∈ s
    · have hv' : v ∉ s := fun hv' => h2 (insert_subset hv' (insert_subset hu'
        (singleton_subset_iff.mpr hw)))
      refine key hu hwD fun p hp => ?_
      have h4 := h3 p hp
      have h5 : p ≠ v := fun h => hv' (h ▸ hp)
      tauto
    · refine key hv hwC fun p hp => ?_
      have h4 := h3 p hp
      have h5 : p ≠ u := fun h => hu' (h ▸ hp)
      tauto
  · refine key hv huC fun p hp => ?_
    have h4 := h3 p hp
    have h5 : p ≠ w := fun h => hw (h ▸ hp)
    tauto

/-- **Lemma 4.3 of arXiv:2604.16905.** Let `Δ` be reduced with more than eight vertices, and let the
link of `v` be the join of a cycle `C` with more than three vertices and the boundary of a triangle
`T`. If `u` is a vertex of `C` and the link of `u` has `g_2 = 1`, then there is a vertex `w` of `C`
such that `{v, u, w}` is a missing face, and `Δ` contains the join of the boundaries of the
triangles `T` and `{v, u, w}`. Since `T` and `{v, u, w}` are not faces, this join is an induced
subcomplex. -/
theorem IsReduced.exists_isMissingFace_of_mem_cycle
    (hv : IsCycleJoinTriangle (link Δ {v}) C T) (hC : 3 < C.faceCount 0) (huC : {u} ∈ C)
    (hu : gNumber (link Δ {u}) 4 2 = 1) :
    ∃ w, w ≠ v ∧ w ≠ u ∧ {w} ∈ C ∧ Leray.IsMissingFace (augFaces Δ) {v, u, w} ∧
      Disjoint T {v, u, w} ∧ T ∉ Δ ∧ boundaryJoin T {v, u, w} ≤ Δ := by
  have hm := hΔ.card_le_of_isMissingFace
  have huv := hv.ne_of_mem huC
  obtain ⟨D', T', hu'⟩ := (hΔ.link_vertex (d := 3) (singleton_mem_right
    (pair_mem_link_iff.mp (hv.le huC)).2)).exists_isCycleJoinTriangle hu
  obtain ⟨D, hu⟩ := hv.exists_isCycleJoinTriangle_link hu' huC hm
  obtain ⟨w, hwv, hwu, hwC, hwD, hw⟩ := hred.exists_notMem hΔ h8 hv hu huC hC
  have hle := boundaryJoin_le hv hu huC hwC hwD
  have hT0 : T.Nonempty := card_pos.mp (by rw [hv.card_eq]; omega)
  have hd : Disjoint T {v, u, w} := by
    simp [hv.center_notMem, (hv.singleton_mem_iff.mp huC).2, (hv.singleton_mem_iff.mp hwC).2]
  refine ⟨w, hwv, hwu, hwC, ⟨fun h => hw ((mem_augFaces_of_nonempty (by simp)).mp h),
    fun s hs => ?_⟩, hd, hv.notMem_of_card_le hm, hle⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact .inl rfl
  · refine .inr (hle (mem_boundaryJoin.mpr ⟨hne, hs.subset.trans subset_union_right, fun h => ?_,
      hs.not_subset⟩))
    obtain ⟨t, ht⟩ := hT0
    exact disjoint_left.mp hd ht (hs.subset (h ht))

/-- The first part of the proof of Lemma 4.5 of arXiv:2604.16905: the vertices of the cycle `C`, if
`C` has more than three vertices. -/
theorem IsReduced.false_of_mem_cycle (hv : IsCycleJoinTriangle (link Δ {v}) C T)
    (hu : IsCycleJoinTriangle (link Δ {u}) D T) (huC : {u} ∈ C) (hC : 3 < C.faceCount 0) :
    False := by
  have hm := hΔ.card_le_of_isMissingFace
  have huv := hv.ne_of_mem huC
  obtain ⟨w, hwv, hwu, hwC, hwD, hw⟩ := hred.exists_notMem hΔ h8 hv hu huC hC
  have hd : Disjoint T {v, u, w} := by
    simp [hv.center_notMem, (hv.singleton_mem_iff.mp huC).2, (hv.singleton_mem_iff.mp hwC).2]
  have hc : ({v, u, w} : Finset ι).card = 3 :=
    card_eq_three.mpr ⟨v, u, w, huv.symm, hwv.symm, hwu.symm, rfl⟩
  obtain ⟨t, ht, hlink⟩ := hred.exists_link_eq T {v, u, w} hv.card_eq hc hd
    (hv.notMem_of_card_le hm) hw (boundaryJoin_le hv hu huC hwC hwD)
  -- The link of `t` is the join of the boundaries of `T` and `{v, u, w}`.
  have htJ := isCycleJoinTriangle_boundaryJoin hv.card_eq hc hd
  rw [← hlink] at htJ
  have hB {a b : ι} (ha : a ∈ ({v, u, w} : Finset ι)) (hb : b ∈ ({v, u, w} : Finset ι)) :
      {a, b} ∈ PreAbstractSimplicialComplex.simplexBoundary ({v, u, w} : Finset ι) := by
    refine PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨by simp,
      Finset.ssubset_iff_subset_ne.mpr
        ⟨insert_subset ha (singleton_subset_iff.mpr hb), fun h => ?_⟩⟩
    have := card_le_two (a := a) (b := b)
    rw [h] at this
    omega
  have huB : {u} ∈ PreAbstractSimplicialComplex.simplexBoundary ({v, u, w} : Finset ι) := by
    simpa using hB (a := u) (b := u) (by simp) (by simp)
  have htD := htJ.singleton_mem_symm hu huB
  -- The cycle of `u` has more than three vertices.
  have hvwD : {v, w} ∉ D := fun h => hw (by
    rw [insert_comm]
    exact ((mem_link_singleton (by simp)).mp (hu.le h)).2)
  obtain ⟨w', hw'u, hw't, -, hw'B, hw'⟩ := hred.exists_notMem hΔ h8 hu htJ htD
    (three_lt_faceCount_of_notMem hu.isCycleComplex (hv.singleton_mem_symm hu huC) hwD hwv.symm
      hvwD)
  have hw'M := singleton_subset_iff.mp
    (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hw'B).2.subset
  refine hw' ?_
  rw [insert_comm]
  exact ((mem_link_singleton (by simp)).mp (htJ.le (hB (by simp) hw'M))).2

/-- The case of Lemma 4.4 of arXiv:2604.16905 in which `u` is a vertex of the cycle `C`. -/
theorem IsReduced.false_of_mem_cycle_of_faceCount_eq_three
    (hv : IsCycleJoinTriangle (link Δ {v}) C T) (hu : IsCycleJoinTriangle (link Δ {u}) D T)
    (huC : {u} ∈ C) (hC : C.faceCount 0 = 3) : False := by
  have hm := hΔ.card_le_of_isMissingFace
  obtain ⟨M, hMc, hMT, hM, hiff⟩ := hv.exists_isMissingFace_of_faceCount_eq_three hC
  have huM : u ∈ M := singleton_subset_iff.mp ((hiff _).mp huC).2.subset
  have hvM : v ∉ M := fun h => (pair_mem_link_iff.mp (hv.le ((hiff {v}).mpr ⟨by simp,
    Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h, fun h1 => by
      rw [← h1, card_singleton] at hMc
      omega⟩⟩))).1 rfl
  have hMΔ : M ∉ Δ := fun h => by
    rcases hv.eq_or_swap hMc hM with rfl | ⟨-, -, h1⟩
    · exact (hv.singleton_mem_iff.mp huC).2 huM
    · exact h1.notMem_of_card_le hm h
  obtain ⟨p, q, hpq, hMe⟩ := card_eq_two.mp (show (M.erase u).card = 2 by
    rw [card_erase_of_mem huM, hMc])
  have hpM : p ∈ M.erase u := by simp [hMe]
  have hqM : q ∈ M.erase u := by simp [hMe]
  have hD {p : ι} (hp : p ∈ M.erase u) : {p} ∈ D := by
    have h1 : {u, p} ∈ C := (hiff _).mpr ⟨by simp, Finset.ssubset_iff_subset_ne.mpr
      ⟨insert_subset huM (singleton_subset_iff.mpr (mem_of_mem_erase hp)), fun h => by
        have := card_le_two (a := u) (b := p)
        rw [h] at this
        omega⟩⟩
    have h2 := (hv.pair_mem_iff hu huC (disjoint_left.mp hMT (mem_of_mem_erase hp))
      (ne_of_mem_erase hp) fun h => hvM (h ▸ mem_of_mem_erase hp)).mp h1
    exact singleton_mem_right h2
  have hpqD : {p, q} ∉ D := fun h => hMΔ (by
    rw [← insert_erase huM, hMe]
    exact ((mem_link_singleton (by simp)).mp (hu.le h)).2)
  exact hred.false_of_mem_cycle hΔ h8 hu hv (hv.singleton_mem_symm hu huC)
    (three_lt_faceCount_of_notMem hu.isCycleComplex (hD hpM) (hD hqM) hpq hpqD)

omit hred in
/-- The second part of the proof of Lemma 4.5 of arXiv:2604.16905: the vertices of the triangle `T`,
if the cycle `C` has more than three vertices. -/
theorem false_of_mem_triangle (hv : IsCycleJoinTriangle (link Δ {v}) C T)
    (hu : IsCycleJoinTriangle (link Δ {u}) E T') (huT : u ∈ T) (hC : 3 < C.faceCount 0) :
    False := by
  have hm := hΔ.card_le_of_isMissingFace
  have huv : u ≠ v := fun h => hv.center_notMem (h ▸ huT)
  have hsymm {s : Finset ι} (h1 : u ∉ s) (h2 : v ∉ s) :
      insert v s ∈ link Δ {u} ↔ insert u s ∈ link Δ {v} := insert_mem_link_comm huv.symm h2 h1
  have hvu : {v} ∈ link Δ {u} := by
    simpa using (hsymm (s := ∅) (by simp) (by simp)).mpr (by simpa using hv.singleton_mem huT)
  -- The vertex `v` is in the triangle `T'`.
  have hvT' : v ∈ T' := by
    by_contra hvT'
    rcases hv.eq_or_swap hu.card_eq
      (hu.isMissingFace_link (hu.singleton_mem_iff.mpr ⟨hvu, hvT'⟩) hm) with rfl | ⟨-, h1, -⟩
    · exact hu.center_notMem huT
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hu.card_eq
      have h2 {a b : ι} := pair_mem_of_isMissingFace h1 hu.card_eq (u := a) (v := b)
      exact notMem_of_three_lt_faceCount hv.isCycleComplex hC hxy hyz hxz
        (h2 (by simp) (by simp)) (h2 (by simp) (by simp)) (h2 (by simp) (by simp))
  obtain ⟨a, b, hab, hTe⟩ := card_eq_two.mp (show (T'.erase v).card = 2 by
    rw [card_erase_of_mem hvT', hu.card_eq])
  obtain ⟨p, q, hpq, hTe'⟩ := card_eq_two.mp (show (T.erase u).card = 2 by
    rw [card_erase_of_mem huT, hv.card_eq])
  have hT : T = {u, p, q} := by rw [← insert_erase huT, hTe']
  have hT' : T' = {v, a, b} := by rw [← insert_erase hvT', hTe]
  have hpT : p ∈ T.erase u := by simp [hTe']
  have hqT : q ∈ T.erase u := by simp [hTe']
  have haT : a ∈ T'.erase v := by simp [hTe]
  have hbT : b ∈ T'.erase v := by simp [hTe]
  rw [mem_erase] at hpT hqT haT hbT
  -- The other two elements of `T` are vertices of the cycle `E` that are not adjacent.
  have hpqu : {p, q} ∉ link Δ {u} := fun h => hv.notMem_of_card_le hm (by
    rw [hT]
    exact ((mem_link_singleton (by simp)).mp h).2)
  have hTu {p : ι} (hp : p ≠ u) (hpT : p ∈ T) : {p} ∈ link Δ {u} := pair_mem_link_iff.mpr
    ⟨hp, (mem_link.mp (hv.pair_mem_of_mem huT hpT)).1⟩
  have hpT' : p ∉ T' := fun h => hpqu (hu.pair_mem h (hTu hqT.1 hqT.2))
  have hqT' : q ∉ T' := fun h => hpqu (pair_comm q p ▸ hu.pair_mem h (hTu hpT.1 hpT.2))
  have hpE : {p} ∈ E := hu.singleton_mem_iff.mpr ⟨hTu hpT.1 hpT.2, hpT'⟩
  have hTmem {c : ι} (hc : c ∈ T) : c = u ∨ c = p ∨ c = q := by simpa [hT] using hc
  -- The neighbours of `p` in `E` are vertices of `C` that are joined to `a` and `b`.
  have hE {x : ι} (hxp : x ≠ p) (hx : {p, x} ∈ E) : {x} ∈ E ∧ x ≠ v ∧ x ∉ T := by
    have hxE : {x} ∈ E := singleton_mem_right hx
    have h1 := hu.singleton_mem_iff.mp hxE
    refine ⟨hxE, fun h => h1.2 (h ▸ hvT'), fun h => ?_⟩
    rcases hTmem h with rfl | rfl | rfl
    · exact (pair_mem_link_iff.mp h1.1).1 rfl
    · exact hxp rfl
    · exact hpqu (hu.le hx)
  have hT'T {c : ι} (hcv : c ≠ v) (hc : c ∈ T') : c ∉ T := fun h => by
    rcases hTmem h with rfl | rfl | rfl
    · exact hu.center_notMem hc
    · exact hpT' hc
    · exact hqT' hc
  have hCpair {c x : ι} (hcv : c ≠ v) (hc : c ∈ T') (hxE : {x} ∈ E) (hxv : x ≠ v) (hxT : x ∉ T) :
      {c, x} ∈ C := by
    have hcT := hT'T hcv hc
    have hcu : c ≠ u := fun h => hcT (h ▸ huT)
    have hxu : x ≠ u := fun h => hxT (h ▸ huT)
    have h1 := hu.union_mem (τ := {v, c}) hxE (insert_subset hvT' (singleton_subset_iff.mpr hc))
      fun h => by
        have := card_le_two (a := v) (b := c)
        rw [h, hu.card_eq] at this
        omega
    rw [show ({x} : Finset ι) ∪ {v, c} = insert v {c, x} by ext; simp; tauto,
      hsymm (by simp [hcu.symm, hxu.symm]) (by simp [hcv.symm, hxv.symm])] at h1
    exact (hv.mem_of_disjoint (by simp [hcT, hxT])).mpr
      (((link Δ {v}).isRelLowerSet_faces h1).2 (subset_insert _ _) (by simp))
  have hface {x : ι} (hxE : {x} ∈ E) : {a, b, x} ∈ Δ := by
    have h1 := hu.union_mem (τ := {a, b}) hxE (insert_subset haT.2 (singleton_subset_iff.mpr hbT.2))
      fun h => by
        have := card_le_two (a := a) (b := b)
        rw [h, hu.card_eq] at this
        omega
    rw [show ({a, b, x} : Finset ι) = {x} ∪ {a, b} by ext; simp; tauto]
    exact (mem_link.mp h1).1
  obtain ⟨x, y, hxy, hxp, hyp, hiff⟩ := exists_pair_mem_iff hu.isCycleComplex hpE
  obtain ⟨hxE, hxv, hxT⟩ := hE hxp ((hiff x hxp).mpr (.inl rfl))
  obtain ⟨hyE, hyv, hyT⟩ := hE hyp ((hiff y hyp).mpr (.inr rfl))
  have hne {c x : ι} (hc : c ∈ T') (hx : {x} ∈ E) : c ≠ x := fun h =>
    (hu.singleton_mem_iff.mp hx).2 (h ▸ hc)
  refine absurd (hv.faceCount_zero_le_eight hΔ hC hab hxy (hne haT.2 hxE) (hne haT.2 hyE)
    (hne hbT.2 hxE) (hne hbT.2 hyE) (hCpair haT.1 haT.2 hxE hxv hxT)
    (hCpair hbT.1 hbT.2 hxE hxv hxT) (hCpair haT.1 haT.2 hyE hyv hyT)
    (hCpair hbT.1 hbT.2 hyE hyv hyT) (hface hxE) (hface hyE) fun w hw => ?_) (by omega)
  rcases hTmem hw with rfl | rfl | rfl
  · rw [show ({a, b, w} : Finset ι) = {w, a, b} by ext; simp; tauto]
    exact ((mem_link_singleton (by simp)).mp (hu.pair_mem_of_mem haT.2 hbT.2)).2
  · exact hface hpE
  · exact hface (hu.singleton_mem_iff.mpr ⟨hTu hqT.1 hqT.2, hqT'⟩)

/-- The links of adjacent vertices are not both joins of cycles and boundaries of triangles. -/
theorem IsReduced.false_of_mem_link (hv : IsCycleJoinTriangle (link Δ {v}) C T)
    (hu : IsCycleJoinTriangle (link Δ {u}) D T') (huv : {u} ∈ link Δ {v}) : False := by
  have hm := hΔ.card_le_of_isMissingFace
  have key {C T} (hv : IsCycleJoinTriangle (link Δ {v}) C T) (huC : {u} ∈ C) : False := by
    obtain ⟨D, hu⟩ := hv.exists_isCycleJoinTriangle_link hu huC hm
    rcases Nat.lt_or_ge 3 (C.faceCount 0) with h3 | h3
    · exact hred.false_of_mem_cycle hΔ h8 hv hu huC h3
    · refine hred.false_of_mem_cycle_of_faceCount_eq_three hΔ h8 hv hu huC (h3.antisymm ?_)
      exact three_le_faceCount_of_isCycleComplex hv.isCycleComplex
  by_cases huT : u ∈ T
  · rcases Nat.lt_or_ge 3 (C.faceCount 0) with h3 | h3
    · exact false_of_mem_triangle hΔ h8 hv hu huT h3
    · obtain ⟨M, hMc, hMT, hM, -⟩ := hv.exists_isMissingFace_of_faceCount_eq_three
        (h3.antisymm (three_le_faceCount_of_isCycleComplex hv.isCycleComplex))
      rcases hv.eq_or_swap hMc hM with rfl | ⟨-, -, h1⟩
      · exact disjoint_left.mp hMT huT huT
      · exact key h1 (h1.singleton_mem_iff.mpr ⟨huv, disjoint_right.mp hMT huT⟩)
  · exact key hv (hv.singleton_mem_iff.mpr ⟨huv, huT⟩)

/-- **Proposition 4.2 of arXiv:2604.16905** (with Lemmas 4.4 and 4.5). Let `Δ` be reduced with more
than eight vertices, and let `v` be a vertex whose link has `g_2 = 1`. Then the link of every
neighbour `u` of `v` has `g_2 ≥ 2`. -/
theorem IsReduced.two_le_gNumber_link [CharP k 2] (hv : gNumber (link Δ {v}) 4 2 = 1)
    (huv : u ≠ v) (he : {v, u} ∈ Δ) : 2 ≤ gNumber (link Δ {u}) 4 2 := by
  have h1 := hΔ.link_vertex (d := 3) (singleton_mem_left he)
  have h2 := hΔ.link_vertex (d := 3) (singleton_mem_right he)
  have h3 : 1 ≤ gNumber (link Δ {u}) 4 2 := h2.one_le_gNumber (by omega) (by omega)
  by_contra h4
  obtain ⟨C, T, hv⟩ := h1.exists_isCycleJoinTriangle hv
  obtain ⟨D, T', hu⟩ := h2.exists_isCycleJoinTriangle (by omega)
  exact hred.false_of_mem_link hΔ h8 hv hu (pair_mem_link_iff.mpr ⟨huv, he⟩)

/-- **Proposition 4.6 of arXiv:2604.16905.** If `Δ` is reduced and has more than eight vertices,
then `g_2 ≥ 2/5 f_0`. Let `I` be the set of the vertices whose links have `g_2 = 1`. Then
`g_2 ≥ |I|`, since `I` is independent, and `4 g_2 ≥ |I| + 2 (f_0 - |I|)` by the
formula for the sum of the numbers `g_2` of the links. -/
theorem IsReduced.two_mul_faceCount_zero_le [CharP k 2] :
    2 * (Δ.faceCount 0 : ℤ) ≤ 5 * gNumber Δ 5 2 := by
  classical
  have hfin : Δ.faces.Finite := Set.toFinite _
  let V := (Rigidity.finite_vertices hfin).toFinset
  have hV {v : ι} : v ∈ V ↔ {v} ∈ Δ := by
    rw [Set.Finite.mem_toFinset, Rigidity.mem_vertices]
  let I := V.filter fun v => gNumber (link Δ {v}) 4 2 = 1
  have hI : (I.card : ℤ) ≤ gNumber Δ 5 2 := by
    refine hΔ.card_le_gNumber (i := 2) (by omega) (by omega) (by omega)
      (fun v hv => hV.mp (mem_filter.mp hv).1) fun v hv w hw hvw he => ?_
    have := hred.two_le_gNumber_link hΔ h8 (mem_filter.mp hv).2 hvw.symm he
    rw [(mem_filter.mp hw).2] at this
    omega
  have hsum := sum_gNumber_link hfin 4 2
  have h3 : gNumber Δ (4 + 1) (2 + 1) = 0 := gNumber_succ_eq_zero (k := 2) hΔ.isGorensteinStar
  rw [h3] at hsum
  have h4 : ∑ v ∈ V, (2 - if gNumber (link Δ {v}) 4 2 = 1 then 1 else 0 : ℤ) ≤
      ∑ v ∈ V, gNumber (link Δ {v}) 4 2 := by
    refine sum_le_sum fun v hv => ?_
    have h5 : 1 ≤ gNumber (link Δ {v}) 4 2 :=
      (hΔ.link_vertex (d := 3) (hV.mp hv)).one_le_gNumber (by omega) (by omega)
    split_ifs <;> omega
  rw [hsum, sum_sub_distrib, sum_const, sum_boole, nsmul_eq_mul,
    Rigidity.card_toFinset_vertices hfin] at h4
  push_cast at h4
  change _ - (I.card : ℤ) ≤ _ at h4
  norm_num at h4
  linarith

end Reduced

/-! ### The lower bound -/

/-- **Theorem 4.7 of arXiv:2604.16905**, the inequality `g_2 ≥ 2/5 f_0 - 6/5`. Let `Δ` be a homology
sphere of dimension four over a field of characteristic two, for example the field with two
elements, such that all missing faces of `Δ` have dimension at most two. The induction over the
number of vertices reduces the inequality to reduced spheres. For at most eight vertices it follows
from `f_0 ≤ 4 g_2` and `f_0 ≥ 7`. -/
theorem IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le [CharP k 2]
    (hΔ : IsSphereInClass k 2 4 Δ) :
    (2 / 5 : ℝ) * Δ.faceCount 0 - 6 / 5 ≤ gNumber Δ 5 2 := by
  have h := le_gNumber_two_of_forall_isReduced (k := k) (l := 2 / 5) (by norm_num)
    (fun Δ hΔ hred => ?_) hΔ
  · linarith
  have h1 : 2 * (Δ.faceCount 0 : ℤ) - 6 ≤ 5 * gNumber Δ 5 2 := by
    rcases Nat.lt_or_ge 8 (Δ.faceCount 0) with h8 | h8
    · have := hred.two_mul_faceCount_zero_le hΔ h8
      omega
    · have h2 := faceCount_zero_le_four_mul_gNumber hΔ
      have h3 := hΔ.one_le_gNumber (i := 1) (by omega) (by omega)
      rw [gNumber, hNumber_zero, hNumber_one (by omega)] at h3
      push_cast at h3
      omega
  have h2 : 2 * (Δ.faceCount 0 : ℝ) - 6 ≤ 5 * gNumber Δ 5 2 := by exact_mod_cast h1
  linarith

/-- **Theorem 4.7 of arXiv:2604.16905** for integers: `5 g_2 ≥ 2 f_0 - 6` for the homology spheres
of dimension four over a field of characteristic two whose missing faces have dimension at most
two. -/
theorem IsSphereInClass.two_mul_faceCount_zero_sub_six_le [CharP k 2]
    (hΔ : IsSphereInClass k 2 4 Δ) :
    2 * (Δ.faceCount 0 : ℤ) - 6 ≤ 5 * gNumber Δ 5 2 := by
  have h := hΔ.two_fifths_mul_faceCount_zero_sub_le
  have h1 : 2 * (Δ.faceCount 0 : ℝ) - 6 ≤ 5 * gNumber Δ 5 2 := by linarith
  exact_mod_cast h1

/-- **Theorem 4.7 of arXiv:2604.16905** in terms of the numbers `g_0` and `g_1`:
`g_2 ≥ 2/5 g_1 + 6/5 g_0`. -/
theorem IsSphereInClass.two_fifths_mul_gNumber_one_add_le [CharP k 2]
    (hΔ : IsSphereInClass k 2 4 Δ) :
    (2 / 5 : ℝ) * gNumber Δ 5 1 + 6 / 5 * gNumber Δ 5 0 ≤ gNumber Δ 5 2 := by
  have h := hΔ.two_fifths_mul_faceCount_zero_sub_le
  have h0 : gNumber Δ 5 0 = 1 := gNumber_zero Δ 5
  have h1 : gNumber Δ 5 1 = Δ.faceCount 0 - 6 := by
    rw [gNumber, hNumber_zero, hNumber_one (by omega)]
    push_cast
    ring
  rw [h0, h1]
  push_cast
  linarith

end TopComb.GNumbers
