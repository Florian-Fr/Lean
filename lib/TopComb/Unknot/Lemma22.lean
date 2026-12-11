module

public import TopComb.Unknot.VertexMove
public import TopComb.Unknot.Lemma20
public import TopComb.Unknot.Shadow
public import TopComb.Unknot.NonverticalSimplex

@[expose] public section

/-!
# Zeeman's Lemma 22 for the column

Let `K` triangulate the column `P = Q × [lo, top]` (`Q ⊆ F` closed and convex, `dim F = q - 1`).
Let `X` be the union of a family `SX` of simplices of `K`, of dimension `≤ m` with
`q - m ≥ 3`, whose vertices lie over `interior Q`, strictly above the base. Let `∂X` be the
union of a subfamily `Sb ⊆ SX` with all vertices at height `top`. Then a PL self-homeomorphism
`φ` of `P` (a small horizontal move of the vertices of `X`) carries `X` to `X' = φ X` with the
properties that Lemma 20 (`TopComb.collapses_column`) consumes:
* (i) `X' ⊆ interior Q × (lo, top]`, so `X'` misses the base; and `φ (∂X) ⊆ interior Q × {top}`,
  the open top facet;
* (ii) `IsNonverticalPoly Q X'`: `X'` is a finite union of non-vertical simplices over `Q`;
* (iii) the closure of the double points of `X'` (in particular of the overshadowed set
  `{x ∈ X' | ∃ y ∈ X', Below (0, 1) x y}`) is covered by
  finitely many affine subspaces of dimension `≤ m - 2`.

The vertex part is `TopComb.Unknot.VerticalGP`. The ambient part is
`TopComb.VertexMove.exists_plEquiv_moveVertices`.

## Main results

* `TopComb.VerticalGP.isNonverticalPoly_realize`: general position of the projected vertices gives
  `IsNonverticalPoly`.
* `TopComb.VerticalGP.overshadowed_subset_doublePts`.
* `TopComb.exists_lemma22` (**Zeeman's Lemma 22**).
-/

noncomputable section

open Set Module Geometry
open TopComb (DimLE)

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace VerticalGP

variable {ι : Type*} [Fintype ι]

theorem simplexSet_empty {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ι → E) :
    simplexSet p ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨w, -, hw, hw1, -⟩
  simp [fun i => hw i (Finset.notMem_empty i)] at hw1

/-- **(ii) in the form of `IsNonverticalPoly`.** If the projected vertices are in general position
on `T`, the simplices of `S` have at most `dim F + 1` vertices in `T`, and the vertices lie over the
convex set `Q`, then `realize p S` is a finite union of non-vertical simplices over `Q`. -/
theorem isNonverticalPoly_realize {T : Finset ι} {p : ι → F × ℝ}
    (hP : GenPosOn T fun i => (p i).1) {S : Finset (Finset ι)}
    (hS : ∀ s ∈ S, s ⊆ T ∧ s.card ≤ finrank ℝ F + 1) {Q : Set F} (hQc : Convex ℝ Q)
    (hpQ : ∀ s ∈ S, ∀ i ∈ s, (p i).1 ∈ Q) : IsNonverticalPoly Q (realize p S) := by
  classical
  let S' := S.filter Finset.Nonempty
  let sf : Fin S'.card → Finset ι := fun k => (S'.equivFin.symm k).1
  have hsf : ∀ k, sf k ∈ S ∧ (sf k).Nonempty := fun k =>
    Finset.mem_filter.1 (S'.equivFin.symm k).2
  let d : Fin S'.card → ℕ := fun k => (sf k).card - 1
  have hd : ∀ k, d k + 1 = (sf k).card := fun k => Nat.sub_add_cancel (hsf k).2.card_pos
  let s : ∀ k, Fin (d k + 1) → F × ℝ := fun k j => p ((sf k).equivFin.symm (Fin.cast (hd k) j))
  have hrange : ∀ k, range (s k) = p '' (sf k : Set ι) := by
    intro k
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ((sf k).equivFin.symm _).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Fin.cast (hd k).symm ((sf k).equivFin ⟨i, hi⟩), ?_⟩
      simp [s]
  refine ⟨S'.card, d, s, fun k => ?_, fun k => ?_, ?_⟩
  · have hai := hP.affineIndependent (hS _ (hsf k).1).1 (hS _ (hsf k).1).2
    let emb : Fin (d k + 1) ↪ (sf k : Set ι) :=
      ⟨fun j => ⟨_, ((sf k).equivFin.symm (Fin.cast (hd k) j)).2⟩, fun a b h =>
        Fin.cast_injective _ ((sf k).equivFin.symm.injective (Subtype.ext
          (congrArg Subtype.val h)))⟩
    exact hai.comp_embedding emb
  · refine convexHull_min ?_ hQc
    rintro _ ⟨j, rfl⟩
    exact hpQ _ (hsf k).1 _ ((sf k).equivFin.symm _).2
  · ext x
    simp only [realize, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hx⟩
      have htne : t.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, simplexSet_empty] at hx
        exact hx
      have htS' : t ∈ S' := Finset.mem_filter.2 ⟨ht, htne⟩
      refine ⟨S'.equivFin ⟨t, htS'⟩, ?_⟩
      have hsk : sf (S'.equivFin ⟨t, htS'⟩) = t := by simp [sf]
      rw [hrange, hsk, ← simplexSet_eq_convexHull]
      exact hx
    · rintro ⟨k, hx⟩
      refine ⟨sf k, (hsf k).1, ?_⟩
      rw [simplexSet_eq_convexHull, ← hrange]
      exact hx

/-- An overshadowed point (`Below`, upwards) is a double point. -/
theorem overshadowed_subset_doublePts (p : ι → F × ℝ) (S : Finset (Finset ι)) :
    {x | x ∈ realize p S ∧ ∃ y ∈ realize p S, Below ((0 : F), (1 : ℝ)) x y} ⊆
      doublePts p S := by
  rintro x ⟨hx, y, hy, t, ht, rfl⟩
  exact mem_doublePts_of_vertical hx hy ht.ne' rfl

end VerticalGP

/-- The union of a family of simplices. -/
def faceUnion (S : Finset (Finset (F × ℝ))) : Set (F × ℝ) :=
  ⋃ t ∈ S, convexHull ℝ (t : Set (F × ℝ))

variable [FiniteDimensional ℝ F]

/-- **Zeeman's Lemma 22** (column form, with U3 and U4). Let `K` triangulate
`P = Q × [lo, top]`, with `Q` closed and convex. Let `X` be the union of a family `SX` of
simplices of `K` with at most `m + 1` vertices each, `q = dim F + 1 ≥ m + 3`, all of whose vertices
lie over `interior Q` and strictly above `lo`. Let `∂X` be the union of a subfamily `Sb` whose
vertices lie at height `top`. Then a PL self-homeomorphism `φ` of `P` carries `X` onto `X'` with:
* (i) `X' ⊆ interior Q × (lo, top]` (so `X'` misses the base), and `φ (∂X) ⊆ interior Q × {top}`;
* (ii) `IsNonverticalPoly Q X'`;
* (iii) the closure of the double points of `X'` (`doublePts`: points sharing a vertical
  line with another point of `X'`) has dimension `≤ m - 2`. This bounds in particular the
  overshadowed points (`VerticalGP.overshadowed_subset_doublePts`). -/
theorem exists_lemma22 {Q : Set F} (hQ : IsClosed Q) (hQc : Convex ℝ Q) {lo top : ℝ}
    {K : SimplicialComplex ℝ (F × ℝ)} (hK : Triangulates K (Q ×ˢ Icc lo top))
    {SX Sb : Finset (Finset (F × ℝ))} (hSX : ∀ t ∈ SX, t ∈ K.faces) (hSb : Sb ⊆ SX) {m : ℕ}
    (hdim : ∀ t ∈ SX, t.card ≤ m + 1) (hm : m + 3 ≤ finrank ℝ F + 1)
    (hvert : ∀ t ∈ SX, ∀ y ∈ t, y.1 ∈ interior Q ∧ lo < y.2)
    (htop : ∀ t ∈ Sb, ∀ y ∈ t, y.2 = top) :
    ∃ (e : PLEquiv (Q ×ˢ Icc lo top) (Q ×ˢ Icc lo top)) (φ : F × ℝ → F × ℝ),
      (∀ x, (e.toHomeomorph x : F × ℝ) = φ x) ∧ InjOn φ (Q ×ˢ Icc lo top) ∧
      (∀ t ∈ K.faces, ∃ g : (F × ℝ) →ᵃ[ℝ] (F × ℝ), EqOn φ g (convexHull ℝ (t : Set (F × ℝ)))) ∧
      φ '' faceUnion SX ⊆ interior Q ×ˢ Ioc lo top ∧
      φ '' faceUnion Sb ⊆ interior Q ×ˢ {top} ∧
      IsNonverticalPoly Q (φ '' faceUnion SX) ∧
      DimLE (closure (doublePts (φ '' faceUnion SX))) ((m : ℤ) - 2) := by
  classical
  obtain ⟨δ, hδ, hmove⟩ := VertexMove.exists_plEquiv_moveVertices hQ hQc hK
  let : Fintype K.vertices := (finite_vertices hK.1).fintype
  have hKP : K.space = Q ×ˢ Icc lo top := hK.2
  -- vertex sets of the simplices of `X`, as sets of vertices of `K`
  have hverts : ∀ t ∈ SX, ∀ y ∈ t, y ∈ K.vertices := fun t ht y hy =>
    K.down_closed (hSX t ht) (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)
  let vS : Finset (F × ℝ) → Finset K.vertices := fun t => t.subtype (· ∈ K.vertices)
  have hmap : ∀ t ∈ SX, (vS t).map (Function.Embedding.subtype _) = t := fun t ht =>
    Finset.subtype_map_of_mem (hverts t ht)
  let S : Finset (Finset K.vertices) := SX.image vS
  let T : Finset K.vertices := S.biUnion id
  have hST : ∀ s ∈ S, s ⊆ T := fun s hs i hi => Finset.mem_biUnion.2 ⟨s, hs, hi⟩
  have hT : ∀ i ∈ T, ∃ t ∈ SX, (i : F × ℝ) ∈ t := by
    intro i hi
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨t, ht, (Finset.mem_subtype.1 his)⟩
  -- a radius keeping the vertices of `X` over `interior Q`
  obtain ⟨r, hr, hrU⟩ := VerticalGP.exists_pos_forall_mem (ι := K.vertices)
    (fun u => (u : F × ℝ).1)
    (U := fun u => if (u : F × ℝ).1 ∈ interior Q then interior Q else univ)
    (fun u => by split_ifs; exacts [isOpen_interior, isOpen_univ])
    (fun u => by split_ifs with h; exacts [h, trivial])
  -- general position of the projected vertices of `X`, one vertex at a time
  obtain ⟨P', hd, hfix, hg⟩ := VerticalGP.exists_genPosOn (fun u : K.vertices => (u : F × ℝ).1)
    T (lt_min hδ hr)
  let p' : K.vertices → F × ℝ := fun u => (P' u, (u : F × ℝ).2)
  let pos' : F × ℝ → F × ℝ := fun y => if h : y ∈ K.vertices then p' ⟨y, h⟩ else y
  have hpos' : ∀ u : K.vertices, pos' u = p' u := fun u => by simp [pos', u.2]
  have hint : ∀ i ∈ T, P' i ∈ interior Q := by
    intro i hi
    obtain ⟨t, ht, hit⟩ := hT i hi
    have hiQ := (hvert t ht _ hit).1
    have := hrU P' (fun u => (hd u).trans_le (min_le_right _ _)) i
    simpa [hiQ] using this
  obtain ⟨e, φ, he, hφinj, hφaff, hfaces⟩ := hmove pos'
    (fun u hu => by simp [pos', hu, p'])
    (fun u hu => by
      simp only [pos', hu, dite_true, p']
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
        ← dist_eq_norm]
      exact (hd ⟨u, hu⟩).trans_le (min_le_left _ _))
    (fun u hu hne => by
      by_cases huT : (⟨u, hu⟩ : K.vertices) ∈ T
      · obtain ⟨t, ht, hut⟩ := hT _ huT
        exact (hvert t ht u hut).1
      · exfalso
        apply hne
        simp only [pos', hu, dite_true, p', hfix _ huT])
  -- the image of a subfamily of `SX`
  have himg : ∀ S' ⊆ SX, φ '' faceUnion S' = VerticalGP.realize p' (S'.image vS) := by
    intro S' hS'
    simp only [faceUnion, image_iUnion₂, VerticalGP.realize, Finset.set_biUnion_finset_image]
    refine iUnion₂_congr fun t ht => ?_
    rw [hfaces t (hSX t (hS' ht)), VerticalGP.simplexSet_eq_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxV := hverts t (hS' ht) x hx
      exact ⟨⟨x, hxV⟩, Finset.mem_subtype.2 hx, (hpos' ⟨x, hxV⟩).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_subtype.1 hu, hpos' u⟩
  have hcard : ∀ s ∈ S, s.card ≤ m + 1 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap t ht]
    exact hdim t ht
  have hgp : VerticalGP.GenPosOn T fun i => (p' i).1 := hg
  refine ⟨e, φ, he, hφinj, hφaff, ?_, ?_, ?_, ?_⟩
  · -- (i): `X'` lies over `interior Q`, strictly above the base
    rw [himg SX subset_rfl]
    refine VerticalGP.realize_subset (hQc.interior.prod (convex_Ioc lo top)) fun s hs i hi => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have hit : (i : F × ℝ) ∈ t := Finset.mem_subtype.1 hi
    have hiP : (i : F × ℝ) ∈ Q ×ˢ Icc lo top := hKP ▸ K.vertices_subset_space i.2
    exact ⟨hint i (hST _ hs hi), (hvert t ht _ hit).2, hiP.2.2⟩
  · -- (i): `∂X` goes to the open top facet
    rw [himg Sb hSb]
    refine VerticalGP.realize_subset (hQc.interior.prod (convex_singleton top))
      fun s hs i hi => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have hit : (i : F × ℝ) ∈ t := Finset.mem_subtype.1 hi
    exact ⟨hint i (hST _ (Finset.mem_image_of_mem vS (hSb ht)) hi), htop t ht (i : F × ℝ) hit⟩
  · -- (ii)
    rw [himg SX subset_rfl]
    refine VerticalGP.isNonverticalPoly_realize hgp
      (fun s hs => ⟨hST s hs, (hcard s hs).trans (by omega)⟩) hQc fun s hs i hi => ?_
    exact interior_subset (hint i (hST s hs hi))
  · -- (iii)
    rw [himg SX subset_rfl]
    exact VerticalGP.dimLE_closure_doublePts hgp (fun s hs => ⟨hST s hs, hcard s hs⟩) hm

/-- **The moved complex** (input to Lemma 23). If `φ` is injective on `|K|` and affine on each
simplex of `K` (as in `exists_lemma22`), a subcomplex `L` of `K` is carried to a simplicial complex
whose space is `φ '' |L|` and whose faces are the images `φ '' s` of the faces of `L`. -/
theorem exists_mapComplex {E : Type*} [AddCommGroup E] [Module ℝ E] {K L : SimplicialComplex ℝ E}
    (hLK : L.faces ⊆ K.faces) {φ : E → E} (hinj : InjOn φ K.space)
    (haff : ∀ t ∈ K.faces, ∃ g : E →ᵃ[ℝ] E, EqOn φ g (convexHull ℝ (t : Set E))) :
    ∃ L' : SimplicialComplex ℝ E, L'.space = φ '' L.space ∧
      (∀ t, t ∈ L'.faces ↔ ∃ s ∈ L.faces, φ '' (s : Set E) = t) ∧
      (L.faces.Finite → L'.faces.Finite) := by
  have hLsp : L.space ⊆ K.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hLK hs, hxs⟩
  refine ⟨L.map φ (hinj.mono hLsp) fun s hs => haff s (hLK hs), SimplicialComplex.space_map,
    fun t => SimplicialComplex.mem_map_faces, SimplicialComplex.finite_faces_map⟩

end TopComb
