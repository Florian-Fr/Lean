module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Card
public import TopComb.Shelling.ShellingCompletion

/-!
# The echo of a two-dimensional complex

Let `K` be a pure two-dimensional complex. Its *echo* is the pure three-dimensional complex on two
copies of the vertices of `K` whose facets are the sets of four vertices that project onto a face of
`K`. The complex `K` is *quiet* if it contains all edges, but not all triangles, and if any four
vertices span at most two triangles of `K`.

* `TopComb.echo K`, `TopComb.mem_echo_iff`;
* `TopComb.faceCount_echo`: the numbers of faces of the echo;
* `TopComb.isAustere_echo`: **the echo of a quiet complex is austere**;
* `TopComb.exists_isShellingOrder_of_key`: a finite family of sets with `d + 1` elements can be
  arranged in a shelling order if a function with natural numbers as values satisfies a condition
  on pairs of sets;
* `TopComb.exists_isShellingOrder_echo`: **the echo has a shelling order if `K` has one in which no
  triangle is attached along its whole boundary**.

## References

* D. Bolognini, P. Sentinelli, *Non-extendably shellable skeleta of simplices*, arXiv:2605.24732,
  Section 3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb

variable {V α : Type*}

/-! ### Shelling orders from a function on the facets -/

/-- **Shelling orders from a function on the facets.** Let `𝓕` be a finite family of sets with
`d + 1` elements and `key` a function on sets with natural numbers as values. Suppose that for
`F ≠ G` in `𝓕` with `key F ≤ key G` there are `x ∈ G`, `x ∉ F`, and `S ∈ 𝓕` with `key S < key G`
and `G \ {x} ⊆ S`. Then the family, sorted by the values of `key`, is a shelling order. -/
theorem exists_isShellingOrder_of_key [DecidableEq V] {d : ℕ} (𝓕 : Finset (Finset V))
    (key : Finset V → ℕ) (hc : ∀ F ∈ 𝓕, #F = d + 1)
    (h : ∀ F ∈ 𝓕, ∀ G ∈ 𝓕, F ≠ G → key F ≤ key G →
      ∃ x ∈ G, x ∉ F ∧ ∃ S ∈ 𝓕, key S < key G ∧ G.erase x ⊆ S) :
    ∃ F : Fin #𝓕 → Finset V, IsShellingOrder d F ∧ ∀ G, G ∈ 𝓕 ↔ ∃ i, F i = G := by
  let r : Finset V → Finset V → Prop := fun F G => key F ≤ key G
  have : Std.Total r := ⟨fun F G => le_total (key F) (key G)⟩
  have : IsTrans (Finset V) r := ⟨fun _ _ _ h1 h2 => le_trans (α := ℕ) h1 h2⟩
  let l := 𝓕.toList.insertionSort r
  have hperm : l.Perm 𝓕.toList := List.perm_insertionSort r _
  have hlen : l.length = #𝓕 := by rw [hperm.length_eq, length_toList]
  have hmem : ∀ G, G ∈ l ↔ G ∈ 𝓕 := fun G => by rw [hperm.mem_iff, mem_toList]
  have hnd : l.Nodup := hperm.nodup_iff.2 (nodup_toList _)
  have hsort : l.Pairwise r := List.pairwise_insertionSort r _
  let F : Fin #𝓕 → Finset V := fun i => l.get (i.cast hlen.symm)
  have hF : ∀ G, G ∈ 𝓕 ↔ ∃ i, F i = G := fun G => by
    rw [← hmem, List.mem_iff_get]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.cast hlen, hi⟩, fun ⟨i, hi⟩ => ⟨i.cast hlen.symm, hi⟩⟩
  have hF' : ∀ i, F i ∈ 𝓕 := fun i => (hF _).2 ⟨i, rfl⟩
  have hinj : Function.Injective F := fun i j hij => by
    have := List.nodup_iff_injective_get.1 hnd hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hmono : ∀ i j, i < j → key (F i) ≤ key (F j) := fun i j hij =>
    List.pairwise_iff_get.1 hsort _ _ hij
  refine ⟨F, isShellingOrder_iff_diff_singleton.2 ⟨fun j => hc _ (hF' j), fun i j hij => ?_⟩, hF⟩
  obtain ⟨x, hx, hxi, S, hS, hSj, hxS⟩ := h _ (hF' i) _ (hF' j) (hinj.ne hij.ne) (hmono i j hij)
  obtain ⟨k, rfl⟩ := (hF S).1 hS
  have hkj : k < j := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with rfl | hlt
    · exact lt_irrefl _ hSj
    · exact absurd (hmono j k hlt) (not_le.2 hSj)
  refine ⟨k, hkj, x, mem_sdiff.2 ⟨hx, hxi⟩, Subset.antisymm (fun y hy => ?_) fun y hy =>
    mem_inter.2 ⟨hxS hy, mem_of_mem_erase hy⟩⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hy
  refine mem_erase.2 ⟨?_, h2⟩
  rintro rfl
  have h3 : F j ⊆ F k := by
    rw [← insert_erase hx]
    exact insert_subset h1 hxS
  exact hkj.ne' (hinj (eq_of_subset_of_card_le h3 (by rw [hc _ (hF' j), hc _ (hF' k)])))

variable [DecidableEq α] {K : PreAbstractSimplicialComplex α}

/-! ### The echo -/

/-- The **echo** of a complex `K` (Definition 3.9 of arXiv:2605.24732). Every vertex `v` of `K` is
replaced by the two vertices `(v, false)` and `(v, true)`. The facets are the sets of four vertices
that project onto a face of `K`. -/
def echo (K : PreAbstractSimplicialComplex α) : PreAbstractSimplicialComplex (α × Bool) where
  faces := {s | s.Nonempty ∧ ∃ F : Finset (α × Bool), #F = 4 ∧ F.image Prod.fst ∈ K ∧ s ⊆ F}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hne =>
    ⟨hne, let ⟨F, h1, h2, h3⟩ := hs.2; ⟨F, h1, h2, ht.trans h3⟩⟩⟩

omit [DecidableEq α] in
/-- A face of a pure complex of dimension two has at most three vertices. -/
theorem card_le_three_of_isPure (hK : K.IsPure 2) {s : Finset α} (hs : s ∈ K) : #s ≤ 3 := by
  obtain ⟨T, -, hT, hc⟩ := isPure_iff.1 hK s hs
  exact (card_le_card hT).trans hc.le

/-- **The faces of the echo** of a pure two-dimensional complex are the sets of at most four
vertices that project onto a face. -/
theorem mem_echo_iff (hK : K.IsPure 2) {s : Finset (α × Bool)} :
    s ∈ echo K ↔ #s ≤ 4 ∧ s.image Prod.fst ∈ K := by
  constructor
  · rintro ⟨hne, F, h1, h2, h3⟩
    exact ⟨h1 ▸ card_le_card h3, (K.isRelLowerSet_faces h2).2 (image_subset_image h3)
      (hne.image _)⟩
  · rintro ⟨h1, h2⟩
    have hne : s.Nonempty := image_nonempty.1 (K.isRelLowerSet_faces h2).1
    obtain ⟨T, hT, hsT, hc⟩ := isPure_iff.1 hK _ h2
    have h3 : s ⊆ T ×ˢ univ := fun x hx =>
      mem_product.2 ⟨hsT (mem_image_of_mem _ hx), mem_univ _⟩
    obtain ⟨F, hsF, hFT, hF⟩ := exists_subsuperset_card_eq h3 h1 (n := 4) (by
      rw [card_product, hc]; simp)
    refine ⟨hne, F, hF, (K.isRelLowerSet_faces hT).2 (fun x hx => ?_) ((hne.mono hsF).image _),
      hsF⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact (mem_product.1 (hFT hy)).1

/-! ### The numbers of faces -/

/-- The number of sets with `k` elements that project onto a given set `A` depends only on the
number of elements of `A`. -/
theorem card_filter_image_fst_eq (A : Finset α) (k : ℕ) :
    #{s ∈ (A ×ˢ (univ : Finset Bool)).powersetCard k | s.image Prod.fst = A} =
      #{s : Finset (Fin #A × Bool) | s.image Prod.fst = univ ∧ #s = k} := by
  let g : Fin #A ↪ α := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : univ.map g = A := by
    ext a
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (A.equivFin.symm i).2,
      fun ha => ⟨A.equivFin ⟨a, ha⟩, by simp [g]⟩⟩
  let G : Fin #A × Bool ↪ α × Bool := g.prodMap (Function.Embedding.refl _)
  have hG : ∀ t : Finset (Fin #A × Bool), (t.map G).image Prod.fst = (t.image Prod.fst).map g := by
    intro t
    rw [map_eq_image, map_eq_image, image_image, image_image]
    rfl
  rw [← card_map (mapEmbedding G).toEmbedding]
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hs, hk⟩, hA⟩
    have hsG : s ⊆ univ.map G := fun x hx => by
      have h1 : x.1 ∈ univ.map g := hg.symm ▸ (mem_product.1 (hs hx)).1
      obtain ⟨i, -, hi⟩ := mem_map.1 h1
      exact mem_map.2 ⟨(i, x.2), mem_univ _, Prod.ext hi rfl⟩
    obtain ⟨t, -, rfl⟩ := subset_map_iff.1 hsG
    refine ⟨t, ⟨map_injective g ?_, by rwa [card_map] at hk⟩, rfl⟩
    rw [← hG, hA, hg]
  · rintro ⟨t, ⟨ht, hk⟩, rfl⟩
    change (t.map G ⊆ _ ∧ #(t.map G) = k) ∧ (t.map G).image Prod.fst = A
    have h1 : (t.map G).image Prod.fst = A := by rw [hG, ht, hg]
    refine ⟨⟨fun x hx => mem_product.2 ⟨?_, mem_univ _⟩, by rw [card_map, hk]⟩, h1⟩
    exact h1 ▸ mem_image_of_mem Prod.fst hx

/-- **The numbers of faces of the echo.** Let `K` be a finite pure two-dimensional complex with
`f₀` vertices, `f₁` edges and `f₂` triangles. Then the echo has `2 f₀` vertices, `f₀ + 4 f₁` edges,
`4 f₁ + 8 f₂` triangles and `f₁ + 12 f₂` facets. -/
theorem faceCount_echo [Finite α] (hK : K.IsPure 2) :
    (echo K).faceCount 0 = 2 * K.faceCount 0 ∧
    (echo K).faceCount 1 = K.faceCount 0 + 4 * K.faceCount 1 ∧
    (echo K).faceCount 2 = 4 * K.faceCount 1 + 8 * K.faceCount 2 ∧
    (echo K).faceCount 3 = K.faceCount 1 + 12 * K.faceCount 2 := by
  classical
  let A : Finset (Finset α) := (Set.toFinite {s | s = ∅ ∨ s ∈ K}).toFinset
  have hA : ∀ s, s ∈ A ↔ s = ∅ ∨ s ∈ K := fun s => Set.Finite.mem_toFinset _
  have key : ∀ k < 4, (echo K).faceCount k = ∑ i ∈ range 4,
      K.augFaceCount i * #{s : Finset (Fin i × Bool) | s.image Prod.fst = univ ∧ #s = k + 1} := by
    intro k hk
    have h1 := sum_augFaces_eq_sum_range hA (fun s hs => card_le_three_of_isPure hK hs)
      fun i => #{s : Finset (Fin i × Bool) | s.image Prod.fst = univ ∧ #s = k + 1}
    simp only [smul_eq_mul] at h1
    rw [← h1]
    let B : Finset (Finset (α × Bool)) := (Set.toFinite {s | s ∈ echo K ∧ #s = k + 1}).toFinset
    have hB : ∀ s, s ∈ B ↔ s ∈ echo K ∧ #s = k + 1 := fun s => Set.Finite.mem_toFinset _
    have h2 : (echo K).faceCount k = #B := by
      rw [faceCount_def, ← Set.ncard_coe_finset]
      congr 1
      ext s
      exact (hB s).symm
    rw [h2, card_eq_sum_card_fiberwise (f := fun s => s.image Prod.fst) (t := A) fun s hs =>
      (hA _).2 (.inr ((mem_echo_iff hK).1 ((hB s).1 hs).1).2)]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter_image_fst_eq]
    congr 1
    ext s
    rw [mem_filter, mem_filter, hB, mem_echo_iff hK, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h3⟩, rfl⟩
      exact ⟨⟨fun x hx => mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩, h3⟩, rfl⟩
    · rintro ⟨⟨-, h3⟩, rfl⟩
      refine ⟨⟨⟨by omega, ((hA _).1 ha).resolve_left fun h => ?_⟩, h3⟩, rfl⟩
      rw [image_eq_empty.1 h, card_empty] at h3
      omega
  have c : ∀ k < 4, ∀ i < 4, #{s : Finset (Fin i × Bool) | s.image Prod.fst = univ ∧ #s = k + 1} =
      ([[0, 2, 0, 0], [0, 1, 4, 0], [0, 0, 4, 8], [0, 0, 1, 12]].getD k []).getD i 0 := by
    decide +kernel
  have key' : ∀ k < 4, (echo K).faceCount k = ∑ i ∈ range 4, K.augFaceCount i *
      ([[0, 2, 0, 0], [0, 1, 4, 0], [0, 0, 4, 8], [0, 0, 1, 12]].getD k []).getD i 0 :=
    fun k hk => (key k hk).trans (sum_congr rfl fun i hi => by rw [c k hk i (mem_range.1 hi)])
  rw [key' 0 (by omega), key' 1 (by omega), key' 2 (by omega), key' 3 (by omega)]
  simp only [sum_range_succ, range_zero, sum_empty, augFaceCount_succ, augFaceCount_zero,
    List.getD_cons_zero, List.getD_cons_succ]
  omega

/-! ### Quiet complexes -/

/-- A pure two-dimensional complex is **quiet** (Definition 3.7 of arXiv:2605.24732) if it contains
all vertices and edges, but not all triangles, and if every set of four vertices contains at most
two of its triangles. -/
structure IsQuiet (K : PreAbstractSimplicialComplex α) : Prop where
  /-- All facets are triangles. -/
  isPure : K.IsPure 2
  /-- Some triangle is not a face. -/
  exists_notMem : ∃ T : Finset α, #T = 3 ∧ T ∉ K
  /-- The complex contains all vertices and edges. -/
  mem_of_card_le : ∀ s : Finset α, s.Nonempty → #s ≤ 2 → s ∈ K
  /-- Four vertices span at most two triangles. -/
  ncard_le : ∀ S : Finset α, #S = 4 → {T | T ∈ K ∧ #T = 3 ∧ T ⊆ S}.ncard ≤ 2

/-- **The echo of a quiet complex is austere** (Theorem 3.11 of arXiv:2605.24732). -/
theorem isAustere_echo (hK : IsQuiet K) : IsAustere (echo K) 3 := by
  constructor
  · obtain ⟨T, hT, hTK⟩ := hK.exists_notMem
    obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < #T)
    refine ⟨insert (t, true) (T.image fun x => (x, false)), ?_, fun h => hTK ?_⟩
    · rw [card_insert_of_notMem (by simp),
        card_image_of_injective _ (Prod.mk_left_injective false), hT]
    · have := ((mem_echo_iff hK.isPure).1 h).2
      rwa [image_insert, image_image, show (Prod.fst ∘ fun x : α => (x, false)) = id from rfl,
        image_id, insert_eq_of_mem ht] at this
  · classical
    intro F hF hFK
    have hA : F.image Prod.fst ∉ K := fun h => hFK ((mem_echo_iff hK.isPure).2 ⟨hF.le, h⟩)
    have hne : F.Nonempty := card_pos.1 (by omega)
    have hA3 : 3 ≤ #(F.image Prod.fst) := by
      by_contra hlt
      exact hA (hK.mem_of_card_le _ (hne.image _) (by omega))
    -- three vertices that do not project onto a face are a minimal nonface
    have hmin : ∀ x ∈ F, (F.erase x).image Prod.fst ∉ K →
        Minimal (· ∉ augFaces (echo K)) (F.erase x) := by
      intro x hx hxK
      have hc : #(F.erase x) = 3 := by rw [card_erase_of_mem hx, hF]
      refine ⟨?_, fun M hM hMF => ?_⟩
      · change F.erase x ∉ augFaces (echo K)
        rw [mem_augFaces_of_nonempty (card_pos.1 (by omega))]
        exact fun h => hxK ((mem_echo_iff hK.isPure).1 h).2
      · by_contra hcon
        have h1 : #M < 3 := hc ▸ card_lt_card ⟨hMF, hcon⟩
        rcases M.eq_empty_or_nonempty with rfl | hMne
        · exact hM (.inl rfl)
        · refine hM (.inr ((mem_echo_iff hK.isPure).2 ⟨by omega, ?_⟩))
          exact hK.mem_of_card_le _ (hMne.image _) (card_image_le.trans (by omega))
    -- two vertices that can be removed
    obtain ⟨x, hx, y, hy, hxy, hxK, hyK⟩ : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧
        (F.erase x).image Prod.fst ∉ K ∧ (F.erase y).image Prod.fst ∉ K := by
      by_cases hinj : Set.InjOn Prod.fst (F : Set (α × Bool))
      · have hc4 : #(F.image Prod.fst) = 4 := (card_image_of_injOn hinj).trans hF
        have hB : #{x ∈ F | (F.erase x).image Prod.fst ∈ K} ≤ 2 := by
          have hfin : {T | T ∈ K ∧ #T = 3 ∧ T ⊆ F.image Prod.fst}.Finite :=
            (F.image Prod.fst).powerset.finite_toSet.subset fun T hT =>
              mem_coe.2 (mem_powerset.2 hT.2.2)
          rw [← Set.ncard_coe_finset]
          refine le_trans (Set.ncard_le_ncard_of_injOn (fun x => (F.erase x).image Prod.fst)
            (fun x hx => ?_) (fun x hx y hy h => ?_) hfin) (hK.ncard_le _ hc4)
          · obtain ⟨hxF, hxK⟩ := mem_filter.1 (mem_coe.1 hx)
            refine ⟨hxK, ?_, image_subset_image (erase_subset _ _)⟩
            rw [card_image_of_injOn (hinj.mono (coe_subset.2 (erase_subset _ _))),
              card_erase_of_mem hxF, hF]
          · have hxF := (mem_filter.1 (mem_coe.1 hx)).1
            have hyF := (mem_filter.1 (mem_coe.1 hy)).1
            by_contra hne
            have h1 : x.1 ∈ (F.erase y).image Prod.fst :=
              mem_image_of_mem _ (mem_erase.2 ⟨hne, hxF⟩)
            rw [show (F.erase y).image Prod.fst = (F.erase x).image Prod.fst from h.symm] at h1
            obtain ⟨z, hz, hzx⟩ := mem_image.1 h1
            obtain ⟨hzx', hzF⟩ := mem_erase.1 hz
            exact hzx' (hinj (mem_coe.2 hzF) (mem_coe.2 hxF) hzx)
        have h1 := card_filter_add_card_filter_not (s := F)
          fun x => (F.erase x).image Prod.fst ∈ K
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1
          (by omega : 1 < #{x ∈ F | (F.erase x).image Prod.fst ∉ K})
        obtain ⟨h2, h3⟩ := mem_filter.1 hx
        obtain ⟨h4, h5⟩ := mem_filter.1 hy
        exact ⟨x, h2, y, h4, hxy, h3, h5⟩
      · simp only [Set.InjOn, not_forall, mem_coe] at hinj
        obtain ⟨x, hx, y, hy, h, hxy⟩ := hinj
        have key : ∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y →
            (F.erase x).image Prod.fst = F.image Prod.fst := by
          intro x hx y hy h hxy
          refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
          by_cases hwx : w = x
          · subst hwx
            exact h ▸ mem_image_of_mem _ (mem_erase.2 ⟨hxy.symm, hy⟩)
          · exact mem_image_of_mem _ (mem_erase.2 ⟨hwx, hw⟩)
        exact ⟨x, hx, y, hy, hxy, by rwa [key x hx y hy h hxy],
          by rwa [key y hy x hx h.symm (Ne.symm hxy)]⟩
    refine ⟨F.erase x, F.erase y, fun h => ?_, erase_subset _ _, erase_subset _ _, hmin x hx hxK,
      hmin y hy hyK⟩
    exact notMem_erase x F (h ▸ mem_erase.2 ⟨hxy, hx⟩)

/-! ### Shelling the echo -/

section Shelling

/-- Four vertices that project onto three vertices contain both copies of one vertex `i` and one
copy of each of the other two. -/
theorem exists_double {F : Finset (α × Bool)} (hF : #F = 4) (hA : #(F.image Prod.fst) = 3) :
    ∃ i, (∀ b, (i, b) ∈ F) ∧ ∀ a ∈ F.image Prod.fst, a ≠ i → ∃ b, (a, b) ∈ F ∧ (a, !b) ∉ F := by
  obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := F)
    (t := F.image Prod.fst) (f := Prod.fst) (by omega) fun x hx => mem_image_of_mem _ hx
  obtain ⟨i, b⟩ := x
  obtain ⟨i', b'⟩ := y
  obtain rfl : i = i' := h
  have hb : b' = !b := by
    cases b <;> cases b' <;> simp_all
  subst hb
  have hi : ∀ c, (i, c) ∈ F := fun c => by
    rcases eq_or_ne c b with rfl | hc
    · exact hx
    · rwa [Bool.eq_not.2 hc]
  have himg : (F.erase (i, b)).image Prod.fst = F.image Prod.fst := by
    refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    by_cases hwx : w = (i, b)
    · subst hwx
      exact mem_image.2 ⟨(i, !b), mem_erase.2 ⟨hxy.symm, hy⟩, rfl⟩
    · exact mem_image_of_mem _ (mem_erase.2 ⟨hwx, hw⟩)
  have hinj : Set.InjOn Prod.fst (F.erase (i, b) : Set (α × Bool)) := by
    rw [← card_image_iff, himg, hA, card_erase_of_mem hx, hF]
  refine ⟨i, hi, fun a ha hai => ?_⟩
  obtain ⟨⟨a, c⟩, hw, rfl⟩ := mem_image.1 ha
  refine ⟨c, hw, fun hw' => ?_⟩
  replace hw' : (a, !c) ∈ F := hw'
  have h1 : (a, c) = (a, !c) := hinj
    (mem_coe.2 (mem_erase.2 ⟨fun h => hai (congrArg Prod.fst h), hw⟩))
    (mem_coe.2 (mem_erase.2 ⟨fun h => hai (congrArg Prod.fst h), hw'⟩)) rfl
  exact (Bool.eq_not_self c).1 (congrArg Prod.snd h1)

variable {m : ℕ} (T : Fin m → Finset α)

/-- The index of the first member of the family `T` that contains `A`. -/
noncomputable def firstIndex (A : Finset α) : ℕ := sInf {n | ∃ j : Fin m, j.1 = n ∧ A ⊆ T j}

variable {T}

omit [DecidableEq α] in
theorem firstIndex_le {A : Finset α} {j : Fin m} (h : A ⊆ T j) : firstIndex T A ≤ j :=
  Nat.sInf_le ⟨j, rfl, h⟩

omit [DecidableEq α] in
theorem exists_eq_firstIndex {A : Finset α} {j : Fin m} (h : A ⊆ T j) :
    ∃ i : Fin m, i.1 = firstIndex T A ∧ A ⊆ T i :=
  Nat.sInf_mem (s := {n | ∃ j : Fin m, j.1 = n ∧ A ⊆ T j}) ⟨j, j, rfl, h⟩

omit [DecidableEq α] in
theorem firstIndex_self (hT : IsShellingOrder 2 T) (j : Fin m) : firstIndex T (T j) = j := by
  obtain ⟨i, hi, h⟩ := exists_eq_firstIndex (Subset.refl (T j))
  rw [← hi, hT.injective (eq_of_subset_of_card_le h (by
    rw [IsShellingOrder.card_eq hT, IsShellingOrder.card_eq hT]))]

variable (T) in
open Classical in
/-- The function that orders the facets of the echo: first by the index of the first triangle that
contains the projection, then into three groups, and finally by the number of vertices in the second
copy. In the block of `T j` the facets with both copies of the vertex `f j` come first, and the
facets over the edges come last. -/
noncomputable def echoKey (f : Fin m → α) (F : Finset (α × Bool)) : ℕ :=
  15 * firstIndex T (F.image Prod.fst) +
    5 * (if #(F.image Prod.fst) = 2 then 2 else
      if ∃ j : Fin m, j.1 = firstIndex T (F.image Prod.fst) ∧ ∀ b, (f j, b) ∈ F then 0 else 1) +
    #{x ∈ F | x.2 = true}

theorem image_fst_insert_erase {G : Finset (α × Bool)} {a : α} {b : Bool} (h : (a, !b) ∈ G)
    {y : α × Bool} (hy : y.1 ∈ G.image Prod.fst) :
    (insert y (G.erase (a, b))).image Prod.fst = G.image Prod.fst := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    rcases mem_insert.1 hw with rfl | hw
    exacts [hy, mem_image_of_mem _ (mem_of_mem_erase hw)]
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    by_cases hwx : w = (a, b)
    · subst hwx
      exact mem_image.2 ⟨(a, !b), mem_insert_of_mem
        (mem_erase.2 ⟨fun h => (Bool.not_eq_self b).1 (congrArg Prod.snd h), h⟩), rfl⟩
    · exact mem_image_of_mem _ (mem_insert_of_mem (mem_erase.2 ⟨hwx, hw⟩))

theorem card_insert_erase {β : Type*} [DecidableEq β] {G : Finset β} {x y : β} (hx : x ∈ G)
    (hy : y ∉ G) : #(insert y (G.erase x)) = #G := by
  rw [card_insert_of_notMem fun h => hy (mem_of_mem_erase h), card_erase_add_one hx]

/-- The condition on pairs of facets for the order of the facets of the echo. -/
theorem echoKey_step (hT : IsShellingOrder 2 T) {f : Fin m → α} (hf : ∀ j, f j ∈ T j)
    (hf' : ∀ j, f j ∉ restrictionSet T j) {F G : Finset (α × Bool)} (hF : #F = 4) (hG : #G = 4)
    {jF jG : Fin m} (hFT : F.image Prod.fst ⊆ T jF) (hGT : G.image Prod.fst ⊆ T jG) (hFG : F ≠ G)
    (hkey : echoKey T f F ≤ echoKey T f G) :
    ∃ x ∈ G, x ∉ F ∧ ∃ S : Finset (α × Bool), (#S = 4 ∧ ∃ j, S.image Prod.fst ⊆ T j) ∧
      echoKey T f S < echoKey T f G ∧ G.erase x ⊆ S := by
  classical
  have hT3 : ∀ j, #(T j) = 3 := IsShellingOrder.card_eq hT
  have htrue : ∀ F : Finset (α × Bool), #F = 4 → #{x ∈ F | x.2 = true} ≤ 4 :=
    fun F h => (card_filter_le _ _).trans h.le
  -- bounds for the key
  have hkey_le : ∀ S : Finset (α × Bool), #S = 4 →
      echoKey T f S ≤ 15 * firstIndex T (S.image Prod.fst) + 14 := by
    intro S hS
    have := htrue S hS
    unfold echoKey
    split_ifs <;> omega
  have hkey_ge : ∀ S : Finset (α × Bool), 15 * firstIndex T (S.image Prod.fst) ≤ echoKey T f S :=
    fun S => by unfold echoKey; omega
  have hle : firstIndex T (F.image Prod.fst) ≤ firstIndex T (G.image Prod.fst) := by
    have h1 := hkey_ge F
    have h2 := hkey_le G hG
    omega
  obtain ⟨i, hi, hFi⟩ := exists_eq_firstIndex hFT
  obtain ⟨j, hj, hGj⟩ := exists_eq_firstIndex hGT
  have h2 : ∀ F : Finset (α × Bool), #F = 4 → 2 ≤ #(F.image Prod.fst) := by
    intro F hF
    have h1 : F ⊆ F.image Prod.fst ×ˢ univ := fun x hx =>
      mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩
    have h2 := card_le_card h1
    rw [card_product, hF, card_univ, Fintype.card_bool] at h2
    omega
  have hG23 : #(G.image Prod.fst) = 2 ∨ #(G.image Prod.fst) = 3 := by
    have h1 := h2 G hG
    have h3 := card_le_card hGj
    rw [hT3] at h3
    omega
  rcases hG23 with hG2 | hG3
  · -- `G` lies over an edge
    obtain ⟨x, hx, hxF⟩ : ∃ x ∈ G, x ∉ F := not_subset.1 fun h =>
      hFG (eq_of_subset_of_card_le h (by rw [hF, hG])).symm
    obtain ⟨r, hr, hrG⟩ := exists_mem_notMem_of_card_lt_card
      (by rw [hG2, hT3 j]; omega : #(G.image Prod.fst) < #(T j))
    have hGall : G = G.image Prod.fst ×ˢ univ := by
      refine eq_of_subset_of_card_le (fun x hx =>
        mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩) ?_
      rw [card_product, hG2, hG, card_univ, Fintype.card_bool]
    obtain ⟨a, b⟩ := x
    have hab : (a, !b) ∈ G := by
      rw [hGall]
      exact mem_product.2 ⟨mem_image.2 ⟨(a, b), hx, rfl⟩, mem_univ _⟩
    have hrG' : (r, false) ∉ G := fun h => hrG (mem_image_of_mem Prod.fst h)
    set S := insert (r, false) (G.erase (a, b)) with hS
    have hSc : #S = 4 := (card_insert_erase hx hrG').trans hG
    have hSj : S.image Prod.fst = T j := by
      have h1 : S.image Prod.fst = insert r (G.image Prod.fst) := by
        refine Subset.antisymm (fun z hz => ?_) (insert_subset
          (mem_image.2 ⟨_, mem_insert_self _ _, rfl⟩) fun z hz => ?_)
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
          rcases mem_insert.1 hw with rfl | hw
          exacts [mem_insert_self _ _,
            mem_insert_of_mem (mem_image_of_mem _ (mem_of_mem_erase hw))]
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
          by_cases hwx : w = (a, b)
          · subst hwx
            exact mem_image.2 ⟨(a, !b), mem_insert_of_mem
              (mem_erase.2 ⟨fun h => (Bool.not_eq_self b).1 (congrArg Prod.snd h), hab⟩), rfl⟩
          · exact mem_image_of_mem _ (mem_insert_of_mem (mem_erase.2 ⟨hwx, hw⟩))
      rw [h1]
      refine eq_of_subset_of_card_le (insert_subset hr hGj) ?_
      rw [card_insert_of_notMem hrG, hG2, hT3]
    refine ⟨(a, b), hx, hxF, S, ⟨hSc, j, hSj.le⟩, ?_, subset_insert _ _⟩
    have h3 := htrue S hSc
    unfold echoKey
    rw [hSj, firstIndex_self hT, ite_eq_right (by rw [hT3]; omega), ite_eq_left hG2, ← hj]
    split_ifs <;> omega
  · -- `G` lies over the triangle `T j`
    have hGT : G.image Prod.fst = T j := eq_of_subset_of_card_le hGj (by rw [hG3, hT3])
    obtain ⟨d, hd, hsingle⟩ := exists_double hG hG3
    have hdT : d ∈ T j := hGT ▸ mem_image_of_mem Prod.fst (hd true)
    have hkeyG : echoKey T f G = 15 * j + 5 * (if d = f j then 0 else 1) +
        #{x ∈ G | x.2 = true} := by
      unfold echoKey
      rw [← hj, ite_eq_right (by omega)]
      congr 4
      refine propext ⟨?_, fun h => ⟨j, rfl, h ▸ hd⟩⟩
      rintro ⟨j', hj', h⟩
      obtain rfl := Fin.ext hj'
      by_contra hne
      obtain ⟨b, -, hb⟩ := hsingle (f j') (hGT ▸ hf j') (Ne.symm hne)
      exact hb (h _)
    -- replacing a copy of `d` by the second copy of `f j`
    have hswap : d ≠ f j → ∀ b, (d, b) ∉ F → ∃ x ∈ G, x ∉ F ∧ ∃ S : Finset (α × Bool),
        (#S = 4 ∧ ∃ j, S.image Prod.fst ⊆ T j) ∧ echoKey T f S < echoKey T f G ∧
        G.erase x ⊆ S := by
      intro hne b hb
      obtain ⟨c, hc, hc'⟩ := hsingle (f j) (hGT ▸ hf j) (Ne.symm hne)
      set S := insert (f j, !c) (G.erase (d, b)) with hS
      have hSc : #S = 4 := (card_insert_erase (hd b) hc').trans hG
      have hSj : S.image Prod.fst = T j :=
        (image_fst_insert_erase (hd _) (hGT ▸ hf j)).trans hGT
      refine ⟨(d, b), hd b, hb, S, ⟨hSc, j, hSj.le⟩, ?_, subset_insert _ _⟩
      have h3 := htrue S hSc
      rw [hkeyG, ite_eq_right hne]
      unfold echoKey
      rw [hSj, firstIndex_self hT, ite_eq_right (by rw [hT3]; omega), ite_eq_left]
      · omega
      · refine ⟨j, rfl, fun e => ?_⟩
        rcases eq_or_ne e c with rfl | he
        · exact mem_insert_of_mem (mem_erase.2 ⟨fun h => hne (congrArg Prod.fst h).symm, hc⟩)
        · rw [Bool.eq_not.2 he]
          exact mem_insert_self _ _
    rcases hle.lt_or_eq with hlt | heq
    · -- `F` lies over an earlier triangle
      rw [← hi, ← hj] at hlt
      obtain ⟨k, hkj, x, hx, hk⟩ := (isShellingOrder_iff_diff_singleton.1 hT).2 i j hlt
      obtain ⟨hxj, hxi⟩ := mem_sdiff.1 hx
      have hxF : ∀ b, (x, b) ∉ F := fun b h => hxi (hFi (mem_image_of_mem Prod.fst h))
      by_cases hxd : x = d
      · subst hxd
        refine hswap (fun h => hf' j (h ▸ ?_)) true (hxF _)
        exact mem_restrictionSet_iff_erase_subset.2 ⟨hxj, k, hkj, hk ▸ inter_subset_left⟩
      · obtain ⟨b, hb, hb'⟩ := hsingle x (hGT ▸ hxj) hxd
        obtain ⟨s, hs, hsj⟩ : ∃ s ∈ T k, s ∉ T j := not_subset.1 fun h =>
          hkj.ne (hT.injective (eq_of_subset_of_card_le h (by rw [hT3, hT3])))
        have hsG : (s, false) ∉ G := fun h => hsj (hGT ▸ mem_image_of_mem Prod.fst h)
        set S := insert (s, false) (G.erase (x, b)) with hS
        have hSc : #S = 4 := (card_insert_erase hb hsG).trans hG
        have hSk : S.image Prod.fst ⊆ T k := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
          rcases mem_insert.1 hw with rfl | hw
          · exact hs
          · obtain ⟨hwx, hwG⟩ := mem_erase.1 hw
            have h1 : w.1 ∈ (T j).erase x := by
              refine mem_erase.2 ⟨fun h => ?_, hGT ▸ mem_image_of_mem _ hwG⟩
              obtain ⟨y, c⟩ := w
              obtain rfl : y = x := h
              rcases eq_or_ne c b with rfl | hc
              · exact hwx rfl
              · exact hb' (Bool.eq_not.2 hc ▸ hwG)
            exact inter_subset_left (hk ▸ h1)
        refine ⟨(x, b), hb, hxF b, S, ⟨hSc, k, hSk⟩, ?_, subset_insert _ _⟩
        have h3 := hkey_le S hSc
        have h4 := firstIndex_le hSk
        have h5 : k.1 < j.1 := hkj
        rw [hkeyG]
        omega
    · -- `F` lies over the same triangle
      obtain rfl : i = j := Fin.ext (by omega)
      have hF3 : #(F.image Prod.fst) = 3 := by
        have h1 := card_le_card hFi
        have h3 := h2 F hF
        rw [hT3] at h1
        by_contra hne
        have h4 : #(F.image Prod.fst) = 2 := by omega
        have h5 : 15 * i + 10 ≤ echoKey T f F := by
          unfold echoKey
          rw [ite_eq_left h4, ← hi]
          omega
        have h6 := htrue G hG
        rw [hkeyG] at hkey
        split_ifs at hkey <;> omega
      have hFT : F.image Prod.fst = T i := eq_of_subset_of_card_le hFi (by rw [hF3, hT3])
      obtain ⟨e, he, hsingle'⟩ := exists_double hF hF3
      by_cases hdF : ∀ b, (d, b) ∈ F
      · -- both copies of `d` lie in `F` and `G`
        have hkeyF : echoKey T f F = 15 * i + 5 * (if d = f i then 0 else 1) +
            #{x ∈ F | x.2 = true} := by
          have hed : e = d := by
            by_contra hne
            obtain ⟨b, -, hb⟩ := hsingle' d (hFT ▸ hdT) (Ne.symm hne)
            exact hb (hdF _)
          subst hed
          unfold echoKey
          rw [← hi, ite_eq_right (by omega)]
          congr 4
          refine propext ⟨?_, fun h => ⟨i, rfl, h ▸ hdF⟩⟩
          rintro ⟨j', hj', h⟩
          obtain rfl := Fin.ext hj'
          by_contra hne
          obtain ⟨b, -, hb⟩ := hsingle' (f j') (hFT ▸ hf j') (Ne.symm hne)
          exact hb (h _)
        obtain ⟨a, haG, haF⟩ : ∃ a, (a, true) ∈ G ∧ (a, true) ∉ F := by
          by_contra hcon
          push Not at hcon
          have h1 : {x ∈ G | x.2 = true} = {x ∈ F | x.2 = true} := by
            refine eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
            obtain ⟨hxG, hx2⟩ := mem_filter.1 hx
            obtain ⟨a, b⟩ := x
            obtain rfl : b = true := hx2
            exact mem_filter.2 ⟨hcon a hxG, rfl⟩
          refine hFG (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hF, hG]))
          obtain ⟨a, b⟩ := x
          cases b with
          | true =>
            have h3 : (a, true) ∈ {x ∈ G | x.2 = true} := by
              rw [h1]
              exact mem_filter.2 ⟨hx, rfl⟩
            exact (mem_filter.1 h3).1
          | false =>
            by_cases had : a = d
            · exact had ▸ hd _
            · have haT : a ∈ T i := hFT ▸ mem_image_of_mem Prod.fst hx
              obtain ⟨b, hb, -⟩ := hsingle a (hGT ▸ haT) had
              cases b with
              | false => exact hb
              | true =>
                have h3 := hcon a hb
                have hed : a ≠ e := fun h => by
                  obtain ⟨c, -, hc⟩ := hsingle' d (hFT ▸ hdT) (fun h' => had (h.trans h'.symm))
                  exact hc (hdF _)
                obtain ⟨c, -, hc⟩ := hsingle' a (hFT ▸ haT) hed
                cases c
                exacts [absurd h3 hc, absurd hx hc]
        have had : a ≠ d := fun h => haF (h ▸ hdF _)
        have haT : a ∈ T i := hGT ▸ mem_image_of_mem Prod.fst haG
        have haG' : (a, false) ∉ G := by
          obtain ⟨b, hb, hb'⟩ := hsingle a (hGT ▸ haT) had
          cases b
          exacts [absurd haG hb', hb']
        set S := insert (a, false) (G.erase (a, true)) with hS
        have hSc : #S = 4 := (card_insert_erase haG haG').trans hG
        have hSi : S.image Prod.fst = T i := by
          rw [← hGT]
          refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
            rcases mem_insert.1 hw with rfl | hw
            exacts [hGT ▸ haT, mem_image_of_mem _ (mem_of_mem_erase hw)]
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
            by_cases hwx : w = (a, true)
            · subst hwx
              exact mem_image.2 ⟨(a, false), mem_insert_self _ _, rfl⟩
            · exact mem_image_of_mem _ (mem_insert_of_mem (mem_erase.2 ⟨hwx, hw⟩))
        refine ⟨(a, true), haG, haF, S, ⟨hSc, i, hSi.le⟩, ?_, subset_insert _ _⟩
        have hcard : #{x ∈ S | x.2 = true} < #{x ∈ G | x.2 = true} := by
          refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
          · obtain ⟨hxS, hx2⟩ := mem_filter.1 hx
            rcases mem_insert.1 hxS with rfl | hxS
            · simp at hx2
            · exact mem_filter.2 ⟨mem_of_mem_erase hxS, hx2⟩
          · have h1 := (mem_filter.1 (h (mem_filter.2 ⟨haG, rfl⟩))).1
            rcases mem_insert.1 h1 with h1 | h1
            · simp at h1
            · exact notMem_erase _ _ h1
        have hdS : ∀ b, (d, b) ∈ S := fun b =>
          mem_insert_of_mem (mem_erase.2 ⟨fun h => had (congrArg Prod.fst h).symm, hd b⟩)
        rw [hkeyG]
        unfold echoKey
        rw [hSi, firstIndex_self hT, ite_eq_right (by rw [hT3]; omega)]
        by_cases hdf : d = f i
        · rw [ite_eq_left hdf, ite_eq_left ⟨i, rfl, hdf ▸ hdS⟩]
          omega
        · rw [ite_eq_right hdf]
          split_ifs <;> omega
      · -- some copy of `d` is missing in `F`
        obtain ⟨b, hb⟩ := not_forall.1 hdF
        refine hswap (fun hdf => ?_) b hb
        have h1 : 15 * i + 5 ≤ echoKey T f F := by
          unfold echoKey
          rw [← hi, ite_eq_right (by omega), ite_eq_right]
          · omega
          · rintro ⟨j', hj', h⟩
            obtain rfl := Fin.ext hj'
            exact hdF (hdf ▸ h)
        have h3 := htrue G hG
        rw [hkeyG, ite_eq_left hdf] at hkey
        omega

/-- **The echo of a shellable complex** (Theorem 3.12 of arXiv:2605.24732). Let `T` be a shelling
order of a pure two-dimensional complex in which no triangle is attached along its whole boundary.
Then the echo of the complex has a shelling order. The members of this order are the facets of the
echo. -/
theorem exists_isShellingOrder_echo (hT : IsShellingOrder 2 T)
    (hno : ∀ j, ¬ IsSpanningFacet T j) : ∃ (n : ℕ) (F : Fin n → Finset (α × Bool)),
      IsShellingOrder 3 F ∧ ofFacets F = echo (ofFacets T) ∧
      ∀ G, (∃ i, F i = G) ↔ #G = 4 ∧ ∃ j, G.image Prod.fst ⊆ T j := by
  classical
  have hf : ∀ j, ∃ x ∈ T j, x ∉ restrictionSet T j := fun j => not_subset.1 fun h =>
    hno j (isSpanningFacet_iff.2 (Subset.antisymm (restrictionSet_subset T j) h))
  choose f hf hf' using hf
  let 𝓕 : Finset (Finset (α × Bool)) :=
    {G ∈ ((univ.biUnion T) ×ˢ univ).powersetCard 4 | ∃ j, G.image Prod.fst ⊆ T j}
  have hmem : ∀ G, G ∈ 𝓕 ↔ #G = 4 ∧ ∃ j, G.image Prod.fst ⊆ T j := fun G => by
    rw [mem_filter, mem_powersetCard]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun ⟨h1, j, h2⟩ => ⟨⟨fun x hx => ?_, h1⟩, j, h2⟩⟩
    exact mem_product.2 ⟨mem_biUnion.2 ⟨j, mem_univ _, h2 (mem_image_of_mem _ hx)⟩, mem_univ _⟩
  obtain ⟨F, hF, hF'⟩ := exists_isShellingOrder_of_key (d := 3) 𝓕 (echoKey T f)
    (fun G hG => ((hmem G).1 hG).1) fun F hF G hG hFG hkey => by
      obtain ⟨hF4, jF, hFT⟩ := (hmem F).1 hF
      obtain ⟨hG4, jG, hGT⟩ := (hmem G).1 hG
      obtain ⟨x, hx, hxF, S, hS, h1, h2⟩ := echoKey_step hT hf hf' hF4 hG4 hFT hGT hFG hkey
      exact ⟨x, hx, hxF, S, (hmem S).2 hS, h1, h2⟩
  have hfac : ∀ G, (∃ i, F i = G) ↔ #G = 4 ∧ ∃ j, G.image Prod.fst ⊆ T j := fun G =>
    (hF' G).symm.trans (hmem G)
  refine ⟨_, F, hF, SetLike.ext fun s => ?_, hfac⟩
  rw [mem_ofFacets_iff]
  refine and_congr_right fun _ => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨G, h1, h2, h3⟩ => ?_⟩
  · obtain ⟨h1, j, h2⟩ := (hfac (F i)).1 ⟨i, rfl⟩
    exact ⟨F i, h1, mem_ofFacets_iff.2 ⟨(card_pos.1 (by omega)).image _, j, h2⟩, hi⟩
  · obtain ⟨i, rfl⟩ := (hfac G).2 ⟨h1, (mem_ofFacets_iff.1 h2).2⟩
    exact ⟨i, h3⟩

end Shelling

end TopComb
