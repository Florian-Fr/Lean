module

public import TopComb.Nerve.LinearColorings
public import Mathlib.Data.Multiset.Fintype

/-!
# Linearly colored complexes and multicomplexes

Y. Civan, E. Yalçın, *Linear colorings of simplicial complexes and collapsing*, arXiv:math/0604628,
Section 3.

A multicomplex over a set `C` of colors is a set of multisets in `C` that contains all submultisets
of its elements. A coloring of the vertices of a simplicial complex `K` gives the multicomplex of
the multisets `S_κ` of colors of the faces `S` of `K`. A multicomplex `Γ` gives a simplicial complex
with vertices `(c, r)`, whose faces lie in the sets `{(c, r) | r < M(c)}` for `M ∈ Γ`.

* `TopComb.LinearColoring.IsLinearColoring.exists_labeling`: for a linear coloring the vertices of
  each color can be numbered such that every facet contains, with a vertex, all vertices of the same
  color with smaller numbers.
* `TopComb.LinearColoring.IsLinearColoring.exists_map_eq`: a linearly colored complex is
  isomorphic to the complex of its multicomplex.
* `TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex`,
  `TopComb.LinearColoring.multicomplex_complexOfMulticomplex`: every multicomplex is the
  multicomplex of a linearly colored complex.
-/

@[expose] public section

open scoped Classical
open PreAbstractSimplicialComplex

namespace TopComb.LinearColoring

variable {α C : Type*} {K : PreAbstractSimplicialComplex α} {κ : α → C} {Γ : Set (Multiset C)}

/-- The **multicomplex of a colored complex**: the multisets `S_κ` of the colors of the vertices of
the faces `S` of `K`, the empty face included. -/
def multicomplex (K : PreAbstractSimplicialComplex α) (κ : α → C) : Set (Multiset C) :=
  {M | ∃ S : Finset α, (S = ∅ ∨ S ∈ K) ∧ S.1.map κ = M}

/-- Proposition 3.3 of arXiv:math/0604628: the multisets `S_κ` form a multicomplex. -/
theorem isLowerSet_multicomplex : IsLowerSet (multicomplex K κ) := by
  rintro _ M' hM ⟨S, hS, rfl⟩
  obtain ⟨T, hT, rfl⟩ : ∃ T ≤ S.1, T.map κ = M' := by
    revert hM
    refine Quotient.inductionOn₂ M' S.1 fun l₁ l₂ => ?_
    rintro ⟨l, hp, hs⟩
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.1 hs
    exact ⟨l', hl'.subperm, Quot.sound hp⟩
  refine ⟨⟨T, Multiset.nodup_of_le hT S.2⟩, ?_, rfl⟩
  rcases Finset.eq_empty_or_nonempty ⟨T, Multiset.nodup_of_le hT S.2⟩ with h | h
  · exact .inl h
  · have hTS : (⟨T, Multiset.nodup_of_le hT S.2⟩ : Finset α) ⊆ S := Finset.val_le_iff.1 hT
    exact .inr ((K.isRelLowerSet_faces (hS.resolve_left fun e =>
      h.ne_empty (Finset.subset_empty.1 (e ▸ hTS)))).2 hTS h)

/-- The **simplicial complex `Δ(Γ)` of a multicomplex** `Γ`: the points `(c, r)` for a color `c` and
a number `r ≥ 0` form a face if they lie in the set `{(c, r) | r < M(c)}` for some `M ∈ Γ`. -/
def complexOfMulticomplex (Γ : Set (Multiset C)) : PreAbstractSimplicialComplex (C × ℕ) where
  faces := {s | s.Nonempty ∧ ∃ M ∈ Γ, s ⊆ M.toEnumFinset}
  isRelLowerSet_faces := fun _ ⟨hs, M, hM, h⟩ =>
    ⟨hs, fun _ hts ht => ⟨ht, M, hM, hts.trans h⟩⟩

/-- Proposition 3.5 of arXiv:math/0604628, first part: the first coordinate is a linear coloring of
the complex `Δ(Γ)`. -/
theorem isLinearColoring_complexOfMulticomplex :
    IsLinearColoring (complexOfMulticomplex Γ) Prod.fst := by
  have key {c : C} {r t : ℕ} (h : r ≤ t) : facetsAt (complexOfMulticomplex Γ) (c, t) ⊆
      facetsAt (complexOfMulticomplex Γ) (c, r) := by
    rintro F ⟨hF, ht⟩
    obtain ⟨-, M, hM, hFM⟩ := hF.1
    refine ⟨hF, hF.2 ⟨Finset.insert_nonempty (c, r) F, M, hM, Finset.insert_subset ?_ hFM⟩
      (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)⟩
    exact Multiset.mem_toEnumFinset _ _ |>.2 (h.trans_lt (Multiset.mem_toEnumFinset _ _ |>.1
      (hFM ht)))
  refine isLinearColoring_iff_subset_or.2 ?_
  rintro ⟨c, r⟩ ⟨_, t⟩ rfl
  exact (le_total r t).symm.imp key key

/-- Proposition 3.5 of arXiv:math/0604628, second part: the multicomplex of `Δ(Γ)` with this
coloring is `Γ`. -/
theorem multicomplex_complexOfMulticomplex (hΓ : IsLowerSet Γ) (h0 : 0 ∈ Γ) :
    multicomplex (complexOfMulticomplex Γ) Prod.fst = Γ := by
  ext M
  constructor
  · rintro ⟨S, rfl | ⟨-, N, hN, hS⟩, rfl⟩
    · exact h0
    · exact hΓ (Multiset.map_fst_le_of_subset_toEnumFinset hS) hN
  · intro hM
    refine ⟨M.toEnumFinset, ?_, M.map_toEnumFinset_fst⟩
    exact M.toEnumFinset.eq_empty_or_nonempty.imp id fun h => ⟨h, M, hM, subset_rfl⟩

/-- Corollary 3.7 of arXiv:math/0604628: for a linear coloring of a finite complex, the `n`
vertices of each color can be labeled with `0, …, n - 1` such that a facet that contains the vertex
`v` contains all vertices of the same color with smaller labels. -/
theorem IsLinearColoring.exists_labeling (hK : K.IsFinite) (h : IsLinearColoring K κ) :
    ∃ r : α → ℕ, (∀ i, Set.BijOn r {v ∈ K.vertices | κ v = i}
        (Set.Iio {v ∈ K.vertices | κ v = i}.ncard)) ∧
      ∀ F, Maximal (fun s => s ∈ K) F → ∀ v ∈ F, ∀ u ∈ K.vertices, κ u = κ v → r u ≤ r v →
        u ∈ F := by
  have : Finite ↥K.vertices := hK
  have hfin (v : α) : (facetsAt K v).Finite :=
    (isFinite_iff_faces_finite.1 hK).subset fun F hF => hF.1.1
  have hV (i : C) : {v ∈ K.vertices | κ v = i}.Finite := hK.subset fun _ hv => hv.1
  let e (v : α) : ℕ := if hv : v ∈ K.vertices then Finite.equivFin K.vertices ⟨v, hv⟩ else 0
  have he : Set.InjOn e K.vertices := fun u hu v hv huv => by
    simp only [e, hu, hv, dite_true] at huv
    exact congrArg Subtype.val ((Finite.equivFin K.vertices).injective (Fin.ext huv))
  let key (v : α) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual (facetsAt K v).ncard, e v)
  have hkey {u v : α} (huv : κ u = κ v) (hle : key u ≤ key v) : facetsAt K v ⊆ facetsAt K u := by
    refine (isLinearColoring_iff_subset_or.1 h u v huv).elim (fun h' => ?_) id
    refine (Set.eq_of_subset_of_ncard_le h' ?_ (hfin v)).ge
    rcases Prod.Lex.toLex_le_toLex.1 hle with hlt | heq
    · exact (OrderDual.toDual_lt_toDual.1 hlt).le
    · exact (congrArg OrderDual.ofDual heq.1).ge
  let r (v : α) : ℕ := {u | (u ∈ K.vertices ∧ κ u = κ v) ∧ key u < key v}.ncard
  have hr {u v : α} (hu : u ∈ K.vertices) (huv : κ u = κ v) (hlt : key u < key v) : r u < r v := by
    refine Set.ncard_lt_ncard ⟨fun x hx => ⟨⟨hx.1.1, hx.1.2.trans huv⟩, hx.2.trans hlt⟩, fun h' =>
      lt_irrefl _ (h' (a := u) ⟨⟨hu, huv⟩, hlt⟩).2⟩ ((hV (κ v)).subset fun x hx => hx.1)
  have hinj (i : C) : Set.InjOn r {v ∈ K.vertices | κ v = i} := fun u hu v hv huv => by
    rcases lt_trichotomy (key u) (key v) with hlt | heq | hlt
    · exact absurd huv (hr hu.1 (hu.2.trans hv.2.symm) hlt).ne
    · exact he hu.1 hv.1 (congrArg (fun x => (ofLex x).2) heq)
    · exact absurd huv (hr hv.1 (hv.2.trans hu.2.symm) hlt).ne'
  have hmaps (i : C) : Set.MapsTo r {v ∈ K.vertices | κ v = i}
      (Set.Iio {v ∈ K.vertices | κ v = i}.ncard) := by
    rintro v ⟨hv, rfl⟩
    exact Set.ncard_lt_ncard ⟨fun x hx => hx.1, fun h' =>
      lt_irrefl _ (h' (a := v) ⟨hv, rfl⟩).2⟩ (hV (κ v))
  refine ⟨r, fun i => ⟨hmaps i, hinj i, ?_⟩, fun F hF v hvF u hu huv hle => ?_⟩
  · refine (Set.eq_of_subset_of_ncard_le (hmaps i).image_subset ?_ (Set.finite_Iio _)).ge
    rw [(hinj i).ncard_image, Set.ncard_eq_toFinset_card']
    simp
  · have hle' : key u ≤ key v := not_lt.1 fun hlt =>
      (hr (mem_vertices_of_mem hF.1 hvF) huv.symm hlt).not_ge hle
    exact (hkey huv hle' ⟨hF, hvF⟩).2

/-- **A linearly colored complex is determined by its multicomplex**: Theorem 3.6 of
arXiv:math/0604628. For a linear coloring `κ` of a finite complex `K` with multicomplex `Γ`, there
is a map `f` that is injective on the vertices, preserves the colors, and maps the faces of `K` onto
the faces of `Δ(Γ)`. -/
theorem IsLinearColoring.exists_map_eq (hK : K.IsFinite) (h : IsLinearColoring K κ) :
    ∃ f : α → C × ℕ, Set.InjOn f K.vertices ∧ (∀ v, (f v).1 = κ v) ∧
      K.map f = complexOfMulticomplex (multicomplex K κ) := by
  obtain ⟨r, hr, hF⟩ := h.exists_labeling hK
  let f (v : α) : C × ℕ := (κ v, r v)
  have hf : Set.InjOn f K.vertices := fun u hu v hv huv =>
    (hr (κ v)).injOn ⟨hu, congrArg Prod.fst huv⟩ ⟨hv, rfl⟩ (congrArg Prod.snd huv)
  have key {F : Finset α} (hFK : Maximal (fun s => s ∈ K) F) :
      F.image f = (F.1.map κ).toEnumFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun v hv => ?_) ?_
    · rw [Multiset.mem_toEnumFinset, Multiset.count_map]
      have hv' := mem_vertices_of_mem hFK.1 hv
      have hsub : Finset.range (r v + 1) ⊆ (F.filter fun u => κ v = κ u).image r := by
        intro n hn
        have hn' : n ≤ r v := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        obtain ⟨u, ⟨hu, huv⟩, rfl⟩ := (hr (κ v)).surjOn
          (show n ∈ Set.Iio _ from hn'.trans_lt ((hr (κ v)).mapsTo ⟨hv', rfl⟩))
        exact Finset.mem_image_of_mem r (Finset.mem_filter.2 ⟨hF F hFK v hv u hu huv hn', huv.symm⟩)
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rwa [Finset.card_range] at this
    · rw [Multiset.card_toEnumFinset, Multiset.card_map, Finset.card_image_of_injOn
        (hf.mono fun v hv => mem_vertices_of_mem hFK.1 hv), Finset.card_val]
  refine ⟨f, hf, fun _ => rfl, SetLike.ext fun s => ?_⟩
  rw [mem_map_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨F, hSF, hFK⟩ := (isFinite_iff_faces_finite.1 hK).exists_le_maximal hS
    exact ⟨(K.isRelLowerSet_faces hS).1.image f, _, ⟨F, .inr hFK.1, rfl⟩,
      (Finset.image_subset_image hSF).trans (key hFK).subset⟩
  · rintro ⟨hs, _, ⟨S, hS, rfl⟩, hsS⟩
    have hS' : S ∈ K := hS.resolve_left fun e => by
      simp only [e, Finset.empty_val, Multiset.map_zero, Multiset.toEnumFinset] at hsS
      exact hs.ne_empty (by simpa using hsS)
    obtain ⟨F, hSF, hFK⟩ := (isFinite_iff_faces_finite.1 hK).exists_le_maximal hS'
    have hsF : s ⊆ F.image f := (key hFK).symm ▸ hsS.trans (Multiset.toEnumFinset_mono
      (Multiset.map_le_map (Finset.val_le_iff.2 hSF)))
    obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hsF
    exact ⟨T, (K.isRelLowerSet_faces hFK.1).2 hTF (Finset.image_nonempty.1 hs), rfl⟩

end TopComb.LinearColoring
