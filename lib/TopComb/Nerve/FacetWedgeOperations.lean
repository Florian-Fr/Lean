module

public import TopComb.Nerve.ContractibleUnions
public import TopComb.Nerve.FacetWedge
public import TopComb.PosetFibers.Gluing
public import TopComb.Simplicial.WedgeComplex

/-!
# Complexes that are contractible after removing facets: suspensions and wedges

Let `K` be a simplicial complex that is contractible after the removal of some of its facets, where
the `j`-th facet has dimension `d j` (`TopComb.Nerve.IsFacetWedge K d`). Then `K` is homotopy
equivalent to the wedge of the spheres `S^{d j}`
(`TopComb.Nerve.IsFacetWedge.nonempty_homotopyEquiv`). This property is preserved by the operations
on complexes that correspond to suspensions and wedges of the spheres:

* `TopComb.Nerve.IsFacetWedge.suspension`: the suspension of `K`, with the dimensions `d j + 1`.
* `TopComb.Nerve.IsFacetWedge.map_sup_point`: the disjoint union of `K` and a point, with one more
  facet, of dimension `0`.
* `TopComb.Nerve.IsFacetWedge.wedgeComplex`: the wedge of two complexes at vertices that do not
  form facets.

For the union of two path-connected complexes with contractible intersection:

* `TopComb.Nerve.nonempty_homotopyEquiv_wedgeComplex`: if `A ∩ B` is contractible, then `A ∪ B` is
  homotopy equivalent to the wedge of `B` and any complex homotopy equivalent to `A`.
* `TopComb.Nerve.exists_isFacetWedge_sup`: if moreover `A` and `B` are homotopy equivalent to
  complexes with the property above, then so is `A ∪ B`, and the family of dimensions is the
  disjoint union of the two families.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.Nerve

variable {ι κ J : Type*}

/-- The complex `K` is contractible after the removal of a family of facets of the dimensions
`d j`, `j ∈ J`. -/
def IsFacetWedge (K : PreAbstractSimplicialComplex ι) (d : J → ℕ) : Prop :=
  ∃ (L : PreAbstractSimplicialComplex ι) (F : J → Finset ι), ContractibleSpace (Poly L) ∧
    (∀ j k, F j ⊆ F k → j = k) ∧ (∀ j, F j ∉ L) ∧ (∀ s, s ∈ K ↔ s ∈ L ∨ ∃ j, s = F j) ∧
      ∀ j, (F j).card = d j + 1

/-- A complex that is contractible after the removal of facets is homotopy equivalent to a wedge of
spheres. -/
theorem IsFacetWedge.nonempty_homotopyEquiv {ι J : Type u} {K : PreAbstractSimplicialComplex ι}
    {d : J → ℕ} (h : IsFacetWedge K d) : Nonempty (Poly K ≃ₕ TopCat.sphereWedge.{u} d) := by
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h
  have h := nonempty_homotopyEquiv_sphereWedge_of_removed_facets F hmax hF hK
  rwa [show (fun j => (F j).card - 1) = d from funext fun j => by rw [hd]; rfl] at h

/-- A contractible complex, with no facets removed. -/
theorem isFacetWedge_of_contractibleSpace [IsEmpty J] {K : PreAbstractSimplicialComplex ι}
    [h : ContractibleSpace (Poly K)] (d : J → ℕ) : IsFacetWedge K d :=
  ⟨K, isEmptyElim, h, isEmptyElim, isEmptyElim, fun _ => by simp, isEmptyElim⟩

/-- Another set of indices for the facets. -/
theorem IsFacetWedge.reindex {J' : Type*} {K : PreAbstractSimplicialComplex ι} {d : J → ℕ}
    (h : IsFacetWedge K d) (e : J' ≃ J) : IsFacetWedge K (d ∘ e) := by
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h
  refine ⟨L, F ∘ e, hL, fun j k h => e.injective (hmax _ _ h), fun j => hF _, fun s => ?_,
    fun j => hd _⟩
  rw [hK, e.surjective.exists]
  rfl

/-- An injective map of the vertices. -/
theorem IsFacetWedge.map [DecidableEq κ] {K : PreAbstractSimplicialComplex ι} {d : J → ℕ}
    (h : IsFacetWedge K d) (f : ι ↪ κ) : IsFacetWedge (K.map f) d := by
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h
  have hinj := Finset.image_injective f.injective
  refine ⟨L.map f, fun j => (F j).image f, (relabelHomeomorph L f).symm.contractibleSpace,
    fun j k h => hmax j k ((Finset.image_subset_image_iff f.injective).1 h), fun j h => ?_,
    fun s => ?_, fun j => by rw [Finset.card_image_of_injective _ f.injective, hd]⟩
  · obtain ⟨t, ht, h⟩ := mem_map_iff.1 h
    exact hF j (hinj h ▸ ht)
  · rw [mem_map_iff, mem_map_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ((hK t).1 ht).imp (fun h => ⟨t, h, rfl⟩) fun ⟨j, hj⟩ => ⟨j, by rw [hj]⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨t, (hK t).2 (Or.inl ht), rfl⟩, ⟨F j, (hK _).2 (Or.inr ⟨j, rfl⟩), rfl⟩]

/-- **An isolated point** gives one more facet, of dimension `0`. -/
theorem IsFacetWedge.map_sup_point [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {d : J → ℕ} (h : IsFacetWedge K d) (f : ι ↪ κ) {t : κ} (ht : ∀ x, f x ≠ t) :
    IsFacetWedge (K.map f ⊔ point t) fun j : Option J => j.elim 0 d := by
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h.map f
  have hv : ∀ s ∈ K.map f, t ∉ s := fun s hs hts => by
    obtain ⟨r, -, rfl⟩ := mem_map_iff.1 hs
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hts
    exact ht x hx
  have hFK (j : J) : F j ∈ K.map f := (hK _).2 (Or.inr ⟨j, rfl⟩)
  refine ⟨L, fun j => j.elim {t} F, hL, ?_, ?_, fun s => ?_, ?_⟩
  · rintro (_ | j) (_ | k) h
    · rfl
    · exact (hv _ (hFK k) (Finset.singleton_subset_iff.1 h)).elim
    · obtain ⟨x, hx⟩ := ((K.map f).isRelLowerSet_faces (hFK j)).1
      exact (hv _ (hFK j) (Finset.mem_singleton.1 (h hx) ▸ hx)).elim
    · exact congrArg some (hmax j k h)
  · rintro (_ | j)
    · exact fun h => hv {t} ((hK _).2 (Or.inl h)) (Finset.mem_singleton_self t)
    · exact hF j
  · rw [mem_sup_iff, hK, mem_point, Option.exists, or_assoc, or_comm (a := ∃ _, _)]
    rfl
  · rintro (_ | j)
    exacts [Finset.card_singleton t, hd j]

/-- **The suspension** has facets of one dimension more. -/
theorem IsFacetWedge.suspension {K : PreAbstractSimplicialComplex ι} {d : J → ℕ}
    (h : IsFacetWedge K d) : IsFacetWedge (suspension K) fun j => d j + 1 := by
  classical
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h
  let L' := Nerve.suspension L ⊔ K.join (simplex {false})
  have hLK : L ≤ K := fun s hs => (hK s).2 (Or.inl hs)
  have hinf : Nerve.suspension L ⊓ K.join (simplex {false}) = L.join (simplex {false}) := by
    refine SetLike.ext fun s => ?_
    have h₁ : s.toRight = ∅ ∨ s.toRight ∈ simplex {false} ↔ s.toRight ⊆ {false} := by
      rw [mem_simplex, Finset.subset_singleton_iff]
      constructor
      · rintro (h | h)
        exacts [Or.inl h, h.2]
      · rintro (h | h)
        exacts [Or.inl h, Or.inr (by rw [h]; exact ⟨Finset.singleton_nonempty _, Or.inr rfl⟩)]
    rw [mem_inf, Nerve.suspension, PreAbstractSimplicialComplex.mem_join_iff,
      PreAbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_join_iff, h₁,
      eq_empty_or_mem_sphereZero_iff]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, h.2.1, Or.inl h.2.2⟩, h.1,
      h.2.1.imp_right fun h => hLK h, h.2.2⟩⟩
  have := contractibleSpace_suspension L
  have := contractibleSpace_join_simplex K false
  have : ContractibleSpace (Poly (Nerve.suspension L ⊓ K.join (simplex {false}))) := by
    rw [hinf]
    exact contractibleSpace_join_simplex L false
  obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup (Nerve.suspension L)
    (K.join (simplex {false}))
  have hFne (j : J) : (F j).Nonempty := Finset.card_pos.1 (by rw [hd]; omega)
  refine ⟨L', fun j => (F j).disjSum {true}, e.symm.contractibleSpace, fun j k h => ?_,
    fun j h => ?_, fun s => ?_, fun j => by rw [Finset.card_disjSum, hd, Finset.card_singleton]⟩
  · refine hmax j k fun x hx => ?_
    exact Finset.inl_mem_disjSum.1 (h (Finset.inl_mem_disjSum.2 hx))
  · rcases h with h | h
    · have h := (PreAbstractSimplicialComplex.mem_join_iff.1 h).2.1
      rw [Finset.toLeft_disjSum] at h
      exact hF j (h.resolve_left (hFne j).ne_empty)
    · have h := (PreAbstractSimplicialComplex.mem_join_iff.1 h).2.2
      rw [Finset.toRight_disjSum] at h
      have h := (mem_simplex.1 (h.resolve_left (Finset.singleton_ne_empty _))).2
      simpa using h (Finset.mem_singleton_self true)
  · constructor
    · intro hs
      obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
      by_cases h : s.toRight = {true}
      · rcases hl with hl | hl
        · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_join_iff.2
            ⟨hne, Or.inl hl, hr⟩))
        · rcases (hK _).1 hl with hl | ⟨j, hj⟩
          · exact Or.inl (Or.inl (PreAbstractSimplicialComplex.mem_join_iff.2
              ⟨hne, Or.inr hl, hr⟩))
          · refine Or.inr ⟨j, ?_⟩
            change s = (F j).disjSum {true}
            rw [← hj, ← h, Finset.toLeft_disjSum_toRight]
      · refine Or.inl (Or.inr (PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne, hl, ?_⟩))
        refine hr.imp_right fun hr => ?_
        rcases mem_sphereZero.1 hr with h' | h'
        · rw [h']
          exact mem_simplex.2 ⟨Finset.singleton_nonempty _, subset_rfl⟩
        · exact (h h').elim
    · rintro ((hs | hs) | ⟨j, rfl⟩)
      · obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
        exact PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne, hl.imp_right fun h => hLK h, hr⟩
      · obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hs
        refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne, hl, hr.imp_right fun h => ?_⟩
        have h := mem_simplex.1 h
        exact mem_sphereZero.2 (Or.inl ((Finset.subset_singleton_iff.1 h.2).resolve_left
          h.1.ne_empty))
      · refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨?_, Or.inr ?_, Or.inr ?_⟩
        · exact ⟨Sum.inr true, Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self _)⟩
        · rw [Finset.toLeft_disjSum]
          exact (hK _).2 (Or.inr ⟨j, rfl⟩)
        · rw [Finset.toRight_disjSum]
          exact mem_sphereZero.2 (Or.inr rfl)

/-! ### Wedges -/

theorem contractibleSpace_point (v : ι) : ContractibleSpace (Poly (point v)) := by
  classical
  refine contractibleSpace_poly_top_of_isCone (v := v) ⟨mem_point.2 rfl, fun s hs => ?_⟩
  rw [mem_point] at hs ⊢
  rw [hs, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]

theorem exists_singleton_mem (K : PreAbstractSimplicialComplex ι) [h : Nonempty (Poly K)] :
    ∃ v, {v} ∈ K := by
  obtain ⟨p⟩ := h
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces p.2).1
  exact ⟨v, (K.isRelLowerSet_faces p.2).2 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)⟩

/-- Two maps from a contractible space into a path-connected space are homotopic. -/
theorem homotopic_of_contractible_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [PathConnectedSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨x, h⟩ := id_nullhomotopic X
  have hf := (ContinuousMap.Homotopic.refl f).comp h
  have hg := (ContinuousMap.Homotopic.refl g).comp h
  rw [ContinuousMap.comp_id] at hf hg
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f x) (g x)
  exact hf.trans (ContinuousMap.Homotopic.trans ⟨⟨⟨fun p => γ p.1, by fun_prop⟩,
    fun _ => γ.source, fun _ => γ.target⟩⟩ hg.symm)

/-- The wedge of two contractible complexes is contractible. -/
theorem contractibleSpace_wedgeComplex [DecidableEq ι] [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {M : PreAbstractSimplicialComplex κ} {v : ι} {w : κ}
    (hv : {v} ∈ K) (hw : {w} ∈ M) [ContractibleSpace (Poly K)] [ContractibleSpace (Poly M)] :
    ContractibleSpace (Poly (wedgeComplex K v M w)) := by
  have : ContractibleSpace (Poly (K.map (Sum.inl : ι → ι ⊕ κ))) :=
    (relabelHomeomorph K Function.Embedding.inl).symm.contractibleSpace
  have : ContractibleSpace (Poly (M.map (wedgeInr v w))) :=
    (relabelHomeomorph M (wedgeInr v w)).symm.contractibleSpace
  have : ContractibleSpace (Poly (K.map (Sum.inl : ι → ι ⊕ κ) ⊓ M.map (wedgeInr v w))) := by
    rw [map_inl_inf_map_wedgeInr hv hw]
    exact contractibleSpace_point _
  obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup (K.map (Sum.inl : ι → ι ⊕ κ))
    (M.map (wedgeInr v w))
  exact e.symm.contractibleSpace

/-- **The wedge of two complexes** with facets whose removal gives contractible complexes. -/
theorem IsFacetWedge.exists_wedgeComplex [DecidableEq ι] [DecidableEq κ] {J' : Type*}
    {K : PreAbstractSimplicialComplex ι} {M : PreAbstractSimplicialComplex κ} {d : J → ℕ}
    {d' : J' → ℕ} (h : IsFacetWedge K d) (h' : IsFacetWedge M d') :
    ∃ v w, {v} ∈ K ∧ {w} ∈ M ∧ IsFacetWedge (wedgeComplex K v M w) (Sum.elim d d') := by
  obtain ⟨L, F, hL, hmax, hF, hK, hd⟩ := h
  obtain ⟨L', F', hL', hmax', hF', hM, hd'⟩ := h'
  obtain ⟨v, hv⟩ := exists_singleton_mem L
  obtain ⟨w, hw⟩ := exists_singleton_mem L'
  have hLK : L ≤ K := fun s hs => (hK s).2 (Or.inl hs)
  have hLM : L' ≤ M := fun s hs => (hM s).2 (Or.inl hs)
  have hFK (j : J) : F j ∈ K := (hK _).2 (Or.inr ⟨j, rfl⟩)
  have hFM (j : J') : F' j ∈ M := (hM _).2 (Or.inr ⟨j, rfl⟩)
  have hinter {s : Finset (ι ⊕ κ)} (h₁ : s ∈ K.map (Sum.inl : ι → ι ⊕ κ))
      (h₂ : s ∈ M.map (wedgeInr v w)) : s = {Sum.inl v} := by
    have h : s ∈ K.map (Sum.inl : ι → ι ⊕ κ) ⊓ M.map (wedgeInr v w) := ⟨h₁, h₂⟩
    rwa [map_inl_inf_map_wedgeInr (hLK hv) (hLM hw), mem_point] at h
  have hinl := Finset.image_injective (Sum.inl_injective (α := ι) (β := κ))
  have hinr := Finset.image_injective (wedgeInr v w).injective
  have hleft (j : J) : (F j).image Sum.inl ∉ M.map (wedgeInr v w) := fun h => by
    have h := hinter (mem_map_iff.2 ⟨_, hFK j, rfl⟩) h
    exact hF j (hinl (h.trans (Finset.image_singleton _ _).symm) ▸ hv)
  have hright (j : J') : (F' j).image (wedgeInr v w) ∉ K.map (Sum.inl : ι → ι ⊕ κ) := fun h => by
    have h := hinter h (mem_map_iff.2 ⟨_, hFM j, rfl⟩)
    refine hF' j (hinr (h.trans ?_) ▸ hw)
    rw [Finset.image_singleton, wedgeInr_self]
  refine ⟨v, w, hLK hv, hLM hw, wedgeComplex L v L' w,
    Sum.elim (fun j => (F j).image Sum.inl) fun j => (F' j).image (wedgeInr v w),
    contractibleSpace_wedgeComplex hv hw, ?_, ?_, fun s => ?_, ?_⟩
  · rintro (j | j) (k | k) h
    · exact congrArg _ (hmax j k ((Finset.image_subset_image_iff Sum.inl_injective).1 h))
    · exact (hleft j (((M.map _).isRelLowerSet_faces (mem_map_iff.2 ⟨_, hFM k, rfl⟩)).2 h
        ((K.isRelLowerSet_faces (hFK j)).1.image _))).elim
    · exact (hright j (((K.map _).isRelLowerSet_faces (mem_map_iff.2 ⟨_, hFK k, rfl⟩)).2 h
        ((M.isRelLowerSet_faces (hFM j)).1.image _))).elim
    · exact congrArg _ (hmax' j k ((Finset.image_subset_image_iff (wedgeInr v w).injective).1 h))
  · rintro (j | j) (h | h)
    · obtain ⟨t, ht, h⟩ := mem_map_iff.1 h
      exact hF j (hinl h ▸ ht)
    · obtain ⟨t, ht, h⟩ := mem_map_iff.1 h
      exact hleft j (mem_map_iff.2 ⟨t, hLM ht, h⟩)
    · obtain ⟨t, ht, h⟩ := mem_map_iff.1 h
      exact hright j (mem_map_iff.2 ⟨t, hLK ht, h⟩)
    · obtain ⟨t, ht, h⟩ := mem_map_iff.1 h
      exact hF' j (hinr h ▸ ht)
  · rw [mem_wedgeComplex_iff, mem_wedgeComplex_iff, Sum.exists]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases (hK t).1 ht with ht | ⟨j, rfl⟩
        exacts [Or.inl (Or.inl ⟨t, ht, rfl⟩), Or.inr (Or.inl ⟨j, rfl⟩)]
      · rcases (hM t).1 ht with ht | ⟨j, rfl⟩
        exacts [Or.inl (Or.inr ⟨t, ht, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)]
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      exacts [Or.inl ⟨t, hLK ht, rfl⟩, Or.inr ⟨t, hLM ht, rfl⟩, Or.inl ⟨_, hFK j, rfl⟩,
        Or.inr ⟨_, hFM j, rfl⟩]
  · rintro (j | j)
    · exact (Finset.card_image_of_injective _ Sum.inl_injective).trans (hd j)
    · exact (Finset.card_image_of_injective _ (wedgeInr v w).injective).trans (hd' j)

/-! ### Unions with contractible intersection -/

section Union

variable {α β : Type u} [DecidableEq α] [DecidableEq β]

theorem pathConnectedSpace_poly_sup {ι : Type*} {A B : PreAbstractSimplicialComplex ι}
    [PathConnectedSpace (Poly A)] [PathConnectedSpace (Poly B)] {c : ι} (hA : {c} ∈ A)
    (hB : {c} ∈ B) : PathConnectedSpace (Poly (A ⊔ B)) := by
  classical
  have h₁ := isPathConnected_range (polyInclusion (le_sup_left : A ≤ A ⊔ B)).continuous
  have h₂ := isPathConnected_range (polyInclusion (le_sup_right : B ≤ A ⊔ B)).continuous
  rw [pathConnectedSpace_iff_univ]
  convert h₁.union h₂ ⟨polyInclusion le_sup_left (polyVertex hA), ⟨_, rfl⟩,
    ⟨polyVertex hB, rfl⟩⟩
  refine (Set.eq_univ_of_forall fun p => ?_).symm
  rcases p.2 with h | h
  exacts [Or.inl ⟨⟨p.1, h⟩, rfl⟩, Or.inr ⟨⟨p.1, h⟩, rfl⟩]

/-- The suspension of a complex with at least one vertex is path-connected. -/
theorem pathConnectedSpace_suspension {ι : Type*} {P : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : {v} ∈ P) : PathConnectedSpace (Poly (Nerve.suspension P)) := by
  classical
  have h (b : Bool) : ({b} : Finset Bool) ∈ simplex {b} :=
    mem_simplex.2 ⟨Finset.singleton_nonempty b, subset_rfl⟩
  have hS : sphereZero = simplex {false} ⊔ simplex {true} := by
    refine SetLike.ext fun s => ?_
    rw [mem_sup_iff, mem_sphereZero]
    constructor
    · rintro (rfl | rfl)
      exacts [Or.inl (h false), Or.inr (h true)]
    · rintro (h | h)
      · exact Or.inl ((Finset.subset_singleton_iff.1 (mem_simplex.1 h).2).resolve_left
          (mem_simplex.1 h).1.ne_empty)
      · exact Or.inr ((Finset.subset_singleton_iff.1 (mem_simplex.1 h).2).resolve_left
          (mem_simplex.1 h).1.ne_empty)
  have hv' (b : Bool) : {Sum.inl v} ∈ P.join (simplex {b}) :=
    PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
      Or.inr (by rwa [show ({Sum.inl v} : Finset (ι ⊕ Bool)).toLeft = {v} by ext; simp]),
      Or.inl (by ext; simp)⟩
  have := contractibleSpace_join_simplex P
  rw [Nerve.suspension, hS, join_sup_right]
  exact pathConnectedSpace_poly_sup (hv' false) (hv' true)

/-- **Unions with contractible intersection.** Let `A` and `B` be complexes such that `|A|` is
path-connected and `|A ∩ B|` is contractible, and let `c` be a vertex of `A ∩ B`. If `|A|` is
homotopy equivalent to `|K|`, then `|A ∪ B|` is homotopy equivalent to the wedge of `K` and `B` at a
vertex `v` of `K` and the vertex `c`. -/
theorem nonempty_homotopyEquiv_wedgeComplex {A B : PreAbstractSimplicialComplex α}
    {K : PreAbstractSimplicialComplex β} [PathConnectedSpace (Poly A)]
    [ContractibleSpace (Poly (A ⊓ B))] (e : Poly A ≃ₕ Poly K) {v : β} (hv : {v} ∈ K) {c : α}
    (hc : {c} ∈ A ⊓ B) : Nonempty (Poly (A ⊔ B) ≃ₕ Poly (wedgeComplex K v B c)) := by
  have : ContractibleSpace (Poly ((A ⊓ B).map (wedgeInr v c))) :=
    (relabelHomeomorph (A ⊓ B) (wedgeInr v c)).symm.contractibleSpace
  have hpt := map_inl_inf_map_wedgeInr (α := β) (β := α) hv hc
  have hptB := map_inl_inf_map_wedgeInr (α := β) (β := α) hv hc.2
  have : ContractibleSpace (Poly (K.map (Sum.inl : β → β ⊕ α) ⊓
      (A ⊓ B).map (wedgeInr v c))) := by
    rw [hpt]
    exact contractibleSpace_point _
  obtain ⟨e', -⟩ := exists_homotopyEquiv_inclusion_sup (K.map (Sum.inl : β → β ⊕ α))
    ((A ⊓ B).map (wedgeInr v c))
  let E : Poly A ≃ₕ Poly (wedgeComplex K v (A ⊓ B) c) :=
    (e.trans (relabelHomeomorph K Function.Embedding.inl).toHomotopyEquiv).trans e'
  have : PathConnectedSpace (Poly (wedgeComplex K v (A ⊓ B) c)) := E.pathConnectedSpace
  have hZ : B.map (Function.Embedding.refl α) ⊓ A =
      (A ⊓ B).map (Function.Embedding.refl α) := by
    rw [map_embedding_refl, map_embedding_refl, inf_comm]
  have hle : (A ⊓ B).map (wedgeInr v c) ≤ B.map (wedgeInr v c) := fun s hs => by
    obtain ⟨t, ht, h⟩ := mem_map_iff.1 hs
    exact mem_map_iff.2 ⟨t, ht.2, h⟩
  have hZ' : B.map (wedgeInr v c) ⊓ wedgeComplex K v (A ⊓ B) c =
      (A ⊓ B).map (wedgeInr v c) := by
    refine le_antisymm ?_ (le_inf hle le_sup_right)
    rintro s ⟨h₁, h₂ | h₂⟩
    · have h : s ∈ K.map (Sum.inl : β → β ⊕ α) ⊓ B.map (wedgeInr v c) := ⟨h₂, h₁⟩
      rw [hptB, ← hpt] at h
      exact h.2
    · exact h₂
  obtain ⟨E'⟩ := nonempty_homotopyEquiv_sup (inf_le_right : A ⊓ B ≤ B) (.refl α) (wedgeInr v c)
    hZ hZ' E (homotopic_of_contractible_source _ _)
  have h₁ : B.map (Function.Embedding.refl α) ⊔ A = A ⊔ B := by
    rw [map_embedding_refl, sup_comm]
  have h₂ : B.map (wedgeInr v c) ⊔ wedgeComplex K v (A ⊓ B) c = wedgeComplex K v B c := by
    rw [wedgeComplex, wedgeComplex, sup_left_comm, sup_eq_left.2 hle]
  exact ⟨(congrHomeomorph h₁).symm.toHomotopyEquiv.trans
    (E'.trans (congrHomeomorph h₂).toHomotopyEquiv)⟩

/-- **Unions with contractible intersection and wedges of spheres.** Let `A` and `B` be complexes
with path-connected polyhedra and contractible intersection. If `A` and `B` are homotopy equivalent
to complexes that are contractible after the removal of facets of the dimensions `d j` and `d' j`,
then `A ∪ B` is homotopy equivalent to such a complex for the union of both families. -/
theorem exists_isFacetWedge_sup {J J' : Type*} {A B : PreAbstractSimplicialComplex α}
    [PathConnectedSpace (Poly A)] [PathConnectedSpace (Poly B)] [ContractibleSpace (Poly (A ⊓ B))]
    {β' : Type u} {K : PreAbstractSimplicialComplex β} {M : PreAbstractSimplicialComplex β'}
    {d : J → ℕ} {d' : J' → ℕ} (hK : IsFacetWedge K d) (hM : IsFacetWedge M d')
    (e : Poly A ≃ₕ Poly K) (e' : Poly B ≃ₕ Poly M) :
    ∃ (γ : Type u) (N : PreAbstractSimplicialComplex γ), IsFacetWedge N (Sum.elim d d') ∧
      Nonempty (Poly (A ⊔ B) ≃ₕ Poly N) := by
  classical
  obtain ⟨c, hc⟩ := exists_singleton_mem (A ⊓ B)
  obtain ⟨w, x, hw, hx, hN⟩ :=
    hM.exists_wedgeComplex (hK.map (Function.Embedding.inl : β ↪ β ⊕ α))
  obtain ⟨y, hy, rfl⟩ := singleton_mem_map_iff.1 hx
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_wedgeComplex e hy hc
  let B' := B.map (wedgeInr (α := β) y c)
  let K' := K.map (Sum.inl : β → β ⊕ α)
  have hB : PathConnectedSpace (Poly B') :=
    (relabelHomeomorph B (wedgeInr (α := β) y c)).toHomotopyEquiv.pathConnectedSpace
  have hinf : B' ⊓ K' = point (Sum.inl y) := by
    rw [inf_comm]
    exact map_inl_inf_map_wedgeInr hy hc.2
  have : ContractibleSpace (Poly (B' ⊓ K')) := by
    rw [hinf]
    exact contractibleSpace_point _
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_wedgeComplex (A := B') (B := K')
    ((relabelHomeomorph B (wedgeInr (α := β) y c)).symm.toHomotopyEquiv.trans e') hw
    (c := Sum.inl y) (by rw [hinf]; exact mem_point.2 rfl)
  have hd : Sum.elim d' d ∘ Equiv.sumComm J J' = Sum.elim d d' := by
    funext j
    cases j <;> rfl
  exact ⟨_, _, hd ▸ hN.reindex (Equiv.sumComm J J'), ⟨e₁.trans
    ((congrHomeomorph (sup_comm K' B')).toHomotopyEquiv.trans e₂)⟩⟩

end Union

end TopComb.Nerve
