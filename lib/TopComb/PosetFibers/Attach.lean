module

public import TopComb.PosetFibers.Gluing
public import TopComb.Simplicial.WedgeComplex

/-!
# Attaching a family of complexes at vertices

Let `Y` be a simplicial complex and `K j`, `j ∈ J`, a family of complexes. For vertices `y j` of `Y`
and `k j` of `K j`, the complex `TopComb.attachComplex Y K y k` is the union of `Y` and copies of
the `K j`, where the vertex `k j` of the copy of `K j` is identified with `y j`. This is the wedge
of `Y` and the `K j`, where the wedge points in `Y` may differ from each other. A void complex `K j`
adds nothing.

* `TopComb.attachComplex`: the complex.
* `TopComb.nonempty_homotopyEquiv_attachComplex_swap`: let `Y` be a complex, and let `K` and `C`
  be complexes with `Y ∩ K = Y ∩ C = L`, where `C` is contractible and the inclusion of `L` into
  `K` is null-homotopic. Then `Y ∪ K` is homotopy equivalent to `Y ∪ C` with a copy of `K` attached
  at a vertex of `C`. The statement allows a family of further complexes attached at vertices
  of `Y`.

The construction is the wedge in the poset fiber theorem of A. Björner, M. L. Wachs and V. Welker,
*Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

section Defs

variable {ι κ J : Type*} [DecidableEq κ] {y : J → ι} {k : J → κ}

/-- The map of the vertices of the `j`-th attached complex: the vertex `k j` is mapped to the vertex
`y j` of the base, and every other vertex to a copy with index `j`. -/
def attachVertex (y : J → ι) (k : J → κ) (j : J) : κ ↪ ι ⊕ J × κ where
  toFun v := if v = k j then Sum.inl (y j) else Sum.inr (j, v)
  inj' v w h := by
    by_cases hv : v = k j <;> by_cases hw : w = k j <;> simp_all

theorem attachVertex_self (j : J) : attachVertex y k j (k j) = Sum.inl (y j) := ite_eq_left rfl

theorem attachVertex_of_ne {j : J} {v : κ} (h : v ≠ k j) : attachVertex y k j v = Sum.inr (j, v) :=
  ite_eq_right h

theorem attachVertex_eq_inl_iff {j : J} {v : κ} {x : ι} :
    attachVertex y k j v = Sum.inl x ↔ v = k j ∧ x = y j := by
  by_cases h : v = k j
  · subst h
    simp [attachVertex_self, eq_comm]
  · simp [attachVertex_of_ne h, h]

theorem attachVertex_eq_inr_iff {i j : J} {v w : κ} :
    attachVertex y k j v = Sum.inr (i, w) ↔ v ≠ k j ∧ j = i ∧ v = w := by
  by_cases h : v = k j
  · subst h
    simp [attachVertex_self]
  · simp [attachVertex_of_ne h, h]

variable [DecidableEq ι] [DecidableEq J]

/-- **The complex `Y` with the complexes `K j` attached at vertices**: the vertex `k j` of `K j` is
identified with the vertex `y j` of `Y`. -/
def attachComplex (Y : PreAbstractSimplicialComplex ι) (K : J → PreAbstractSimplicialComplex κ)
    (y : J → ι) (k : J → κ) : PreAbstractSimplicialComplex (ι ⊕ J × κ) where
  faces := {s | s ∈ Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) ∨
    ∃ j, s ∈ (K j).map (attachVertex y k j)}
  isRelLowerSet_faces := by
    rintro s (hs | ⟨j, hs⟩)
    · have := (Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ)).isRelLowerSet_faces hs
      exact ⟨this.1, fun t hts ht => Or.inl (this.2 hts ht)⟩
    · have := ((K j).map (attachVertex y k j)).isRelLowerSet_faces hs
      exact ⟨this.1, fun t hts ht => Or.inr ⟨j, this.2 hts ht⟩⟩

variable {Y Y' : PreAbstractSimplicialComplex ι} {K : J → PreAbstractSimplicialComplex κ}

theorem mem_attachComplex {s : Finset (ι ⊕ J × κ)} : s ∈ attachComplex Y K y k ↔
    s ∈ Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) ∨
      ∃ j, s ∈ (K j).map (attachVertex y k j) :=
  Iff.rfl

theorem map_inl_le_attachComplex :
    Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) ≤ attachComplex Y K y k :=
  fun _ h => Or.inl h

theorem map_attachVertex_le_attachComplex (j : J) :
    (K j).map (attachVertex y k j) ≤ attachComplex Y K y k :=
  fun _ h => Or.inr ⟨j, h⟩

theorem attachComplex_sup_left : attachComplex (Y ⊔ Y') K y k =
    attachComplex Y K y k ⊔ Y'.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) := by
  refine SetLike.ext fun s => ?_
  change _ ↔ s ∈ attachComplex Y K y k ∨ _
  rw [mem_attachComplex, mem_attachComplex]
  have : s ∈ (Y ⊔ Y').map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) ↔
      s ∈ Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) ∨
        s ∈ Y'.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) := by
    simp only [mem_map_iff]
    constructor
    · rintro ⟨t, ht | ht, rfl⟩
      exacts [Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨t, Or.inl ht, rfl⟩, ⟨t, Or.inr ht, rfl⟩]
  rw [this]
  exact or_right_comm

/-- Attaching one more complex to the family. -/
theorem attachComplex_update {j : J} (hj : K j = ⊥) (N : PreAbstractSimplicialComplex κ) :
    attachComplex Y (Function.update K j N) y k =
      attachComplex Y K y k ⊔ N.map (attachVertex y k j) := by
  refine SetLike.ext fun s => ?_
  change _ ↔ s ∈ attachComplex Y K y k ∨ _
  rw [mem_attachComplex, mem_attachComplex, or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    by_cases h : i = j
    · subst h
      rw [Function.update_self] at hi
      exact Or.inr hi
    · rw [Function.update_of_ne h] at hi
      exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hs)
    · refine ⟨i, ?_⟩
      rwa [Function.update_of_ne]
      rintro rfl
      rw [hj] at hi
      obtain ⟨t, ht, -⟩ := mem_map_iff.1 hi
      exact ht
    · refine ⟨j, ?_⟩
      rwa [Function.update_self]

/-- A face of the attached complexes with all vertices in the base is a vertex. -/
theorem attachComplex_inf_map_inl (hy : ∀ j, K j ≠ ⊥ → ({y j} : Finset ι) ∈ Y) :
    attachComplex Y K y k ⊓ Y'.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) =
      (Y ⊓ Y').map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) := by
  refine SetLike.ext fun s => ⟨?_, ?_⟩
  · rintro ⟨hs, hs'⟩
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs'
    refine mem_map_iff.2 ⟨t, ⟨?_, ht⟩, rfl⟩
    rcases hs with hs | ⟨j, hs⟩
    · obtain ⟨t', ht', h⟩ := mem_map_iff.1 hs
      rwa [← Finset.image_injective Function.Embedding.inl.injective h]
    · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs
      have hK : K j ≠ ⊥ := by
        intro h0
        rw [h0] at hr
        exact hr
      have ht1 : t = {y j} := by
        refine (Finset.Nonempty.subset_singleton_iff (Y'.isRelLowerSet_faces ht).1).1 fun x hx => ?_
        have hx' : (Sum.inl x : ι ⊕ J × κ) ∈ r.image (attachVertex y k j) := by
          rw [h]
          exact Finset.mem_image_of_mem _ hx
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hx'
        exact Finset.mem_singleton.2 (attachVertex_eq_inl_iff.1 hv).2
      rw [ht1]
      exact hy j hK
  · intro hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    exact ⟨Or.inl (mem_map_iff.2 ⟨t, ht.1, rfl⟩), mem_map_iff.2 ⟨t, ht.2, rfl⟩⟩

/-- A copy of a further complex, attached at a point outside of `Y`, is disjoint from the complex
with the other complexes attached. -/
theorem attachComplex_inf_map_attachVertex {j : J} (hj : K j = ⊥)
    (hy : ∀ i, K i ≠ ⊥ → ({y i} : Finset ι) ∈ Y) (hyj : ({y j} : Finset ι) ∉ Y)
    (N : PreAbstractSimplicialComplex κ) :
    attachComplex Y K y k ⊓ N.map (attachVertex y k j) = ⊥ := by
  refine eq_bot_iff.2 fun s hs => ?_
  exfalso
  obtain ⟨hs, hs'⟩ := hs
  obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs'
  obtain ⟨v, hv⟩ := (N.isRelLowerSet_faces ht).1
  have hv' : attachVertex y k j v ∈ t.image (attachVertex y k j) := Finset.mem_image_of_mem _ hv
  rcases hs with hs | ⟨i, hs⟩
  · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs
    rw [← h] at hv'
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 hv'
    rw [(attachVertex_eq_inl_iff.1 hxv.symm).2] at hx
    exact hyj (singleton_mem_of_mem hr hx)
  · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs
    have hKi : K i ≠ ⊥ := by
      intro h0
      rw [h0] at hr
      exact hr
    rw [← h] at hv'
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv'
    by_cases hvk : v = k j
    · subst hvk
      rw [attachVertex_self, attachVertex_eq_inl_iff] at hwv
      exact hyj (hwv.2 ▸ hy i hKi)
    · rw [attachVertex_of_ne hvk, attachVertex_eq_inr_iff] at hwv
      exact hKi (hwv.2.1 ▸ hj)

/-- Injective maps of the vertices of the base and of the attached complexes give an injective map
of the complex with the attached complexes. -/
theorem map_attachComplex {ι' κ' : Type*} [DecidableEq ι'] [DecidableEq κ'] (a : ι → ι')
    (b : κ ↪ κ') : (attachComplex Y K y k).map (Sum.map a (Prod.map id b)) =
      attachComplex (Y.map a) (fun j => (K j).map b) (a ∘ y) (b ∘ k) := by
  have h₁ : Sum.map a (Prod.map id b) ∘ (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) =
      (Function.Embedding.inl : ι' ↪ ι' ⊕ J × κ') ∘ a := rfl
  have h₂ (j : J) : Sum.map a (Prod.map id b) ∘ attachVertex y k j =
      attachVertex (a ∘ y) (b ∘ k) j ∘ b := by
    funext v
    by_cases hv : v = k j
    · subst hv
      change Sum.map _ _ (attachVertex y k j (k j)) = attachVertex (a ∘ y) (b ∘ k) j ((b ∘ k) j)
      rw [attachVertex_self, attachVertex_self]
      rfl
    · change Sum.map _ _ (attachVertex y k j v) = attachVertex (a ∘ y) (b ∘ k) j (b v)
      have hv' : b v ≠ (b ∘ k) j := fun h => hv (b.injective h)
      rw [attachVertex_of_ne hv, attachVertex_of_ne hv']
      rfl
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff, mem_attachComplex]
  constructor
  · rintro ⟨t, ht | ⟨j, ht⟩, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
      refine Or.inl (mem_map_iff.2 ⟨_, mem_map_iff.2 ⟨r, hr, rfl⟩, ?_⟩)
      rw [Finset.image_image, Finset.image_image, h₁]
    · obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
      refine Or.inr ⟨j, mem_map_iff.2 ⟨_, mem_map_iff.2 ⟨r, hr, rfl⟩, ?_⟩⟩
      rw [Finset.image_image, Finset.image_image, h₂]
  · rintro (h | ⟨j, h⟩)
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
      exact ⟨_, Or.inl (mem_map_iff.2 ⟨r, hr, rfl⟩), by
        rw [Finset.image_image, Finset.image_image, h₁]⟩
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 h
      obtain ⟨r, hr, rfl⟩ := mem_map_iff.1 ht
      exact ⟨_, Or.inr ⟨j, mem_map_iff.2 ⟨r, hr, rfl⟩⟩, by
        rw [Finset.image_image, Finset.image_image, h₂]⟩

/-- If all attached complexes are void, only the base remains. -/
theorem attachComplex_bot :
    attachComplex Y (fun _ : J => (⊥ : PreAbstractSimplicialComplex κ)) y k =
      Y.map (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) := by
  refine SetLike.ext fun s => ⟨?_, Or.inl⟩
  rintro (h | ⟨j, h⟩)
  · exact h
  · obtain ⟨t, ht, -⟩ := mem_map_iff.1 h
    exact ht.elim

end Defs

/-- The image of a vertex under the map of polyhedra of an injective map of the vertices. -/
theorem polyMap_polyVertex {α β : Type*} [DecidableEq β] {L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex β} (φ : α ↪ β) (h : L.map φ ≤ Z) {a : α}
    (ha : ({a} : Finset α) ∈ L) :
    polyMap φ h (polyVertex ha) =
      polyVertex (h (mem_map_iff.2 ⟨_, ha, Finset.image_singleton _ _⟩) :
        ({φ a} : Finset β) ∈ Z) := by
  refine poly_ext ?_
  rw [polyMap_val]
  change Finsupp.mapDomain _ (vertex ⊤ a).1 = (vertex ⊤ (φ a)).1
  rw [vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- Null-homotopic inclusions of subcomplexes are preserved by injective maps of the vertices. -/
theorem homotopic_const_map {α β : Type*} [DecidableEq β] {M N : PreAbstractSimplicialComplex α}
    (φ : α ↪ β) (h : M ≤ N) (h' : M.map φ ≤ N.map φ) {v : α} (hv : ({v} : Finset α) ∈ N)
    (hv' : ({φ v} : Finset β) ∈ N.map φ)
    (H : (polyInclusion h).Homotopic (ContinuousMap.const _ (polyVertex hv))) :
    (polyInclusion h').Homotopic (ContinuousMap.const _ (polyVertex hv')) := by
  let r := relabelHomeomorph M φ
  have H' := ((ContinuousMap.Homotopic.refl (polyMap φ (le_refl (N.map φ)))).comp H).comp
    (ContinuousMap.Homotopic.refl (⟨r.symm, r.symm.continuous⟩ : C(Poly (M.map φ), Poly M)))
  convert H' using 1
  · refine ContinuousMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := r.surjective x
    symm
    change polyMap φ le_rfl (polyInclusion h (r.symm (r x))) = _
    rw [r.symm_apply_apply]
    refine poly_ext ?_
    rw [polyMap_val]
    exact (polyMap_val φ le_rfl x).symm
  · refine ContinuousMap.ext fun x => ?_
    symm
    change polyMap φ le_rfl (polyVertex hv) = polyVertex hv'
    rw [polyMap_polyVertex]

/-- If `C` and `K` are complexes with one common vertex as their intersection and `C` is
contractible, the inclusion of `K` into the union is a homotopy equivalence. -/
theorem exists_homotopyEquiv_sup_of_inf_eq_point {ι : Type*} [DecidableEq ι]
    {C K : PreAbstractSimplicialComplex ι} [ContractibleSpace (Poly C)] {v : ι}
    (h : K ⊓ C = point v) : ∃ e : Poly K ≃ₕ Poly (K ⊔ C), IsInclusion e.toFun := by
  have : ContractibleSpace (Poly (K ⊓ C)) := by
    rw [h]
    refine contractibleSpace_poly_top_of_isCone (v := v) ⟨mem_point.2 rfl, fun σ hσ => ?_⟩
    rw [mem_point] at hσ ⊢
    rw [hσ, Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
  exact exists_homotopyEquiv_inclusion_sup K C

variable {ι κ J : Type u} [DecidableEq ι] [DecidableEq J]

/-- **Exchanging a subcomplex for a contractible one.** Let `Y`, `K` and `C` be complexes with
`Y ∩ K = L = Y ∩ C`, where `C` is contractible. Suppose that the inclusion of `L` into `K` is
homotopic to the constant map at a vertex `k j` of `K`, and let `c = y j` be a vertex of `C` that is
not in `Y`. Then `Y ∪ K` is homotopy equivalent to `Y ∪ C` with a copy of `K` attached at `c`.
The statement allows a family `F` of complexes attached at vertices of `Y`. -/
theorem nonempty_homotopyEquiv_attachComplex_swap {Y K C L : PreAbstractSimplicialComplex ι}
    {F : J → PreAbstractSimplicialComplex ι} {y k : J → ι} (hK : Y ⊓ K = L) (hC : Y ⊓ C = L)
    [ContractibleSpace (Poly C)] {j : J} (hFj : F j = ⊥)
    (hF : ∀ i, F i ≠ ⊥ → ({y i} : Finset ι) ∈ Y) (hyC : ({y j} : Finset ι) ∈ C)
    (hyY : ({y j} : Finset ι) ∉ Y) (hk : ({k j} : Finset ι) ∈ K)
    (hnull : (polyInclusion (hK ▸ inf_le_right : L ≤ K)).Homotopic
      (ContinuousMap.const _ (polyVertex hk))) :
    Nonempty (Poly (attachComplex (Y ⊔ K) F y k) ≃ₕ
      Poly (attachComplex (Y ⊔ C) (Function.update F j K) y k)) := by
  have hLK : L ≤ K := hK ▸ inf_le_right
  have hLC : L ≤ C := hC ▸ inf_le_right
  have hLY : L ≤ Y := hC ▸ inf_le_left
  set inl : ι ↪ ι ⊕ J × ι := Function.Embedding.inl with hinl
  set g : ι ↪ ι ⊕ J × ι := attachVertex y k j with hg
  set W := attachComplex Y F y k with hW
  have hgk : g (k j) = inl (y j) := attachVertex_self j
  -- the copy of `K` meets the contractible complex in one vertex
  have hpt : K.map g ⊓ C.map inl = point (inl (y j)) := by
    refine SetLike.ext fun s => ⟨?_, ?_⟩
    · rintro ⟨hs, hs'⟩
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs'
      obtain ⟨r, -, h⟩ := mem_map_iff.1 hs
      rw [mem_point]
      have ht1 : t = {y j} := by
        refine (Finset.Nonempty.subset_singleton_iff (C.isRelLowerSet_faces ht).1).1 fun x hx => ?_
        have hx' : inl x ∈ r.image g := h ▸ Finset.mem_image_of_mem _ hx
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hx'
        exact Finset.mem_singleton.2 (attachVertex_eq_inl_iff.1 hv).2
      rw [ht1, Finset.image_singleton]
    · intro hs
      rw [mem_point] at hs
      subst hs
      exact ⟨mem_map_iff.2 ⟨_, hk, by rw [Finset.image_singleton, hgk]⟩,
        mem_map_iff.2 ⟨_, hyC, Finset.image_singleton _ _⟩⟩
  have : ContractibleSpace (Poly (C.map inl)) := (relabelHomeomorph C inl).symm.contractibleSpace
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_sup_of_inf_eq_point hpt
  let e₁ : Poly (K.map inl) ≃ₜ Poly (K.map g) :=
    (relabelHomeomorph K inl).symm.trans (relabelHomeomorph K g)
  let e : Poly (K.map inl) ≃ₕ Poly (K.map g ⊔ C.map inl) := e₁.toHomotopyEquiv.trans e₂
  have hWinl (Y' : PreAbstractSimplicialComplex ι) (h : Y ⊓ Y' = L) :
      W ⊓ Y'.map inl = L.map inl := by
    rw [← h]
    exact attachComplex_inf_map_inl hF
  have hZ : W.map (Function.Embedding.refl _) ⊓ K.map inl =
      (L.map inl).map (Function.Embedding.refl _) := by
    rw [map_embedding_refl, map_embedding_refl, hWinl K hK]
  have hZ' : W.map (Function.Embedding.refl _) ⊓ (K.map g ⊔ C.map inl) =
      (L.map inl).map (Function.Embedding.refl _) := by
    rw [map_embedding_refl, map_embedding_refl]
    refine le_antisymm ?_ ?_
    · rintro s ⟨hs, hs' | hs'⟩
      · exact (eq_bot_iff.1 (attachComplex_inf_map_attachVertex hFj hF hyY K) ⟨hs, hs'⟩ :
          s ∈ (⊥ : PreAbstractSimplicialComplex _)).elim
      · exact (hWinl C hC).le ⟨hs, hs'⟩
    · exact (hWinl C hC).ge.trans (inf_le_inf_left _ le_sup_right)
  have hLW : L.map inl ≤ W := (hWinl C hC).ge.trans inf_le_left
  -- both maps of `L` into the union of the copy of `K` and `C` are null-homotopic
  have hLg : L.map g ≤ K.map g ⊔ C.map inl := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    exact Or.inl (mem_map_iff.2 ⟨t, hLK ht, rfl⟩)
  have hLi : L.map inl ≤ K.map g ⊔ C.map inl := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    exact Or.inr (mem_map_iff.2 ⟨t, hLC ht, rfl⟩)
  have hcZ : ({inl (y j)} : Finset (ι ⊕ J × ι)) ∈ K.map g ⊔ C.map inl :=
    Or.inr (mem_map_iff.2 ⟨_, hyC, Finset.image_singleton _ _⟩)
  have h₁ : (polyMap g hLg).Homotopic (ContinuousMap.const _ (polyVertex hcZ)) := by
    have h := (ContinuousMap.Homotopic.refl
      (polyMap g (le_sup_left : K.map g ≤ K.map g ⊔ C.map inl))).comp hnull
    convert h using 1
    · refine ContinuousMap.ext fun x => poly_ext ?_
      rw [polyMap_val]
      exact (polyMap_val g le_sup_left (polyInclusion hLK x)).symm
    · refine ContinuousMap.ext fun x => ?_
      symm
      change polyMap g le_sup_left (polyVertex hk) = polyVertex hcZ
      rw [polyMap_polyVertex]
      refine poly_ext ?_
      change (vertex ⊤ (g (k j))).1 = (vertex ⊤ (inl (y j))).1
      rw [hgk]
  have h₂ : (polyMap inl hLi).Homotopic (ContinuousMap.const _ (polyVertex hcZ)) := by
    have h := (ContinuousMap.Homotopic.refl
      (polyMap inl (le_sup_right : C.map inl ≤ K.map g ⊔ C.map inl))).comp
      (homotopic_of_contractibleSpace (polyInclusion hLC)
        (ContinuousMap.const _ (polyVertex hyC)))
    convert h using 1
    · refine ContinuousMap.ext fun x => poly_ext ?_
      rw [polyMap_val]
      exact (polyMap_val inl le_sup_right (polyInclusion hLC x)).symm
    · refine ContinuousMap.ext fun x => ?_
      symm
      change polyMap inl le_sup_right (polyVertex hyC) = polyVertex hcZ
      rw [polyMap_polyVertex]
  let r := relabelHomeomorph L inl
  obtain ⟨E⟩ := nonempty_homotopyEquiv_sup (A := W) (L := L.map inl) (Z := K.map inl)
    (Z' := K.map g ⊔ C.map inl) hLW (Function.Embedding.refl _) (Function.Embedding.refl _) hZ hZ'
    e (by
      have h := (h₁.trans h₂.symm).comp (ContinuousMap.Homotopic.refl
        (⟨r.symm, r.symm.continuous⟩ : C(Poly (L.map inl), Poly L)))
      convert h using 1
      · refine ContinuousMap.ext fun x => ?_
        obtain ⟨x, rfl⟩ := r.surjective x
        change e₂.toFun (e₁ (polyMap (Function.Embedding.refl _) _ (r x))) =
          polyMap g hLg (r.symm (r x))
        rw [r.symm_apply_apply]
        have h3 : polyMap (Function.Embedding.refl _) (hZ ▸ inf_le_right) (r x) =
            relabelHomeomorph K inl (polyInclusion hLK x) := by
          refine poly_ext ?_
          rw [polyMap_val]
          refine Finsupp.mapDomain_id.trans ?_
          exact (polyMap_val inl le_rfl x).trans
            (polyMap_val inl le_rfl (polyInclusion hLK x)).symm
        rw [h3]
        change e₂.toFun (relabelHomeomorph K g
          ((relabelHomeomorph K inl).symm (relabelHomeomorph K inl (polyInclusion hLK x)))) = _
        rw [Homeomorph.symm_apply_apply]
        refine Subtype.ext ((he₂ _).trans (Subtype.ext ?_))
        rw [polyMap_val]
        exact polyMap_val g le_rfl (polyInclusion hLK x)
      · refine ContinuousMap.ext fun x => ?_
        obtain ⟨x, rfl⟩ := r.surjective x
        symm
        change polyMap inl hLi (r.symm (r x)) = polyMap (Function.Embedding.refl _) _ (r x)
        rw [r.symm_apply_apply]
        refine poly_ext ?_
        rw [polyMap_val, polyMap_val]
        exact (polyMap_val inl le_rfl x).symm.trans Finsupp.mapDomain_id.symm)
  have hX : W.map (Function.Embedding.refl _) ⊔ K.map inl = attachComplex (Y ⊔ K) F y k := by
    rw [map_embedding_refl, attachComplex_sup_left]
  have hX' : W.map (Function.Embedding.refl _) ⊔ (K.map g ⊔ C.map inl) =
      attachComplex (Y ⊔ C) (Function.update F j K) y k := by
    rw [map_embedding_refl, attachComplex_update hFj, attachComplex_sup_left, sup_comm (K.map g),
      sup_assoc]
  exact ⟨((congrHomeomorph hX).symm.toHomotopyEquiv.trans E).trans
    (congrHomeomorph hX').toHomotopyEquiv⟩

end TopComb
