module

public import TopComb.Index.GIndex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public section

/-!
# The pairwise deleted join of a simplicial complex

For a simplicial complex `K` on `V` and a type `ι` of copies, the `ι`-fold `2`-wise deleted join
`K^{*ι}_{Δ(2)}` (`deletedJoinTwo K ι`) has the vertices `⟨v, i⟩` (vertex `v` in copy `i`) and as
faces the nonempty `σ` whose slices `σ_i = {v | ⟨v, i⟩ ∈ σ}` are empty or faces of `K` and pairwise
disjoint (each `v` lies in at most one slice): the joins `F₁ ⊎ ⋯ ⊎ F_p` of pairwise disjoint faces
of Definition 6.3.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*. A group acting on the copies
acts simplicially.

* `deletedJoinTwo_join` (Lemma 6.4.3 of the book, and Lemma 5.5.2 for two copies): the vertex
  bijection `⟨inl v, i⟩ ↦ inl ⟨v, i⟩`, `⟨inr w, i⟩ ↦ inr ⟨w, i⟩` is an isomorphism
  `(K * L)^{*ι}_{Δ(2)} ≅ K^{*ι}_{Δ(2)} * L^{*ι}_{Δ(2)}`, equivariant for every action on `ι`;
* `deletedJoinTwo_top_eq_E`: for a group `G`, `(σ^n)^{*G}_{Δ(2)} = G^{*(n+1)}` (copies labelled by
  the elements of `G`), the complex of `E_n G`;
* `gIndex_deletedJoinTwo_top` (Corollary 6.4.4 of the book): `ind_G (σ^n)^{*G}_{Δ(2)} = n` for a
  nontrivial finite group `G`, in particular for `G = ℤ/p`.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Definition 6.3.1, Lemmas 5.5.2 and 6.4.3,
  Corollary 6.4.4.
-/

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.PFoldDeletedJoin

variable {V W ι : Type*}

/-- The slice `σ_i = {v | ⟨v, i⟩ ∈ σ}` of `σ` in copy `i`. -/
def slice (σ : Finset (Σ _ : V, ι)) (i : ι) : Finset V :=
  σ.preimage (fun v => (⟨v, i⟩ : Σ _ : V, ι)) fun _ _ _ _ h => congrArg Sigma.fst h

@[simp]
theorem mem_slice {σ : Finset (Σ _ : V, ι)} {i : ι} {v : V} : v ∈ slice σ i ↔ ⟨v, i⟩ ∈ σ :=
  mem_preimage

theorem slice_mono {σ τ : Finset (Σ _ : V, ι)} (h : τ ⊆ σ) (i : ι) : slice τ i ⊆ slice σ i :=
  fun _ hv => mem_slice.2 (h (mem_slice.1 hv))

/-- The face condition of the deleted join, without nonemptiness: the slices are pairwise
disjoint and each is empty or a face of `K`. -/
def IsDeletedFace (K : AbstractSimplicialComplex V) (σ : Finset (Σ _ : V, ι)) : Prop :=
  Set.InjOn Sigma.fst (σ : Set (Σ _ : V, ι)) ∧ ∀ i, (slice σ i).Nonempty → slice σ i ∈ K

theorem IsDeletedFace.mono {K : AbstractSimplicialComplex V} {σ τ : Finset (Σ _ : V, ι)}
    (hσ : IsDeletedFace K σ) (h : τ ⊆ σ) : IsDeletedFace K τ :=
  ⟨hσ.1.mono (coe_subset.mpr h), fun i hi =>
    (K.isRelLowerSet_faces (hσ.2 i (hi.mono (slice_mono h i)))).2 (slice_mono h i) hi⟩

variable (ι) in
/-- The `ι`-fold `2`-wise deleted join `K^{*ι}_{Δ(2)}`. -/
def deletedJoinTwo (K : AbstractSimplicialComplex V) : AbstractSimplicialComplex (Σ _ : V, ι) where
  faces := {σ | σ.Nonempty ∧ IsDeletedFace K σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    exact ⟨hne, fun τ hτσ hτne => ⟨hτne, hσ.mono hτσ⟩⟩
  singleton_mem w := by
    refine ⟨singleton_nonempty w, by rw [coe_singleton]; exact Set.injOn_singleton _ _,
      fun i hi => ?_⟩
    obtain ⟨v, hv⟩ := hi
    have hw : w = ⟨v, i⟩ := (mem_singleton.mp (mem_slice.mp hv)).symm
    have : slice {w} i = {v} := by
      ext u
      rw [mem_slice, mem_singleton, mem_singleton, hw]
      exact ⟨fun h => congrArg Sigma.fst h, fun h => h ▸ rfl⟩
    rw [this]
    exact K.singleton_mem v

variable {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

theorem mem_deletedJoinTwo {σ : Finset (Σ _ : V, ι)} :
    σ ∈ deletedJoinTwo ι K ↔ σ.Nonempty ∧ IsDeletedFace K σ :=
  Iff.rfl

theorem eq_empty_or_mem_deletedJoinTwo_iff {σ : Finset (Σ _ : V, ι)} :
    σ = ∅ ∨ σ ∈ deletedJoinTwo ι K ↔ IsDeletedFace K σ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro (rfl | h)
    · exact ⟨by simp, fun i hi => absurd hi (by simp [slice])⟩
    · exact h.2
  · rcases σ.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩

/-- A group acting on the copies acts simplicially on the deleted join. -/
instance {G : Type*} [Group G] [MulAction G ι] : (deletedJoinTwo ι K).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ⟨hσ.1.map, fun x hx y hy hxy => ?_, fun i hi => ?_⟩⟩
  · obtain ⟨x', hx', rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := mem_map.mp (mem_coe.mp hy)
    have := hσ.2.1 hx' hy' hxy
    rw [this]
  · have hsl : slice (σ.map ⟨(g • ·), MulAction.injective g⟩) i = slice σ (g⁻¹ • i) := by
      ext v
      rw [mem_slice, mem_slice, mem_map]
      constructor
      · rintro ⟨⟨u, j⟩, hu, h⟩
        simp only [Function.Embedding.coeFn_mk, Sigma.smul_mk, Sigma.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [← eq_of_heq h, inv_smul_smul]
        exact hu
      · intro h
        exact ⟨_, h, by simp [Sigma.smul_mk]⟩
    rw [hsl] at hi ⊢
    exact hσ.2.2 _ hi

/-! ### Lemma 6.4.3 -/

/-- The vertex bijection `Σ _ : V ⊕ W, ι ≃ (Σ _ : V, ι) ⊕ (Σ _ : W, ι)`. -/
def sumEquiv : (Σ _ : V ⊕ W, ι) ≃ (Σ _ : V, ι) ⊕ (Σ _ : W, ι) where
  toFun
    | ⟨Sum.inl v, i⟩ => Sum.inl ⟨v, i⟩
    | ⟨Sum.inr w, i⟩ => Sum.inr ⟨w, i⟩
  invFun
    | Sum.inl ⟨v, i⟩ => ⟨Sum.inl v, i⟩
    | Sum.inr ⟨w, i⟩ => ⟨Sum.inr w, i⟩
  left_inv := by rintro ⟨v | w, i⟩ <;> rfl
  right_inv := by rintro (⟨v, i⟩ | ⟨w, i⟩) <;> rfl

theorem sumEquiv_smul {G : Type*} [Group G] [MulAction G ι] (g : G) (x : Σ _ : V ⊕ W, ι) :
    sumEquiv (g • x) = g • sumEquiv x := by
  obtain ⟨v | w, i⟩ := x <;> rfl

theorem mem_toLeft_map_sumEquiv {σ : Finset (Σ _ : V ⊕ W, ι)} {x : Σ _ : V, ι} :
    x ∈ (σ.map sumEquiv.toEmbedding).toLeft ↔ (⟨Sum.inl x.1, x.2⟩ : Σ _ : V ⊕ W, ι) ∈ σ := by
  rw [mem_toLeft, mem_map_equiv]
  rfl

theorem mem_toRight_map_sumEquiv {σ : Finset (Σ _ : V ⊕ W, ι)} {x : Σ _ : W, ι} :
    x ∈ (σ.map sumEquiv.toEmbedding).toRight ↔ (⟨Sum.inr x.1, x.2⟩ : Σ _ : V ⊕ W, ι) ∈ σ := by
  rw [mem_toRight, mem_map_equiv]
  rfl

theorem slice_toLeft_map_sumEquiv (σ : Finset (Σ _ : V ⊕ W, ι)) (i : ι) :
    slice (σ.map sumEquiv.toEmbedding).toLeft i = (slice σ i).toLeft := by
  ext v
  rw [mem_slice, mem_toLeft_map_sumEquiv, mem_toLeft, mem_slice]

theorem slice_toRight_map_sumEquiv (σ : Finset (Σ _ : V ⊕ W, ι)) (i : ι) :
    slice (σ.map sumEquiv.toEmbedding).toRight i = (slice σ i).toRight := by
  ext v
  rw [mem_slice, mem_toRight_map_sumEquiv, mem_toRight, mem_slice]

theorem injOn_fst_iff_map_sumEquiv (σ : Finset (Σ _ : V ⊕ W, ι)) :
    Set.InjOn Sigma.fst (σ : Set (Σ _ : V ⊕ W, ι)) ↔
      Set.InjOn Sigma.fst ((σ.map sumEquiv.toEmbedding).toLeft : Set (Σ _ : V, ι)) ∧
        Set.InjOn Sigma.fst ((σ.map sumEquiv.toEmbedding).toRight : Set (Σ _ : W, ι)) := by
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · have := h (mem_toLeft_map_sumEquiv.mp hx) (mem_toLeft_map_sumEquiv.mp hy)
        (congrArg Sum.inl hxy)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [Sigma.mk.injEq, Sum.inl.injEq, heq_eq_eq] at this ⊢
      exact this
    · have := h (mem_toRight_map_sumEquiv.mp hx) (mem_toRight_map_sumEquiv.mp hy)
        (congrArg Sum.inr hxy)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [Sigma.mk.injEq, Sum.inr.injEq, heq_eq_eq] at this ⊢
      exact this
  · rintro ⟨hl, hr⟩ ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy (hxy : x1 = y1)
    subst hxy
    rcases x1 with v | w
    · have := hl (x₁ := ⟨v, x2⟩) (x₂ := ⟨v, y2⟩) (mem_toLeft_map_sumEquiv.mpr hx)
        (mem_toLeft_map_sumEquiv.mpr hy) rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      rw [this]
    · have := hr (x₁ := ⟨w, x2⟩) (x₂ := ⟨w, y2⟩) (mem_toRight_map_sumEquiv.mpr hx)
        (mem_toRight_map_sumEquiv.mpr hy) rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      rw [this]

theorem eq_empty_or_mem_iff {α : Type*} (M : AbstractSimplicialComplex α) (s : Finset α) :
    (s = ∅ ∨ s ∈ M) ↔ (s.Nonempty → s ∈ M) := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · simp [h, h.ne_empty]

theorem nonempty_imp_mem_join_iff {τ : Finset (V ⊕ W)} :
    (τ.Nonempty → τ ∈ K.join L) ↔
      (τ.toLeft.Nonempty → τ.toLeft ∈ K) ∧ (τ.toRight.Nonempty → τ.toRight ∈ L) := by
  rw [mem_join_iff, eq_empty_or_mem_iff, eq_empty_or_mem_iff]
  rcases τ.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ h => absurd h (by simp)⟩ <;> rintro ⟨x, hx⟩ <;> simp at hx
  · simp [h]

/-- **The pairwise deleted join of a join is the join of the pairwise deleted joins.** Lemma 6.4.3
of J. Matoušek, *Using the Borsuk–Ulam Theorem*: the vertex bijection `sumEquiv` is an isomorphism
`(K * L)^{*ι}_{Δ(2)} ≅ K^{*ι}_{Δ(2)} * L^{*ι}_{Δ(2)}`. -/
theorem mem_deletedJoinTwo_join_iff {σ : Finset (Σ _ : V ⊕ W, ι)} :
    σ ∈ deletedJoinTwo ι (K.join L) ↔
      σ.map sumEquiv.toEmbedding ∈ (deletedJoinTwo ι K).join (deletedJoinTwo ι L) := by
  rw [mem_join_iff, eq_empty_or_mem_deletedJoinTwo_iff, eq_empty_or_mem_deletedJoinTwo_iff,
    mem_deletedJoinTwo, IsDeletedFace, IsDeletedFace, IsDeletedFace, map_nonempty,
    injOn_fst_iff_map_sumEquiv]
  simp only [slice_toLeft_map_sumEquiv, slice_toRight_map_sumEquiv, nonempty_imp_mem_join_iff,
    forall_and]
  tauto

/-- **The pairwise deleted join of a join, equivariantly.** Lemma 6.4.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, as an equivariant isomorphism: for every action of a group `G` on the copies,
`(K * L)^{*ι}_{Δ(2)} ≅ K^{*ι}_{Δ(2)} * L^{*ι}_{Δ(2)}` by a `G`-equivariant vertex bijection. -/
theorem deletedJoinTwo_join (G : Type*) [Group G] [MulAction G ι] :
    ∃ e : (Σ _ : V ⊕ W, ι) ≃ (Σ _ : V, ι) ⊕ (Σ _ : W, ι),
      (∀ σ, σ ∈ deletedJoinTwo ι (K.join L) ↔
        σ.map e.toEmbedding ∈ (deletedJoinTwo ι K).join (deletedJoinTwo ι L)) ∧
      ∀ (g : G) x, e (g • x) = g • e x :=
  ⟨sumEquiv, fun _ => mem_deletedJoinTwo_join_iff, sumEquiv_smul⟩

/-! ### Corollary 6.4.4 -/

/-- `(σ^n)^{*G}_{Δ(2)} = G^{*(n+1)}`: the deleted join of the `n`-simplex, with copies labelled
by the elements of `G`, is the complex of `E_n G`. -/
theorem deletedJoinTwo_top_eq_E (G : Type) [Group G] (n : ℕ) :
    deletedJoinTwo G (⊤ : AbstractSimplicialComplex (Fin (n + 1))) = GIndex.E G n := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletedJoinTwo, TauCeti.mem_indexedJoin_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
    ⟨h.1, h.2, fun i hi => TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hi⟩⟩

/-- **The `G`-index of the pairwise deleted join of a simplex.** Corollary 6.4.4 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*: for a nontrivial finite group `G` (for instance `ℤ/p`),
`ind_G (σ^n)^{*G}_{Δ(2)} = n`, where `G` acts by translating the copies. -/
theorem gIndex_deletedJoinTwo_top (G : Type) [Group G] [Finite G] [Nontrivial G] (n : ℕ) :
    let K := deletedJoinTwo G (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
    let _ := K.realizationMulAction G
    GIndex.gIndex G K.Realization = n := by
  intro K _
  have key : ∀ (L : AbstractSimplicialComplex (Σ _ : Fin (n + 1), G))
      [L.IsSimplicialAction G], L = GIndex.E G n →
      (let _ := L.realizationMulAction G; GIndex.gIndex G L.Realization = n) := by
    rintro L _ rfl
    exact GIndex.gIndex_E G n
  exact key K (deletedJoinTwo_top_eq_E G n)

end TopComb.PFoldDeletedJoin
