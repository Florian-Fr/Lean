module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# Spurs and their collapse

Definitions 2.3 and 2.4, the simplicial part of Lemma 2.5 and Lemma 2.6 of arXiv:2109.11952
(F. Frick, M. Superdock).

A *spur* in a pointed simplicial complex `(X, u)` is a set `S` of vertices adjacent to `u`,
pairwise non-adjacent, no two of which have a common neighbour other than `u` (`IsSpur`); two
spurs are *compatible* if they are disjoint and joined by at most one edge (`Compatible`).

The collapse `X / S` identifies the vertices of `S` to one vertex `w` (`collapse`). Its vertex type
is `Option {v // v ∉ S}`, with `none` the vertex `w`, and its faces are the images of the faces of
`X` under the quotient map `collapseMap S`. Lemma 2.5 says that the identifications produce a
simplicial complex: the quotient map is injective on every face (`lemma_2_5_injOn`), and two
distinct faces with the same image are `{v}, {v'}` or `{u, v}, {u, v'}` with `v, v' ∈ S`
(`lemma_2_5_faces`). The statement on fundamental groups is in `FreeAbelianPi1.Collapse`.
-/

@[expose] public section

namespace FreeAbelianPi1

variable {V : Type*}

/-- Two vertices are adjacent in `X`: they are distinct and lie in a common face of `X`. -/
def Adj (X : AbstractSimplicialComplex V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ σ ∈ X, a ∈ σ ∧ b ∈ σ

theorem Adj.symm {X : AbstractSimplicialComplex V} {a b : V} (h : Adj X a b) : Adj X b a :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- Definition 2.3 of arXiv:2109.11952: `S` is a spur in `(X, u)`: (1) every vertex of `S` is
adjacent to `u`, (2) no two distinct vertices of `S` are adjacent, (3) no two distinct vertices of
`S` have a common neighbour other than `u`. -/
structure IsSpur (X : AbstractSimplicialComplex V) (u : V) (S : Finset V) : Prop where
  notMem : u ∉ S
  adj_base : ∀ v ∈ S, Adj X u v
  not_adj : ∀ v ∈ S, ∀ v' ∈ S, ¬ Adj X v v'
  common : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → ∀ x, Adj X v x → Adj X v' x → x = u

/-- Definition 2.4 of arXiv:2109.11952 (the condition on a pair of spurs): `S` and `S'` are
disjoint and at most one edge of `X` joins a vertex of `S` to a vertex of `S'`. -/
def Compatible (X : AbstractSimplicialComplex V) (S S' : Finset V) : Prop :=
  Disjoint S S' ∧ ∀ v₁ ∈ S, ∀ v₁' ∈ S', ∀ v₂ ∈ S, ∀ v₂' ∈ S',
    Adj X v₁ v₁' → Adj X v₂ v₂' → v₁ = v₂ ∧ v₁' = v₂'

theorem Compatible.symm {X : AbstractSimplicialComplex V} {S S' : Finset V}
    (h : Compatible X S S') : Compatible X S' S :=
  ⟨h.1.symm, fun v₁ h₁ v₁' h₁' v₂ h₂ v₂' h₂' a b =>
    (h.2 v₁' h₁' v₁ h₁ v₂' h₂' v₂ h₂ a.symm b.symm).symm⟩

section Collapse

variable [DecidableEq V] (S : Finset V)

/-- The vertex type of `X / S`: the vertices outside `S`, and one vertex `none` for `S`. -/
abbrev CollapseVertex := Option {v : V // v ∉ S}

/-- The quotient map `X → X / S`, sending every vertex of `S` to `none`. -/
def collapseMap (v : V) : CollapseVertex S :=
  if h : v ∈ S then none else some ⟨v, h⟩

variable {S}

theorem collapseMap_of_mem {v : V} (h : v ∈ S) : collapseMap S v = none := by
  simp [collapseMap, h]

theorem collapseMap_of_notMem {v : V} (h : v ∉ S) : collapseMap S v = some ⟨v, h⟩ := by
  simp [collapseMap, h]

theorem collapseMap_eq_none_iff {v : V} : collapseMap S v = none ↔ v ∈ S := by
  by_cases h : v ∈ S <;> simp [collapseMap, h]

theorem collapseMap_injOn_compl {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    (h : collapseMap S a = collapseMap S b) : a = b := by
  rw [collapseMap_of_notMem ha, collapseMap_of_notMem hb] at h
  simpa using h

theorem collapseMap_eq_iff {a b : V} :
    collapseMap S a = collapseMap S b ↔ a = b ∨ (a ∈ S ∧ b ∈ S) := by
  constructor
  · intro h
    by_cases ha : a ∈ S
    · rw [collapseMap_of_mem ha, eq_comm, collapseMap_eq_none_iff] at h
      exact Or.inr ⟨ha, h⟩
    · have hb : b ∉ S := fun hb => by
        rw [collapseMap_of_mem hb, collapseMap_eq_none_iff] at h; exact ha h
      exact Or.inl (collapseMap_injOn_compl ha hb h)
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [collapseMap_of_mem ha, collapseMap_of_mem hb]

variable (S)

/-- The collapse `X / S` (Lemma 2.5): the image of `X` under `collapseMap S`. Every vertex is a
face; the vertex `none` is the image of the vertices of `S` (an isolated vertex if `S = ∅`). -/
def collapse (X : AbstractSimplicialComplex V) : AbstractSimplicialComplex (CollapseVertex S) :=
  (X.toPreAbstractSimplicialComplex.map (collapseMap S)).addSingletons

variable {S}

theorem mem_collapse {X : AbstractSimplicialComplex V} {τ : Finset (CollapseVertex S)} :
    τ ∈ collapse S X ↔ (∃ σ ∈ X, σ.image (collapseMap S) = τ) ∨ ∃ y, τ = {y} := by
  change τ ∈ (X.toPreAbstractSimplicialComplex.map (collapseMap S)).faces ∪ _ ↔ _
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  rfl

theorem image_mem_collapse {X : AbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ X) :
    σ.image (collapseMap S) ∈ collapse S X :=
  mem_collapse.mpr (Or.inl ⟨σ, hσ, rfl⟩)

/-- Adjacent vertices of `X` with distinct images have adjacent images in `X / S`. -/
theorem Adj.collapse {X : AbstractSimplicialComplex V} {a b : V} (h : Adj X a b)
    (hne : collapseMap S a ≠ collapseMap S b) :
    Adj (collapse S X) (collapseMap S a) (collapseMap S b) := by
  obtain ⟨-, σ, hσ, ha, hb⟩ := h
  exact ⟨hne, _, image_mem_collapse hσ, Finset.mem_image_of_mem _ ha,
    Finset.mem_image_of_mem _ hb⟩

/-- Adjacency in `X / S` lifts to adjacency in `X`. -/
theorem exists_adj_of_adj_collapse {X : AbstractSimplicialComplex V}
    {y z : CollapseVertex S} (h : Adj (collapse S X) y z) :
    ∃ a b, collapseMap S a = y ∧ collapseMap S b = z ∧ Adj X a b := by
  obtain ⟨hne, τ, hτ, hy, hz⟩ := h
  rcases mem_collapse.mp hτ with ⟨σ, hσ, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a, b, rfl, rfl, fun hab => hne (hab ▸ rfl), σ, hσ, ha, hb⟩
  · simp only [Finset.mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hne

/-- Adjacency in `X / S` between images of vertices outside `S` is adjacency in `X`. -/
theorem adj_collapse_iff {X : AbstractSimplicialComplex V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    Adj (collapse S X) (collapseMap S a) (collapseMap S b) ↔ Adj X a b := by
  refine ⟨fun h => ?_, fun h => h.collapse fun e => h.1 (collapseMap_injOn_compl ha hb e)⟩
  obtain ⟨a', b', ha', hb', hab⟩ := exists_adj_of_adj_collapse h
  have e1 : a' = a := by
    rcases collapseMap_eq_iff.mp ha' with h | h
    · exact h
    · exact absurd h.2 ha
  have e2 : b' = b := by
    rcases collapseMap_eq_iff.mp hb' with h | h
    · exact h
    · exact absurd h.2 hb
  exact e1 ▸ e2 ▸ hab

/-- Adjacency in `X / S` to the collapsed vertex. -/
theorem adj_collapse_none_iff {X : AbstractSimplicialComplex V} {a : V} (ha : a ∉ S) :
    Adj (collapse S X) (collapseMap S a) none ↔ ∃ v ∈ S, Adj X a v := by
  constructor
  · intro h
    obtain ⟨a', b', ha', hb', hab⟩ := exists_adj_of_adj_collapse h
    have e1 : a' = a := by
      rcases collapseMap_eq_iff.mp ha' with h | h
      · exact h
      · exact absurd h.2 ha
    exact ⟨b', collapseMap_eq_none_iff.mp hb', e1 ▸ hab⟩
  · rintro ⟨v, hv, hav⟩
    rw [← collapseMap_of_mem hv]
    refine hav.collapse ?_
    rw [collapseMap_of_mem hv, collapseMap_of_notMem ha]
    exact Option.some_ne_none _

variable {X : AbstractSimplicialComplex V} {u : V}

/-- **Lemma 2.5 of arXiv:2109.11952** (simplicial part, first half): the quotient map
`X → X / S` is injective on every face of `X`, since no two vertices of a spur are adjacent. -/
theorem lemma_2_5_injOn (hS : IsSpur X u S) {σ : Finset V} (hσ : σ ∈ X) :
    Set.InjOn (collapseMap S) (σ : Set V) := by
  intro a ha b hb hab
  rcases collapseMap_eq_iff.mp hab with h | ⟨haS, hbS⟩
  · exact h
  · by_contra hne
    exact hS.not_adj a haS b hbS ⟨hne, σ, hσ, ha, hb⟩

/-- **Lemma 2.5 of arXiv:2109.11952** (simplicial part, second half): two distinct faces of `X`
with the same image in `X / S` are `{v}, {v'}` or `{u, v}, {u, v'}` for `v, v' ∈ S`; these are the
identifications prescribed by the collapse. -/
theorem lemma_2_5_faces (hS : IsSpur X u S) {σ τ : Finset V} (hσ : σ ∈ X) (hτ : τ ∈ X)
    (h : σ.image (collapseMap S) = τ.image (collapseMap S)) :
    σ = τ ∨ ∃ v ∈ S, ∃ v' ∈ S, (σ = {v} ∧ τ = {v'}) ∨ (σ = {u, v} ∧ τ = {u, v'}) := by
  -- vertices outside `S` lie in `σ` iff they lie in `τ`
  have hrest : ∀ x, x ∉ S → (x ∈ σ ↔ x ∈ τ) := by
    intro x hx
    constructor
    · intro hxσ
      have : collapseMap S x ∈ τ.image (collapseMap S) := h ▸ Finset.mem_image_of_mem _ hxσ
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rcases collapseMap_eq_iff.mp hyx with rfl | ⟨-, h'⟩
      · exact hy
      · exact absurd h' hx
    · intro hxτ
      have : collapseMap S x ∈ σ.image (collapseMap S) := h ▸ Finset.mem_image_of_mem _ hxτ
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rcases collapseMap_eq_iff.mp hyx with rfl | ⟨-, h'⟩
      · exact hy
      · exact absurd h' hx
  by_cases hσS : ∃ v ∈ σ, v ∈ S
  · obtain ⟨v, hvσ, hvS⟩ := hσS
    -- `τ` also meets `S`
    have hnone : none ∈ τ.image (collapseMap S) := by
      rw [← h, ← collapseMap_of_mem hvS]; exact Finset.mem_image_of_mem _ hvσ
    obtain ⟨v', hv'τ, hv'⟩ := Finset.mem_image.mp hnone
    have hv'S := collapseMap_eq_none_iff.mp hv'
    -- `v` is the only vertex of `σ` in `S`, and `v'` the only one of `τ`
    have honlyσ : ∀ x ∈ σ, x ∈ S → x = v := fun x hx hxS =>
      lemma_2_5_injOn hS hσ hx hvσ (by rw [collapseMap_of_mem hxS, collapseMap_of_mem hvS])
    have honlyτ : ∀ x ∈ τ, x ∈ S → x = v' := fun x hx hxS =>
      lemma_2_5_injOn hS hτ hx hv'τ (by rw [collapseMap_of_mem hxS, collapseMap_of_mem hv'S])
    by_cases hvv : v = v'
    · subst hvv
      left
      ext x
      by_cases hx : x ∈ S
      · exact ⟨fun hxσ => honlyσ x hxσ hx ▸ hv'τ, fun hxτ => honlyτ x hxτ hx ▸ hvσ⟩
      · exact hrest x hx
    · right
      -- every other vertex is a common neighbour of `v` and `v'`, hence `u`
      have hsub : ∀ x ∈ σ, x ∉ S → x = u := by
        intro x hxσ hx
        have hxτ := (hrest x hx).mp hxσ
        have hxv : x ≠ v := fun e => hx (e ▸ hvS)
        have hxv' : x ≠ v' := fun e => hx (e ▸ hv'S)
        exact hS.common v hvS v' hv'S hvv x ⟨hxv.symm, σ, hσ, hvσ, hxσ⟩
          ⟨hxv'.symm, τ, hτ, hv'τ, hxτ⟩
      refine ⟨v, hvS, v', hv'S, ?_⟩
      by_cases huσ : u ∈ σ
      · right
        have huτ : u ∈ τ := (hrest u hS.notMem).mp huσ
        refine ⟨?_, ?_⟩
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · by_cases hxS : x ∈ S
            · exact Or.inr (honlyσ x hx hxS)
            · exact Or.inl (hsub x hx hxS)
          · rcases hx with rfl | rfl
            · exact huσ
            · exact hvσ
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · by_cases hxS : x ∈ S
            · exact Or.inr (honlyτ x hx hxS)
            · exact Or.inl (hsub x ((hrest x hxS).mpr hx) hxS)
          · rcases hx with rfl | rfl
            · exact huτ
            · exact hv'τ
      · left
        have huτ : u ∉ τ := fun h => huσ ((hrest u hS.notMem).mpr h)
        refine ⟨?_, ?_⟩
        · ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hvσ⟩
          by_cases hxS : x ∈ S
          · exact honlyσ x hx hxS
          · exact absurd (hsub x hx hxS ▸ hx) huσ
        · ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun hx => hx ▸ hv'τ⟩
          by_cases hxS : x ∈ S
          · exact honlyτ x hx hxS
          · exact absurd (hsub x ((hrest x hxS).mpr hx) hxS ▸ hx) huτ
  · -- `σ` avoids `S`; then so does `τ`, and the quotient map is injective there
    push Not at hσS
    left
    have hτS : ∀ x ∈ τ, x ∉ S := by
      intro x hxτ hxS
      have : none ∈ σ.image (collapseMap S) := by
        rw [h, ← collapseMap_of_mem hxS]; exact Finset.mem_image_of_mem _ hxτ
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp this
      exact hσS y hy (collapseMap_eq_none_iff.mp hy')
    ext x
    by_cases hx : x ∈ S
    · exact ⟨fun hxσ => absurd hx (hσS x hxσ), fun hxτ => absurd hx (hτS x hxτ)⟩
    · exact hrest x hx

/-- **Lemma 2.6(a) of arXiv:2109.11952.** If `S`, `S'` are compatible spurs in `(X, u)`, then
(the image of) `S'` is a spur in `(X / S, u)`. -/
theorem lemma_2_6_a {S' : Finset V} (hS : IsSpur X u S) (hS' : IsSpur X u S')
    (hc : Compatible X S S') :
    IsSpur (collapse S X) (collapseMap S u) (S'.image (collapseMap S)) := by
  have hS'S : ∀ v ∈ S', v ∉ S := fun v hv hvS => Finset.disjoint_left.mp hc.1 hvS hv
  have hu := hS.notMem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp h
    exact hS'.notMem (collapseMap_injOn_compl (hS'S v hv) hu hvu ▸ hv)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (adj_collapse_iff hu (hS'S v hv)).mpr (hS'.adj_base v hv)
  · intro y hy y' hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hy'
    rw [adj_collapse_iff (hS'S v hv) (hS'S v' hv')]
    exact hS'.not_adj v hv v' hv'
  · intro y hy y' hy' hne z hz hz'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hy'
    have hvv : v ≠ v' := fun e => hne (e ▸ rfl)
    rcases z with _ | ⟨x, hx⟩
    · -- the collapsed vertex would give two edges between `S` and `S'`
      rw [adj_collapse_none_iff (hS'S v hv)] at hz
      rw [adj_collapse_none_iff (hS'S v' hv')] at hz'
      obtain ⟨s, hs, hvs⟩ := hz
      obtain ⟨s', hs', hvs'⟩ := hz'
      exact absurd (hc.2 s hs v hv s' hs' v' hv' hvs.symm hvs'.symm).2 hvv
    · rw [← collapseMap_of_notMem hx, adj_collapse_iff (hS'S v hv) hx] at hz
      rw [← collapseMap_of_notMem hx, adj_collapse_iff (hS'S v' hv') hx] at hz'
      rw [← collapseMap_of_notMem hx, hS'.common v hv v' hv' hvv x hz hz']

/-- **Lemma 2.6(b) of arXiv:2109.11952.** If `S`, `S'`, `S''` are pairwise compatible spurs in
`(X, u)`, then (the images of) `S'` and `S''` are compatible spurs in `(X / S, u)`. -/
theorem lemma_2_6_b {S' S'' : Finset V} (hS : IsSpur X u S) (hS' : IsSpur X u S')
    (hS'' : IsSpur X u S'') (h' : Compatible X S S') (h'' : Compatible X S S'')
    (h''' : Compatible X S' S'') :
    IsSpur (collapse S X) (collapseMap S u) (S'.image (collapseMap S)) ∧
      IsSpur (collapse S X) (collapseMap S u) (S''.image (collapseMap S)) ∧
      Compatible (collapse S X) (S'.image (collapseMap S)) (S''.image (collapseMap S)) := by
  have hS'S : ∀ v ∈ S', v ∉ S := fun v hv hvS => Finset.disjoint_left.mp h'.1 hvS hv
  have hS''S : ∀ v ∈ S'', v ∉ S := fun v hv hvS => Finset.disjoint_left.mp h''.1 hvS hv
  refine ⟨lemma_2_6_a hS hS' h', lemma_2_6_a hS hS'' h'', ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v', hv', hvv⟩ := Finset.mem_image.mp hy'
    have := collapseMap_injOn_compl (hS''S v' hv') (hS'S v hv) hvv
    exact Finset.disjoint_left.mp h'''.1 hv (this ▸ hv')
  · intro y₁ hy₁ y₁' hy₁' y₂ hy₂ y₂' hy₂' a b
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨v₁', hv₁', rfl⟩ := Finset.mem_image.mp hy₁'
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hy₂
    obtain ⟨v₂', hv₂', rfl⟩ := Finset.mem_image.mp hy₂'
    rw [adj_collapse_iff (hS'S v₁ hv₁) (hS''S v₁' hv₁')] at a
    rw [adj_collapse_iff (hS'S v₂ hv₂) (hS''S v₂' hv₂')] at b
    obtain ⟨e₁, e₂⟩ := h'''.2 v₁ hv₁ v₁' hv₁' v₂ hv₂ v₂' hv₂' a b
    exact ⟨e₁ ▸ rfl, e₂ ▸ rfl⟩

/-- The number of vertices of `X / S`. -/
theorem card_collapseVertex [Fintype V] (S : Finset V) :
    Fintype.card (CollapseVertex S) = Fintype.card V - S.card + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]

end Collapse

end FreeAbelianPi1
