module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Star
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic

/-!
# Chapter 2, Section 1: definitions for abstract simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.1, pp. 7–15, Definitions 2.1–2.14,
2.16–2.22 and 2.24.

An abstract simplicial complex on a set `α` is a `PreAbstractSimplicialComplex α`: a set of
nonempty finite subsets of `α`, closed under nonempty subsets. The empty simplex is left out, and
the vertices are the `x` for which `{x}` is a face. The empty complex `{∅}` is `⊥`; the void complex
has no counterpart. An `AbstractSimplicialComplex α` is one in which every element of `α` is a
vertex.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike

namespace CombinatorialAlgebraicTopology

variable {α β γ : Type*}

/-! ### Complexes -/

/-- **Definition 2.9** (p. 10). An abstract simplicial complex on a set `α` is a collection of
finite subsets of `α` that is closed under subsets. The collections that contain the empty set are
the `K : PreAbstractSimplicialComplex α`, where `K` has the nonempty members of the collection as
its faces. -/
theorem definition_2_9 (α : Type*) : ∃ e : PreAbstractSimplicialComplex α ≃
    {Δ : Set (Finset α) // ∅ ∈ Δ ∧ ∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ},
      ∀ K, (e K : Set (Finset α)) = insert ∅ K.faces := by
  refine ⟨⟨fun K => ⟨insert ∅ K.faces, Or.inl rfl, ?_⟩,
    fun Δ => ⟨{X | X ∈ Δ.1 ∧ X.Nonempty}, fun X hX => ⟨hX.2, fun Y hY hne =>
      ⟨Δ.2.2 X hX.1 Y hY, hne⟩⟩⟩, fun K => ?_, fun Δ => ?_⟩, fun _ => rfl⟩
  · rintro X hX Y hY
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · rcases hX with rfl | hX
      · exact (hne.ne_empty (Finset.subset_empty.1 hY)).elim
      · exact Or.inr ((K.isRelLowerSet_faces hX).2 hY hne)
  · refine PreAbstractSimplicialComplex.ext (Set.ext fun X => ⟨fun h => ?_, fun h => ?_⟩)
    · exact h.1.resolve_left (Finset.Nonempty.ne_empty h.2)
    · exact ⟨Or.inr h, (K.isRelLowerSet_faces h).1⟩
  · refine Subtype.ext (Set.ext fun X => ?_)
    constructor
    · rintro (rfl | h)
      exacts [Δ.2.1, h.1]
    · intro h
      exact X.eq_empty_or_nonempty.imp id fun hne => ⟨h, hne⟩

/-- **Definition 2.1** (p. 7). For a finite set `α` the complexes of Definition 2.9 are the finite
abstract simplicial complexes on `α`: every one of them has finitely many simplices, and the largest
one, the simplex `⊤` on `α`, consists of all subsets of `α`. -/
theorem definition_2_1 [Finite α] (K : PreAbstractSimplicialComplex α) :
    K.faces.Finite ∧ K ≤ ⊤ ∧
      ∀ X : Finset α, X ∈ insert ∅ (⊤ : PreAbstractSimplicialComplex α).faces := by
  have := Fintype.ofFinite α
  have : Finite (Finset α) := inferInstance
  exact ⟨Set.toFinite (K.faces : Set (Finset α)), le_top,
    fun X => X.eq_empty_or_nonempty.imp id fun h => h⟩

/-- **Example 2.2** (p. 8): the complex with the nonempty simplices `{0}`, `{1}`, `{2}`, `{0, 1}`,
`{0, 2}` and `{1, 2}`. Together with the set `{0, 1, 2}` these are the nonempty simplices of the
simplex on the three vertices. -/
theorem example_2_2 (σ : Finset (Fin 3)) :
    (σ ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) ↔
      σ ∈ ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3)))) ∧
    (σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin 3)) ↔
      σ ∈ simplexBoundary (Finset.univ : Finset (Fin 3)) ∨ σ = {0, 1, 2}) := by
  have h : ∀ σ : Finset (Fin 3), σ ∈ (⊤ : PreAbstractSimplicialComplex (Fin 3)) ↔ σ.Nonempty :=
    fun _ => Iff.rfl
  rw [mem_simplexBoundary, h]
  revert σ
  decide

/-- **Remark 2.3** (p. 8). A collection of finite sets that is closed under subsets is void or
contains the empty set. The empty complex `{∅}` is `⊥`: it has no nonempty simplex, and in
particular no vertices, and it is the only such complex. -/
theorem remark_2_3 :
    (∀ Δ : Set (Finset α), (∀ X ∈ Δ, ∀ Y ⊆ X, Y ∈ Δ) → Δ = ∅ ∨ ∅ ∈ Δ) ∧
    insert ∅ (⊥ : PreAbstractSimplicialComplex α).faces = {∅} ∧
    ∀ K : PreAbstractSimplicialComplex α, (∀ x, ({x} : Finset α) ∉ K) ↔ K = ⊥ := by
  refine ⟨fun Δ h => ?_, ?_, fun K => ⟨fun h => ?_, ?_⟩⟩
  · rcases Δ.eq_empty_or_nonempty with h₀ | ⟨X, hX⟩
    · exact Or.inl h₀
    · exact Or.inr (h X hX ∅ (Finset.empty_subset X))
  · exact Set.ext fun X => ⟨fun h => h.resolve_right id, Or.inl⟩
  · refine SetLike.ext fun σ => ⟨fun hσ => ?_, False.elim⟩
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
    exact h x (singleton_mem_of_mem hσ hx)
  · rintro rfl x h
    exact h

/-- **Remark 2.4** (p. 8) and the text on p. 8: the dimension. The dimension of a simplex `σ` is
`σ.card - 1`. The dimension of a finite complex with at least one vertex is the maximum of the
dimensions of its simplices, and a subcomplex has at most the dimension of the complex. The
dimension of the empty complex is the least element `⊥` of `WithBot ℕ∞`, which stands for `-1`. -/
theorem remark_2_4 (K : PreAbstractSimplicialComplex α) :
    (K ≠ ⊥ → K.faces.Finite → ∃ σ ∈ K, dimension K = ((σ.card - 1 : ℕ) : WithBot ℕ∞) ∧
      ∀ τ ∈ K, τ.card - 1 ≤ σ.card - 1) ∧
    (dimension K = ⊥ ↔ K = ⊥) ∧ ∀ L, L ≤ K → dimension L ≤ dimension K := by
  refine ⟨fun hK hfin => ?_, dimension_eq_bot_iff, fun L => dimension_mono⟩
  have hne : K.faces.Nonempty := by
    by_contra h
    exact hK (SetLike.ext fun σ => ⟨fun hσ => h ⟨σ, hσ⟩, False.elim⟩)
  obtain ⟨σ, hσ, hmax⟩ := hfin.exists_maximalFor (fun σ => σ.card - 1) K.faces hne
  have hmax' : ∀ τ ∈ K, τ.card - 1 ≤ σ.card - 1 := fun τ hτ =>
    (le_total (σ.card - 1) (τ.card - 1)).elim (hmax hτ) id
  refine ⟨σ, hσ, le_antisymm (dimension_le_iff.2 fun τ hτ => ?_) (le_dimension hσ), hmax'⟩
  exact_mod_cast hmax' τ hτ

/-- The skeleton (p. 8): the `d`-skeleton of `K` consists of the simplices of dimension at most `d`.
It is a subcomplex of `K`. -/
theorem section_2_1_skeleton (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    (∀ σ, σ ∈ K.skeleton d ↔ σ ∈ K ∧ σ.card - 1 ≤ d) ∧ K.skeleton d ≤ K := by
  refine ⟨fun σ => ?_, skeleton_le K d⟩
  rw [mem_skeleton, Nat.sub_le_iff_le_add]

/-- **Remark 2.5** (p. 8). To a simplex `δ` of `K` belongs the complex `Δ^δ` of all its subsets,
which is a subcomplex of `K`. -/
theorem remark_2_5 (K : PreAbstractSimplicialComplex α) {δ : Finset α} (hδ : δ ∈ K) :
    (∀ σ, σ ∈ simplex δ ↔ σ.Nonempty ∧ σ ⊆ δ) ∧ simplex δ ≤ K :=
  ⟨fun _ => mem_simplex, fun _ hσ => (K.isRelLowerSet_faces hδ).2 (mem_simplex.1 hσ).2
    (mem_simplex.1 hσ).1⟩

/-! ### Simplicial maps -/

section Maps

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

omit [DecidableEq α] in
/-- **Definition 2.6** (p. 9). A simplicial map from `K` to `L` is a map `f` of the vertices such
that `f(σ)` is a simplex of `L` for every simplex `σ` of `K`. Here `f` is defined on the whole type
of vertices. -/
theorem definition_2_6 (f : α → β) :
    (∃ g : SimplicialMap K L, ⇑g = f) ↔ ∀ σ ∈ K, σ.image f ∈ L :=
  ⟨by rintro ⟨g, rfl⟩ σ hσ; exact g.map_face hσ, fun h => ⟨⟨f, fun σ hσ => h σ hσ⟩, rfl⟩⟩

omit [DecidableEq α] in
/-- **Definition 2.6** (p. 9) for a map `f` that is defined only on the vertices of `K` and has
vertices of `L` as values: it is the restriction of a `SimplicialMap` if and only if it sends
simplices to simplices. -/
theorem definition_2_6_vertices [Nonempty β]
    (f : {x // ({x} : Finset α) ∈ K} → {y // ({y} : Finset β) ∈ L}) :
    (∃ g : SimplicialMap K L, ∀ x, g x.1 = (f x).1) ↔
      ∀ (σ : Finset α) (hσ : σ ∈ K),
        σ.attach.image (fun x => (f ⟨x.1, singleton_mem_of_mem hσ x.2⟩).1) ∈ L := by
  classical
  have key : ∀ (g : α → β) (_ : ∀ x, g x.1 = (f x).1) (σ : Finset α) (hσ : σ ∈ K),
      σ.attach.image (fun x => (f ⟨x.1, singleton_mem_of_mem hσ x.2⟩).1) = σ.image g := by
    intro g hg σ hσ
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hg ⟨x, _⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hg ⟨x, _⟩).symm⟩
  constructor
  · rintro ⟨g, hg⟩ σ hσ
    rw [key g hg σ hσ]
    exact g.map_face hσ
  · intro h
    let g : α → β := fun x =>
      if hx : ({x} : Finset α) ∈ K then (f ⟨x, hx⟩).1 else Classical.arbitrary β
    have hg : ∀ x, g x.1 = (f x).1 := fun x => dite_eq_left x.2
    exact ⟨⟨g, fun {σ} hσ => key g hg σ hσ ▸ h σ hσ⟩, hg⟩

/-- **Example 2.7** (p. 9). Every map of the three vertices is a simplicial map of the complex of
Example 2.2 to itself. This does not hold for the complex with the maximal simplices `{0, 1}` and
`{0, 2}`. -/
theorem example_2_7 :
    (∀ f : Fin 3 → Fin 3, ∀ σ ∈ simplexBoundary (Finset.univ : Finset (Fin 3)),
      σ.image f ∈ simplexBoundary (Finset.univ : Finset (Fin 3))) ∧
    ¬ ∀ f : Fin 3 → Fin 3, ∀ σ ∈ simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex {0, 2},
      σ.image f ∈ simplex ({0, 1} : Finset (Fin 3)) ⊔ simplex {0, 2} := by
  constructor
  · intro f σ hσ
    rw [mem_simplexBoundary] at hσ ⊢
    refine ⟨hσ.1.image f, (Finset.subset_univ _).ssubset_of_ne fun h => ?_⟩
    have h₁ := Finset.card_lt_card hσ.2
    have h₂ := Finset.card_image_le (s := σ) (f := f)
    rw [h] at h₂
    omega
  · intro h
    rcases h ![1, 2, 0] {0, 1} (Or.inl (mem_simplex.2 ⟨by simp, subset_rfl⟩)) with h₁ | h₁
    · exact absurd (mem_simplex.1 h₁).2 (by decide)
    · exact absurd (mem_simplex.1 h₁).2 (by decide)

/-- The observations on p. 9: the identity and the composition of simplicial maps are simplicial
maps, every map of the vertices is a simplicial map to a simplex, and the inclusion of a subcomplex
is a simplicial map. -/
theorem section_2_1_maps :
    (∃ i : SimplicialMap K K, ⇑i = id) ∧
    (∀ (g : SimplicialMap L M) (f : SimplicialMap K L), ∃ h : SimplicialMap K M, ⇑h = g ∘ f) ∧
    (∀ f : α → β, ∃ g : SimplicialMap K (⊤ : PreAbstractSimplicialComplex β), ⇑g = f) ∧
    ∀ K' : PreAbstractSimplicialComplex α, K' ≤ K → ∃ i : SimplicialMap K' K, ⇑i = id :=
  ⟨⟨.id K, SimplicialMap.coe_id⟩, fun g f => ⟨g.comp f, SimplicialMap.coe_comp g f⟩,
    fun f => ⟨⟨f, fun {_} hσ => (K.isRelLowerSet_faces hσ).1.image f⟩, rfl⟩,
    fun _ h => ⟨.inclusion h, SimplicialMap.coe_inclusion h⟩⟩

/-- **Definition 2.8** (p. 9). An isomorphism of `K` and `L` is a bijection of the vertices that is
simplicial in both directions. There is one if and only if a map `f` that is injective on the
vertices of `K` carries `K` to `L`. -/
theorem definition_2_8 [Nonempty β] :
    (∃ e : {x // ({x} : Finset α) ∈ K} ≃ {y // ({y} : Finset β) ∈ L},
      (∀ (σ : Finset α) (hσ : σ ∈ K),
        σ.attach.image (fun x => (e ⟨x.1, singleton_mem_of_mem hσ x.2⟩).1) ∈ L) ∧
      ∀ (τ : Finset β) (hτ : τ ∈ L),
        τ.attach.image (fun y => (e.symm ⟨y.1, singleton_mem_of_mem hτ y.2⟩).1) ∈ K) ↔
      ∃ f : α → β, Set.InjOn f {x | ({x} : Finset α) ∈ K} ∧ K.map f = L := by
  classical
  constructor
  · rintro ⟨e, h₁, h₂⟩
    obtain ⟨f, hf⟩ := (definition_2_6_vertices e).2 h₁
    refine ⟨f, fun x hx y hy hxy => ?_, le_antisymm f.map_le fun τ hτ => ?_⟩
    · have := e.injective (Subtype.ext (((hf ⟨x, hx⟩).symm.trans hxy).trans (hf ⟨y, hy⟩)))
      exact congrArg Subtype.val this
    · refine mem_map_iff.2 ⟨_, h₂ τ hτ, ?_⟩
      rw [Finset.image_image]
      ext y
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Function.comp_apply]
      constructor
      · rintro ⟨y', hy', rfl⟩
        rwa [hf, e.apply_symm_apply]
      · intro hy
        exact ⟨y, hy, by rw [hf, e.apply_symm_apply]⟩
  · rintro ⟨f, hf, rfl⟩
    have hv : ∀ x : {x // ({x} : Finset α) ∈ K}, ({f x.1} : Finset β) ∈ K.map f := fun x =>
      singleton_mem_map_iff.2 ⟨x.1, x.2, rfl⟩
    let e : {x // ({x} : Finset α) ∈ K} ≃ {y // ({y} : Finset β) ∈ K.map f} :=
      Equiv.ofBijective (fun x => ⟨f x.1, hv x⟩)
        ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y =>
          (singleton_mem_map_iff.1 y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩
    refine ⟨e, (definition_2_6_vertices e).1 ⟨.toImage K f, fun x =>
      congrFun (SimplicialMap.coe_toImage K f) x.1⟩, fun τ hτ => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 hτ
    convert hσ using 1
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x', hx', rfl⟩ := hy
      have : e.symm ⟨f x', hv ⟨x', singleton_mem_of_mem hσ hx'⟩⟩ =
          ⟨x', singleton_mem_of_mem hσ hx'⟩ := e.symm_apply_eq.2 rfl
      rwa [this]
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, congrArg Subtype.val
        (e.symm_apply_apply ⟨x, singleton_mem_of_mem hσ hx⟩)⟩

/-- The example after **Definition 2.8** (p. 10): all permutations of the three vertices are
automorphisms of the complex of Example 2.2. -/
theorem definition_2_8_example (e : Equiv.Perm (Fin 3)) :
    (simplexBoundary (Finset.univ : Finset (Fin 3))).map e = simplexBoundary Finset.univ := by
  refine le_antisymm ?_ fun σ hσ => mem_map_iff.2 ⟨_, example_2_7.1 e.symm σ hσ, ?_⟩
  · exact (SimplicialMap.map_le_iff _).2 fun σ hσ => example_2_7.1 e σ hσ
  · rw [Finset.image_image, e.self_comp_symm, Finset.image_id]

/-- **Example 2.10** (p. 10): the finite nonempty sets of natural numbers in which, of any two
elements, one divides the other, are the simplices of an abstract simplicial complex. -/
theorem example_2_10 : ∃ K : AbstractSimplicialComplex ℕ,
    ∀ σ : Finset ℕ, σ ∈ K ↔ σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ∣ b ∨ b ∣ a := by
  refine ⟨⟨⟨{σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ∣ b ∨ b ∣ a}, fun σ hσ => ⟨hσ.1,
    fun τ hτ hne => ⟨hne, fun a ha b hb => hσ.2 a (hτ ha) b (hτ hb)⟩⟩⟩, fun v => ?_⟩,
    fun _ => Iff.rfl⟩
  refine ⟨Finset.singleton_nonempty v, fun a ha b hb => Or.inl ?_⟩
  rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]

/-- **Remark 2.11** (p. 10). The simplicial maps satisfy the laws of a category: the composition is
associative and has the identity maps as units. For the category of abstract simplicial complexes
see `example_4_12`. -/
theorem remark_2_11 {δ : Type*} [DecidableEq δ] {N : PreAbstractSimplicialComplex δ}
    (h : SimplicialMap M N) (g : SimplicialMap L M) (f : SimplicialMap K L) :
    (h.comp g).comp f = h.comp (g.comp f) ∧ f.comp (.id K) = f ∧ (SimplicialMap.id L).comp f = f :=
  ⟨SimplicialMap.comp_assoc h g f, SimplicialMap.comp_id f, SimplicialMap.id_comp f⟩

end Maps

/-! ### Deletion, link and star -/

section LinkStar

variable [DecidableEq α] (K : PreAbstractSimplicialComplex α)

omit [DecidableEq α] in
/-- **Definition 2.12** (p. 10). The deletion of `τ` consists of the simplices of `K` that do not
contain `τ`. -/
theorem definition_2_12 (τ σ : Finset α) : σ ∈ deletion K τ ↔ σ ∈ K ∧ ¬ τ ⊆ σ := mem_deletion

omit [DecidableEq α] in
/-- The first degenerate case after **Definition 2.12** (p. 10): the deletion of the vertex `v` from
the complex `{∅, {v}}` is the empty complex. -/
theorem definition_2_12_vertex (v : α) : deletion (simplex {v}) {v} = ⊥ := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, False.elim⟩
  obtain ⟨h₁, h₂⟩ := mem_deletion.1 h
  obtain ⟨hne, hs⟩ := mem_simplex.1 h₁
  exact (h₂ (Finset.Nonempty.subset_singleton_iff hne |>.1 hs).ge).elim

omit [DecidableEq α] in
/-- **Display (2.1)** (p. 10): the deletion of a set `S` of simplices is the intersection of the
deletions of its members. It consists of the simplices of `K` that contain no member of `S`. -/
theorem display_2_1 (S : Set (Finset α)) (σ : Finset α) :
    σ ∈ K ⊓ ⨅ τ ∈ S, deletion K τ ↔ σ ∈ K ∧ ∀ τ ∈ S, ¬ τ ⊆ σ := by
  have h : (K ⊓ ⨅ τ ∈ S, deletion K τ) = ⟨{σ | σ ∈ K ∧ ∀ τ ∈ S, ¬ τ ⊆ σ}, fun σ hσ =>
      ⟨(K.isRelLowerSet_faces hσ.1).1, fun ρ hρ hne => ⟨(K.isRelLowerSet_faces hσ.1).2 hρ hne,
        fun τ hτ hs => hσ.2 τ hτ (hs.trans hρ)⟩⟩⟩ := by
    refine le_antisymm ?_ (le_inf (fun σ hσ => hσ.1) (le_iInf₂ fun τ hτ => ?_))
    · intro σ hσ
      refine ⟨hσ.1, fun τ hτ => ?_⟩
      have : (K ⊓ ⨅ τ ∈ S, deletion K τ) ≤ deletion K τ := inf_le_right.trans (iInf₂_le τ hτ)
      exact (mem_deletion.1 (this hσ)).2
    · intro σ hσ
      exact mem_deletion.2 ⟨hσ.1, hσ.2 τ hτ⟩
  rw [h]
  rfl

/-- **Definition 2.13** (p. 11). The link of `τ` consists of the simplices `σ` of `K` that are
disjoint from `τ` and for which `σ ∪ τ` is a simplex. -/
theorem definition_2_13 (τ σ : Finset α) :
    σ ∈ link K τ ↔ σ ∈ K ∧ σ ∩ τ = ∅ ∧ σ ∪ τ ∈ K := by
  rw [mem_link, Finset.disjoint_iff_inter_eq_empty]

/-- The example after **Definition 2.13** (p. 11): in the hollow tetrahedron, the link of an edge
consists of the two vertices that do not belong to the edge. -/
theorem definition_2_13_example (τ : Finset (Fin 4)) (hτ : τ.card = 2) (σ : Finset (Fin 4)) :
    σ ∈ link (simplexBoundary Finset.univ) τ ↔ ∃ v ∉ τ, σ = {v} := by
  rw [mem_link, mem_simplexBoundary, mem_simplexBoundary]
  revert τ σ
  decide

/-- **Display (2.2)** (p. 11): the link of a set `S` of simplices is the intersection of the links
of its members. -/
theorem display_2_2 (S : Set (Finset α)) (σ : Finset α) :
    σ ∈ K ⊓ ⨅ τ ∈ S, link K τ ↔ σ ∈ K ∧ ∀ τ ∈ S, σ ∩ τ = ∅ ∧ σ ∪ τ ∈ K := by
  have h : (K ⊓ ⨅ τ ∈ S, link K τ) =
      ⟨{σ | σ ∈ K ∧ ∀ τ ∈ S, σ ∩ τ = ∅ ∧ σ ∪ τ ∈ K}, fun σ hσ =>
        ⟨(K.isRelLowerSet_faces hσ.1).1, fun ρ hρ hne => ⟨(K.isRelLowerSet_faces hσ.1).2 hρ hne,
          fun τ hτ => ⟨Finset.subset_empty.1 ((Finset.inter_subset_inter_right hρ).trans
            (hσ.2 τ hτ).1.le), (K.isRelLowerSet_faces (hσ.2 τ hτ).2).2
              (Finset.union_subset_union_left hρ) (hne.mono Finset.subset_union_left)⟩⟩⟩⟩ := by
    refine le_antisymm ?_ (le_inf (fun σ hσ => hσ.1) (le_iInf₂ fun τ hτ => ?_))
    · intro σ hσ
      refine ⟨hσ.1, fun τ hτ => ?_⟩
      have : (K ⊓ ⨅ τ ∈ S, link K τ) ≤ link K τ := inf_le_right.trans (iInf₂_le τ hτ)
      exact ((definition_2_13 K τ σ).1 (this hσ)).2
    · intro σ hσ
      exact (definition_2_13 K τ σ).2 ⟨hσ.1, hσ.2 τ hτ⟩
  rw [h]
  rfl

/-- **Definition 2.14** (p. 11), part (1): the closed star of `τ` consists of the simplices `σ` for
which `σ ∪ τ` is a simplex. -/
theorem definition_2_14 (τ σ : Finset α) : σ ∈ closedStar K τ ↔ σ ∈ K ∧ σ ∪ τ ∈ K :=
  mem_closedStar

/-- **Definition 2.14** (p. 11), part (2), and the formulas after it. The open star of `τ` is the
set of the simplices that contain `τ`. The link is the intersection of the closed star with the
deletion of the vertices of `τ`, and `K` is the disjoint union of the open star and the deletion of
`τ`. -/
theorem definition_2_14_openStar (τ : Finset α) :
    link K τ = closedStar K τ ⊓ ⨅ v ∈ τ, deletion K {v} ∧
      K.faces = {σ | σ ∈ K ∧ τ ⊆ σ} ∪ (deletion K τ).faces ∧
        Disjoint {σ | σ ∈ K ∧ τ ⊆ σ} (deletion K τ).faces := by
  refine ⟨le_antisymm (le_inf link_le_closedStar (le_iInf₂ fun v hv σ hσ => ?_)) fun σ hσ => ?_,
    Set.ext fun σ => ⟨fun h => ?_, ?_⟩,
    Set.disjoint_left.2 fun σ h₁ h₂ => (mem_deletion.1 h₂).2 h₁.2⟩
  · refine mem_deletion.2 ⟨link_le hσ, fun h => ?_⟩
    exact Finset.disjoint_left.1 (mem_link.1 hσ).2.1 (Finset.singleton_subset_iff.1 h) hv
  · refine mem_link.2 ⟨closedStar_le hσ.1, Finset.disjoint_left.2 fun v hv hvτ => ?_,
      (mem_closedStar.1 hσ.1).2⟩
    have : (⨅ v ∈ τ, deletion K {v}) ≤ deletion K {v} := iInf₂_le v hvτ
    exact (mem_deletion.1 (this hσ.2)).2 (Finset.singleton_subset_iff.2 hv)
  · by_cases hs : τ ⊆ σ
    · exact Or.inl ⟨h, hs⟩
    · exact Or.inr (mem_deletion.2 ⟨h, hs⟩)
  · rintro (h | h)
    · exact h.1
    · exact deletion_le h

/-- **Display (2.3)** (p. 11): `K` is the union of the closed star and the deletion of a vertex
`v`. -/
theorem display_2_3 (v : α) : K = closedStar K {v} ⊔ deletion K {v} := closedStar_sup_deletion.symm

end LinkStar

/-! ### The join -/

section Join

variable (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
  (M : PreAbstractSimplicialComplex γ)

/-- **Definition 2.16** (p. 12). The vertex sets are made disjoint by the disjoint union `α ⊕ β`. A
nonempty set is a simplex of the join `K * L` if and only if its part in `α` is a simplex of `K` and
its part in `β` is a simplex of `L`; here the empty set is a simplex. -/
theorem definition_2_16 (σ : Finset (α ⊕ β)) : σ ∈ join K L ↔ σ.Nonempty ∧
    (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) ∧ (σ.toRight = ∅ ∨ σ.toRight ∈ L) := mem_join_iff

private theorem eq_empty_or_mem_join {X Y : Type*} (N : Finset X → Prop) (N' : Finset Y → Prop)
    (s : Finset (X ⊕ Y)) :
    (s = ∅ ∨ s.Nonempty ∧ (s.toLeft = ∅ ∨ N s.toLeft) ∧ (s.toRight = ∅ ∨ N' s.toRight)) ↔
      (s.toLeft = ∅ ∨ N s.toLeft) ∧ (s.toRight = ∅ ∨ N' s.toRight) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h₁ : (∅ : Finset (X ⊕ Y)).toLeft = ∅ := by ext; simp
    have h₂ : (∅ : Finset (X ⊕ Y)).toRight = ∅ := by ext; simp
    simp [h₁, h₂]
  · simp [hs, hs.ne_empty]

private theorem eq_empty_or_nonempty_and_subset {X : Type*} (s t : Finset X) :
    (s = ∅ ∨ s.Nonempty ∧ s ⊆ t) ↔ s ⊆ t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simp [hs, hs.ne_empty]

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The text after **Definition 2.16** (p. 12): the join is commutative and associative, up to the
natural bijections of the vertices. -/
theorem definition_2_16_comm_assoc : (join K L).map (Equiv.sumComm α β) = join L K ∧
    (join (join K L) M).map (Equiv.sumAssoc α β γ) = join K (join L M) := by
  refine ⟨map_join_swap, SetLike.ext fun σ => ?_⟩
  have h : σ ∈ (join (join K L) M).map (Equiv.sumAssoc α β γ) ↔
      σ.image (Equiv.sumAssoc α β γ).symm ∈ join (join K L) M := by
    rw [mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rwa [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
    · intro h
      exact ⟨_, h, by rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩
  have h₁ : (σ.image (Equiv.sumAssoc α β γ).symm).toLeft.toLeft = σ.toLeft := by
    ext x; simp [Equiv.symm_apply_eq]
  have h₂ : (σ.image (Equiv.sumAssoc α β γ).symm).toLeft.toRight = σ.toRight.toLeft := by
    ext x; simp [Equiv.symm_apply_eq]
  have h₃ : (σ.image (Equiv.sumAssoc α β γ).symm).toRight = σ.toRight.toRight := by
    ext x; simp [Equiv.symm_apply_eq]

  rw [h, mem_join_iff, mem_join_iff, mem_join_iff (K := K), Finset.image_nonempty, h₃]
  refine and_congr_right fun _ => ?_
  have hl := eq_empty_or_mem_join (· ∈ K) (· ∈ L) (σ.image (Equiv.sumAssoc α β γ).symm).toLeft
  have hr := eq_empty_or_mem_join (· ∈ L) (· ∈ M) σ.toRight
  rw [h₁, h₂] at hl
  rw [h₁, h₂, hl, mem_join_iff, hr, and_assoc]

/-- The text after **Definition 2.16** (p. 12): for a simplex `τ` of `K` the closed star of `τ` is
isomorphic to the join of `τ` with its link. The bijection of the vertices sorts them into the
vertices of `τ` and the other ones. -/
theorem definition_2_16_star {τ : Finset α} (hτ : τ ∈ K) :
    (closedStar K τ).map (TauCeti.partitionEmbedding (· ∈ τ)) = join (simplex τ) (link K τ) :=
  map_closedStar_eq_join hτ

omit [DecidableEq α] in
/-- The text after **Definition 2.16** (p. 12): coning. The join of `K` with a single vertex is the
cone of `K`. -/
theorem definition_2_16_cone : join K (⊤ : PreAbstractSimplicialComplex PUnit) = cone K := by
  refine SetLike.ext fun σ => ?_
  rw [mem_join_iff, mem_cone_iff]
  refine and_congr_right fun _ => and_iff_left ?_
  exact σ.toRight.eq_empty_or_nonempty

/-- The text after **Definition 2.16** (p. 12): `n`-coning. The join of `K` with the complex of `n`
vertices without edges is obtained by attaching `n` cones over `K`, one after another: it is the
union of the cones of `K` with the apexes `Sum.inr i`. -/
theorem definition_2_16_nCone {n : ℕ} [NeZero n] :
    join K (⊥ : AbstractSimplicialComplex (Fin n)).toPreAbstractSimplicialComplex =
      ⨆ i : Fin n, (cone K).map (Sum.map id fun _ => i) := by
  refine le_antisymm (fun σ hσ => ?_) (iSup_le fun i => (SimplicialMap.map_le_iff _).2 ?_)
  · obtain ⟨hne, hl, hr⟩ := mem_join_iff.1 hσ
    have key : ∀ i, (σ.toRight = ∅ ∨ σ.toRight = {i}) →
        σ ∈ (cone K).map (Sum.map id fun _ : PUnit => i) := by
      intro i hi
      have hσ' : σ = (σ.toLeft.disjSum (σ.toRight.image fun _ => PUnit.unit)).image
          (Sum.map id fun _ : PUnit => i) := by
        ext (a | b)
        · simp
        · rcases hi with hi | hi
          · have : Sum.inr b ∉ σ := fun h => by simpa [hi] using Finset.mem_toRight.2 h
            simp [hi, this]
          · rw [← Finset.mem_toRight, hi]
            simp [eq_comm]
      refine mem_map_iff.2 ⟨_, mem_cone_iff.2 ⟨?_, ?_⟩, hσ'.symm⟩
      · rw [hσ'] at hne
        exact Finset.image_nonempty.1 hne
      · simpa using hl
    rcases hr with hr | hr
    · exact (le_iSup (fun i : Fin n => (cone K).map (Sum.map id fun _ : PUnit => i)) 0)
        (key 0 (Or.inl hr))
    · obtain ⟨i, hi⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.1 hr
      exact (le_iSup (fun i : Fin n => (cone K).map (Sum.map id fun _ : PUnit => i)) i)
        (key i (Or.inr hi))
  · intro σ hσ
    obtain ⟨hne, hl⟩ := mem_cone_iff.1 hσ
    have h₁ : (σ.image (Sum.map id fun _ : PUnit => i)).toLeft = σ.toLeft := by ext a; simp
    refine mem_join_iff.2 ⟨hne.image _, h₁.symm ▸ hl, ?_⟩
    rcases (σ.image (Sum.map id fun _ : PUnit => i)).toRight.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · refine Or.inr (TauCeti.AbstractSimplicialComplex.mem_bot.2 ⟨i, ?_⟩)
      exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨h, fun j hj => by
        have := Finset.mem_toRight.1 hj
        simp only [Finset.mem_image, Sum.exists, Sum.map_inl, Sum.map_inr] at this
        rcases this with ⟨a, -, h⟩ | ⟨a, -, h⟩
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inr_injective h).symm⟩

/-- **Example 2.17** (p. 12), parts (1) and (2): the join of the simplices on `A` and `B` is the
simplex on the disjoint union of `A` and `B`, and the join with the empty complex does not change a
complex. Part (3) concerns the void complex, which has no counterpart here. -/
theorem example_2_17 (A : Finset α) (B : Finset β) :
    join (simplex A) (simplex B) = simplex (A.disjSum B) ∧
      join K (⊥ : PreAbstractSimplicialComplex β) = K.map Sum.inl := by
  refine ⟨SetLike.ext fun σ => ?_, join_bot⟩
  rw [mem_join_iff, mem_simplex, mem_simplex, mem_simplex]
  refine and_congr_right fun _ => ?_
  rw [eq_empty_or_nonempty_and_subset, eq_empty_or_nonempty_and_subset]
  constructor
  · rintro ⟨h₁, h₂⟩ (a | b) hx
    · exact Finset.inl_mem_disjSum.2 (h₁ (Finset.mem_toLeft.2 hx))
    · exact Finset.inr_mem_disjSum.2 (h₂ (Finset.mem_toRight.2 hx))
  · intro h
    exact ⟨fun a ha => Finset.inl_mem_disjSum.1 (h (Finset.mem_toLeft.1 ha)),
      fun b hb => Finset.inr_mem_disjSum.1 (h (Finset.mem_toRight.1 hb))⟩

end Join

/-! ### Posets -/

/-- **Definition 2.18** (pp. 12–13). A poset is a set with a relation `≥` that is reflexive (the
page calls this idempotency), antisymmetric and transitive. In a poset, `x` covers `y` if `x > y`
and there is no `z` with `x > z > y`. -/
theorem definition_2_18 (P : Type*) :
    (∃ e : PartialOrder P ≃ {r : P → P → Prop // (∀ x, r x x) ∧ (∀ x y, r x y → r y x → x = y) ∧
      ∀ x y z, r x y → r y z → r x z}, ∀ (o : PartialOrder P) x y, (e o).1 x y ↔ x ≥ y) ∧
    ∀ [PartialOrder P] (x y : P), y ⋖ x ↔ x > y ∧ ¬ ∃ z, x > z ∧ z > y := by
  refine ⟨⟨⟨fun o => ⟨fun x y => y ≤ x, fun _ => le_rfl, fun _ _ h₁ h₂ => le_antisymm h₂ h₁,
    fun _ _ _ h₁ h₂ => h₂.trans h₁⟩, fun r =>
      { le := fun x y => r.1 y x
        le_refl := r.2.1
        le_trans := fun _ _ _ h₁ h₂ => r.2.2.2 _ _ _ h₂ h₁
        le_antisymm := fun _ _ h₁ h₂ => r.2.2.1 _ _ h₂ h₁ },
    fun o => PartialOrder.ext fun _ _ => Iff.rfl, fun _ => rfl⟩, fun _ _ _ => Iff.rfl⟩, ?_⟩
  intro _ x y
  exact ⟨fun h => ⟨h.1, fun ⟨_, h₁, h₂⟩ => h.2 h₂ h₁⟩, fun h => ⟨h.1, fun z h₁ h₂ =>
    h.2 ⟨z, h₂, h₁⟩⟩⟩

/-- **Definition 2.19** (p. 13). The elements of the face poset `F(K)`, written `Face K`, are the
nonempty simplices of `K`, and the order is the inclusion. -/
theorem definition_2_19 (K : PreAbstractSimplicialComplex α) :
    Set.range (Subtype.val : Face K → Finset α) = K.faces ∧
      ∀ σ τ : Face K, σ ≤ τ ↔ (σ : Finset α) ⊆ τ :=
  ⟨Subtype.range_val, fun _ _ => Iff.rfl⟩

/-- **Definition 2.20** (p. 13). A linear extension of a poset `P` is a linear order `L` on `P` with
`x >_L y` whenever `x > y`; equivalently, `x ≤ y` implies `x ≤_L y`. Every poset has one. -/
theorem definition_2_20 (P : Type*) [PartialOrder P] :
    (∀ L : LinearOrder P, (∀ x y : P, x > y → L.lt y x) ↔ ∀ x y : P, x ≤ y → L.le x y) ∧
      ∃ L : LinearOrder P, ∀ x y : P, x > y → L.lt y x := by
  have h : ∀ L : LinearOrder P,
      (∀ x y : P, x > y → L.lt y x) ↔ ∀ x y : P, x ≤ y → L.le x y := by
    intro L
    constructor
    · intro h x y hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · exact L.le_refl x
      · exact ((@lt_iff_le_not_ge _ L.toPreorder _ _).1 (h y x hlt)).1
    · intro h x y hxy
      exact @lt_of_le_of_ne _ L.toPartialOrder _ _ (h y x hxy.le) hxy.ne
  exact ⟨h, (inferInstance : LinearOrder (LinearExtension P)),
    (h _).2 fun x y hxy => toLinearExtension.monotone hxy⟩

private theorem exists_lt_iff_lex {X : Type*} (g : X → ℕ) [M : LinearOrder X] :
    ∃ L : LinearOrder X, ∀ x y, L.lt x y ↔ g x < g y ∨ g x = g y ∧ M.lt x y :=
  ⟨LinearOrder.lift' (fun x => toLex (g x, x))
    fun _ _ h => (Prod.ext_iff.1 (toLex.injective h)).2, fun x y =>
      Prod.Lex.toLex_lt_toLex (x := (g x, x)) (y := (g y, y))⟩

/-- The example after **Definition 2.20** (p. 13): the standard linear extension of the face poset.
Let `M` be any linear order on the faces of `K`. The faces are ordered by their dimension, and
faces of equal dimension by `M`. This is a linear extension of the face poset. -/
theorem definition_2_20_example (K : PreAbstractSimplicialComplex α) (M : LinearOrder (Face K)) :
    ∃ L : LinearOrder (Face K),
      (∀ σ τ, L.lt σ τ ↔ σ.1.card < τ.1.card ∨ σ.1.card = τ.1.card ∧ M.lt σ τ) ∧
        ∀ σ τ : Face K, σ > τ → L.lt τ σ := by
  obtain ⟨L, hL⟩ := @exists_lt_iff_lex (Face K) (fun σ => σ.1.card) M
  exact ⟨L, hL, fun σ τ h => (hL τ σ).2 (Or.inl (Finset.card_lt_card h))⟩

/-! ### Subdivisions -/

/-- **Definition 2.21** (p. 13). The nonempty simplices of the barycentric subdivision `Bd K` are
the sets `{σ₁, …, σₜ}` of faces of `K` with `σ₁ ⊃ σ₂ ⊃ ⋯ ⊃ σₜ` and `t ≥ 1`. The vertices of `Bd K`
are the faces of `K`. -/
theorem definition_2_21 [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    (∀ τ : Finset (Face K), τ ∈ barycentricSubdivision K ↔
      ∃ l : List (Face K), l ≠ [] ∧ l.Pairwise (fun σ ρ => ρ.1 ⊂ σ.1) ∧ l.toFinset = τ) ∧
    ∀ σ : Face K, {σ} ∈ barycentricSubdivision K := by
  classical
  refine ⟨fun τ => ?_, fun σ => (barycentricSubdivision K).singleton_mem σ⟩
  rw [mem_barycentricSubdivision_iff']
  constructor
  · rintro ⟨hne, hc⟩
    -- sort the chain by a linear extension of the face poset
    let τ' : Finset (LinearExtension (Face K)) := τ
    have hs := Finset.sortedLT_sort τ'
    let l : List (LinearExtension (Face K)) := (τ'.sort (· ≤ ·)).reverse
    have hmem : ∀ x : LinearExtension (Face K), x ∈ l ↔ x ∈ τ' := fun x => by simp [l]
    refine ⟨l, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact List.ne_nil_of_mem ((hmem x).2 hx)
    · have h₁ : l.Pairwise fun σ ρ => ρ < σ := List.pairwise_reverse.2 hs.pairwise
      refine h₁.imp_of_mem fun {σ ρ} hσ hρ h => ?_
      rcases hc σ ((hmem σ).1 hσ) ρ ((hmem ρ).1 hρ) with h' | h'
      · exact (not_le.2 h (toLinearExtension.monotone (show (σ : Face K) ≤ ρ from h'))).elim
      · exact h'.ssubset_of_ne fun he => h.ne (Subtype.ext he)
    · exact Finset.ext fun x => List.mem_toFinset.trans (hmem x)
  · rintro ⟨l, hne, hl, rfl⟩
    refine ⟨?_, fun σ hσ ρ hρ => ?_⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
      exact ⟨x, List.mem_toFinset.2 hx⟩
    · by_cases h : σ = ρ
      · exact Or.inl (h ▸ subset_rfl)
      · have : Std.Symm fun σ ρ : Face K => σ.1 ⊆ ρ.1 ∨ ρ.1 ⊆ σ.1 := ⟨fun _ _ h => Or.symm h⟩
        have hl' : l.Pairwise fun σ ρ : Face K => σ.1 ⊆ ρ.1 ∨ ρ.1 ⊆ σ.1 :=
          hl.imp fun {_ _} h => Or.inr h.1
        exact List.Pairwise.forall_of_forall (R := fun σ ρ : Face K => σ.1 ⊆ ρ.1 ∨ ρ.1 ⊆ σ.1)
          (fun _ _ => Or.inl subset_rfl) hl' (List.mem_toFinset.1 hσ) (List.mem_toFinset.1 hρ)

/-- **Definition 2.22** (pp. 13–14). The stellar subdivision of `K` at the simplex `σ`, with the new
vertex `v`: its simplices are the simplices of `K` that do not contain `σ`, and the sets `τ ∪ {v}`
for the simplices `τ` of `K` with `τ ∪ σ ∈ K` that do not contain `σ`; here `τ` may be empty. If `σ`
has at least two elements, the vertices are those of `K` and `v`. -/
theorem definition_2_22 [DecidableEq α] {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    (hσ : σ ∈ K) {v : α} (hv : ({v} : Finset α) ∉ K) :
    (∀ ρ, ρ ∈ stellarSubdivision K σ v ↔ (ρ ∈ K ∧ ¬ σ ⊆ ρ) ∨
      ∃ τ, (τ = ∅ ∨ τ ∈ K) ∧ τ ∪ σ ∈ K ∧ ¬ σ ⊆ τ ∧ ρ = insert v τ) ∧
    (1 < σ.card → ∀ x, ({x} : Finset α) ∈ stellarSubdivision K σ v ↔
      ({x} : Finset α) ∈ K ∨ x = v) := by
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  have hvK : ∀ ρ ∈ K, v ∉ ρ := fun ρ => notMem_of_singleton_notMem hv
  refine ⟨fun ρ => ?_, fun hc x => ⟨fun h => ?_, ?_⟩⟩
  · rw [mem_stellarSubdivision_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h₁, h₂, h₃⟩)
      · exact Or.inl h
      · refine Or.inr ⟨ρ.erase v, ?_, h₃, h₂, (Finset.insert_erase h₁).symm⟩
        exact (ρ.erase v).eq_empty_or_nonempty.imp id fun hne' =>
          (K.isRelLowerSet_faces h₃).2 Finset.subset_union_left hne'
    · rintro (h | ⟨τ, h₁, h₂, h₃, rfl⟩)
      · exact Or.inl ⟨hvK ρ h.1, h⟩
      · have : v ∉ τ := fun h => hvK _ h₂ (Finset.mem_union_left _ h)
        rw [Finset.erase_insert this]
        exact Or.inr ⟨Finset.mem_insert_self v τ, h₃, h₂⟩
  · exact (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h).symm
  · rintro (h | rfl)
    · refine (mem_stellarSubdivision_iff_of_notMem (hvK _ h)).2 ⟨h, fun hs => ?_⟩
      have := Finset.card_le_card hs
      rw [Finset.card_singleton] at this
      omega
    · exact singleton_mem_stellarSubdivision_iff.2 hσ

/-- **Definition 2.22** (p. 14), the convention for a vertex: at a vertex `x` no new vertex is
introduced, that is `x̂ = x`, and the stellar subdivision is `K` itself. -/
theorem definition_2_22_vertex [DecidableEq α] (K : PreAbstractSimplicialComplex α) (x : α) :
    stellarSubdivision K {x} x = K := by
  refine SetLike.ext fun τ => ?_
  rw [mem_stellarSubdivision_iff]
  by_cases h : x ∈ τ
  · have h₁ : τ.erase x ∪ {x} = τ := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase h]
    simp [h, h₁]
  · simp [h]

/-! ### Pushforward -/

/-- **Definition 2.24** (p. 15). The simplices of the pushforward `f(K)`, written `K.map f`, are the
sets `f(σ)` for the simplices `σ` of `K`. The universal property: `f` is a simplicial map from `K`
to `Ω` if and only if `f(K)` is a subcomplex of `Ω`. -/
theorem definition_2_24 [DecidableEq β] (f : α → β) (K : PreAbstractSimplicialComplex α) :
    (K.map f).faces = {τ | ∃ σ ∈ K, σ.image f = τ} ∧
      ∀ Ω : PreAbstractSimplicialComplex β, (∀ σ ∈ K, σ.image f ∈ Ω) ↔ K.map f ≤ Ω :=
  ⟨faces_map f, fun _ => (SimplicialMap.map_le_iff f).symm⟩

end CombinatorialAlgebraicTopology
