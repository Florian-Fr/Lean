module

public import TopComb.Simplicial.WedgeComplex
public import TopComb.Simplicial.Pullback
public import TopComb.Simplicial.IteratedStellar

/-!
# Chapter 2, Section 1: abstract simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.1, pp. 11–16: the wedge of two
complexes, the barycentric subdivision as an iterated stellar subdivision, pullbacks.

An abstract simplicial complex on a set `α` is a `PreAbstractSimplicialComplex α`: a set of
nonempty finite subsets of `α`, closed under nonempty subsets. The empty simplex is left out, and
the vertices are the `x` for which `{x}` is a face. The empty complex is `⊥`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb TopComb.Nerve
open TauCeti.PreAbstractSimplicialComplex TauCeti.SetLike

namespace CombinatorialAlgebraicTopology

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-! ### Definition 2.15 -/

section Wedge

variable (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) {v : α} {w : β}

/-- **Definition 2.15** (pp. 11–12), the simplices. The wedge of `K` and `L` with respect to the
vertices `v` and `w` is a complex on `α ⊕ β`, with `Sum.inl v` as the common vertex. A set `s` is a
simplex if and only if it is a simplex of `K`, or it becomes a simplex of `L` once the common vertex
is replaced with `w`: the map `wedgeInr v w` sends `w` to the common vertex and every other `b` to
`Sum.inr b`. -/
theorem definition_2_15 {s : Finset (α ⊕ β)} : s ∈ wedgeComplex K v L w ↔
    (∃ σ ∈ K, σ.image Sum.inl = s) ∨ ∃ ρ ∈ L, ρ.image (wedgeInr v w) = s :=
  mem_wedgeComplex_iff

variable {K L}

/-- **Definition 2.15** (p. 12), the vertices: those of `K` other than `v`, those of `L` other than
`w`, and the common vertex `Sum.inl v`. -/
theorem definition_2_15_vertices (hv : ({v} : Finset α) ∈ K) (x : α ⊕ β) :
    ({x} : Finset (α ⊕ β)) ∈ wedgeComplex K v L w ↔
      (∃ a, ({a} : Finset α) ∈ K ∧ a ≠ v ∧ x = Sum.inl a) ∨
        (∃ b, ({b} : Finset β) ∈ L ∧ b ≠ w ∧ x = Sum.inr b) ∨ x = Sum.inl v := by
  rcases x with a | b
  · rw [singleton_inl_mem_wedgeComplex hv]
    constructor
    · intro h
      by_cases hav : a = v
      · exact Or.inr (Or.inr (congrArg _ hav))
      · exact Or.inl ⟨a, h, hav, rfl⟩
    · rintro (⟨a', h, -, hx⟩ | ⟨b, -, -, hx⟩ | hx)
      · exact Sum.inl_injective hx ▸ h
      · exact (Sum.inl_ne_inr hx).elim
      · exact Sum.inl_injective hx ▸ hv
  · rw [singleton_inr_mem_wedgeComplex]
    constructor
    · rintro ⟨h, hb⟩
      exact Or.inr (Or.inl ⟨b, h, hb, rfl⟩)
    · rintro (⟨a, -, -, hx⟩ | ⟨b', h, hb, hx⟩ | hx)
      · exact (Sum.inr_ne_inl hx).elim
      · exact Sum.inr_injective hx ▸ ⟨h, hb⟩
      · exact (Sum.inr_ne_inl hx).elim

/-- Addition to **Definition 2.15**: the order of the two complexes does not matter. A map that is
injective on the vertices carries the wedge of `K` and `L` to that of `L` and `K`. -/
theorem definition_2_15_comm : ∃ f : α ⊕ β → β ⊕ α,
    Set.InjOn f {x | ({x} : Finset (α ⊕ β)) ∈ wedgeComplex K v L w} ∧
      (wedgeComplex K v L w).map f = wedgeComplex L w K v :=
  ⟨_, injOn_wedgeComplex_comm, map_wedgeComplex_comm⟩

/-- Addition to **Definition 2.15**, compare display (2.8): the polyhedron of the wedge is the union
of closed copies of the polyhedra of `K` and `L` which have only the point at the common vertex in
common. -/
theorem definition_2_15_realization (hv : ({v} : Finset α) ∈ K) (hw : ({w} : Finset β) ∈ L) :
    ∃ (i : C(Poly K, Poly (wedgeComplex K v L w))) (j : C(Poly L, Poly (wedgeComplex K v L w))),
      Topology.IsClosedEmbedding i ∧ Topology.IsClosedEmbedding j ∧
        Set.range i ∪ Set.range j = Set.univ ∧
          ∀ x y, i x = j y ↔ x = polyVertex hv ∧ y = polyVertex hw :=
  exists_isClosedEmbedding_wedgeComplex hv hw

end Wedge

/-! ### Proposition 2.23 -/

section Subdivision

variable {K : PreAbstractSimplicialComplex α}

omit [DecidableEq α] in
private theorem pairwise_of_decreasing (L : LinearOrder (Face K))
    (hL : ∀ σ τ : Face K, σ.1 ⊆ τ.1 → L.le σ τ) {l : List (Face K)}
    (hdec : l.Pairwise fun σ τ => L.lt τ σ) :
    (l.map Subtype.val).Pairwise fun σ τ => ¬ σ ⊆ τ := by
  refine List.pairwise_map.2 (hdec.imp fun {σ τ} h hστ => ?_)
  exact (@not_lt _ L _ _).2 (hL σ τ hστ) h

omit [DecidableEq α] in
private theorem mem_map_val {l : List (Face K)} (hl : ∀ σ, σ ∈ l) (σ : Finset α) :
    σ ∈ l.map Subtype.val ↔ σ ∈ K :=
  ⟨fun h => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 h
    exact τ.2, fun h => List.mem_map.2 ⟨⟨σ, h⟩, hl _, rfl⟩⟩

private theorem exists_list_decreasing {X : Type*} [Finite X] [LinearOrder X] :
    ∃ l : List X, (∀ x, x ∈ l) ∧ l.Pairwise fun x y => y < x := by
  have := Fintype.ofFinite X
  exact ⟨(Finset.univ.sort (· ≤ ·)).reverse, fun x => by simp,
    List.pairwise_reverse.2 (Finset.sortedLT_sort Finset.univ).pairwise⟩

omit [DecidableEq α] in
/-- The list in **Proposition 2.23**: for a finite complex and any linear order on its faces, the
faces can be listed in decreasing order. -/
theorem proposition_2_23_exists_list (hK : K.faces.Finite) (L : LinearOrder (Face K)) :
    ∃ l : List (Face K), (∀ σ, σ ∈ l) ∧ l.Pairwise fun σ τ => L.lt τ σ :=
  have : Finite (Face K) := hK
  @exists_list_decreasing (Face K) _ L

/-- **Proposition 2.23** (p. 14). Let `L` be a linear order on the faces of `K` that extends the
order of the face poset, and let `l` be the list of all faces in decreasing order. The stellar
subdivisions of `K` at the faces in `l`, one after another, give the barycentric subdivision of `K`:
its vertices, the faces of `K`, are renamed by the injective map `stellarVertex`. As in the book,
the subdivision at a vertex `x` introduces no new vertex (`stellarVertex {x} = Sum.inl x`), and that
at any other face `σ` introduces the vertex `Sum.inr σ`. -/
theorem proposition_2_23 (L : LinearOrder (Face K)) (hL : ∀ σ τ : Face K, σ.1 ⊆ τ.1 → L.le σ τ)
    (l : List (Face K)) (hl : ∀ σ, σ ∈ l) (hdec : l.Pairwise fun σ τ => L.lt τ σ) :
    Function.Injective (stellarVertex : Finset α → α ⊕ Finset α) ∧
      (l.map Subtype.val).foldl
          (fun M σ => stellarSubdivision M (σ.image Sum.inl) (stellarVertex σ)) (K.map Sum.inl) =
        (barycentricSubdivision K).toPreAbstractSimplicialComplex.map
          fun σ : Face K => stellarVertex σ.1 :=
  ⟨stellarVertex_injective, foldl_stellarSubdivision_stellarVertex _ (mem_map_val hl)
    (pairwise_of_decreasing L hL hdec)⟩

/-- **Proposition 2.23** (p. 14) with a new vertex `Sum.inr σ` for every face `σ`, also for the
vertices of `K`. -/
theorem proposition_2_23_newVertices (L : LinearOrder (Face K))
    (hL : ∀ σ τ : Face K, σ.1 ⊆ τ.1 → L.le σ τ)
    (l : List (Face K)) (hl : ∀ σ, σ ∈ l) (hdec : l.Pairwise fun σ τ => L.lt τ σ) :
    (l.map Subtype.val).foldl
        (fun M σ => stellarSubdivision M (σ.image Sum.inl) (Sum.inr σ)) (K.map Sum.inl) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map
        fun σ : Face K => (Sum.inr σ.1 : α ⊕ Finset α) :=
  foldl_stellarSubdivision_eq_map_barycentricSubdivision _ (mem_map_val hl)
    (pairwise_of_decreasing L hL hdec)

/-- The claim in the proof of **Proposition 2.23** (p. 14). After the stellar subdivisions at the
faces in an initial part `l` of the decreasing list, the simplices are the unions of a chain
`σ₁ ⊃ ⋯ ⊃ σₘ` of faces in `l`, as new vertices `Sum.inr σᵢ`, and a set `ρ` of old vertices that is
empty or a face outside `l`, with `ρ ⊆ σₘ`. -/
theorem proposition_2_23_claim (l : List (Finset α)) (hl : ∀ σ ∈ l, σ ∈ K)
    (hup : ∀ σ ∈ l, ∀ τ ∈ K, σ ⊂ τ → τ ∈ l) (hpair : l.Pairwise fun σ τ => ¬ σ ⊆ τ)
    {s : Finset (α ⊕ Finset α)} :
    s ∈ l.foldl (fun M σ => stellarSubdivision M (σ.image Sum.inl) (Sum.inr σ)) (K.map Sum.inl) ↔
      s.Nonempty ∧ (s.toLeft.Nonempty → s.toLeft ∈ K ∧ s.toLeft ∉ l) ∧
        (∀ τ ∈ s.toRight, τ ∈ l ∧ s.toLeft ⊆ τ) ∧
          ∀ τ ∈ s.toRight, ∀ τ' ∈ s.toRight, τ ⊆ τ' ∨ τ' ⊆ τ := by
  rw [foldl_stellarSubdivision_eq_partialBarycentric l hl hup hpair, mem_partialBarycentric_iff]
  · refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall₂_congr fun τ _ => ?_) Iff.rfl))
    exact ⟨fun h => h.2, fun h => ⟨hl τ h.1, h⟩⟩
  · intro σ hσ τ hτ hστ
    rcases hστ.eq_or_ssubset with rfl | h
    · exact hσ
    · exact hup σ hσ τ hτ h

end Subdivision

/-! ### Definition 2.25 -/

section Pullback

variable (f : α → β) (g : β → γ)

omit [DecidableEq α] in
/-- **Definition 2.25** (p. 16). A finite set `σ` is a simplex of the pullback `f⁻¹(Ω)`, written
`Ω.comap f`, if and only if `f(σ)` is a simplex of `Ω`. -/
theorem definition_2_25 (Ω : PreAbstractSimplicialComplex β) {σ : Finset α} :
    σ ∈ Ω.comap f ↔ σ.image f ∈ Ω :=
  PreAbstractSimplicialComplex.mem_comap

omit [DecidableEq α] in
/-- The universal property after **Definition 2.25** (p. 16): `f` is a simplicial map from `Δ` to
`Ω` if and only if `Δ` is a subcomplex of the pullback `f⁻¹(Ω)`. -/
theorem definition_2_25_universal (Δ : PreAbstractSimplicialComplex α)
    (Ω : PreAbstractSimplicialComplex β) : (∀ σ ∈ Δ, σ.image f ∈ Ω) ↔ Δ ≤ Ω.comap f :=
  le_comap_iff.symm

omit [DecidableEq α] in
/-- Pushforward and pullback (p. 16): `f(Δ) ⊆ Ω` if and only if `Δ ⊆ f⁻¹(Ω)`. -/
theorem definition_2_25_galoisConnection :
    GaloisConnection (fun Δ : PreAbstractSimplicialComplex α => Δ.map f) fun Ω => Ω.comap f :=
  gc_map_comap f

/-- The note after **Definition 2.25** (p. 16): for a bijective `f` the pullback is the pushforward
along the inverse map, so that the notation `f⁻¹(Ω)` has one meaning, and the pushforward and the
pullback along `f` are inverse to each other. -/
theorem definition_2_25_bijective (e : α ≃ β) (Δ : PreAbstractSimplicialComplex α)
    (Ω : PreAbstractSimplicialComplex β) :
    Ω.comap e = Ω.map e.symm ∧ (Ω.comap e).map e = Ω ∧ (Δ.map e).comap e = Δ := by
  have h₁ : (Ω.comap e).map e = Ω := map_comap_of_surjective e.surjective
  refine ⟨?_, h₁, comap_map_of_injective e.injective⟩
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_comap, mem_map_iff]
  constructor
  · exact fun h => ⟨_, h, by rw [Finset.image_image, e.symm_comp_self, Finset.image_id]⟩
  · rintro ⟨τ, hτ, rfl⟩
    rwa [Finset.image_image, e.self_comp_symm, Finset.image_id]

/-- The identities at the end of Section 2.1 (p. 16): `id(Δ) = Δ`, `g(f(Δ)) = (g ∘ f)(Δ)` and
`f⁻¹(g⁻¹(Ω)) = (g ∘ f)⁻¹(Ω)`; moreover `id⁻¹(Δ) = Δ`. -/
theorem definition_2_25_identities (Δ : PreAbstractSimplicialComplex α)
    (Ω : PreAbstractSimplicialComplex γ) :
    Δ.map id = Δ ∧ (Δ.map f).map g = Δ.map (g ∘ f) ∧
      (Ω.comap g).comap f = Ω.comap (g ∘ f) ∧ Δ.comap id = Δ := by
  refine ⟨?_, ?_, comap_comp _ _ _, comap_id _⟩
  · refine SetLike.ext fun σ => ?_
    rw [mem_map_iff]
    exact ⟨fun ⟨τ, hτ, h⟩ => by rwa [← h, Finset.image_id], fun h => ⟨σ, h, Finset.image_id⟩⟩
  · refine SetLike.ext fun σ => ?_
    rw [mem_map_iff, mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 hτ
      exact ⟨ρ, hρ, Finset.image_image.symm⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨_, mem_map_iff.2 ⟨ρ, hρ, rfl⟩, Finset.image_image⟩

end Pullback

end CombinatorialAlgebraicTopology
