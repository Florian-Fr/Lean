module

public import TopComb.Girth.ShortWalkSums
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The first homology of complexes of short distances in graphs of large girth

Let `G` be a graph with girth greater than `3 j`, for `j ≥ 1`. Let `K` be a complex on the vertices
with the edges of `G`, and `L` a complex whose simplices have diameter at most `j` in `G`.

* `eq_zero_of_boundary_eq_map`: a `1`-chain of `K` whose image in `L` is a boundary is zero. The
  coefficient of an edge is the value of a cocycle of `L`, the sum along shortest walks of the
  indicator function of the edge.
* `SimplicialComplexCat.card_edgeSet_add_one_le`: the rank of the map `H₁(K) → H₁(L)` is at least
  `|E(G)| - |V(G)| + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex SimpleGraph
open AbstractSimplicialComplex (RealizationCell)

universe u v

namespace TopComb

section Chains

variable {V : Type u} [LinearOrder V] {R : Type v} [CommRing R] {K L : AbstractSimplicialComplex V}
  {G : SimpleGraph V} {j : ℕ}

/-- A `1`-chain of a complex with the edges of `G` is zero if its image in a complex of sets of
diameter at most `j` is a boundary, if `G` has girth greater than `3 j`. -/
theorem eq_zero_of_boundary_eq_map (hj : 1 ≤ j) (hG : ((3 * j : ℕ) : ℕ∞) < G.egirth)
    (hK : ∀ u v, u ≠ v → {u, v} ∈ K → G.Adj u v)
    (hL : ∀ σ ∈ L, ∀ u ∈ σ, ∀ v ∈ σ, G.edist u v ≤ j)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ⇑f = id) {z : OrderedSimplicialChain K R 1} {y : OrderedSimplicialChain L R 2}
    (h : OrderedSimplicialChain.boundary R 1 y = OrderedSimplicialChain.map R f 1 z) : z = 0 := by
  have hG' : ((2 * j : ℕ) : ℕ∞) < G.egirth := lt_of_le_of_lt (Nat.cast_le.2 (by omega)) hG
  refine Finsupp.ext fun e => ?_
  have he : e.vertexEmbedding 0 < e.vertexEmbedding 1 :=
    e.strictMono_vertexEmbedding Fin.zero_lt_one
  let c (u v : V) : R := if u = e.vertexEmbedding 0 ∧ v = e.vertexEmbedding 1 then 1 else
    if v = e.vertexEmbedding 0 ∧ u = e.vertexEmbedding 1 then -1 else 0
  have hc (u v : V) : c v u = -c u v := by
    by_cases h₁ : u = e.vertexEmbedding 0 ∧ v = e.vertexEmbedding 1
    · simp [c, h₁.1, h₁.2, he.ne, he.ne']
    · by_cases h₂ : v = e.vertexEmbedding 0 ∧ u = e.vertexEmbedding 1
      · simp [c, h₂.1, h₂.2, he.ne, he.ne']
      · simp [c, h₁, h₂]
  have hF := isAlternating_geodesicSum hc hG'
  have key : cochainPairing (fun w : Fin 2 → V => geodesicSum G c j (w 0) (w 1)) ∘ₗ
      OrderedSimplicialChain.map R f 1 = Finsupp.lapply e := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    have hd : Finset.univ.image d.vertexEmbedding ∈ K := d.image_vertexEmbedding ▸ d.1.2
    have hd' : Finset.univ.image d.vertexEmbedding ∈ L := by
      have := f.map_face' hd
      change Finset.image f _ ∈ _ at this
      rwa [hf, Finset.image_id] at this
    have hlt : d.vertexEmbedding 0 < d.vertexEmbedding 1 :=
      d.strictMono_vertexEmbedding Fin.zero_lt_one
    have hadj : G.Adj (d.vertexEmbedding 0) (d.vertexEmbedding 1) := by
      refine hK _ _ hlt.ne ?_
      convert hd using 1
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨fun h => h.elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩, ?_⟩
      rintro ⟨i, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lapply_apply]
    rw [← OrderedSimplicialChain.tupleChain_vertexEmbedding,
      OrderedSimplicialChain.map_tupleChain f hd, hf, Function.id_comp,
      hF.cochainPairing_tupleChain hd', OrderedSimplicialChain.tupleChain_vertexEmbedding,
      geodesicSum_eq hc hG' (Walk.cons hadj Walk.nil) (by simpa using hj)]
    rw [Walk.sumDarts_cons, Walk.sumDarts_nil, add_zero, Finsupp.single_apply]
    by_cases hde : d = e
    · subst hde
      simp [c]
    · have h₁ : ¬ (d.vertexEmbedding 0 = e.vertexEmbedding 0 ∧
          d.vertexEmbedding 1 = e.vertexEmbedding 1) := fun h₁ => hde <| RealizationCell.ext <| by
        rw [← d.image_vertexEmbedding, ← e.image_vertexEmbedding]
        congr 1
        funext i
        fin_cases i
        exacts [h₁.1, h₁.2]
      have h₂ : ¬ (d.vertexEmbedding 1 = e.vertexEmbedding 0 ∧
          d.vertexEmbedding 0 = e.vertexEmbedding 1) := fun h₂ => by
        rw [h₂.1, h₂.2] at hlt
        exact lt_asymm hlt he
      simp [c, h₁, h₂, hde]
  have h₁ := LinearMap.congr_fun key z
  rw [LinearMap.comp_apply, ← h, hF.cochainPairing_boundary fun w _ hw =>
    geodesicSum_cocycle hc hG w fun a b => hL _ hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))] at h₁
  exact h₁.symm

theorem card_edgeSet_le [Finite V] (hK : ∀ u v, G.Adj u v → {u, v} ∈ K) :
    Nat.card G.edgeSet ≤ Nat.card (RealizationCell K 1) := by
  have h (e : G.edgeSet) : e.1.toFinset ∈ K ∧ e.1.toFinset.card = 2 := by
    obtain ⟨e, he⟩ := e
    induction e with
    | _ u v =>
      refine ⟨by simpa [Sym2.toFinset_mk_eq] using hK u v he, ?_⟩
      exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet he)
  have : Finite (RealizationCell K 1) := Finite.of_injective
    (fun c => c.1.1) fun c d h => RealizationCell.ext h
  refine Nat.card_le_card_of_injective
    (fun e => (⟨⟨e.1.toFinset, (h e).1⟩, (h e).2⟩ : RealizationCell K 1)) fun e e' hee => ?_
  refine Subtype.ext (Sym2.ext fun v => ?_)
  have h₁ : e.1.toFinset = e'.1.toFinset := congrArg (fun c => c.1.1) hee
  rw [← Sym2.mem_toFinset, h₁, Sym2.mem_toFinset]

/-- The dimension of the space of `1`-cycles of a complex that contains the edges of `G` is at least
`|E(G)| - |V(G)| + 1`. -/
theorem card_edgeSet_add_one_le_finrank_ker (k : Type v) [Field k] [Finite V] [Nonempty V]
    (hK : ∀ u v, G.Adj u v → {u, v} ∈ K) :
    Nat.card G.edgeSet + 1 ≤ Module.finrank k
      (LinearMap.ker (OrderedSimplicialChain.boundary (K := K) k 0)) + Nat.card V := by
  have hfin (n : ℕ) : Finite (RealizationCell K n) := Finite.of_injective
    (fun c => c.1.1) fun c d h => RealizationCell.ext h
  have hdim (n : ℕ) : Module.finrank k (OrderedSimplicialChain K k n) =
      Nat.card (RealizationCell K n) := by
    have := Fintype.ofFinite (RealizationCell K n)
    exact (Module.finrank_finsupp_self k).trans Nat.card_eq_fintype_card.symm
  let a : OrderedSimplicialChain K k 0 →ₗ[k] k := cochainPairing fun _ => 1
  have ha : IsAlternating fun _ : Fin 1 → V => (1 : k) :=
    ⟨fun w σ => by simp [Subsingleton.elim σ 1], fun w hw =>
      absurd (Function.injective_of_subsingleton w) hw⟩
  have h₁ : LinearMap.range (OrderedSimplicialChain.boundary (K := K) k 0) ≤ LinearMap.ker a := by
    rintro _ ⟨y, rfl⟩
    exact ha.cochainPairing_boundary (fun w _ _ => by simp [Fin.sum_univ_two]) y
  have h₂ : a ≠ 0 := fun h => by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h₃ : a (Finsupp.single (RealizationCell.vertex K v) 1) = 1 :=
      (cochainPairing_single _ _ _).trans (mul_one _)
    rw [h] at h₃
    exact zero_ne_one h₃
  have h₃ : Nat.card (RealizationCell K 0) ≤ Nat.card V :=
    Nat.card_le_card_of_injective (fun c => c.vertexEmbedding 0) fun c d h => by
      rw [c.eq_vertex, d.eq_vertex]
      exact congrArg _ h
  have h₄ := LinearMap.finrank_range_add_finrank_ker
    (OrderedSimplicialChain.boundary (K := K) k 0)
  have h₅ := LinearMap.finrank_range_add_finrank_ker a
  have h₆ : Module.finrank k (LinearMap.range a) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective h₂), finrank_top, Module.finrank_self]
  have h₇ := Submodule.finrank_mono h₁
  have h₈ := card_edgeSet_le hK
  rw [hdim] at h₄ h₅
  change Module.finrank k (LinearMap.range (OrderedSimplicialChain.boundary (K := K) k 0)) +
    Module.finrank k (LinearMap.ker (OrderedSimplicialChain.boundary (K := K) k 0)) =
      Nat.card (RealizationCell K 1) at h₄
  omega

end Chains

namespace SimplicialComplexCat

/-- **First homology and girth.** Let `G` be a graph on a finite nonempty vertex set with girth
greater than `3 j`, for `j ≥ 1`. Let `K` be a complex with the edges of `G`, and let the simplices
of `L` have diameter at most `j` in `G`. Then the rank of a map `H₁(K) → H₁(L)` that is induced by
the identity of the vertices is at least `|E(G)| - |V(G)| + 1`. -/
theorem card_edgeSet_add_one_le (k : Type v) [Field k] {V : Type u} [Finite V] [Nonempty V]
    {K L : AbstractSimplicialComplex V} {G : SimpleGraph V} {j : ℕ} (hj : 1 ≤ j)
    (hG : ((3 * j : ℕ) : ℕ∞) < G.egirth)
    (hK : ∀ σ : Finset V, σ.card = 2 → (σ ∈ K ↔ ∃ u ∈ σ, ∃ v ∈ σ, G.Adj u v))
    (hL : ∀ σ ∈ L, ∀ u ∈ σ, ∀ v ∈ σ, G.edist u v ≤ j) (f : of V K ⟶ of V L)
    (hf : vertexMap f = id) :
    Nat.card G.edgeSet + 1 ≤
      Module.finrank k (LinearMap.range ((homology k 1).map f).hom) + Nat.card V := by
  let o : LinearOrder V := vertexOrder (of V K)
  have : Finite (of V K).carrier := inferInstanceAs (Finite V)
  have hK₁ (u v : V) (h : G.Adj u v) : {u, v} ∈ K :=
    (hK _ (Finset.card_pair h.ne)).2 ⟨u, by simp, v, by simp, h⟩
  have hK₂ (u v : V) (h : u ≠ v) (h' : {u, v} ∈ K) : G.Adj u v := by
    obtain ⟨a, ha, b, hb, hab⟩ := (hK _ (Finset.card_pair h)).1 h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd hab (G.irrefl), hab, hab.symm, absurd hab (G.irrefl)]
  refine (card_edgeSet_add_one_le_finrank_ker k hK₁).trans (Nat.add_le_add_right ?_ _)
  exact finrank_le_finrank_range_homology_map (k := k) f 0
    (LinearMap.ker (OrderedSimplicialChain.boundary (K := K) k 0)) (fun _ h => h)
    fun z _ y h => eq_zero_of_boundary_eq_map hj hG hK₂ hL f hf h

end SimplicialComplexCat

end TopComb
