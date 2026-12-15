module

public import TopComb.Index.SarkariaInequality
public import TopComb.Kneser.SarkariaIndex

/-!
# Sarkaria's inequality and Kneser colorings (Sections 5.7 and 5.8)

Statements of Sections 5.7 and 5.8 of J. Matoušek, *Using the Borsuk–Ulam Theorem*.

Encoding. A simplicial complex is an `AbstractSimplicialComplex V` (faces are nonempty, every
vertex is a face; the book's empty face is left out). A simplicial `ℤ₂`-complex is a complex with
a simplicial action of `ℤˣ = {±1}` on its vertices; its polyhedron carries the induced action, and
`TopComb.Z2.ind` is the `ℤ₂`-index, with `⊥` for `-1` (the empty space) and `⊤` for `∞`.

* A partition `L₀ = L₁ ∪ L₂` of the faces of `L₀` is given by a family `S` of vertex sets:
  `L₁` consists of the faces in `S`, `L₂` of the others. `Δ₀(L₁)` is the order complex of the
  poset `TopComb.Sarkaria.FacesIn L₀ S` of the faces in `S`, and `Δ₀(L₂)` that of
  `FacesIn L₀ Sᶜ`; `sd L₀` is TauCeti's barycentric subdivision, the order complex of the face
  poset; `*` is the join (`AbstractSimplicialComplex.join`).
* An invariant subcomplex `L` of `L₀` is a precomplex `L ≤ L₀` whose faces form an invariant family
  (`TopComb.Sarkaria.IsInvariant`); its polyhedron `‖L‖` is the subspace of `|L₀|` of the points
  supported on faces of `L` (`TopComb.Sarkaria.polyhedron`). `Δ(L₀ ∖ L)` is the order complex of
  `FacesIn L₀ Lᶜ`, the faces of `L₀` not in `L`.
* In Section 5.8, a simplicial complex `K` on the vertex set `[n]` is a `TopComb.Cx N` on
  `Fin (N + 1)`, `n = N + 1` (vertices of `Fin (N + 1)` that are not faces of `K` are allowed; they
  are minimal nonfaces). `F = F(K)` is `K.minNonfaces (Cx.full N)`, the inclusion-minimal nonempty
  vertex sets that are not faces, and `KG(F)` is `TopComb.kneserGraph F`, with chromatic number
  `SimpleGraph.chromaticNumber : ℕ∞`. The deleted join `K^{*2}_Δ` is the library's coordinate model
  `TopComb.Z2.complexDeletedJoin K` (as in the deleted join test, Theorem 5.5.5); for Lemma 5.8.1,
  `(σ^{n-1})^{*2}_Δ` is the simplicial complex `TopComb.Sarkaria.deletedJoinCx (Fin n)` on
  `Fin 2 × Fin n` and `K^{*2}_Δ` its subcomplex `TopComb.Sarkaria.deletedJoinSub K`. A map
  `f : K → ℝ^d` is a continuous map on the polyhedron `K.space ⊆ ℝ^n`; the support `supp x` of a
  point `x` of `K.space` is the face of `K` whose relative interior contains `x`.
* Theorem 5.7.2 is stated additively, `ind L₀ + 1 ≤ (ind L + 1) + (ind Δ(L₀ ∖ L) + 1)`, with
  `WithBot.succ` for `+ 1` (`-1 ↦ 0`, `∞ ↦ ∞`), so that infinite indices are allowed; likewise
  Theorem 5.8.2, `n ≤ ind K^{*2}_Δ + 1 + χ(KG(F))`, and its hypothesis `d + χ(KG(F)) + 2 ≤ n`.
  Lemma 5.8.1 compares `ind + 1` with the chromatic number in `ℕ∞`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Sarkaria

attribute [local instance] AbstractSimplicialComplex.faceMulAction
  AbstractSimplicialComplex.realizationMulAction

namespace UsingBorsukUlam

variable {V : Type*} [DecidableEq V]

/-- **Lemma 5.7.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 122, the simplicial embedding:
for a partition of the faces of `L₀` into `L₁` (the faces in `S`) and `L₂` (the others), the
canonical map `φ : sd L₀ → Δ₀(L₁) * Δ₀(L₂)`, sending every face of `L₀` to itself in the factor of
its part, is an injective simplicial map. -/
theorem lemma_5_7_1 (L₀ : AbstractSimplicialComplex V) (S : Set (Finset V)) :
    ∃ φ : PreAbstractSimplicialComplex.SimplicialMap
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          L₀.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
        ((orderComplex (FacesIn L₀ S)).join
          (orderComplex (FacesIn L₀ Sᶜ))).toPreAbstractSimplicialComplex,
      Function.Injective φ ∧
        (∀ (σ : Face L₀) (h : σ.1 ∈ S), φ σ = Sum.inl ⟨σ, h⟩) ∧
        ∀ (σ : Face L₀) (h : σ.1 ∉ S), φ σ = Sum.inr ⟨σ, h⟩ :=
  ⟨splitMap L₀ S, splitMap_injective L₀ S,
    fun _ _ => (split_eq_inl L₀ S).mpr rfl, fun _ _ => (split_eq_inr L₀ S).mpr rfl⟩

/-- **Lemma 5.7.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 122, the `ℤ₂`-map: if `L₀` is
a simplicial `ℤ₂`-complex and the parts `L₁`, `L₂` are invariant (equivalently `S` is), the
canonical map `φ` is equivariant, and `φ` gives a `ℤ₂`-map `|L₀| → |Δ₀(L₁) * Δ₀(L₂)|` (through the
homeomorphism `|sd L₀| ≅ |L₀|`). -/
theorem lemma_5_7_1_map (L₀ : AbstractSimplicialComplex V) (S : Set (Finset V))
    [MulAction ℤˣ V] [L₀.IsSimplicialAction ℤˣ] [IsInvariant ℤˣ S] :
    (∀ (g : ℤˣ) (σ : Face L₀), splitMap L₀ S (g • σ) = g • splitMap L₀ S σ) ∧
      Nonempty (EquivariantMap ℤˣ L₀.Realization
        ((orderComplex (FacesIn L₀ S)).join (orderComplex (FacesIn L₀ Sᶜ))).Realization) :=
  ⟨split_smul L₀ S, ⟨splitEquivariantMap L₀ S⟩⟩

/-- **Theorem 5.7.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 123, Sarkaria's inequality
`ind L ≥ ind L₀ - ind Δ(L₀ ∖ L) - 1`, in the additive form
`ind L₀ + 1 ≤ (ind L + 1) + (ind Δ(L₀ ∖ L) + 1)`: for a finite simplicial `ℤ₂`-complex `L₀` and an
invariant subcomplex `L`. -/
theorem theorem_5_7_2 [Finite V] (L₀ : AbstractSimplicialComplex V) [MulAction ℤˣ V]
    [L₀.IsSimplicialAction ℤˣ] (L : PreAbstractSimplicialComplex V)
    (_hL : L ≤ L₀.toPreAbstractSimplicialComplex) [IsInvariant ℤˣ (L : Set (Finset V))] :
    WithBot.succ (Z2.ind L₀.Realization) ≤
      WithBot.succ (Z2.ind (polyhedron ℤˣ L₀ L)) +
        WithBot.succ (Z2.ind (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) :=
  succ_ind_le_add L₀ L

/-- **Lemma 5.8.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 124: for a simplicial complex
`K` on the vertex set `[n] = Fin (N + 1)` with the system `F` of minimal nonfaces,
`ind Δ((σ^{n-1})^{*2}_Δ ∖ K^{*2}_Δ) ≤ χ(KG(F)) - 1`, stated as
`ind Δ((σ^{n-1})^{*2}_Δ ∖ K^{*2}_Δ) + 1 ≤ χ(KG(F))`. -/
theorem lemma_5_8_1 {N : ℕ} (K : Cx N) :
    WithBot.succ (Z2.ind (orderComplex (FacesIn (deletedJoinCx (Fin (N + 1)))
        (deletedJoinSub K : Set (Finset (DJVertex (Fin (N + 1)))))ᶜ)).Realization) ≤
      (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber :=
  succ_ind_complement_le_chromaticNumber K

/-- **Theorem 5.8.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 125, Sarkaria's
coloring/embedding theorem: for a simplicial complex `K` on `n = N + 1` vertices with the system `F`
of minimal nonfaces, `ind K^{*2}_Δ ≥ n - χ(KG(F)) - 1`, stated as `n ≤ ind K^{*2}_Δ + 1 + χ(KG(F))`.
Consequently, if `d ≤ n - χ(KG(F)) - 2` (stated as `d + 2 + χ(KG(F)) ≤ n`), then for every map
`f : K → ℝ^d` the images of some two disjoint faces of `K` intersect. -/
theorem theorem_5_8_2 {N : ℕ} (K : Cx N) :
    ((N + 1 : ℕ) : ℕ∞) ≤ WithBot.succ (Z2.ind (Z2.complexDeletedJoin K)) +
        (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber ∧
      ∀ d : ℕ, ((d + 2 : ℕ) : ℕ∞) + (kneserGraph (K.minNonfaces (Cx.full N))).chromaticNumber ≤
          ((N + 1 : ℕ) : ℕ∞) →
        ∀ f : C(K.space, EuclideanSpace ℝ (Fin d)), ∃ σ ∈ K.faces, ∃ τ ∈ K.faces,
          Disjoint σ τ ∧ ∃ x y : K.space, supp x.1 ⊆ σ ∧ supp y.1 ⊆ τ ∧ f x = f y := by
  refine ⟨natCast_le_succ_ind_add_chromaticNumber K, fun d h f => ?_⟩
  obtain ⟨x, y, hd, he⟩ := exists_disjoint_eq_of_add_chromaticNumber_le K h f
  exact ⟨supp x.1, x.2.2.2, supp y.1, y.2.2.2, hd, x, y, subset_rfl, subset_rfl, he⟩

end UsingBorsukUlam
