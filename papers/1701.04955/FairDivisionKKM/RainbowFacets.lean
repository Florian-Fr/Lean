module

public import TopComb.Combinatorics.Pseudomanifold.Barycentric
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization

/-!
# Rainbow facets of Sperner colorings of pseudomanifolds (Section 4)

Lemmas 4.3 and 4.6 and Theorems 4.7 and 4.8 of M. Asada, F. Frick, V. Pisharody, M. Polevy,
D. Stoner, L. H. Tsang, Z. Wellner, *Fair division and generalizations of Sperner- and KKM-type
results*, arXiv:1701.04955, numbered as in the paper. Each is proved by the corresponding
declaration of the library (`TopComb.Pseudomanifold`).

* **Lemma 4.3** (`lemma_4_3`): `d + 1` facets of a `d`-pseudomanifold on `d + 2` vertices force a
  vertex of degree `d + 1`.
* **Lemma 4.6** (`lemma_4_6`): every facet `σ` of `B` is exhibited by a rainbow facet of `K`.
* **Theorem 4.7** (`theorem_4_7`, `theorem_4_7_stacked`, `theorem_4_7_sphere`): at least
  `(f_{d-1}(B) - 2) / (d - 1)` rainbow facets with pairwise distinct sets of colors; equality only
  if `B` is stacked, and strict inequality if `B` is not a sphere.
* **Theorem 4.8** (`theorem_4_8`): for `d + 1` Sperner colorings `c 0, …, c d`, at least
  `(f_{d-1}(B) - 2) / (d - 1)` sets of `d + 1` colors are exhibited by rainbow faces with respect
  to `c 0, …, c d`.

Complexes are Mathlib's `PreAbstractSimplicialComplex`. A `d`-pseudomanifold with boundary is
`TopComb.Pseudomanifold.IsPseudomanifoldWithBoundary K d` (finite, pure, strongly connected, every
ridge in one or two facets, connected links of the faces of codimension at least two), a closed
one is `IsClosedPseudomanifold`. "`∂K` is a subdivision of `B`" is the carried subdivision
`IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ`, with `κ x` the face of `B` subdivided by
the vertex `x` of `∂K`.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace FairDivisionKKM

variable {ι β : Type*} [DecidableEq ι]

/-- The geometric realization `|B|` of a complex `B`: the points of the standard realization of
`B` (with all singletons added) whose support is a face of `B`. -/
abbrev polyhedron [DecidableEq β] (B : PreAbstractSimplicialComplex β) : Type _ :=
  {x : AbstractSimplicialComplex.Realization B.addSingletons // x.1.support ∈ B}

/-- **Lemma 4.3.** Let `K` be a `d`-pseudomanifold and `σ₁, …, σ_{d+1}` pairwise distinct facets
of `K` that involve only `d + 2` vertices. Then `K` has a vertex of degree `d + 1`. -/
theorem lemma_4_3 {d : ℕ} {K : PreAbstractSimplicialComplex ι}
    (hK : IsClosedPseudomanifold K d) (σ : Fin (d + 1) → Finset ι)
    (hσ : ∀ i, σ i ∈ K ∧ (σ i).card = d + 1) (hinj : Function.Injective σ)
    (hW : (Finset.univ.biUnion σ).card = d + 2) :
    ∃ v, ({v} : Finset ι) ∈ K ∧ degree K v = d + 1 :=
  exists_degree_eq_of_facets hK.isWeakPseudomanifold hK.hasConnectedLinks σ hσ hinj hW

/-- **Lemma 4.6.** Let `B` be a `(d - 1)`-pseudomanifold and `K` a `d`-pseudomanifold with
boundary such that `∂K` is a subdivision of `B`, Sperner colored with respect to `B`. Then for
every `(d - 1)`-face `σ` of `B` there is a rainbow facet of `K` that exhibits the `d` colors of
`σ` (and one additional distinct color). -/
theorem lemma_4_6 [DecidableEq β] {d : ℕ} (hd : 1 ≤ d) {K : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ c)
    {σ : Finset β} (hσ : σ ∈ B) (hσc : σ.card = d) :
    ∃ F, IsRainbowFacet K d c F ∧ σ ⊆ F.image c := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hB
  exact exists_rainbowFacet_superset hK.2.1.isWeakPseudomanifold hK.1
    hB.isWeakPseudomanifold.isPure hL hc hσ hσc

/-- The bound of Theorem 4.7 and its strict form, in the paper's variables. -/
theorem theorem_4_7_aux [DecidableEq β] {d : ℕ} (hd : 2 ≤ d) {K : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ c) :
    ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) ≤ (rainbowColorSets K d c).ncard ∧
      (¬ IsStacked (d - 1) B →
        ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) < (rainbowColorSets K d c).ncard) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hB ⊢
  have hn : 1 ≤ n := by omega
  obtain ⟨h1, h2⟩ :=
    numFacets_le_of_carriedSubdivision hn hK.2.1.isWeakPseudomanifold hK.1 hB hL hc
  have hsub : ((n + 1 : ℕ) : ℚ) - 1 = n := by push_cast; ring
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  rw [hsub]
  refine ⟨?_, fun hns => ?_⟩
  · rw [div_le_iff₀ hpos]
    have : (numFacets B n : ℚ) ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2 := by
      exact_mod_cast h1
    linarith
  · rw [div_lt_iff₀ hpos]
    have : (numFacets B n : ℚ) + 1 ≤ n * (rainbowColorSets K (n + 1) c).ncard + 2 := by
      exact_mod_cast h2 hns
    linarith

/-- **Theorem 4.7**, the bound. Let `B` be a `(d - 1)`-pseudomanifold and `K` a `d`-pseudomanifold
with boundary such that `∂K` is a subdivision of `B`, Sperner colored with respect to `B`. Then
`K` has at least `(f_{d-1}(B) - 2) / (d - 1)` rainbow facets with pairwise distinct sets of
colors. -/
theorem theorem_4_7 [DecidableEq β] {d : ℕ} (hd : 2 ≤ d) {K : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ c) :
    ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) ≤ (rainbowColorSets K d c).ncard :=
  (theorem_4_7_aux hd hB hK hL hc).1

/-- **Theorem 4.7**, equality. In the setting of Theorem 4.7, the bound holds with equality only
if `B` is stacked (the paper states this for `d ≥ 4`). -/
theorem theorem_4_7_stacked [DecidableEq β] {d : ℕ} (hd : 2 ≤ d)
    {K : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
    {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ c)
    (heq : ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) = (rainbowColorSets K d c).ncard) :
    IsStacked (d - 1) B := by
  by_contra hns
  exact (theorem_4_7_aux hd hB hK hL hc).2 hns |>.ne heq

/-- **Theorem 4.7**, spheres. In the setting of Theorem 4.7, the bound is not sharp if `B` is not a
sphere, that is, if its geometric realization is not homeomorphic to the `(d - 1)`-sphere (the
paper states this for `d ≥ 4`). -/
theorem theorem_4_7_sphere [DecidableEq β] {d : ℕ} (hd : 2 ≤ d)
    {K : PreAbstractSimplicialComplex ι} {B : PreAbstractSimplicialComplex β}
    {κ : ι → Finset β} {c : ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ c)
    (hsph : IsEmpty (polyhedron B ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) < (rainbowColorSets K d c).ncard := by
  refine (theorem_4_7_aux hd hB hK hL hc).2 fun hst => ?_
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hst
  obtain ⟨e⟩ := hst.isCombinatorialSphere.nonempty_homeomorph_sphere
    (A := B.addSingletons) (fun _ h => Or.inl h)
  exact hsph.false e

/-- **Theorem 4.8.** Let `B` be a `(d - 1)`-pseudomanifold and `K` a `d`-pseudomanifold with
boundary such that `∂K` is a subdivision of `B`, and let `c 0, …, c d` be `d + 1` Sperner colorings
of `K` with respect to `B`. Then there are `m ≥ (f_{d-1}(B) - 2) / (d - 1)` sets `I` of `d + 1`
colors such that for each of them some face of `K` has vertices `v 0, …, v d` (not necessarily
distinct) with `{c 0 (v 0), …, c d (v d)} = I`; `colorfulColorSets K d c` is the set of these. -/
theorem theorem_4_8 [DecidableEq β] {d : ℕ} (hd : 2 ≤ d) {K : PreAbstractSimplicialComplex ι}
    {B : PreAbstractSimplicialComplex β} {κ : ι → Finset β} {c : Fin (d + 1) → ι → β}
    (hB : IsClosedPseudomanifold B (d - 1)) (hK : IsPseudomanifoldWithBoundary K d)
    (hL : IsCarriedSubdivision (K.pseudomanifoldBoundary d) B κ)
    (hc : ∀ j, IsSpernerColoringWrt (K.pseudomanifoldBoundary d) κ (c j)) :
    ((numFacets B (d - 1) : ℚ) - 2) / (d - 1) ≤ (colorfulColorSets K d c).ncard := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hB ⊢
  have hn : 1 ≤ n := by omega
  have hsub : ((n + 1 : ℕ) : ℚ) - 1 = n := by push_cast; ring
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  rw [hsub, div_le_iff₀ hpos]
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- without vertices of `K`, `B` has no vertices and no facets
    have hemp : {σ : Finset β | σ ∈ B ∧ σ.card = n + 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun σ hσ' => ?_
      obtain ⟨hσ, -⟩ := hσ'
      obtain ⟨b, hb⟩ := nonempty_of_mem hσ
      have := hL.odd_vertices b (TopComb.Pseudomanifold.singleton_mem_of_mem hσ hb)
      rw [Set.eq_empty_of_isEmpty {x : ι | ({x} : Finset ι) ∈ carriedSub _ κ {b}},
        Set.ncard_empty] at this
      exact Nat.not_odd_zero this
    have h0 : numFacets B n = 0 := by
      unfold numFacets
      rw [hemp, Set.ncard_empty]
    rw [h0]
    push_cast
    have : (0 : ℚ) ≤ n * (colorfulColorSets K (n + 1) c).ncard := by positivity
    linarith
  · have h := numFacets_le_colorful hn hK.2.1.isWeakPseudomanifold hK.1 hB hL hc
    have : (numFacets B n : ℚ) ≤ n * (colorfulColorSets K (n + 1) c).ncard + 2 := by
      exact_mod_cast h
    linarith

end FairDivisionKKM
