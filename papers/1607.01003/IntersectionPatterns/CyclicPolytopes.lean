module

public import IntersectionPatterns.Spheres
public import TopComb.Polytope.Cyclic
public import TopComb.Polytope.Neighborly
public import TopComb.Kneser.StableBounds
public import TopComb.Kneser.AlmostBounds

/-!
# Stable Kneser graphs, cyclic and neighborly polytopes

Section 5 of arXiv:1607.01003 after Theorem 5.3. The cyclic `2d`-polytope on `N + 1` vertices is
`cyclicPolytope N (2d)`, the convex hull of the points `γ(0), …, γ(N)` of the moment curve
`γ(s) = (s, s², …, s^{2d})`; its missing faces are the stable `(d + 1)`-sets
(`section_5_minNonfaces`), so the stable Kneser graph `KG'(n, 2n + k)` is the Kneser graph of
the missing faces of `∂C_{2n-2}(2n + k)` (`section_5_stableKneser`), and Theorem 5.3 gives
Schrijver's chromatic number `k + 2` (`theorem_5_1_of_theorem_5_3`). Lemma 5.2 (Shemer) is
`lemma_5_2`, proved in the library with affine dependences in place of Gale diagrams; with it and
Theorem 5.3 follows Corollary 5.4. The open problem after it is the proposition
`OpenProblem_5_4`.

A neighborly `2d`-polytope is given by points `p : Fin (N + 1) → ℝ^{2d}` such that every set of at
most `d` of them spans a face (`TopComb.Polytope.IsNeighborly p d`) and whose convex hull has
interior points (dimension `2d`).
-/

@[expose] public section

noncomputable section

open Finset TopComb TopComb.Polytope

namespace IntersectionPatterns

variable {N : ℕ}

/-- The cyclic `D`-polytope `C_D(N + 1)`, with vertices `γ(0), …, γ(N)` on the moment curve. -/
def cyclicPolytope (N D : ℕ) : Fin (N + 1) → EuclideanSpace ℝ (Fin D) :=
  cyclicPts D fun v => ((v : ℕ) : ℝ)

theorem strictMono_natCast_val : StrictMono fun v : Fin (N + 1) => ((v : ℕ) : ℝ) :=
  fun _ _ h => by simp only; exact_mod_cast h

/-- Cyclic polytopes are simplicial. -/
theorem cyclicPolytope_simplicial (D : ℕ) : IsSimplicialConfig (cyclicPolytope N D) :=
  isSimplicialConfig_cyclicPts strictMono_natCast_val.injective

/-- A cyclic polytope `C_D(N + 1)` with `N + 1 ≥ D + 1` vertices has dimension `D`. -/
theorem cyclicPolytope_interior_nonempty {D : ℕ} (hD : D ≤ N) :
    (interior (hull (cyclicPolytope N D))).Nonempty :=
  interior_hull_cyclicPts_nonempty strictMono_natCast_val.injective hD

/-- **Gale's evenness criterion** (Section 5 of arXiv:1607.01003): a set `σ` of `D` vertices of
`C_D(N + 1)` is a facet iff between any two vertices outside `σ` there is an even number of
vertices of `σ`. -/
theorem gale_evenness_criterion {D : ℕ} (hD1 : 1 ≤ D) (hD : D ≤ N)
    {σ : Finset (Fin (N + 1))} (hcard : σ.card = D) :
    σ ∈ (boundaryCx (cyclicPolytope N D)).faces ↔
      ∀ i j, i ∉ σ → j ∉ σ → i < j → Even (σ.filter fun k => i < k ∧ k < j).card :=
  gale_evenness strictMono_natCast_val hD1 hD hcard

/-- Section 5 of arXiv:1607.01003: cyclic `2d`-polytopes are neighborly. -/
theorem cyclicPolytope_neighborly {d : ℕ} (hd : d ≤ N) :
    IsNeighborly (cyclicPolytope N (2 * d)) d :=
  isNeighborly_cyclicPts strictMono_natCast_val hd

/-- Section 5 of arXiv:1607.01003: a `(d + 1)`-set `σ` is a `d`-face of `C_{2d}(N + 1)`,
`N + 1 ≥ 2d + 2`, iff it contains a pair `i, i + 1` (cyclically, `N, 0`). -/
theorem cyclicPolytope_face_iff {d : ℕ} (hd : 1 ≤ d) (hN : 2 * d + 2 ≤ N + 1)
    {σ : Finset (Fin (N + 1))} (hcard : σ.card = d + 1) :
    σ ∈ (boundaryCx (cyclicPolytope N (2 * d))).faces ↔ ∃ i ∈ σ, i + 1 ∈ σ :=
  mem_boundaryCx_cyclicPts_iff strictMono_natCast_val hd hN hcard

/-- Section 5 of arXiv:1607.01003: the missing faces of the cyclic `2d`-polytope on
`N + 1 ≥ 2d + 2` vertices are exactly the stable `(d + 1)`-sets. -/
theorem section_5_minNonfaces {d : ℕ} (hd : 1 ≤ d) (hN : 2 * d + 2 ≤ N + 1) :
    (boundaryCx (cyclicPolytope N (2 * d))).minNonfaces (Cx.full N) =
      {σ | σ.card = d + 1 ∧ TopComb.IsStable 2 σ} :=
  minNonfaces_boundaryCx_cyclicPts strictMono_natCast_val hd hN

/-- Section 5 of arXiv:1607.01003: the stable Kneser graph `KG'(n, 2n + k)` is
`KG²(∂C_{2n-2}(2n + k), Δ_{2n+k-1})`; as families, the stable `n`-subsets of the `N + 1 = 2n + k`
vertices are the missing faces of `C_{2n-2}(2n + k)`. -/
theorem section_5_stableKneser {n k : ℕ} (hn : 2 ≤ n) (hN : N + 1 = 2 * n + k) :
    (boundaryCx (cyclicPolytope N (2 * n - 2))).minNonfaces (Cx.full N) =
      {σ | σ.card = n ∧ TopComb.IsStable 2 σ} := by
  have h2 : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [h2, section_5_minNonfaces (by omega) (by omega), Nat.sub_add_cancel (by omega)]

/-- **Theorem 5.1 of arXiv:1607.01003 (Schrijver), chromatic part, by the paper's proof**: for
`n ≥ 2`, the stable Kneser graph `KG'(n, 2n + k)` has chromatic number `k + 2`, from
Theorem 5.3 for the boundary of `C_{2n-2}(2n + k)`. -/
theorem theorem_5_1_of_theorem_5_3 {n k : ℕ} (hn : 2 ≤ n) :
    familyChromatic 2 {A : Finset (Fin (2 * n + k)) | A.card = n ∧ TopComb.IsStable 2 A} =
      k + 2 := by
  obtain ⟨N, hN⟩ : ∃ N, 2 * n + k = N + 1 := ⟨2 * n + k - 1, by omega⟩
  rw [hN, ← section_5_stableKneser hn hN.symm,
    theorem_5_3_polytope (cyclicPolytope_simplicial _)
      (cyclicPolytope_interior_nonempty (by omega))]
  omega

/-- **Theorem 5.1 of arXiv:1607.01003 (Schrijver), chromatic part**: for `n ≥ 1`, the stable
`n`-subsets of a `(2n + k)`-cycle form a family with chromatic number `k + 2`. This is the
library's Schrijver theorem (`TopComb.familyChromatic_two_stable_kSets`, via Gale's lemma and
Tucker's lemma); `theorem_5_1_of_theorem_5_3` is the paper's derivation for `n ≥ 2`. -/
theorem theorem_5_1 {n k : ℕ} (hn : 1 ≤ n) :
    familyChromatic 2 {A : Finset (Fin (2 * n + k)) | A.card = n ∧ TopComb.IsStable 2 A} =
      k + 2 := by
  have h := familyChromatic_two_stable_kSets (r := 2) (n := 2 * n + k) (k := n) le_rfl hn
    (by omega)
  simp only [mem_kSets] at h
  rw [h]
  omega

/-- **Theorem 5.1 of arXiv:1607.01003 (Schrijver), chromatic part**, as a statement about the
stable Kneser graph `KG'(n, 2n + k)`. -/
theorem theorem_5_1_graph {n k : ℕ} (hn : 1 ≤ n) :
    (kneserGraph
        {A : Finset (Fin (2 * n + k)) | A.card = n ∧ TopComb.IsStable 2 A}).chromaticNumber =
      k + 2 := by
  have hne :
      ∅ ∉ {A : Finset (Fin (2 * n + k)) | A.card = n ∧ TopComb.IsStable 2 A} := by
    simp only [Set.mem_ofPred_eq, card_empty, not_and]
    omega
  have hcol := familyColorable_familyChromatic (r := 2) le_rfl hne
  rw [theorem_5_1 hn] at hcol
  apply le_antisymm
  · exact_mod_cast ((familyColorable_two_iff hne).mp hcol).chromaticNumber_le
  · apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
    intro m hm
    have h := familyChromatic_le ((familyColorable_two_iff hne).mpr hm)
    rw [theorem_5_1 hn] at h
    exact_mod_cast h

/-- **Lemma 5.2 of arXiv:1607.01003 (Shemer).** Every missing face of a neighborly
`2d`-polytope on `N + 1 ≥ 2d + 2` vertices has `d + 1` vertices (dimension `d`). -/
theorem lemma_5_2 {d : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * d))}
    (hn : IsNeighborly p d) (hint : (interior (hull p)).Nonempty) (hN : 2 * d + 2 ≤ N + 1)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (boundaryCx p).minNonfaces (Cx.full N)) :
    σ.card = d + 1 :=
  card_eq_of_mem_minNonfaces (by simp) hn hint hN hσ

/-- **Corollary 5.4 of arXiv:1607.01003.** If `P` is a neighborly `2d`-polytope on
`N + 1 ≥ 2d + 2` vertices (that is, not a simplex), then `KG²(∂P, Δ_N)` is a subgraph of
`KG(d + 1, N + 1)` (its vertices, the missing faces, are `(d + 1)`-sets) and
`χ(KG²(∂P, Δ_N)) = N + 1 - 2d = χ(KG(d + 1, N + 1))`. -/
theorem corollary_5_4 {d : ℕ} {p : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * d))}
    (hn : IsNeighborly p d) (hint : (interior (hull p)).Nonempty) (hN : 2 * d + 2 ≤ N + 1) :
    (boundaryCx p).minNonfaces (Cx.full N) ⊆ {σ : Finset (Fin (N + 1)) | σ.card = d + 1} ∧
      familyChromatic 2 ((boundaryCx p).minNonfaces (Cx.full N)) = N + 1 - 2 * d ∧
      familyChromatic 2 {σ : Finset (Fin (N + 1)) | σ.card = d + 1} = N + 1 - 2 * d := by
  refine ⟨fun σ hσ => lemma_5_2 hn hint hN hσ,
    theorem_5_3_polytope (neighborly_simplicial hn) hint, ?_⟩
  have h := familyChromatic_kSets (r := 2) (n := N + 1) (k := d + 1) le_rfl (by omega) (by omega)
  simp only [kSets] at h
  rw [h]
  omega

/-- The easy half of Lemma 5.2 of arXiv:1607.01003, in every dimension: every missing face of a
`d`-neighborly polytope has at least `d + 1` vertices. -/
theorem corollary_5_4_le_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {p : Fin (N + 1) → E} (hn : IsNeighborly p d) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ (boundaryCx p).minNonfaces (Cx.full N)) : d + 1 ≤ σ.card := by
  by_contra h
  exact hσ.2.1 ((hn σ hσ.1 (by omega)).mem_boundaryCx hσ.1)

/-- Corollary 5.4 of arXiv:1607.01003 for cyclic polytopes, where the missing faces are known
explicitly (the stable `(d + 1)`-sets, `section_5_minNonfaces`) and Lemma 5.2 is not needed. -/
theorem corollary_5_4_cyclic {d : ℕ} (hd : 1 ≤ d) (hN : 2 * d + 2 ≤ N + 1) :
    (boundaryCx (cyclicPolytope N (2 * d))).minNonfaces (Cx.full N) ⊆
        {σ : Finset (Fin (N + 1)) | σ.card = d + 1} ∧
      familyChromatic 2 ((boundaryCx (cyclicPolytope N (2 * d))).minNonfaces (Cx.full N)) =
        N + 1 - 2 * d ∧
      familyChromatic 2 {σ : Finset (Fin (N + 1)) | σ.card = d + 1} = N + 1 - 2 * d := by
  refine ⟨?_, (corollary_5_4 (cyclicPolytope_neighborly (by omega))
    (cyclicPolytope_interior_nonempty (by omega)) hN).2⟩
  rw [section_5_minNonfaces hd hN]
  exact fun σ hσ => hσ.1

/-- The open problem after Corollary 5.4 of arXiv:1607.01003, as a proposition: for every
neighborly `2d`-polytope `P` on `N + 1 ≥ 2d + 2` vertices, the Kneser graph `KG²(∂P, Δ_N)` is
vertex-critical, that is, deleting any one missing face leaves a family with a proper coloring by
`N - 2d` colors (one less than its chromatic number, `corollary_5_4`). -/
def OpenProblem_5_4 : Prop :=
  ∀ (N d : ℕ) (p : Fin (N + 1) → EuclideanSpace ℝ (Fin (2 * d))), IsNeighborly p d →
    (interior (hull p)).Nonempty → 2 * d + 2 ≤ N + 1 →
      ∀ σ ∈ (boundaryCx p).minNonfaces (Cx.full N),
        FamilyColorable 2 (N - 2 * d) ((boundaryCx p).minNonfaces (Cx.full N) \ {σ})

end IntersectionPatterns
