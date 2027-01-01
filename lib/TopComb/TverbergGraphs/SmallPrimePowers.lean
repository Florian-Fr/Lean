module

public import TopComb.Prescribable.Complex
public import TopComb.TverbergCounts.GeneralPosition
public import TopComb.TverbergGraphs.Criterion
public import TopComb.TverbergGraphs.ClosedStrata
public import TopComb.TverbergGraphs.CompleteGraphDeficits
public import TopComb.TverbergGraphs.ComponentConnectivity
public import TopComb.TverbergGraphs.RefinedCriterion

/-!
# Tverberg graphs for small prime powers

Let `r ≥ 2`, `d ≥ 1`, `N = (d + 1)(r - 1)`, let `q` be a prime power that divides `r` with
`r ≥ (d + 2) q`, and let `H` be a graph on the vertices of `Δ_n` with all degrees at most `r - 1`,
each of whose blocks is a chordal graph or a cycle. If `n ≥ N + max {ε_r(H), ε_q(H) - 2,
ε_{q, r - dq}(H) - 1}`, then `H` is a Tverberg graph for affine maps `Δ_n → ℝ^d` (Theorem 1.5 of
arXiv:2611.41670).

* `TopComb.TverbergGraphs.isClosed_setOf_isTverbergFace`: the affine maps for which a given face of
  the deleted join is a Tverberg face form a closed set;
* `TopComb.TverbergGraphs.exists_isTverbergFace_of_affineSpan_eq_top`: the limit argument, which
  reduces statements on Tverberg faces to affine maps whose image affinely spans `ℝ^d`;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isAcyclicBelow_of_le_card`: the criterion
  that follows from the refined `G`-box criterion and the bound for closed strata;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_small_primePow`: **Theorem 1.5 of
  arXiv:2611.41670**;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_completeGraph_of_small_primePow` and
  `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_completeGraph_of_mem_table`: complete graphs,
  and the rows of Table 3 of arXiv:2611.41670.
-/

@[expose] public section

noncomputable section

open Finset Function Topology

namespace TopComb.TverbergGraphs

open TverbergCounts Chessboard

variable {n d r p α : ℕ}

/-! ### The limit argument -/

section Limit

variable {Λ : Type} [DecidableEq Λ]

/-- Being a Tverberg face depends only on the values of the map on the simplex. -/
theorem isTverbergFace_congr {f g : (Fin (n + 1) → ℝ) → Fin d → ℝ} (h : Set.EqOn f g (Simplex n))
    {σ : Finset (Vertex n Λ)} : IsTverbergFace f σ ↔ IsTverbergFace g σ := by
  rw [IsTverbergFace, IsTverbergFace, Set.iInter_congr fun c =>
    Set.image_congr fun x (hx : x ∈ face (labelFace σ c)) => h hx.1]

/-- **The intersection condition passes to the limit**: the configurations `x` of vertex images for
which a given face `σ` of the deleted join is a Tverberg face form a closed set. -/
theorem isClosed_setOf_isTverbergFace [Nonempty Λ] (σ : Finset (Vertex n Λ)) :
    IsClosed {x : Fin (n + 1) → Fin d → ℝ | IsTverbergFace (affMap x) σ} := by
  have hK (c : Λ) : CompactSpace (face (labelFace σ c)) :=
    isCompact_iff_compactSpace.1 (isCompact_face _)
  let c₀ : Λ := Classical.arbitrary Λ
  have hc (c : Λ) : Continuous fun q : (Fin (n + 1) → Fin d → ℝ) × ∀ c, face (labelFace σ c) =>
      affMap q.1 (q.2 c) := by
    have h (v : Fin (n + 1)) : Continuous
        fun q : (Fin (n + 1) → Fin d → ℝ) × ∀ c, face (labelFace σ c) => (q.2 c : _ → ℝ) v :=
      (continuous_apply v).comp
        (continuous_subtype_val.comp ((continuous_apply c).comp continuous_snd))
    unfold affMap
    fun_prop
  have h1 : IsClosed {q : (Fin (n + 1) → Fin d → ℝ) × ∀ c, face (labelFace σ c) |
      ∀ c, affMap q.1 (q.2 c) = affMap q.1 (q.2 c₀)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_eq (hc c) (hc c₀)
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    choose w hw hwy using Set.mem_iInter.1 hy
    exact ⟨(x, fun c => ⟨w c, hw c⟩), fun c => (hwy c).trans (hwy c₀).symm, rfl⟩
  · rintro ⟨⟨x, w⟩, hw, rfl⟩
    exact ⟨affMap x (w c₀), Set.mem_iInter.2 fun c => ⟨w c, (w c).2, hw c⟩⟩

/-- If `n ≥ d`, the configurations of `n + 1` points that affinely span `ℝ^d` are dense. -/
theorem dense_affineSpan_eq_top (hn : d ≤ n) :
    Dense {x : Fin (n + 1) → Fin d → ℝ | affineSpan ℝ (Set.range x) = ⊤} := by
  refine (dense_isInGeneralPosition n 0 d).mono fun x hx => ?_
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n + 1)))) (n := d + 1)
    (by simpa using hn)
  have h1 := (hx.1 S hS.le).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hS])
  refine top_le_iff.1 (h1 ▸ affineSpan_mono ℝ ?_)
  rintro _ ⟨v, rfl⟩
  exact ⟨v, rfl⟩

/-- **The limit argument.** Let `n ≥ d` and let `𝓢` be a set of faces of the deleted join. If every
affine map `Δ_n → ℝ^d` whose vertex images affinely span `ℝ^d` has a Tverberg face in `𝓢`, then
every affine map has a Tverberg face in `𝓢`. -/
theorem exists_isTverbergFace_of_affineSpan_eq_top [Finite Λ] [Nonempty Λ] (hn : d ≤ n)
    {𝓢 : Set (Finset (Vertex n Λ))}
    (h : ∀ b : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ),
      affineSpan ℝ (Set.range (vertexImages b)) = ⊤ → ∃ σ ∈ 𝓢, IsTverbergFace b σ)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : ∃ σ ∈ 𝓢, IsTverbergFace a σ := by
  have h1 : IsClosed (⋃ σ ∈ 𝓢, {x : Fin (n + 1) → Fin d → ℝ | IsTverbergFace (affMap x) σ}) :=
    𝓢.toFinite.isClosed_biUnion fun σ _ => isClosed_setOf_isTverbergFace σ
  have h2 : {x : Fin (n + 1) → Fin d → ℝ | affineSpan ℝ (Set.range x) = ⊤} ⊆
      ⋃ σ ∈ 𝓢, {x : Fin (n + 1) → Fin d → ℝ | IsTverbergFace (affMap x) σ} := fun x hx => by
    obtain ⟨b, rfl⟩ := exists_vertexImages_eq x
    obtain ⟨σ, hσ, hb⟩ := h b hx
    exact Set.mem_biUnion hσ ((isTverbergFace_congr (eqOn_affMap_vertexImages b)).1 hb)
  have h3 := h1.closure_subset_iff.2 h2
    ((dense_affineSpan_eq_top hn).closure_eq ▸ Set.mem_univ (vertexImages a))
  obtain ⟨σ, hσ, ha⟩ := Set.mem_iUnion₂.1 h3
  exact ⟨σ, hσ, (isTverbergFace_congr (eqOn_affMap_vertexImages a)).2 ha⟩

end Limit

/-! ### The criterion -/

variable {H : SimpleGraph (Fin (n + 1))}

/-- **A refined criterion for Tverberg graphs and affine maps.** Let `d ≥ 1`, `r ≥ 2`,
`N = (d + 1)(r - 1)`, `n ≥ d`, let `p^α` divide `r`, and let `H` be a graph on the vertices of `Δ_n`
with all degrees at most `r - 1`. Consider the complexes of partial proper list colorings of `H`
whose lists are nonempty unions of parts of a partition of the colors into parts with `p^α`
elements. If the coloring complex of `H` is homologically `(N - 1)`-connected over `𝔽_p`, all these
complexes are homologically connected and homologically `(N - 3)`-connected, and those for lists
with at least `r - d p^α` elements are homologically `(N - 2)`-connected, then `H` is a Tverberg
graph for affine maps. -/
theorem isTverbergGraph_affineMaps_of_isAcyclicBelow_of_le_card [Fact p.Prime] (hd : 1 ≤ d)
    (hr : 2 ≤ r) (hn : d ≤ n) (h : p ^ α ∣ r) (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hH : IsAcyclicBelow (ZMod p) (coloringComplex (Fin r) H) ((d + 1) * (r - 1) + 1))
    (hbox : ∀ (ι : Type) [DecidableEq ι] (π : Fin r → ι), (∀ c, #{c' | π c' = π c} = p ^ α) →
      ∀ L : Fin (n + 1) → Finset (Fin r), (∀ v, (L v).Nonempty) → (∀ v, IsUnionOfParts π (L v)) →
        IsAcyclicBelow (ZMod p) (listColoringComplex H L) (max 2 ((d + 1) * (r - 1) - 1)) ∧
          ((∀ v, r - d * p ^ α ≤ #(L v)) →
            IsAcyclicBelow (ZMod p) (listColoringComplex H L) ((d + 1) * (r - 1)))) :
    IsTverbergGraph r (affineMaps n d) H := by
  classical
  obtain ⟨G, ⟨e⟩, hG⟩ := exists_subgroup_card_orbit_eq (by omega) h
  obtain ⟨hcomm, hexp⟩ := mul_comm_and_pow_eq_one e
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hbox' (U : Set (Vertex n (Fin r))) (hU : IsBox G U) :=
    hbox (MulAction.orbitRel.Quotient G (Fin r)) (Quotient.mk _) (fun c => by
      rw [← hG c, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1
      ext c'
      rw [mem_filter, Set.mem_toFinset, and_iff_right (mem_univ _), Quotient.eq]
      rfl) (boxLists U) (fun v => (hU v).1.imp fun _ hc => mem_boxLists.2 hc)
      fun v c c' hcc' hc => by
        obtain ⟨g, rfl⟩ : c' ∈ MulAction.orbit G c :=
          MulAction.orbitRel_apply.1 (Quotient.eq.1 hcc'.symm)
        exact mem_boxLists.2 ((hU v).2 g c (mem_boxLists.1 hc))
  rintro _ ⟨a, rfl⟩
  refine exists_tverbergFace_forall_mem (fun v => ?_)
    (exists_isTverbergFace_of_affineSpan_eq_top (𝓢 := {σ | σ ∈ coloringComplex (Fin r) H}) hn
      (fun b hb => ?_) a)
  · rw [Fintype.card_fin]
    have := hdeg v
    omega
  · refine exists_isTverbergFace_of_closed_strata (p := p) (G := G) hd (by simpa) hcomm hexp b
      (fun g σ hσ => map_smul_mem_coloringComplex g hσ) ?_ (fun U hU _ => ?_)
      fun U hU hne hcl => ?_
    · rwa [Fintype.card_fin]
    · rw [Fintype.card_fin, fullSub_coloringComplex]
      exact (hbox' U hU).1
    · rw [Fintype.card_fin, fullSub_coloringComplex]
      refine (hbox' U hU).2 fun v => ?_
      have h1 := card_sub_mul_le_ncard_of_isClosed_stratum hd hb hG hne hcl v
      rwa [Fintype.card_fin, show {c : Fin r | (⟨v, c⟩ : Vertex n (Fin r)) ∈ U} = boxLists U v by
        ext c
        simp, Set.ncard_coe_finset] at h1

/-- **Tverberg graphs for small prime powers** (Theorem 1.5 of arXiv:2611.41670). Let `r ≥ 2`,
`d ≥ 1`, `N = (d + 1)(r - 1)`, let `q` be a prime power that divides `r` with `r ≥ (d + 2) q`, and
let `H` be a graph on the vertices of `Δ_n` with all degrees at most `r - 1`, each of whose blocks
is a chordal graph or a cycle. If `n ≥ N + max {ε_r(H), ε_q(H) - 2, ε_{q, r - dq}(H) - 1}`, then `H`
is a Tverberg graph for affine maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_affineMaps_of_small_primePow {q : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hq : IsPrimePow q) (hqr : q ∣ r) (hqd : (d + 2) * q ≤ r) (hH : IsBlockChordalOrCycle H)
    (hdeg : ∀ v, (H.neighborSet v).ncard ≤ r - 1)
    (hn : (d + 1) * (r - 1) + max (graphDeficit H r)
      (max (graphDeficit H q - 2) (graphDeficitOfCard H q (r - d * q) - 1)) ≤ n) :
    IsTverbergGraph r (affineMaps n d) H := by
  obtain ⟨p, α, hp, -, rfl⟩ := (isPrimePow_nat_iff _).1 hq
  have : Fact p.Prime := ⟨hp⟩
  have hq2 := hq.two_le
  have hr6 : 6 ≤ r := (Nat.mul_le_mul (by omega : 3 ≤ d + 2) hq2).trans hqd
  have hN : (d + 1) * 5 ≤ (d + 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hn1, hn2⟩ := max_le_iff.1 (Nat.le_sub_of_add_le' hn)
  obtain ⟨hn2, hn3⟩ := max_le_iff.1 hn2
  refine isTverbergGraph_affineMaps_of_isAcyclicBelow_of_le_card (p := p) (α := α) hd hr
    (by omega) hqr hdeg ?_ fun ι _ π hπ L hne hL => ⟨?_, fun hm => ?_⟩
  · refine isAcyclicBelow_listColoringComplex_of_graphDeficit (π := fun _ => ()) (b := r) hH
      (by simp) (fun _ => ⟨⟨0, by omega⟩, mem_univ _⟩) (fun _ _ _ _ _ => mem_univ _) ?_
    rw [Fintype.card_fin]
    omega
  · refine isAcyclicBelow_listColoringComplex_of_graphDeficit hH hπ hne hL ?_
    rw [Fintype.card_fin, max_eq_right (by omega)]
    omega
  · refine isAcyclicBelow_listColoringComplex_of_graphDeficitOfCard hH hπ hne hL hm ?_
    rw [Fintype.card_fin]
    omega

/-! ### Complete graphs -/

/-- **Theorem 1.5 of arXiv:2611.41670 for complete graphs.** Let `r ≥ 2`, `d ≥ 1` and
`N = (d + 1)(r - 1)`, let `q` be a prime power that divides `r` with `r ≥ (d + 2) q`, let
`1 ≤ ℓ ≤ r` and put `m = r - dq`. If `n ≥ N + max {ℓ - ν(ℓ, r), ℓ - ν(ℓ, q) - 2, ε - 1}` with `ε =
min {ℓ - ν(ℓ, q), (ℓ - 1) max {0, 2ℓ - 2 - m} + max {0, 2ℓ - 1 - m}}`, then the complete graph on
`ℓ` vertices of `Δ_n` is a Tverberg graph for affine maps. -/
theorem isTverbergGraph_affineMaps_completeGraph_of_small_primePow {q ℓ : ℕ}
    (e : Fin ℓ ↪ Fin (n + 1)) (hr : 2 ≤ r) (hd : 1 ≤ d) (hq : IsPrimePow q) (hqr : q ∣ r)
    (hqd : (d + 2) * q ≤ r) (hℓ : 1 ≤ ℓ) (hℓr : ℓ ≤ r)
    (hn : (d + 1) * (r - 1) + max (ℓ - connBound ℓ r) (max (ℓ - connBound ℓ q - 2)
      (min (ℓ - connBound ℓ q) ((ℓ - 1) * (2 * ℓ - 2 - (r - d * q)) +
        (2 * ℓ - 1 - (r - d * q))) - 1)) ≤ n) :
    IsTverbergGraph r (affineMaps n d) (completeGraphMap e) := by
  refine isTverbergGraph_affineMaps_of_small_primePow hr hd hq hqr hqd
    (isBlockChordalOrCycle_of_isChordal isChordal_completeGraphMap)
    (fun v => (ncard_neighborSet_completeGraphMap_le v).trans (Nat.sub_le_sub_right hℓr 1)) ?_
  rwa [graphDeficit_completeGraph_map hℓ (by omega), graphDeficit_completeGraph_map hℓ hq.one_lt.le,
    graphDeficitOfCard_completeGraph_map hℓ hq.one_lt.le]

/-- The rows `(r, q, D, ℓ)` of Table 3 of arXiv:2611.41670: the complete graph with `ℓ` vertices is
a Tverberg graph for the prime power `q` and the dimensions `d ≤ D`. -/
def completeGraphTable : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(12, 3, 1, 5), (12, 4, 1, 5), (15, 3, 2, 5), (15, 5, 1, 6), (20, 4, 3, 5), (20, 5, 2, 6),
    (21, 7, 1, 7), (24, 8, 1, 7), (28, 7, 2, 7), (30, 3, 7, 5), (30, 5, 4, 6)}

/-- **Complete graphs without additional vertices** (Table 3 of arXiv:2611.41670). For every row
`(r, q, D, ℓ)` of the table, `1 ≤ d ≤ D` and `n ≥ (d + 1)(r - 1)`, the complete graph on `ℓ`
vertices of `Δ_n` is a Tverberg graph for affine maps `Δ_n → ℝ^d`. For example, this holds for
`r = 20`, `ℓ = 5` and `d ≤ 3`. -/
theorem isTverbergGraph_affineMaps_completeGraph_of_mem_table {q D ℓ : ℕ}
    (h : (r, q, D, ℓ) ∈ completeGraphTable) (hd : 1 ≤ d) (hdD : d ≤ D)
    (hn : (d + 1) * (r - 1) ≤ n) (e : Fin ℓ ↪ Fin (n + 1)) :
    IsTverbergGraph r (affineMaps n d) (completeGraphMap e) := by
  have key : ∀ t ∈ completeGraphTable, ∀ d ∈ Icc 1 t.2.2.1,
      2 ≤ t.1 ∧ t.2.1 ∣ t.1 ∧ (d + 2) * t.2.1 ≤ t.1 ∧ 1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 ∧
        max (t.2.2.2 - connBound t.2.2.2 t.1) (max (t.2.2.2 - connBound t.2.2.2 t.2.1 - 2)
          (min (t.2.2.2 - connBound t.2.2.2 t.2.1)
            ((t.2.2.2 - 1) * (2 * t.2.2.2 - 2 - (t.1 - d * t.2.1)) +
              (2 * t.2.2.2 - 1 - (t.1 - d * t.2.1))) - 1)) = 0 := by decide +kernel
  have hpp : ∀ t ∈ completeGraphTable, t.2.1 ∈ ({3, 4, 5, 7, 8} : Finset ℕ) := by decide +kernel
  have hq : IsPrimePow q := by
    have h1 := hpp _ h
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_three.isPrimePow
    · exact Nat.prime_two.isPrimePow.pow two_ne_zero
    · exact Nat.prime_five.isPrimePow
    · exact (by norm_num : Nat.Prime 7).isPrimePow
    · exact Nat.prime_two.isPrimePow.pow three_ne_zero
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key _ h d (mem_Icc.2 ⟨hd, hdD⟩)
  exact isTverbergGraph_affineMaps_completeGraph_of_small_primePow e h1 hd hq h2 h3 h4 h5
    (by rw [h6]; exact hn)

end TopComb.TverbergGraphs
