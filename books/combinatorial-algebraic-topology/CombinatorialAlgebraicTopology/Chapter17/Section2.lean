module

public import TopComb.Combinatorics.CircularChromatic
public import TopComb.Combinatorics.FractionalChromatic

/-!
# Chapter 17, Section 2: State graphs and the variations of the chromatic number

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 17.2, pp. 298–301: Items 17.8–17.20.

The set `[n]` is `Fin n`, the numbers `0, …, n - 1`. The Kneser graph `KG_{n,k}` is
`SimpleGraph.kneserGraph (Fin n) k`, the circle graph `R_r` is `TopComb.circleGraph r`, and the
finite graph `R_{n,k}` is `TopComb.circularCompleteGraph n k`. The fractional chromatic number
`χ_f(G)` is `TopComb.fractionalChromaticNumber G` and the circular chromatic number `χ_c(G)` is
`TopComb.circularChromaticNumber G`; both are real numbers. In both cases a graph with an edge has
homomorphisms only to the state graphs with `n ≥ 2k` or `r ≥ 2`.
-/

@[expose] public section

open SimpleGraph TopComb

namespace CombinatorialAlgebraicTopology

variable {V W : Type*}

/-! ### Complete graphs as state graphs -/

/-- **Definition 17.8** (p. 298). For a finite graph with at least one vertex, `χ(G)` is the minimal
positive integer `n` for which there is a homomorphism `G → K_n`. -/
theorem definition_17_8 [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ n : ℕ, G.chromaticNumber = n ∧
      IsLeast {n : ℕ | 0 < n ∧ Nonempty (G →g completeGraph (Fin n))} n := by
  have := Fintype.ofFinite V
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
  have hc : G.Colorable n := chromaticNumber_le_iff_colorable.1 hn.symm.le
  refine ⟨n, hn.symm, ⟨Nat.pos_of_ne_zero ?_, hc⟩, fun m hm => ?_⟩
  · rintro rfl
    exact (not_isEmpty_of_nonempty V) (colorable_zero_iff.1 hc)
  · have h := (show G.Colorable m from hm.2).chromaticNumber_le
    rw [← hn] at h
    exact_mod_cast h

/-- **Corollary 17.9** (p. 298). If there is a homomorphism `T → G`, then `χ(T) ≤ χ(G)`. -/
theorem corollary_17_9 {T : SimpleGraph W} {G : SimpleGraph V} (φ : T →g G) :
    T.chromaticNumber ≤ G.chromaticNumber :=
  chromaticNumber_mono_of_hom φ

/-! ### Kneser graphs and the fractional chromatic number -/

/-- **Definition 17.10** (p. 298). The vertices of the Kneser graph `KG_{n,k}` are the `k`-subsets
of `[n]`, and for `k ≥ 1` two of them are adjacent if and only if they are disjoint. -/
theorem definition_17_10 {n k : ℕ} (hk : 1 ≤ k) (S T : {S : Finset (Fin n) // S.card = k}) :
    (kneserGraph (Fin n) k).Adj S T ↔ Disjoint S.1 T.1 :=
  kneserGraph_adj_iff_disjoint hk S T

/-- **Example 17.11**, first item (p. 298): `KG_{2k,k}` is a perfect matching on `C(2k, k)`
vertices; the neighbour of a set is its complement. -/
theorem example_17_11_matching {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : (kneserGraph (Fin (2 * k)) k).Subgraph).IsPerfectMatching ∧
      Fintype.card {S : Finset (Fin (2 * k)) // S.card = k} = (2 * k).choose k := by
  refine ⟨Subgraph.isPerfectMatching_iff.2 fun S => ?_, by simp⟩
  have hc : S.1ᶜ.card = k := by rw [Finset.card_compl, S.2, Fintype.card_fin]; omega
  refine ⟨⟨S.1ᶜ, hc⟩, (kneserGraph_adj_iff_disjoint hk _ _).2 disjoint_compl_right,
    fun T hT => Subtype.ext ?_⟩
  have hd : Disjoint S.1 T.1 := (kneserGraph_adj_iff_disjoint hk _ _).1 hT
  exact Finset.eq_of_subset_of_card_le (Finset.subset_compl_comm.1
    (Finset.subset_compl_iff_disjoint_right.2 hd)) (by rw [hc, T.2])

/-- **Example 17.11**, second item (p. 298): `KG_{n,1}` is the complete graph `K_n`. -/
theorem example_17_11_complete (n : ℕ) :
    Nonempty (kneserGraph (Fin n) 1 ≃g completeGraph (Fin n)) :=
  ⟨kneserGraphOneIsoTop (Fin n)⟩

/-- The **Petersen graph**: an outer pentagon `(0, i)` with edges `i ~ i ± 1`, an inner pentagram
`(1, i)` with edges `i ~ i ± 2`, and the spokes `(0, i) ~ (1, i)`. -/
def petersenGraph : SimpleGraph (Fin 2 × Fin 5) where
  Adj p q := (p.1 = 0 ∧ q.1 = 0 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
    (p.1 = 1 ∧ q.1 = 1 ∧ (p.2 = q.2 + 2 ∨ q.2 = p.2 + 2)) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The pairs of elements of `[5]` as the vertices of the Petersen graph. -/
def petersenPair (p : Fin 2 × Fin 5) : {S : Finset (Fin 5) // S.card = 2} :=
  ⟨if p.1 = 0 then {2 * p.2, 2 * p.2 + 1} else {2 * p.2 + 2, 2 * p.2 + 4}, by
    revert p; decide⟩

/-- **Example 17.11**, third item (p. 298): `KG_{5,2}` is the Petersen graph. -/
theorem example_17_11_petersen : Nonempty (petersenGraph ≃g kneserGraph (Fin 5) 2) := by
  refine ⟨⟨Equiv.ofBijective petersenPair ?_, fun {p q} => ?_⟩⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by decide, by simp [Nat.choose]⟩
  · change (kneserGraph (Fin 5) 2).Adj (petersenPair p) (petersenPair q) ↔ _
    revert p q
    decide

/-- **Definition 17.12** (p. 299), for a graph with an edge: `χ_f(G)` is the infimum of `n / k` over
the pairs `(n, k)`, `k ≥ 1`, `n ≥ 2k`, with a homomorphism `G → KG_{n,k}`. -/
theorem definition_17_12 {G : SimpleGraph V} (hG : G ≠ ⊥) :
    fractionalChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧
      Nonempty (G →g kneserGraph (Fin n) k) ∧ x = n / k} :=
  fractionalChromaticNumber_eq_sInf_two_mul_le hG

/-- **Definition 17.12** (p. 299) for all graphs, without the condition `n ≥ 2k`. -/
theorem definition_17_12_all (G : SimpleGraph V) :
    fractionalChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧
      Nonempty (G →g kneserGraph (Fin n) k) ∧ x = n / k} := rfl

/-- **Definition 17.13** (p. 299). The number `χ̃_f(G)`: the infimum of `n / k` over the covers of
the vertices by `n` independent sets `I₁, …, I_n` such that every vertex is covered at least `k`
times, `k ≥ 1`. -/
noncomputable def coverChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ (∃ I : Fin n → Set V,
    (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, k ≤ {i | v ∈ I i}.ncard) ∧ x = n / k}

/-- The text after **Definition 17.13** (p. 299): by making the independent sets smaller, every
vertex can be covered exactly `k` times. -/
theorem definition_17_13_exact {G : SimpleGraph V} {n k : ℕ} {I : Fin n → Set V}
    (hI : ∀ i, G.IsIndepSet (I i)) (hc : ∀ v, k ≤ {i | v ∈ I i}.ncard) :
    ∃ J : Fin n → Set V, (∀ i, J i ⊆ I i) ∧ (∀ i, G.IsIndepSet (J i)) ∧
      ∀ v, {i | v ∈ J i}.ncard = k := by
  choose s hs hsk using fun v => Set.exists_subset_card_eq (hc v)
  refine ⟨fun i => {v | i ∈ s v}, fun i v hv => hs v hv,
    fun i => (hI i).mono fun v hv => hs v hv, hsk⟩

/-- **Definition 17.14** (p. 299). A fractional colouring is a function `f` with nonnegative values
on the independent sets of a finite graph such that `∑_{I ∋ v} f(I) ≥ 1` for every vertex `v`. -/
theorem definition_17_14 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f : IndepSets G → ℝ) :
    IsFractionalColoring G f ↔ (∀ I, 0 ≤ f I) ∧ ∀ v, 1 ≤ ∑ I with v ∈ I.1, f I := by
  constructor
  · exact fun h => ⟨h.nonneg, fun v => by convert h.one_le v⟩
  · exact fun h => ⟨h.1, fun v => by convert h.2 v⟩

/-- **Definition 17.14** (p. 299), the weight of a fractional colouring. -/
theorem definition_17_14_weight [Fintype V] {G : SimpleGraph V} (f : IndepSets G → ℝ) :
    fractionalWeight f = ∑ I, f I := rfl

/-- **Definition 17.14** (p. 299). The number `χ̂_f(G)`: the infimum of the weights of the
fractional colourings. -/
noncomputable def weightChromaticNumber [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {x | ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧ fractionalWeight f = x}

/-- **Proposition 17.15** (p. 299): `χ̂_f(G) = χ̃_f(G)`. -/
theorem proposition_17_15 [Fintype V] (G : SimpleGraph V) :
    weightChromaticNumber G = coverChromaticNumber G :=
  (fractionalChromaticNumber_eq_sInf_weight G).symm.trans
    (fractionalChromaticNumber_eq_sInf_cover G)

/-- The remark after **Proposition 17.15** (p. 300): the infimum of the weights is attained by a
fractional colouring with rational values. -/
theorem proposition_17_15_rational [Fintype V] (G : SimpleGraph V) :
    ∃ g : IndepSets G → ℚ, IsFractionalColoring G (fun I => (g I : ℝ)) ∧
      fractionalWeight (fun I => (g I : ℝ)) = weightChromaticNumber G := by
  obtain ⟨g, hg, h⟩ := exists_rat_isFractionalColoring G
  exact ⟨g, hg, h.trans (fractionalChromaticNumber_eq_sInf_weight G)⟩

/-- The text after **Definition 17.14** (p. 299): `χ̂_f(G) ≤ χ(G)`. -/
theorem definition_17_14_le [Fintype V] {G : SimpleGraph V} {n : ℕ} (hn : G.chromaticNumber = n) :
    weightChromaticNumber G ≤ n :=
  (fractionalChromaticNumber_eq_sInf_weight G).symm.trans_le <|
    fractionalChromaticNumber_le_of_colorable (chromaticNumber_le_iff_colorable.1 hn.le)

/-- **Proposition 17.16** (p. 300): `χ̃_f(G) = χ_f(G)`. -/
theorem proposition_17_16 (G : SimpleGraph V) :
    coverChromaticNumber G = fractionalChromaticNumber G :=
  (fractionalChromaticNumber_eq_sInf_cover G).symm

/-- The bijection in the proof of **Proposition 17.16** (p. 300) between the homomorphisms
`φ : G → KG_{n,k}` and the covers of the vertices by `n` independent sets `I₁, …, I_n` such that
every vertex is covered `k` times: `v ∈ I_i` if and only if `i ∈ φ(v)`. -/
theorem proposition_17_16_bijection (G : SimpleGraph V) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ e : (G →g kneserGraph (Fin n) k) ≃
        {I : Fin n → Set V // (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, {i | v ∈ I i}.ncard = k},
      ∀ φ i v, v ∈ (e φ).1 i ↔ i ∈ (φ v).1 :=
  ⟨homKneserEquiv G n hk, fun _ _ _ => Iff.rfl⟩

/-! ### The circular chromatic number -/

/-- **Definition 17.17** (p. 300). For `r ≥ 2`, the vertices of `R_r` are the unit vectors of the
plane `ℂ`, and two of them are adjacent if and only if their angle, which lies in `[0, π]`, is at
least `2π / r`. -/
theorem definition_17_17 {r : ℝ} (hr : 2 ≤ r) (x y : Circle) :
    (circleGraph r).Adj x y ↔
      2 * Real.pi / r ≤ InnerProductGeometry.angle (x : ℂ) (y : ℂ) :=
  circleGraph_adj_iff (two_pos.trans_le hr)

/-- **Definition 17.18** (p. 300), for a graph with an edge: `χ_c(G)` is the infimum of the real
numbers `r ≥ 2` with a homomorphism `G → R_r`. -/
theorem definition_17_18 {G : SimpleGraph V} (hG : G ≠ ⊥) :
    circularChromaticNumber G = sInf {r : ℝ | 2 ≤ r ∧ Nonempty (G →g circleGraph r)} :=
  circularChromaticNumber_eq_sInf_two_le hG

/-- **Definition 17.19** (p. 301). For `k ≥ 1`, two vertices `x, y` of `R_{n,k}` are adjacent if and
only if `k ≤ |x - y| ≤ n - k`. -/
theorem definition_17_19 {n k : ℕ} (hk : 1 ≤ k) (x y : Fin n) :
    (circularCompleteGraph n k).Adj x y ↔
      (k : ℤ) ≤ |(x : ℤ) - y| ∧ |(x : ℤ) - y| ≤ (n : ℤ) - k :=
  circularCompleteGraph_adj_iff hk

/-- **Definition 17.19**, first example (p. 301): `R_{2k,k}` is a perfect matching on `2k`
vertices. -/
theorem definition_17_19_matching {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : (circularCompleteGraph (2 * k) k).Subgraph).IsPerfectMatching :=
  isPerfectMatching_circularCompleteGraph hk

/-- **Definition 17.19**, second example (p. 301): `R_{2k+1,k}` is a cycle with `2k + 1`
vertices. -/
theorem definition_17_19_cycle {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (circularCompleteGraph (2 * k + 1) k ≃g cycleGraph (2 * k + 1)) :=
  ⟨circularCompleteGraphIsoCycle hk⟩

/-- **Definition 17.19**, third example (p. 301): `R_{n,1} = KG_{n,1} = K_n`. -/
theorem definition_17_19_complete (n : ℕ) :
    circularCompleteGraph n 1 = completeGraph (Fin n) ∧
      Nonempty (circularCompleteGraph n 1 ≃g kneserGraph (Fin n) 1) :=
  ⟨circularCompleteGraph_one n, ⟨circularCompleteGraph_one n ▸ (kneserGraphOneIsoTop (Fin n)).symm⟩⟩

/-- **Definition 17.19**, fourth example (p. 301): `R_{n,2}` is the complement, without loops, of a
cycle with `n` vertices. -/
theorem definition_17_19_complement (n : ℕ) :
    circularCompleteGraph n 2 = (cycleGraph n)ᶜ :=
  circularCompleteGraph_two n

/-- **Proposition 17.20** (p. 301), for a graph with an edge: `χ_c(G)` is the infimum of `n / k`
over the pairs `(n, k)`, `k ≥ 1`, `n ≥ 2k`, with a homomorphism `G → R_{n,k}`. -/
theorem proposition_17_20 {G : SimpleGraph V} (hG : G ≠ ⊥) :
    circularChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧
      Nonempty (G →g circularCompleteGraph n k) ∧ x = n / k} :=
  circularChromaticNumber_eq_sInf_two_mul_le hG

/-- The remark after **Proposition 17.20** (p. 301), for a finite graph with an edge:
`χ(G) - 1 < χ_c(G) ≤ χ(G)`. -/
theorem proposition_17_20_remark [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) {n : ℕ}
    (hn : G.chromaticNumber = n) :
    (n : ℝ) - 1 < circularChromaticNumber G ∧ circularChromaticNumber G ≤ n :=
  sub_one_lt_circularChromaticNumber_and_le hG hn

end CombinatorialAlgebraicTopology
