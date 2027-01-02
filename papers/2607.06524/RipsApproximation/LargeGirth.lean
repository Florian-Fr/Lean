module

public import RipsApproximation.GraphSpaces
public import TopComb.Girth.DenseGraphs
public import TopComb.Girth.FirstHomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

/-!
# Graphs of large girth with many edges

* `RipsApproximation.kc`, `RipsApproximation.dc`: the numbers `k(c)` and `d(c)` of arXiv:2607.06524.
* `RipsApproximation.alpha`: the exponent `α(c)` of Theorem 3.8, and `RipsApproximation.alpha_eq`,
  `α(c) = 1 / d(c)`.
* `RipsApproximation.lemma_3_7`: for every prime `q` a connected bipartite graph with the girth, the
  number of vertices, the number of edges and the bound for the first homology that the paper states
  for the graph `CD(k(c), q)` of Lazebnik, Ustimenko and Woldar. The graphs here are the coset
  graphs of `TopComb.Girth.exists_connected_bipartite_graph`.
* `RipsApproximation.card_edgeSet_add_one_le_finrank_graphComplex`: the first homology of a
  connected graph with girth at least `4` has dimension at least `|E| - |V| + 1`.
* `RipsApproximation.card_edgeSet_add_one_le`: for a connected graph with girth at least
  `3 ⌊c²⌋ + 1` the rank of `H₁(VR(X)_1) → H₁(VR(X)_{c²})` is at least `|E| - |V| + 1`. This part of
  Lemma 3.6 is used in the proof of Theorem 3.8.
-/

open CategoryTheory TopComb
open scoped NNReal

namespace RipsApproximation

universe u

/-! ### The exponent -/

/-- The smallest odd integer `k(c) > 1` with `k(c) ≥ 3 ⌊c²⌋ - 4`. -/
noncomputable def kc (c : ℝ≥0) : ℕ := sInf {k | Odd k ∧ 1 < k ∧ 3 * (⌊c ^ 2⌋₊ : ℤ) - 4 ≤ k}

/-- The number `d(c) = k(c) - ⌊(k(c) + 2) / 4⌋ + 1`. -/
noncomputable def dc (c : ℝ≥0) : ℕ := kc c - (kc c + 2) / 4 + 1

/-- The exponent `α(c) = 1 / max {3, ⌊3 m / 2⌋ - 1}` with `m = ⌊(3 / 2) ⌊c²⌋⌋`. -/
noncomputable def alpha (c : ℝ≥0) : ℝ :=
  let m : ℕ := ⌊(3 / 2 : ℝ) * (⌊c ^ 2⌋₊ : ℝ)⌋₊
  1 / max 3 ((⌊3 * (m : ℝ) / 2⌋₊ : ℝ) - 1)

/-- The number `m = max {3, ⌊3 ⌊c²⌋ / 2⌋}`, for which the coset graphs of girth at least `2 m + 2`
are used. -/
noncomputable def halfGirth (c : ℝ≥0) : ℕ := max 3 (3 * ⌊c ^ 2⌋₊ / 2)

theorem one_le_floor_sq {c : ℝ≥0} (hc : 1 ≤ c) : 1 ≤ ⌊c ^ 2⌋₊ :=
  Nat.le_floor (by simpa using one_le_pow₀ hc)

theorem kc_eq {c : ℝ≥0} (hc : 1 ≤ c) : kc c = 2 * halfGirth c - 3 := by
  have hj := one_le_floor_sq hc
  refine IsLeast.csInf_eq ⟨⟨⟨halfGirth c - 2, ?_⟩, ?_, ?_⟩, fun k hk => ?_⟩
  · unfold halfGirth; omega
  · unfold halfGirth; omega
  · unfold halfGirth; omega
  · obtain ⟨⟨l, rfl⟩, h₁, h₂⟩ := hk
    unfold halfGirth
    omega

theorem dc_eq {c : ℝ≥0} (hc : 1 ≤ c) : dc c = 3 * halfGirth c / 2 - 1 := by
  rw [dc, kc_eq hc]
  have : 3 ≤ halfGirth c := le_max_left _ _
  omega

/-- The identity `α(c) = 1 / d(c)` from the proof of Theorem 3.8. -/
theorem alpha_eq {c : ℝ≥0} (hc : 1 ≤ c) : alpha c = 1 / dc c := by
  have h₁ : ⌊(3 / 2 : ℝ) * (⌊c ^ 2⌋₊ : ℝ)⌋₊ = 3 * ⌊c ^ 2⌋₊ / 2 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    congr 1
    push_cast
    ring
  have h₂ : ⌊3 * ((3 * ⌊c ^ 2⌋₊ / 2 : ℕ) : ℝ) / 2⌋₊ = 3 * (3 * ⌊c ^ 2⌋₊ / 2) / 2 := by
    rw [← Nat.floor_div_eq_div (K := ℝ) (3 * (3 * ⌊c ^ 2⌋₊ / 2)) 2, Nat.cast_mul]
    rfl
  have hj := one_le_floor_sq hc
  rw [alpha, dc_eq hc]
  simp only [h₁, h₂]
  congr 1
  have h₃ : 1 ≤ 3 * (3 * ⌊c ^ 2⌋₊ / 2) / 2 := by omega
  rw [← Nat.cast_one, ← Nat.cast_sub h₃]
  have h₄ : (3 : ℝ) = (3 : ℕ) := by norm_num
  rw [h₄, ← Nat.cast_max, Nat.cast_inj, halfGirth]
  omega

theorem one_le_dc (c : ℝ≥0) : 1 ≤ dc c := by rw [dc]; omega

theorem alpha_pos {c : ℝ≥0} (hc : 1 ≤ c) : 0 < alpha c := by
  rw [alpha_eq hc]
  have : 0 < dc c := by rw [dc]; omega
  positivity

/-! ### Estimates -/

theorem rpow_inv_le {v q d : ℕ} (hd : 1 ≤ d) (h : v ≤ 2 * q ^ d) :
    (v : ℝ) ^ (1 / (d : ℝ)) ≤ 2 ^ (1 / (d : ℝ)) * q := by
  have h₁ : (v : ℝ) ≤ 2 * (q : ℝ) ^ d := by exact_mod_cast h
  refine (Real.rpow_le_rpow (Nat.cast_nonneg v) h₁ (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg q) (by omega)]

/-- The numerical part of the proof of Theorem 3.8: `|V|^(1 + 1 / d) / 12 ≤ |E| - |V|` if
`2 |E| = q |V|`, `q ≥ 3` and `|V| ≤ 2 q^d`. -/
theorem rpow_le_of_card {v e q d : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q) (hv : 0 < v) (h : v ≤ 2 * q ^ d)
    (he : 2 * e = q * v) : 1 / 12 * (v : ℝ) ^ (1 + 1 / (d : ℝ)) + v ≤ e := by
  have hv' : (0 : ℝ) < v := Nat.cast_pos.2 hv
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h₁ : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (Real.rpow_one 2)
    exact (div_le_one (by positivity)).2 hd'
  have h₂ := rpow_inv_le hd h
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h₃ : (v : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * q :=
    h₂.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have h₄ : (2 : ℝ) * e = q * v := by exact_mod_cast he
  rw [Real.rpow_add hv', Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h₃ hv'.le, mul_le_mul_of_nonneg_left hq' hv'.le]

/-! ### First homology -/

theorem mem_cliqueComplex_iff_of_card_eq_two {V : Type*} {G : SimpleGraph V} {σ : Finset V}
    (hσ : σ.card = 2) : σ ∈ cliqueComplex G ↔ ∃ u ∈ σ, ∃ v ∈ σ, G.Adj u v := by
  classical
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hσ
  constructor
  · intro h
    exact ⟨u, by simp, v, by simp, h.2 (by simp) (by simp) huv⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨⟨u, by simp⟩, ?_⟩
    have huv' : G.Adj u v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd hab (G.irrefl), hab, hab.symm, absurd hab (G.irrefl)]
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact fun _ => huv'

/-- For a connected graph with girth at least `4` the dimension of the first homology is at least
`|E| - |V| + 1`. -/
theorem card_edgeSet_add_one_le_finrank_graphComplex (k : Type u) [Field k] {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (h : (4 : ℕ∞) ≤ G.egirth) :
    Nat.card G.edgeSet + 1 ≤ Module.finrank k
      ((SimplicialComplexCat.homology k 1).obj (.of V (graphComplex G))) + Fintype.card V := by
  classical
  have hne : Nonempty V := hG.nonempty
  have hfin : Finite (SimplicialComplexCat.of V (graphComplex G)).carrier :=
    inferInstanceAs (Finite V)
  have h₁ := SimplicialComplexCat.card_edgeSet_add_one_le k (K := graphComplex G)
    (L := graphComplex G) (G := G) le_rfl (lt_of_lt_of_le (by norm_num) h) (fun σ hσ => ?_)
    (fun σ hσ u hu v hv => ?_) (𝟙 _) rfl
  · rw [Nat.card_eq_fintype_card (α := V)] at h₁
    exact h₁.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
  · rw [← mem_cliqueComplex_iff_of_card_eq_two hσ]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hσ.le, h.2⟩⟩
  · rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact (eq_or_ne u v).elim Or.inr fun huv => Or.inl (hσ.2.2 hu hv huv)

/-- For a connected graph with girth at least `3 ⌊c²⌋ + 1` the rank of the map
`H₁(VR(X)_1) → H₁(VR(X)_{c²})` is at least `|E| - |V| + 1`, where `X` is the vertex set with the
shortest path metric. -/
theorem card_edgeSet_add_one_le (k : Type u) [Field k] {c : ℝ≥0} (hc : 1 ≤ c) {V : Type}
    [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (h : ((3 * ⌊c ^ 2⌋₊ + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    Nat.card G.edgeSet + 1 ≤
      structureRank (homology k (rips (graphSpace G hG)) 1) (le_sq_mul hc 1) + Fintype.card V := by
  classical
  have hne : Nonempty V := hG.nonempty
  rw [← Nat.card_eq_fintype_card]
  refine SimplicialComplexCat.card_edgeSet_add_one_le k (V := V)
    (K := ripsComplexAt (graphSpace G hG) 1) (L := ripsComplexAt (graphSpace G hG) (c ^ 2 * 1))
    (G := G) (one_le_floor_sq hc)
    (lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self _)) h) (fun σ hσ => ?_)
    (fun σ hσ u hu v hv => ?_)
    ((rips (graphSpace G hG)).map (homOfLE (le_sq_mul hc 1))) rfl
  · rw [(lemma_2_1 hG).2.2]
    exact mem_cliqueComplex_iff_of_card_eq_two hσ
  · rw [mul_one, (lemma_2_1 hG).1] at hσ
    rcases eq_or_ne u v with rfl | huv
    · simp
    · exact (hσ.2 hu hv huv).2

/-! ### The graphs of Lemma 3.7 -/

/-- **Lemma 3.7 of arXiv:2607.06524**, with coset graphs in place of `CD(k(c), q)`. For every
`c ≥ 1` and every prime `q` there is a connected bipartite graph with girth at least `k(c) + 5`,
which is at least `3 ⌊c²⌋ + 1`, with `|V| ≤ 2 q^d(c)`, `|E| = q |V| / 2` and
`|E| ≥ 2^(-1 - 1/d(c)) |V|^(1 + 1/d(c))`. The number of vertices is at least `q`.
The first homology of `G` has dimension at least `|E| - |V| + 1`, and at least
`|V|^(1 + 1/d(c)) / 12` if `q ≥ 3`, for every field. -/
theorem lemma_3_7 {c : ℝ≥0} (hc : 1 ≤ c) {q : ℕ} (hq : q.Prime) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ G.IsBipartite ∧
      ((kc c + 5 : ℕ) : ℕ∞) ≤ G.egirth ∧ ((3 * ⌊c ^ 2⌋₊ + 1 : ℕ) : ℕ∞) ≤ G.egirth ∧
      2 * Nat.card G.edgeSet = q * Fintype.card V ∧ q ≤ Fintype.card V ∧
      Fintype.card V ≤ 2 * q ^ dc c ∧
      (2 : ℝ) ^ (-1 - 1 / (dc c : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (dc c : ℝ)) ≤
        Nat.card G.edgeSet ∧
      ∀ (k : Type u) [Field k],
        Nat.card G.edgeSet + 1 ≤ Module.finrank k
          ((SimplicialComplexCat.homology k 1).obj (.of V (graphComplex G))) + Fintype.card V ∧
        (3 ≤ q → 1 / 12 * (Fintype.card V : ℝ) ^ (1 + 1 / (dc c : ℝ)) ≤ Module.finrank k
          ((SimplicialComplexCat.homology k 1).obj (.of V (graphComplex G)))) := by
  have := Fact.mk hq
  have h₃ : 3 ≤ halfGirth c := le_max_left _ _
  have h₄ : 3 * ⌊c ^ 2⌋₊ / 2 ≤ halfGirth c := le_max_right _ _
  obtain ⟨V, hV, G, h₁, h₂, h₅, h₆, h₇, h₈⟩ :=
    Girth.exists_connected_bipartite_graph (ZMod q) (m := halfGirth c) (by omega)
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card] at h₆ h₇ h₈
  rw [Nat.card_eq_fintype_card (α := V)] at h₆ h₇ h₈
  rw [← dc_eq hc] at h₈
  refine ⟨V, this, G, h₁, h₂, le_trans (Nat.cast_le.2 ?_) h₅, le_trans (Nat.cast_le.2 ?_) h₅, h₆,
    h₇, h₈, ?_, fun k _ => ?_⟩
  · rw [kc_eq hc]; omega
  · omega
  · have hd := one_le_dc c
    have hv : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (hq.pos.trans_le h₇)
    have h₉ := rpow_inv_le hd h₈
    have h₁₀ : (2 : ℝ) * Nat.card G.edgeSet = q * Fintype.card V := by exact_mod_cast h₆
    have h₁₁ : (2 : ℝ) ^ (-(1 / (dc c : ℝ))) * 2 ^ (1 / (dc c : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    rw [Real.rpow_add hv, Real.rpow_one, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one]
    have h₁₂ : (2 : ℝ) ^ (-(1 / (dc c : ℝ))) * (Fintype.card V : ℝ) ^ (1 / (dc c : ℝ)) ≤ q := by
      calc _ ≤ (2 : ℝ) ^ (-(1 / (dc c : ℝ))) * (2 ^ (1 / (dc c : ℝ)) * q) :=
            mul_le_mul_of_nonneg_left h₉ (by positivity)
        _ = q := by rw [← mul_assoc, h₁₁, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁₂ hv.le]
  · have hg : (4 : ℕ∞) ≤ G.egirth := le_trans (by exact_mod_cast (by omega : 4 ≤ _)) h₅
    have h₉ := card_edgeSet_add_one_le_finrank_graphComplex k h₁ hg
    refine ⟨h₉, fun hq' => ?_⟩
    have h₁₀ := rpow_le_of_card (one_le_dc c) hq' (hq.pos.trans_le h₇) h₈ h₆
    have h₁₁ : (Nat.card G.edgeSet : ℝ) + 1 ≤ Module.finrank k
        ((SimplicialComplexCat.homology k 1).obj (.of V (graphComplex G))) + Fintype.card V := by
      exact_mod_cast h₉
    linarith

end RipsApproximation
