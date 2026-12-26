module

public import TopComb.MetricGraphs.Overview

/-!
# Chapter 3, Section 2: Cayley graphs and word metrics

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 3.2.3, pp. 73–74.

Let `S` be a set of generators of a group `G`; it need not be symmetric or finite. The Cayley graph
`leftCayleyGraph S` has the vertices `G` and an edge of length `1` from `g` to `s g` for each pair
of `g ∈ G` and `s ∈ S`. The word metrics and Cayley graphs of the library have the edges from `g` to
`g s`, and `Group.wordDist S g h` is the word length of `g⁻¹ h`. The map `g ↦ g⁻¹` is an isometry
between the two graphs (`cayleyGraph_inv`), so that the statements for one of them hold for the
other one.
-/

@[expose] public section

open Set TauCeti Group Multiplicative TopComb TopComb.LengthStructures TopComb.MetricGluing
  TopComb.MetricGraphs TopComb.GromovHyperbolic TopComb.QuasiIsometries
open scoped Pointwise Topology ENNReal NNReal

namespace MetricGeometry

variable {G : Type*} [Group G] {S : Set G}

/-! ### Cayley graphs -/

/-- **The Cayley graph** (p. 73): the vertices are the elements of `G`, and there is an edge from
`g` to `s g` for each pair of `g ∈ G` and `s ∈ S`. -/
def leftCayleyGraph (S : Set G) : Multigraph G (G × S) where
  ends e b := if b then e.2 * e.1 else e.1

/-- **The Cayley graph** (p. 73): the metric graph with the edges from `g` to `s g` of length `1` is
isometric to the metric graph with the edges from `g` to `g s`, by the map `g ↦ g⁻¹`. -/
theorem cayleyGraph_inv (S : Set G) :
    ∃ Φ : MetricGraph (leftCayleyGraph S) (fun _ => 1) ≃ᵢ CayleySpace S,
      ∀ g, Φ (.vertex _ _ g) = CayleySpace.vertex S g⁻¹ := by
  let ψ : G × S ≃ G × S :=
    { toFun := fun e => ((e.2 * e.1)⁻¹, e.2)
      invFun := fun e => ((e.1 * e.2)⁻¹, e.2)
      left_inv := fun e => Prod.ext (by simp) rfl
      right_inv := fun e => Prod.ext (by simp) rfl }
  exact ⟨MetricGraph.isometryEquiv _ _ (Equiv.inv G) ψ (fun _ => true) (fun _ => rfl) fun e b => by
    cases b <;> simp [ψ, leftCayleyGraph, cayleyMultigraph], fun g => rfl⟩

/-- **Remark 3.2.18** (p. 73): a set of generators and the set that also contains the inverses have
the same word metric. -/
theorem remark_3_2_18 (S : Set G) (g h : G) : wordDist (S ∪ S⁻¹) g h = wordDist S g h := by
  have h1 : symmUnit (S ∪ S⁻¹) = symmUnit S := by
    ext x
    simp only [mem_symmUnit_iff, mem_union, Set.mem_inv, inv_inv]
    tauto
  rw [wordDist_def, wordDist_def, wordLength_def, wordLength_def, h1]

/-- **Exercise 3.2.19 (1)** (p. 73): the Cayley graph of `ℤ` with the generator `1` is the real line
with the vertices at the integers. -/
theorem exercise_3_2_19_int :
    ∃ Φ : CayleySpace ({ofAdd 1} : Set (Multiplicative ℤ)) ≃ᵢ ℝ,
      ∀ n, Φ (CayleySpace.vertex _ n) = (n.toAdd : ℝ) :=
  exists_isometryEquiv_int

/-- **Exercise 3.2.19 (2)** (p. 73): the Cayley graph of `ℤ / m`, `m ≥ 1`, with the generator `1` is
the circle of length `m`, with the vertices at the integers modulo `m`. -/
theorem exercise_3_2_19_zmod {m : ℕ} [NeZero m] :
    ∃ Φ : CayleySpace ({ofAdd 1} : Set (Multiplicative (ZMod m))) ≃ᵢ AddCircle (m : ℝ),
      ∀ k, Φ (CayleySpace.vertex _ k) = ((k.toAdd.val : ℝ) : AddCircle (m : ℝ)) :=
  exists_isometryEquiv_zmod

/-- **Exercise 3.2.19 (3)** (p. 73): the Cayley graph of `ℤ²` with the generators `(1, 0)`, `(0, 1)`
is the union of the lines `x = n` and `y = n`, `n ∈ ℤ`, in the plane, with the intrinsic metric. -/
theorem exercise_3_2_19_square :
    ∃ Φ : CayleySpace ({ofAdd (1, 0), ofAdd (0, 1)} : Set (Multiplicative (ℤ × ℤ))) ≃ᵢ
        IntrinsicSpace {z : ℂ | (∃ n : ℤ, z.re = n) ∨ ∃ n : ℤ, z.im = n},
      ∀ g, ((toIntrinsicSpace.symm (Φ (CayleySpace.vertex _ g)) :
        {z : ℂ | (∃ n : ℤ, z.re = n) ∨ ∃ n : ℤ, z.im = n}) : ℂ) =
          g.toAdd.1 + g.toAdd.2 * Complex.I :=
  exists_isometryEquiv_square

/-- **Exercise 3.2.19 (4)** (p. 73): the Cayley graph of `ℤ²` with the generators `(1, 0)`,
`(0, 1)`, `(1, 1)` is the union of the lines `x = n`, `y = n` and `x - y = n`, `n ∈ ℤ`, in the
plane, with the intrinsic metric. The coordinates `x`, `y` are those of the basis `1`,
`ω = (-1 + √3 i) / 2`, so that the triangles are regular with sides of length `1`. -/
theorem exercise_3_2_19_triangle :
    ∃ Φ : CayleySpace ({ofAdd (1, 0), ofAdd (0, 1), ofAdd (1, 1)} :
        Set (Multiplicative (ℤ × ℤ))) ≃ᵢ
      IntrinsicSpace {z : ℂ | ∃ x y : ℝ, (x : ℂ) + y * (⟨-1 / 2, √3 / 2⟩ : ℂ) = z ∧
        ((∃ n : ℤ, x = n) ∨ (∃ n : ℤ, y = n) ∨ ∃ n : ℤ, x - y = n)},
      ∀ g, ((toIntrinsicSpace.symm (Φ (CayleySpace.vertex _ g)) :
        {z : ℂ | ∃ x y : ℝ, (x : ℂ) + y * (⟨-1 / 2, √3 / 2⟩ : ℂ) = z ∧
          ((∃ n : ℤ, x = n) ∨ (∃ n : ℤ, y = n) ∨ ∃ n : ℤ, x - y = n)}) : ℂ) =
        g.toAdd.1 + g.toAdd.2 * (⟨-1 / 2, √3 / 2⟩ : ℂ) :=
  exists_isometryEquiv_triangle

/-- **Exercise 3.2.19 (5)** (pp. 73–74): the Cayley graph of the free group with two generators is a
tree. Any two points are the ends of exactly one arc, no subset is homeomorphic to the circle, and
at every vertex there are four ends of edges. -/
theorem exercise_3_2_19_free :
    IsConnected (cayleyMultigraph (range (FreeGroup.of : Fin 2 → _))) ∧
    IsTopologicalTree (CayleySpace (range (FreeGroup.of : Fin 2 → _))) ∧
    (∀ f : Circle → CayleySpace (range (FreeGroup.of : Fin 2 → _)), ¬ Topology.IsEmbedding f) ∧
    ∀ g : FreeGroup (Fin 2), Nat.card {p : (FreeGroup (Fin 2) × range (FreeGroup.of : Fin 2 → _)) ×
      Bool // (cayleyMultigraph _).ends p.1 p.2 = g} = 4 := by
  have hc : IsConnected (cayleyMultigraph (range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))) :=
    isTree_cayleyMultigraph_freeGroup.toIsConnected
  have : Fact (Subgroup.closure (range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) = ⊤) :=
    ⟨isConnected_cayleyMultigraph_iff.1 hc⟩
  have ht := (isRealTree_cayleySpace_freeGroup (α := Fin 2)).isTopologicalTree
  exact ⟨hc, ht, not_isEmbedding_circle ht, card_ends_cayleyMultigraph_freeGroup⟩

/-! ### Word metrics -/

/-- **Definition 3.2.20** (p. 74): the word metric is the restriction of the distance of the Cayley
graph to its vertices. For the edges from `g` to `g s` it is the word length of `g⁻¹ h`, and for the
edges from `g` to `s g` it is the word length of `g h⁻¹`. -/
theorem definition_3_2_20 (hS : Subgroup.closure S = ⊤) (g h : G) :
    edist (CayleySpace.vertex S g) (CayleySpace.vertex S h) = wordLength S (g⁻¹ * h) ∧
      edist (MetricGraph.vertex (leftCayleyGraph S) (fun _ => 1) g) (.vertex _ _ h) =
        wordLength S (g * h⁻¹) := by
  have key (g h : G) :
      edist (CayleySpace.vertex S g) (CayleySpace.vertex S h) = wordLength S (g⁻¹ * h) := by
    rw [MetricGraph.edist_vertex_vertex, vertexEDist_cayleyMultigraph hS]
  refine ⟨key g h, ?_⟩
  obtain ⟨Φ, hΦ⟩ := cayleyGraph_inv S
  rw [← Φ.edist_eq, hΦ, hΦ, key, inv_inv]

/-- **Exercise 3.2.21** (p. 74): the word metric is a metric with finite values. -/
theorem exercise_3_2_21 (hS : Subgroup.closure S = ⊤) :
    (∀ g h : G, edist (CayleySpace.vertex S g) (CayleySpace.vertex S h) =
      ENNReal.ofReal (wordDist S g h)) ∧
    (∀ g h, wordDist S g h = 0 ↔ g = h) ∧ (∀ g h, wordDist S g h = wordDist S h g) ∧
      ∀ g h k, wordDist S g k ≤ wordDist S g h + wordDist S h k := by
  refine ⟨fun g h => ?_, fun g h => ?_, wordDist_comm S, wordDist_triangle hS⟩
  · rw [(definition_3_2_20 hS g h).1, wordDist_def, ENNReal.ofReal_natCast]
  · rw [wordDist_def, Nat.cast_eq_zero, wordLength_eq_zero_iff (hS ▸ Subgroup.mem_top _),
      inv_mul_eq_one]

/-- **Exercise 3.2.22** (p. 74), `ℤ` with the generator `1`: the word metric is `|n - m|`, and the
balls of radius `5` have `11` elements. -/
theorem exercise_3_2_22_int :
    (∀ m n : ℤ, wordDist {ofAdd 1} (ofAdd m) (ofAdd n) = |(n - m : ℝ)|) ∧
      {n | wordLength ({ofAdd 1} : Set (Multiplicative ℤ)) n ≤ 5}.ncard = 11 := by
  refine ⟨fun m n => ?_, wordGrowth_int_five⟩
  rw [wordDist_def, wordLength_int, Nat.cast_natAbs]
  simp [neg_add_eq_sub]

/-- **Exercise 3.2.22** (p. 74), `ℤ / m` with the generator `1`: the word length of `k`,
`0 ≤ k < m`, is the minimum of `k` and `m - k`, and the balls of radius `5` have `min m 11`
elements. -/
theorem exercise_3_2_22_zmod {m : ℕ} [NeZero m] :
    (∀ k : Multiplicative (ZMod m),
      wordLength {ofAdd (1 : ZMod m)} k = min k.toAdd.val (m - k.toAdd.val)) ∧
      {k | wordLength ({ofAdd 1} : Set (Multiplicative (ZMod m))) k ≤ 5}.ncard = min m 11 :=
  ⟨wordLength_zmod, wordGrowth_zmod_five⟩

/-- **Exercise 3.2.22** (p. 74), `ℤ²` with the generators `(1, 0)`, `(0, 1)`: the word length of
`(a, b)` is `|a| + |b|`, and the balls of radius `5` have `61` elements. -/
theorem exercise_3_2_22_square :
    (∀ g : Multiplicative (ℤ × ℤ), wordLength {ofAdd (1, 0), ofAdd (0, 1)} g =
      g.toAdd.1.natAbs + g.toAdd.2.natAbs) ∧
      {g : Multiplicative (ℤ × ℤ) | wordLength {ofAdd (1, 0), ofAdd (0, 1)} g ≤ 5}.ncard = 61 :=
  ⟨wordLength_square, wordGrowth_square_five⟩

/-- **Exercise 3.2.22** (p. 74), `ℤ²` with the generators `(1, 0)`, `(0, 1)`, `(1, 1)`: the word
length of `(a, b)` is the maximum of `|a|`, `|b|` and `|a - b|`, and the balls of radius `5` have
`91` elements. -/
theorem exercise_3_2_22_triangle :
    (∀ g : Multiplicative (ℤ × ℤ), wordLength {ofAdd (1, 0), ofAdd (0, 1), ofAdd (1, 1)} g =
      max (max g.toAdd.1.natAbs g.toAdd.2.natAbs) (g.toAdd.1 - g.toAdd.2).natAbs) ∧
      {g : Multiplicative (ℤ × ℤ) |
        wordLength {ofAdd (1, 0), ofAdd (0, 1), ofAdd (1, 1)} g ≤ 5}.ncard = 91 :=
  ⟨wordLength_triangle, wordGrowth_triangle_five⟩

/-- **Exercise 3.2.23** (p. 74): let `S` be a symmetric set of generators. The distance of `g` and
`h` in the Cayley graph with the edges from `g` to `s g` is the smallest number `n` such that
`g = h₁ h₂ ⋯ hₙ h` with `hᵢ ∈ S`. -/
theorem exercise_3_2_23 (hS : Subgroup.closure S = ⊤) (hsymm : S⁻¹ = S) (g h : G) :
    ∃ n : ℕ, edist (MetricGraph.vertex (leftCayleyGraph S) (fun _ => 1) g) (.vertex _ _ h) = n ∧
      IsLeast {n : ℕ | ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.length = n ∧ g = w.prod * h} n := by
  refine ⟨wordLength S (g * h⁻¹), (definition_3_2_20 hS g h).2, ?_, ?_⟩
  · have hmem : g * h⁻¹ ∈ Submonoid.closure S := by
      have h1 := Subgroup.closure_toSubmonoid S
      rw [hsymm, union_self, hS] at h1
      rw [← h1]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    refine ⟨w, hw.1, ?_, by rw [hw.2, inv_mul_cancel_right]⟩
    rw [hlen, wordLength_eq_setWordLength_of_symm hsymm]
  · rintro n ⟨w, hw, rfl, hg⟩
    rw [wordLength_eq_setWordLength_of_symm hsymm]
    exact Monoid.setWordLength_le_length ⟨hw, by rw [hg, mul_inv_cancel_right]⟩

/-- **After Exercise 3.2.23** (p. 74): for the edges from `g` to `g s` the distance of `g` and `h`
is the length of a shortest word in the generators that is equal to `g⁻¹ h`. -/
theorem exercise_3_2_23_right (hS : Subgroup.closure S = ⊤) (hsymm : S⁻¹ = S) (g h : G) :
    ∃ n : ℕ, edist (CayleySpace.vertex S g) (CayleySpace.vertex S h) = n ∧
      IsLeast {n : ℕ | ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.length = n ∧ w.prod = g⁻¹ * h} n := by
  obtain ⟨n, h1, h2⟩ := exercise_3_2_23 hS hsymm g⁻¹ h⁻¹
  refine ⟨n, ?_, ?_⟩
  · rw [← h1, (definition_3_2_20 hS _ _).1, (definition_3_2_20 hS _ _).2, inv_inv]
  · simpa only [← mul_inv_eq_iff_eq_mul, inv_inv, eq_comm (a := g⁻¹ * h)] using h2

end MetricGeometry
