module

public import TopComb.BorsukUlam
public import TopComb.Kneser.GaleHemisphere
public import TopComb.Kneser.HypergraphChromatic
public import TopComb.Kneser.VertexCritical

/-!
# Section 4: the conjecture of Kneser and its generalizations

A. Björner, *Topological methods*, Section 4, pp. 1825–1827.

A partition of the `n`-subsets of a finite set `X` into `m` classes is given by a function
`c : {A : Finset X // A.card = n} → Fin m`; empty classes are allowed. The graph `KG_{n,k}` of the
chapter is `SimpleGraph.kneserGraph X n` for a set `X` with `2n + k` elements: its vertices are the
`n`-subsets of `X`, and its edges are the pairs of disjoint `n`-subsets. The graph of A. Schrijver
is its induced subgraph on the `n`-subsets of `Fin (2 * n + k)` that contain no two consecutive
elements in the circular order.
-/

public section

open TopComb Finset Metric
open scoped RealInnerProductSpace

namespace TopologicalMethods

variable {X : Type*} [Fintype X] {n k t : ℕ}

/-- **Theorem 4.1** (p. 1825; L. Lovász): if the `n`-subsets of a set with `2n + k` elements are
partitioned into `k + 1` classes, then some class contains two disjoint `n`-sets. -/
theorem theorem_4_1 (hn : 1 ≤ n) (hX : Fintype.card X = 2 * n + k)
    (c : {A : Finset X // A.card = n} → Fin (k + 1)) : ∃ A B, c A = c B ∧ Disjoint A.1 B.1 := by
  obtain ⟨A, B, hAB, h⟩ := SimpleGraph.exists_monochromatic_edge_kneserGraph (V := X) hn (by omega)
    (by rw [Fintype.card_fin]; omega) c
  exact ⟨A, B, h, (SimpleGraph.kneserGraph_adj_iff_disjoint hn _ _).1 hAB⟩

/-- **Section 4, `k + 2` classes suffice** (p. 1825): the `n`-subsets of a set with `2n + k`
elements can be partitioned into `k + 2` classes such that any two `n`-sets in the same class
intersect. -/
theorem section_4_upper_bound (hn : 1 ≤ n) (hX : Fintype.card X = 2 * n + k) :
    ∃ c : {A : Finset X // A.card = n} → Fin (k + 2), ∀ A B, c A = c B → ¬Disjoint A.1 B.1 := by
  obtain ⟨c⟩ := SimpleGraph.colorable_kneserGraph (V := X) hn (by omega)
  have h : Fintype.card X - 2 * n + 2 = k + 2 := by omega
  rw [h] at c
  exact ⟨c, fun A B hAB hd => c.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hn _ _).2 hd) hAB⟩

/-- **Section 4, Theorem 4.1 for graphs** (p. 1825): the graph `KG_{n,k}` is not
`(k + 1)`-colorable. -/
theorem section_4_kneser_graph (hn : 1 ≤ n) (hX : Fintype.card X = 2 * n + k) :
    ¬(SimpleGraph.kneserGraph X n).Colorable (k + 1) := by
  rintro ⟨c⟩
  obtain ⟨A, B, h, hd⟩ := theorem_4_1 hn hX c
  exact c.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hn _ _).2 hd) h

/-- **Section 4, the theorem of Gale** (p. 1825; D. Gale): for `n, k ≥ 1` there are `2n + k` points
on the sphere `S^k` such that every open hemisphere contains at least `n` of them. -/
theorem section_4_gale (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ x : Fin (2 * n + k) → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Function.Injective x ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        n ≤ #{i | 0 < ⟪(u : EuclideanSpace ℝ (Fin (k + 1))), x i⟫} := by
  obtain ⟨x, hx, h⟩ := exists_gale_configuration k hn
  refine ⟨x, hx hk, fun u => h u fun h0 => ?_⟩
  have := u.2
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
  exact zero_ne_one this

/-- The sets without consecutive elements in the circular order are the independent sets of the
cycle. -/
private theorem isCyclicallyStable_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N) {A : Finset (Fin N)} :
    A.IsCyclicallyStable ↔ ∀ i, ¬(i ∈ A ∧ i + 1 ∈ A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [isCyclicallyStable_def]
  constructor
  · rintro h i ⟨h1, h2⟩
    refine h h1 h2 (fun h => ?_) (SimpleGraph.cycleGraph_adj.2 (Or.inr (add_sub_cancel_left i 1)))
    exact one_ne_zero (left_eq_add.1 h)
  · intro h i hi j hj _ hadj
    rcases SimpleGraph.cycleGraph_adj.1 hadj with h1 | h1
    · exact h j ⟨hj, by rwa [← h1, add_sub_cancel]⟩
    · exact h i ⟨hi, by rwa [← h1, add_sub_cancel]⟩

/-- **Section 4, the theorem of Schrijver** (p. 1827; A. Schrijver): if the `n`-subsets of the
`(2n + k)`-element circularly ordered set that contain no two consecutive elements are partitioned
into `k + 1` classes, then some class contains two disjoint sets. -/
theorem section_4_schrijver (hn : 1 ≤ n) [NeZero (2 * n + k)]
    (c : {A : Finset (Fin (2 * n + k)) // A.card = n ∧ ∀ i, ¬(i ∈ A ∧ i + 1 ∈ A)} → Fin (k + 1)) :
    ∃ A B, c A = c B ∧ Disjoint A.1 B.1 := by
  have hmem (A : cyclicallyStableFinsets (2 * n + k) n) :
      A.1.card = n ∧ ∀ i, ¬(i ∈ A.1 ∧ i + 1 ∈ A.1) :=
    (mem_cyclicallyStableFinsets.1 A.2).imp_right (isCyclicallyStable_iff (by omega)).1
  obtain ⟨A, B, hAB, h⟩ := SimpleGraph.exists_monochromatic_edge_schrijverGraph (n := 2 * n + k) hn
    (by omega) (by rw [Fintype.card_fin]; omega) fun A => c ⟨A.1, hmem A⟩
  exact ⟨_, _, h, hAB.2⟩

/-- **Section 4, minimality of the class of Schrijver** (p. 1827; A. Schrijver): if one of the
`n`-subsets without consecutive elements is omitted, then the other ones can be partitioned into
`k + 1` classes such that any two sets in the same class intersect. -/
theorem section_4_schrijver_minimal (hn : 1 ≤ n) [NeZero (2 * n + k)] (S : Finset (Fin (2 * n + k)))
    (hS : S.card = n ∧ ∀ i, ¬(i ∈ S ∧ i + 1 ∈ S)) :
    ∃ c : {A : Finset (Fin (2 * n + k)) // (A.card = n ∧ ∀ i, ¬(i ∈ A ∧ i + 1 ∈ A)) ∧ A ≠ S} →
      Fin (k + 1), ∀ A B, c A = c B → ¬Disjoint A.1 B.1 := by
  have hst : ∀ A : Finset (Fin (2 * n + k)), (∀ i, ¬(i ∈ A ∧ i + 1 ∈ A)) → IsStable 2 A :=
    fun A hA => isStable_two_of_isCyclicallyStable ((isCyclicallyStable_iff (by omega)).2 hA)
  obtain ⟨c, hc, hp⟩ := familyColorable_isStable_ne hn (by omega) hS.1 (hst S hS.2)
  have hF (A : {A : Finset (Fin (2 * n + k)) //
      (A.card = n ∧ ∀ i, ¬(i ∈ A ∧ i + 1 ∈ A)) ∧ A ≠ S}) :
      A.1 ∈ {σ | σ ∈ kSets (2 * n + k) n ∧ IsStable 2 σ ∧ σ ≠ S} :=
    ⟨A.2.1.1, hst _ A.2.1.2, A.2.2⟩
  refine ⟨fun A => ⟨c A.1, (hc _ (hF A)).trans_eq (by omega)⟩, fun A B he hd => ?_⟩
  obtain ⟨i, j, hij⟩ := hp ![A.1, B.1] (by
    intro i; fin_cases i
    exacts [hF A, hF B]) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hd.symm])
  have he' : c A.1 = c B.1 := congrArg Fin.val he
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Theorem 4.3** (p. 1827; N. Alon, P. Frankl, L. Lovász): let `n, t ≥ 1`. If the `n`-subsets of
a set with `t n + (t - 1) k` elements are partitioned into `k + 1` classes, then some class contains
`t` pairwise disjoint `n`-sets. -/
theorem theorem_4_3 (hn : 1 ≤ n) (ht : 1 ≤ t) (hX : Fintype.card X = t * n + (t - 1) * k)
    (c : {A : Finset X // A.card = n} → Fin (k + 1)) :
    ∃ A : Fin t → {A : Finset X // A.card = n},
      (∀ i j, i ≠ j → Disjoint (A i).1 (A j).1) ∧ ∀ i j, c (A i) = c (A j) := by
  classical
  rcases Nat.lt_or_ge 1 t with ht2 | ht1
  · have hlow : ¬FamilyColorable t (k + 1) (kSets (Fintype.card X) n) := by
      intro h
      have h1 := familyChromatic_le h
      rw [familyChromatic_kSets ht2 hn (by omega),
        Nat.div_le_iff_le_mul_add_pred (by omega)] at h1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : (s + 2) * (m + 1) = (s + 2) * m + (s + 2) := by ring
      have e2 : (s + 1) * (k + 1) = (s + 1) * k + (s + 1) := by ring
      simp only [Nat.add_sub_cancel, show s + 2 - 1 = s + 1 by omega] at h1 hX
      rw [e2] at h1
      omega
    let e := Fintype.equivFin X
    have hcard : ∀ B : Finset (Fin (Fintype.card X)), B.card = n →
        (B.map e.symm.toEmbedding).card = n := fun B hB => by rw [card_map, hB]
    obtain ⟨σ, hσ, hd, hc⟩ := not_familyColorable_iff.1 hlow
      (fun B => if h : B ∈ kSets (Fintype.card X) n then c ⟨_, hcard B h⟩ else 0) fun B hB => by
        rw [dite_eq_left hB]
        exact (c _).2
    refine ⟨fun i => ⟨_, hcard _ (hσ i)⟩, fun i j hij => (disjoint_map _).2 (hd i j hij),
      fun i j => ?_⟩
    have h := hc i j
    rw [dite_eq_left (hσ i), dite_eq_left (hσ j)] at h
    exact Fin.ext h
  · obtain rfl : t = 1 := le_antisymm ht1 ht
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := n)
      (by rw [card_univ, hX]; omega)
    exact ⟨fun _ => ⟨A, hA⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ _ => rfl⟩

/-- **Section 4, Theorem 4.3 for products** (p. 1827): if the statement of Theorem 4.3 holds for two
values `t₁` and `t₂` of `t`, for all `n` and `k`, then it holds for `t₁ t₂`. The proof is the
elementary argument that the chapter mentions: the sets with `t₂ n + (t₂ - 1) k` elements are
partitioned according to the class of `t₂` pairwise disjoint `n`-sets that they contain. -/
theorem section_4_products {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (h₁ : ∀ n k : ℕ, 1 ≤ n → ∀ (Y : Type) [Fintype Y], Fintype.card Y = t₁ * n + (t₁ - 1) * k →
      ∀ c : {A : Finset Y // A.card = n} → Fin (k + 1), ∃ A : Fin t₁ → {A : Finset Y // A.card = n},
        (∀ i j, i ≠ j → Disjoint (A i).1 (A j).1) ∧ ∀ i j, c (A i) = c (A j))
    (h₂ : ∀ n k : ℕ, 1 ≤ n → ∀ (Y : Type) [Fintype Y], Fintype.card Y = t₂ * n + (t₂ - 1) * k →
      ∀ c : {A : Finset Y // A.card = n} → Fin (k + 1), ∃ A : Fin t₂ → {A : Finset Y // A.card = n},
        (∀ i j, i ≠ j → Disjoint (A i).1 (A j).1) ∧ ∀ i j, c (A i) = c (A j))
    (n k : ℕ) (hn : 1 ≤ n) (Y : Type) [Fintype Y]
    (hY : Fintype.card Y = t₁ * t₂ * n + (t₁ * t₂ - 1) * k)
    (c : {A : Finset Y // A.card = n} → Fin (k + 1)) :
    ∃ A : Fin (t₁ * t₂) → {A : Finset Y // A.card = n},
      (∀ i j, i ≠ j → Disjoint (A i).1 (A j).1) ∧ ∀ i j, c (A i) = c (A j) := by
  classical
  set m := t₂ * n + (t₂ - 1) * k with hm
  -- `t₂` disjoint sets in the same class inside every set with `m` elements
  have key : ∀ Z : {Z : Finset Y // Z.card = m}, ∃ (A : Fin t₂ → {A : Finset Y // A.card = n})
      (a : Fin (k + 1)), (∀ i, (A i).1 ⊆ Z.1) ∧ (∀ i j, i ≠ j → Disjoint (A i).1 (A j).1) ∧
        ∀ i, c (A i) = a := by
    intro Z
    have hcard : ∀ B : Finset Z.1, B.card = n → (B.map (Function.Embedding.subtype _)).card = n :=
      fun B hB => by rw [card_map, hB]
    obtain ⟨A, hA, hc⟩ := h₂ n k hn Z.1 (by rw [Fintype.card_coe, Z.2])
      fun B => c ⟨_, hcard B.1 B.2⟩
    refine ⟨fun i => ⟨_, hcard _ (A i).2⟩, c ⟨_, hcard _ (A ⟨0, ht₂⟩).2⟩, fun i => ?_,
      fun i j hij => (disjoint_map _).2 (hA i j hij), fun i => hc i ⟨0, ht₂⟩⟩
    intro y hy
    obtain ⟨z, -, rfl⟩ := mem_map.1 hy
    exact z.2
  choose A a hAZ hAd hAc using key
  have hY' : Fintype.card Y = t₁ * m + (t₁ - 1) * k := by
    obtain ⟨s, rfl⟩ : ∃ s, t₁ = s + 1 := ⟨t₁ - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, t₂ = u + 1 := ⟨t₂ - 1, by omega⟩
    have e : (s + 1) * (u + 1) - 1 = (s + 1) * u + s := by
      rw [mul_add, mul_one]
      omega
    rw [hY, hm, e, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  obtain ⟨Z, hZ, hZa⟩ := h₁ m k (by nlinarith [Nat.zero_le ((t₂ - 1) * k)]) Y hY' a
  refine ⟨fun x => A (Z (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2,
    fun x y hxy => ?_, fun x y => by rw [hAc, hAc]; exact hZa _ _⟩
  by_cases h : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
  · have h' : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun h' =>
      hxy (finProdFinEquiv.symm.injective (Prod.ext h h'))
    beta_reduce
    rw [h]
    exact hAd _ _ _ h'
  · exact (hZ _ _ h).mono (hAZ _ _) (hAZ _ _)

end TopologicalMethods
